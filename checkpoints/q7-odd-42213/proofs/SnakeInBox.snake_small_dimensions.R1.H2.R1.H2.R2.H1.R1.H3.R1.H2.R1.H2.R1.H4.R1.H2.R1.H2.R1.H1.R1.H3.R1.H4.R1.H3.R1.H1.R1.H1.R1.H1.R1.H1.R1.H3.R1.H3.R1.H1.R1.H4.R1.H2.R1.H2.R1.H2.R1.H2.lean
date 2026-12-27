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
private def s2691904 : Store4 := (node (node (node (node (node (lf 57349) (lf 3154436111) (lf 679955) (lf 8255299679)) (node (lf 2951695242168969035784) (lf 30239925518358) (lf 1135030266232520860) (lf 3260747)) (node (lf 12819062927) (lf 105015844192430) (lf 1108016365385072806) (lf 15033720928)) (node (lf 11745435815) (lf 6241787981) (lf 141303419347121) (lf 138553498501216))) (node (node (lf 4630814725) (lf 62125695688745) (lf 122609976631495) (lf 3162371)) (node (lf 1728659) (lf 136901614280873) (lf 14967070935) (lf 3178861)) (node (lf 15100813469) (lf 1728707) (lf 1007723) (lf 131952670539816)) (node (lf 26391030824968) (lf 1695823) (lf 2023651) (lf 26391030824968))) (node (node (lf 4765048839) (lf 97318390276241) (lf 4501428942933745877018) (lf 3293467)) (node (lf 1515681) (lf 4094124061) (lf 141302345441441) (lf 98965710602256)) (node (lf 1859747) (lf 1630279) (lf 110016824868412175078228012) (lf 123157516910646)) (node (lf 1433773) (lf 13893165199) (lf 2039929) (lf 1433773))) (node (node (lf 11342520453) (lf 12550856883) (lf 6510321693) (lf 3195179)) (node (lf 1286173) (lf 139100905971885) (lf 55531914428452) (lf 123155772080156)) (node (lf 125905424130181) (lf 5369266184) (lf 13503521126143666798638) (lf 16643981379)) (node (lf 7315234853) (lf 6510223377) (lf 16980598971) (lf 7315234853)))) (node (node (node (lf 1106053) (lf 4058562945784431820814) (lf 14698569875) (lf 8188182622)) (node (lf 7674566190327676371080) (lf 9076653869361651925158) (lf 6510338139) (lf 3211601)) (node (lf 122058542678170) (lf 4094042145) (lf 16712081641) (lf 16107462768)) (node (lf 100617059360903) (lf 7315628109) (lf 9445818464107210014896) (lf 136354743648356))) (node (node (lf 1155205) (lf 3288703017) (lf 1108007568621101254) (lf 3227907)) (node (lf 1482899) (lf 4228358203) (lf 53332690051153) (lf 3342701)) (node (lf 10805813393) (lf 6778626117) (lf 2056427) (lf 12080144436)) (node (lf 128104447402121) (lf 6375989319) (lf 2056403) (lf 128104447402121))) (node (node (lf 13355835527) (lf 797232803100295312) (lf 14967070875) (lf 3326241)) (node (lf 1777849) (lf 4094074925) (lf 9445746397716005191840) (lf 123154966773776)) (node (lf 29139809902597) (lf 12027664488512300269574) (lf 139104396091597) (lf 131953610063926)) (node (lf 1433763) (lf 8781650092566125265038) (lf 1153058410315186392) (lf 1433763))) (node (node (lf 95118293082253) (lf 1482805) (lf 8389369933) (lf 3326251)) (node (lf 270233571774644236) (lf 1135011022429913260) (lf 1044961022799544484) (lf 131951865233436)) (node (lf 6641602578041397330052) (lf 1695949) (lf 16040714415) (lf 123159664394326)) (node (lf 11879686285) (lf 132506252353743) (lf 68726792364093) (lf 11879686285)))) (node (node (node (lf 1204359) (lf 12819226791) (lf 753746) (lf 141304224751857)) (node (lf 7674638256168252833928) (lf 1107989974220161190) (lf 6376087639) (lf 3342685)) (node (lf 1318945) (lf 4026925088) (lf 132506789388457) (lf 100066832859176)) (node (lf 6715398561535624495238) (lf 14027432077) (lf 1007715) (lf 16643981419))) (node (node (lf 1613957) (lf 3288670225) (lf 16711885015) (lf 3326211)) (node (lf 1482885) (lf 16845873339) (lf 53332622934096) (lf 3309935)) (node (lf 1335331) (lf 6778560517) (lf 62129722662957) (lf 125356405981236)) (node (lf 6789194545579406164104) (lf 7449731087) (lf 1728691) (lf 6789194545579406164104))) (node (node (lf 2751537159) (lf 3691421747) (lf 1810525) (lf 3309861)) (node (lf 1270064576834265106) (lf 8389107757) (lf 1859683) (lf 136349106503696)) (node (lf 55528894341157) (lf 14430036103) (lf 130307497500845) (lf 14362894422)) (node (lf 1925307) (lf 5436465169) (lf 1153058409375531192) (lf 1925307))) (node (node (lf 96216999387271) (lf 4026966052) (lf 139103322218715) (lf 3350935)) (node (lf 14832345243) (lf 516155) (lf 16040927431) (lf 12080021539)) (node (lf 30239724216359) (lf 1695939) (lf 62129856946225) (lf 131955757547606)) (node (lf 15906218149) (lf 123709085556881) (lf 68726725247036) (lf 15906218149)))) (node (node (node (lf 1597587) (lf 16040583343) (lf 51682885648454) (lf 141304157634800)) (node (lf 3422773267) (lf 12416639145) (lf 15101321435) (lf 3195235)) (node (lf 6509830161) (lf 680003) (lf 1925227) (lf 123156577386536)) (node (lf 26940786647049) (lf 15906611405) (lf 811059) (lf 136355548954736))) (node (node (lf 2617319431) (lf 91882494582086001678942224) (lf 6241869907) (lf 3277079)) (node (lf 47832446984199) (lf 16845856923) (lf 123710025212065) (lf 3219847)) (node (lf 811043) (lf 125907840311429) (lf 68726792429613) (lf 136351522422836)) (node (lf 8560118009301034107016) (lf 16040730831) (lf 16712130743) (lf 8560118009301034107016))) (node (node (lf 9731907719) (lf 3691405331) (lf 8389369947) (lf 3260711)) (node (lf 120407060603027) (lf 68723570810909) (lf 55531981545509) (lf 98966515908636)) (node (lf 88255274414894044026257412) (lf 5369282628) (lf 1957999) (lf 1925187)) (node (lf 4094042157) (lf 7583965261) (lf 8389615675) (lf 4094042157))) (node (node (lf 11745222791) (lf 1499191) (lf 123709890863261) (lf 3342663)) (node (lf 14832345229) (lf 4228341815) (lf 1108016365787955366) (lf 1597475)) (node (lf 10846892702916925472774) (lf 1925339) (lf 62129655382064) (lf 15033262176)) (node (lf 1433647) (lf 1080978823360118928) (lf 1153060609606910140) (lf 1433647))))) (node (node (node (node (lf 155653) (lf 7449468967) (lf 6107619411) (lf 8255299647)) (node (lf 114908697059465) (lf 34088551759894) (lf 1135030266232406172) (lf 3293515)) (node (lf 14966841499) (lf 4228358193) (lf 16175145189) (lf 15302156388)) (node (lf 100616656707719) (lf 7315529805) (lf 141303419314385) (lf 15301697636))) (node (node (lf 9463472261) (lf 3288719377) (lf 999917878962176198) (lf 3187075)) (node (lf 12013756563) (lf 16711622837) (lf 14967038159) (lf 3195245)) (node (lf 1319057) (lf 1859779) (lf 1941739) (lf 136350717116456)) (node (lf 97318121824421) (lf 5436465223) (lf 2023635) (lf 97318121824421))) (node (node (lf 11208302727) (lf 132503030833321) (lf 14967087323) (lf 3326235)) (node (lf 1777825) (lf 8389107771) (lf 141302345375905) (lf 100065222246416)) (node (lf 1351717) (lf 5839118407) (lf 139104396091621) (lf 125356540198966)) (node (lf 1417379) (lf 16040845519) (lf 136905775456441) (lf 1417379))) (node (node (lf 11342585993) (lf 12282388627) (lf 68725987057741) (lf 3244331)) (node (lf 51131384569883) (lf 139100905971869) (lf 59380406452260) (lf 125354795368476)) (node (lf 125906229502117) (lf 647245) (lf 16175194319) (lf 16644595832)) (node (lf 7315365933) (lf 7583965201) (lf 16846119099) (lf 7315365933)))) (node (node (node (lf 1204357) (lf 11879702695) (lf 981902380672499858) (lf 8188182590)) (node (lf 7674638247921714299016) (lf 1107989974287311026) (lf 53332690001999) (lf 3178845)) (node (lf 999903581619568782) (lf 4161241136) (lf 16175145129) (lf 16644333688)) (node (lf 12282355879) (lf 14027432133) (lf 8892402629997261095088) (lf 138553766936676))) (node (node (lf 11074117765) (lf 3288702993) (lf 1108007568553951430) (lf 3252619)) (node (lf 12147990675) (lf 4094124083) (lf 53332690051105) (lf 3211631)) (node (lf 15100813469) (lf 5167947781) (lf 1941613) (lf 13087703092)) (node (lf 128104984289445) (lf 7449731143) (lf 2056371) (lf 128104984289445))) (node (node (lf 13356032135) (lf 1080961229026328744) (lf 14698569883) (lf 3178789)) (node (lf 14564139169) (lf 4094074909) (lf 9445746397716005126304) (lf 125353990062096)) (node (lf 55528894308389) (lf 14430101703) (lf 139104396091565) (lf 136351656640566)) (node (lf 1532079) (lf 1712209) (lf 1153058410315186360) (lf 1532079))) (node (node (lf 112710479126669) (lf 32988906012708) (lf 6241755165) (lf 3178801)) (node (lf 414364153214640154) (lf 1135011022429847708) (lf 1062975421309026468) (lf 136349911810076)) (node (lf 8412490009117514285188) (lf 1679555) (lf 1080995317913600174) (lf 125358687682646)) (node (lf 15906250925) (lf 123709085573265) (lf 68727664902236) (lf 15906250925)))) (node (node (node (lf 1335431) (lf 11745419407) (lf 671812) (lf 141304224751841)) (node (lf 1204243) (lf 101717107974313) (lf 6376054863) (lf 3211615)) (node (lf 2214830097) (lf 1597507) (lf 136904835899561) (lf 11274838056)) (node (lf 1384489) (lf 14832738501) (lf 1007699) (lf 16644923512))) (node (node (lf 13221798021) (lf 7583703081) (lf 16711950553) (lf 3350935)) (node (lf 12147990661) (lf 12819325083) (lf 53332622934048) (lf 3342703)) (node (lf 303139) (lf 6778626117) (lf 68727060930637) (lf 12080472116)) (node (lf 8560118009301034123428) (lf 4058707078566841466894) (lf 1126035161941164210) (lf 8560118009301034123428))) (node (node (lf 2751537157) (lf 3959857203) (lf 6510321755) (lf 3326245)) (node (lf 10537361555) (lf 8389107741) (lf 13060772240729089523746) (lf 138548129792016)) (node (lf 55528894275589) (lf 963883583311200390) (lf 139104127393965) (lf 15033983072)) (node (lf 1053944579064430754) (lf 62128917192783) (lf 2056315) (lf 1053944579064430754))) (node (node (lf 11745239183) (lf 103916265447589) (lf 123709890977949) (lf 3211591)) (node (lf 103914386186381) (lf 4228309039) (lf 15637995687) (lf 12080930868)) (node (lf 25841275035655) (lf 1794255) (lf 62129789829200) (lf 136353804124246)) (node (lf 12684992653) (lf 132505178579089) (lf 141304224768237) (lf 12684992653)))) (node (node (node (lf 873787397950718084) (lf 16040452239) (lf 51682885648406) (lf 141304157634784)) (node (lf 369322658980085779) (lf 136901614297257) (lf 123710025162959) (lf 3228003)) (node (lf 1297089471455658000) (lf 811075) (lf 893035) (lf 125355600674856)) (node (lf 26391030841380) (lf 14832738445) (lf 679987) (lf 138554572243056))) (node (node (lf 4764803079) (lf 97318524493969) (lf 8255152219) (lf 3293463)) (node (lf 1252030384766599174) (lf 9224227824150620029082) (lf 141302345490649) (lf 85771570872336)) (node (lf 1351843) (lf 125358017388738) (lf 110016824881924623630630988) (lf 138550545711156)) (node (lf 385069) (lf 14027448463) (lf 2023639) (lf 385069))) (node (node (lf 92918464454791) (lf 92484965266054652776169490) (lf 6241869853) (lf 3309863)) (node (lf 120409073885339) (lf 95509714816837451367415836) (lf 59930162274341) (lf 100066027552796)) (node (lf 99517413531813) (lf 43985163288584) (lf 7584211023) (lf 1597547)) (node (lf 7315267629) (lf 62128917192781) (lf 1007707) (lf 7315267629))) (node (node (lf 13892968591) (lf 30239992635415) (lf 139103322218653) (lf 3162443)) (node (lf 121508719730829) (lf 4228309039) (lf 1071984269831225510) (lf 1335363)) (node (lf 10846928735012479320070) (lf 1053962173398220994) (lf 141303419363565) (lf 15772418144)) (node (lf 3288719399) (lf 1728595) (lf 1153060609606779068) (lf 3288719399))))) (node (node (node (node (lf 155655) (lf 4228243471) (lf 14698602707) (lf 8255168575)) (node (lf 114908697043081) (lf 105015642841255) (lf 1826911) (lf 3342667)) (node (lf 104464343318670) (lf 4228358177) (lf 16712016101) (lf 1335403)) (node (lf 12282306727) (lf 6241755205) (lf 141303419314353) (lf 15772450916))) (node (node (lf 1122437) (lf 7583703087) (lf 1108007568621101266) (lf 3195139)) (node (lf 14161240211) (lf 16711622825) (lf 1008928926708973774) (lf 3244397)) (node (lf 1843361) (lf 1613893) (lf 1958123) (lf 138549740404776)) (node (lf 101716705222823) (lf 6376005711) (lf 2023603) (lf 101716705222823))) (node (node (lf 13355786375) (lf 132503030833297) (lf 14832853203) (lf 3211553)) (node (lf 1515657) (lf 33539064504349) (lf 9445746397716005191888) (lf 13087408144)) (node (lf 29140078370853) (lf 5302181895) (lf 132507057823949) (lf 12214689846)) (node (lf 1532077) (lf 14966972559) (lf 141303956185305) (lf 1532077))) (node (node (lf 756683911430455428) (lf 12550824083) (lf 53332555702301) (lf 3260715)) (node (lf 51131384602653) (lf 139100905906333) (lf 1062977070778040516) (lf 10469859356)) (node (lf 125905692565637) (lf 745551) (lf 16175194287) (lf 16912449603)) (node (lf 11879686309) (lf 62128917192721) (lf 1135045110511911098) (lf 11879686309)))) (node (node (node (lf 1335429) (lf 12819243183) (lf 6241804357) (lf 8188051518)) (node (lf 7674638256168252850316) (lf 1107986675685277862) (lf 6510338135) (lf 3277149)) (node (lf 122058542678158) (lf 4161241120) (lf 16712016041) (lf 16912769148)) (node (lf 11745419399) (lf 14832771277) (lf 9445818464107209818288) (lf 16107044971))) (node (node (lf 13221601413) (lf 7583703085) (lf 136904298930391) (lf 3293443)) (node (lf 1286277) (lf 12819341499) (lf 53332689952801) (lf 3244399)) (node (lf 123705863938193) (lf 827461) (lf 68727060930661) (lf 117659824472116)) (node (lf 128105521225897) (lf 5302181903) (lf 1859795) (lf 128105521225897))) (node (node (lf 891803995215036551) (lf 1080961229026328720) (lf 16846119067) (lf 3195173)) (node (lf 118759605141640) (lf 8389107765) (lf 9445746397715736690848) (lf 15771762704)) (node (lf 55528088969221) (lf 118211393151111) (lf 139104127590605) (lf 138550679928886)) (node (lf 1925295) (lf 6510223439) (lf 1153058410315055288) (lf 1925295))) (node (node (lf 918828892453707908) (lf 4026966066) (lf 8389369885) (lf 3309875)) (node (lf 10537361549) (lf 1564735) (lf 1062977070777794724) (lf 138548935098396)) (node (lf 8412526040113556504708) (lf 1794253) (lf 1974385) (lf 14362173526)) (node (lf 12684992677) (lf 132505178595473) (lf 68727664902204) (lf 12684992677)))) (node (node (node (lf 1597575) (lf 16040452263) (lf 753732) (lf 141304224686305)) (node (lf 3422740499) (lf 12416639157) (lf 12913153249393756520526) (lf 3318163)) (node (lf 53328528777233) (lf 565315) (lf 136905372803241) (lf 13087604776)) (node (lf 26940786663461) (lf 15906480325) (lf 1007667) (lf 16912449643))) (node (node (lf 1105927) (lf 62125695639569) (lf 136354476007638) (lf 3326217)) (node (lf 98966516678788) (lf 16845889723) (lf 53332622835744) (lf 3252619)) (node (lf 319523) (lf 5167947781) (lf 68727060930605) (lf 15772057652)) (node (lf 8560118005452542083208) (lf 14027448519) (lf 2040055) (lf 8560118005452542083208))) (node (node (lf 2751602697) (lf 3557187603) (lf 68725987057755) (lf 3211559)) (node (lf 12550643867) (lf 33538661785629) (lf 1876195) (lf 10940022812)) (node (lf 88253503491431971867082756) (lf 4765294601) (lf 8855504637150434525356) (lf 15301640259)) (node (lf 1417261) (lf 62127843434513) (lf 1024123) (lf 1417261))) (node (node (lf 13892722831) (lf 12416622757) (lf 139103053766813) (lf 3227975)) (node (lf 121506572230797) (lf 516151) (lf 15235342503) (lf 12214255651)) (node (lf 30239321546759) (lf 1925327) (lf 62129789829168) (lf 138552827412566)) (node (lf 15906349229) (lf 132506252353681) (lf 141304224653501) (lf 15906349229)))) (node (node (node (lf 2483101701) (lf 1450033) (lf 47834259308566) (lf 141304157569248)) (node (lf 1269907) (lf 16711622839) (lf 15101321431) (lf 3309923)) (node (lf 1319069) (lf 1614019) (lf 909419) (lf 11275165736)) (node (lf 22542538801160) (lf 15906480269) (lf 67076786634802) (lf 138555109113976))) (node (node (lf 2617434119) (lf 132503030849705) (lf 6376087635) (lf 3326231)) (node (lf 1252047976952643590) (lf 1548349) (lf 141302345490641) (lf 10939924496)) (node (lf 1368227) (lf 112163408068740) (lf 110016382146554406048989228) (lf 13087719478)) (node (lf 483373) (lf 14966972615) (lf 2023607) (lf 483373))) (node (node (lf 11342520455) (lf 12282405043) (lf 6510321741) (lf 3326247)) (node (lf 14698373275) (lf 139100906021045) (lf 59380406698052) (lf 13087506460)) (node (lf 125905692598437) (lf 4698177544) (lf 7584210991) (lf 1925315)) (node (lf 4094009381) (lf 62127843418129) (lf 1007675) (lf 4094009381))) (node (node (lf 927837190414786694) (lf 34088551858214) (lf 139103053652125) (lf 3195211)) (node (lf 8117414157133615939724) (lf 12819325111) (lf 1108013066850189478) (lf 1597603)) (node (lf 100617059377319) (lf 1679437) (lf 141303419363537) (lf 131956428636256)) (node (lf 4228259887) (lf 712787) (lf 1139548160517701820) (lf 4228259887))))) (node (node (node (node (lf 9518817198302440767492) (lf 7449600047) (lf 14430134419) (lf 7449862207)) (node (lf 6493974569610265067656) (lf 855785096552530086) (lf 53332690034775) (lf 3178833)) (node (lf 122056529363086) (lf 4228259873) (lf 15638241449) (lf 1925283)) (node (lf 11342766215) (lf 7315497029) (lf 9445818464107210014928) (lf 131956697071716))) (node (node (lf 11074084997) (lf 62125695688721) (lf 1108004270019068102) (lf 3219847)) (node (lf 1286291) (lf 1116994424628740264) (lf 1843297) (lf 3309933)) (node (lf 15100813457) (lf 630853) (lf 1925347) (lf 100067638165556)) (node (lf 128104984289447) (lf 7449747535) (lf 2056419) (lf 128104984289447))) (node (node (lf 11208351879) (lf 132503030800529) (lf 16846151899) (lf 3293473)) (node (lf 1777801) (lf 68723570860085) (lf 8302034753247350751392) (lf 117657408552976)) (node (lf 55528357437477) (lf 5839052807) (lf 132507057823917) (lf 15772074038)) (node (lf 1925293) (lf 16040714383) (lf 141303956185273) (lf 1925293))) (node (node (lf 86321394720901) (lf 6863008549520194945170) (lf 68725987057693) (lf 3309867)) (node (lf 51131384569869) (lf 851282596235411612) (lf 1062977070778040484) (lf 15771861020)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 132507191861423) (lf 16913031292)) (node (lf 12685025453) (lf 101553901350691461298487312) (lf 2072701) (lf 12685025453)))) (node (node (node (lf 1597573) (lf 16040468655) (lf 6174687300) (lf 7382745150)) (node (lf 7674638256168252850312) (lf 1107989974287311014) (lf 6510338127) (lf 3293533)) (node (lf 122058542629006) (lf 4161142816) (lf 136905372803301) (lf 98967321215016)) (node (lf 12282290311) (lf 15906513101) (lf 9445818463007429755056) (lf 16108052592))) (node (node (lf 1351813) (lf 62125695672337) (lf 15101272279) (lf 3318163)) (node (lf 1482909) (lf 12685107355) (lf 53332555735073) (lf 3285391)) (node (lf 15100813457) (lf 565253) (lf 62129722662989) (lf 123157382692916)) (node (lf 128104984289417) (lf 7449862223) (lf 1859763) (lf 128104984289417))) (node (node (lf 1122313) (lf 1466419) (lf 9224371956933029675162) (lf 3227941)) (node (lf 1270064576834273307) (lf 4094009373) (lf 9445746396616225063072) (lf 131951059927056)) (node (lf 29140078338053) (lf 13893165191) (lf 139104127590573) (lf 14362001475)) (node (lf 1532067) (lf 7583965263) (lf 1121531562716496056) (lf 1532067))) (node (node (lf 9731956871) (lf 3557179428) (lf 105181121531399715726917660) (lf 3277117)) (node (lf 12684861595) (lf 4228341815) (lf 16577847529) (lf 11275624488)) (node (lf 1368103) (lf 1925325) (lf 62129856946257) (lf 15772336214)) (node (lf 11611185293) (lf 132506252353741) (lf 68727664771132) (lf 11611185293)))) (node (node (node (lf 1335443) (lf 12819226767) (lf 1761367) (lf 141303956250849)) (node (lf 5570224147) (lf 136901614297269) (lf 123710025195735) (lf 3162467)) (node (lf 6509830173) (lf 581699) (lf 1117024664621449384) (lf 117659019165736)) (node (lf 22542605918217) (lf 13758931085) (lf 811091) (lf 16913358972))) (node (node (lf 1543577607) (lf 7583703057) (lf 6376104027) (lf 3211543)) (node (lf 47832446984211) (lf 12550824091) (lf 53332488618016) (lf 3187075)) (node (lf 417827) (lf 6778560517) (lf 68726792429645) (lf 131953475846196)) (node (lf 8560118009301034123400) (lf 14966989007) (lf 16712130775) (lf 8560118009301034123400))) (node (node (lf 9740061023700435124228) (lf 3959873587) (lf 53332555816989) (lf 3227943)) (node (lf 14698127515) (lf 68723570810925) (lf 1876069) (lf 92369446043676)) (node (lf 88255274378863047984037892) (lf 5436383241) (lf 9298240007368015970476) (lf 15302418532)) (node (lf 3288703013) (lf 6510223437) (lf 8389615707) (lf 3288703013))) (node (node (lf 113811198713999) (lf 846777897163571364) (lf 139103322218701) (lf 3293511)) (node (lf 121508719730843) (lf 516143) (lf 1108016365787955398) (lf 12215148598)) (node (lf 30239724199943) (lf 1794243) (lf 62129789599792) (lf 125359358771296)) (node (lf 15906218125) (lf 1080987069898670284) (lf 1153060609606910172) (lf 15906218125)))) (node (node (node (lf 4630585349) (lf 3288719401) (lf 122610110881991) (lf 141303889133792)) (node (lf 1466515) (lf 12416622761) (lf 15101321423) (lf 3342691)) (node (lf 10805813393) (lf 1630403) (lf 876643) (lf 15771959336)) (node (lf 26391030841352) (lf 8707854109071898083468) (lf 2056439) (lf 26391030841352))) (node (node (lf 4764917767) (lf 132503030849681) (lf 8255168603) (lf 3277083)) (node (lf 1252047979033059334) (lf 4094124085) (lf 141302345490593) (lf 92368640737296)) (node (lf 1466531) (lf 125357547602052) (lf 110016824881924623630434348) (lf 117659958689846)) (node (lf 10994736881380318609442) (lf 16040714439) (lf 16577650871) (lf 10994736881380318609442))) (node (node (lf 9731907717) (lf 12550840499) (lf 8389402717) (lf 3162411)) (node (lf 981886983818403986) (lf 139100906021021) (lf 59380406698020) (lf 117658213859356)) (node (lf 125906229469349) (lf 5369282568) (lf 7449731119) (lf 16107724912)) (node (lf 3020201997) (lf 7584096337) (lf 16980599003) (lf 3020201997))) (node (node (lf 2951695242168969052168) (lf 34088551858198) (lf 1135030266232520908) (lf 3244363)) (node (lf 14966841505) (lf 12819292335) (lf 1108016365787725990) (lf 14362632278)) (node (lf 96218610196615) (lf 5436448837) (lf 141303419363505) (lf 136354475212896)) (node (lf 7449485359) (lf 745555) (lf 1153060608667254972) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa1e14385a5051d 0x1832147c25d0515 0xff420d479f8baa 0x17ac2c9840e8f43) (w 0x1e962c9860c8f47 0x6fc17d817104f9 0x18ac325866302ae 0x1c31086290c46)) (q (w 0x16942d784f88f4f 0x1eae2ca827e8f53 0x12641bd47ad8c1a 0x94413f47af893e) (w 0x1ece1fe84108f63 0x1ed605480b10035 0x108e21185a30851 0x1cc2214c6af0cb1))) (q (q (w 0x196639b873b0a86 0x3323dbc59f0bed 0xff420c47b9824a 0x1ef635c867c8f77) (w 0x1efe14f82a30e45 0x13923e0c59709c1 0x127421247c38a86 0x10642c986088f8b)) (q (w 0x1c3c15287388f8f 0xbd430647bf8f7e 0x1f2e31b80ba8f93 0x1b5a3e6c11d0209) (w 0x2f23e7c6eb054a 0x80413e47d18c6e 0x4740834201840a 0x1f56128826e8fa7)))) (q (q (q (w 0x18ea3ebc5430bfd 0x1a54341462f8c5e 0x18ee0df83670cce 0x17323ecc1830519) (w 0xec43e347db8b72 0x18cc33443ad875a 0x1e9420c43b1837e 0x1f1e0c182868cd3)) (q (w 0x17ea3eec59909c1 0xa6439347df85c6 0xa5438847e18e1e 0x1b6a3f0c7e1053e) (w 0x18f23f1c6d70532 0x7940e9463d8c66 0x1c2c3b1801a8fcb 0x1c7414c87448ec7))) (q (q (w 0xa64152874a8fcf 0x1fae2a485fe8fd3 0xff420947ed88fa 0x12fe25f85fa8fdf) (w 0x1fc609d813d0369 0x108a3f9c52b0bfd 0x176c30647f5893a 0x1fe62a185868fef)) (q (w 0x168e2d185b10519 0x13123fdc5df089d 0x166c20947fd88ee 0x199e33381be8fff) (w 0xef4221839306f5 0x113a400c4cd099e 0xa3206cc40901b2 0x4fc37b88038b7e))))) (q (q (q (q (w 0x52c1384805827a 0x202629685f0900f 0xc3a405c25104d9 0x17ba406c2f50466) (w 0x111c2f2480f8baa 0x1c9a223c1cd0396 0x9f2408c29d0546 0x29c00d481385ea)) (q (w 0x52c1354815815a 0x20661ca8556902f 0xef4224c4490949 0x16ca40dc10d020a) (w 0x166c136481d8bc6 0xd9c3de86aa903f 0x1f22411c5611043 0x1234412c8130b2a))) (q (q (w 0x20a635a8628904f 0x155a415c0070cc6 0x20b627284e903e2 0x155c0f581f10371) (w 0x20c617081d2905f 0x20c2419c52b0af1 0x20a433f483185ba 0x1f2a414c367000e)) (q (w 0x189e00386250c4e 0x9aa41ac4630961 0x123420c483784a2 0x35c23a844e9073) (w 0x20f62a684e69077 0x74a41fc25104f9 0x138216fc2df05ca 0xacc18048418296)))) (q (q (q (w 0x18c2421c10d020e 0x160440c46318c66 0x139c0dc84e903d6 0x1372150c2a102be) (w 0x18ce20785818b2e 0x16ca40cc1ed03a5 0x10142f1884584c2 0x21262cd8410908f)) (q (w 0x212e17a845f04fa 0x74a426c14b0335 0x17542f5484f84c2 0x214e17a883e90a3) (w 0x104242ac5df0b65 0x50c137485788c2 0x216e166826c90b3 0x21763a1852d0e91))) (q (q (w 0x64242fc3df096d 0xd7a430c20b034a 0x14d42f6486387be 0x17b2433c2cd10cb) (w 0x128421248698ae2 0x21b6196841490d7 0x1a437c32d081d 0x9ba314c62b0c52)) (q (w 0xb342f7462b9092 0x21c606a81089093 0x20723ddc48d0f75 0xcc0b4481d880a) (w 0x21d6196873090e7 0x1d0a43bc3b10d65 0xe1c2f54879865a 0x62c427828a90f7)))))) (q (q (q (q (q (w 0x97413b484f827a 0x98415a85b290fb 0x62c09e81d3109e 0x22060c081d290ff) (w 0x3f2441c2ed0c15 0x20ac0df488581aa 0x221e1f084b69057 0xd62444c59504d9)) (q (w 0x198c0df488b87be 0x19fe33f83668cc7 0x223620785930bdd 0xf7c447c32d06b1) (w 0x224e23084149123 0x9ba44ac2331099 0xaf413b48978ffe 0x118442f4899849e))) (q (q (w 0x28e05182669137 0xa3a44ec0d50575 0x153c273489f852e 0x228e19284129143) (w 0x204c452c5950c19 0x188c3108006914f 0x188e42b86ec8c43 0x12ca454c4610965)) (q (w 0x35c1bd48ab88be 0x218609e8860915b 0xd4a457c4610db5 0xbc443b48b1863e) (w 0x182430682070ac2 0x74c2f9884490ef 0x22d61ef87709167 0x67245bc2cd0bd9)))) (q (q (q (w 0x12c45848b98296 0x22f6034808c9177 0x22fe13685950bdd 0xd4a45ac34b1169) (w 0x232460c31f082e 0x7142f248c3848a 0x21fe2d4852910fe 0x21c047806b07ed)) (q (w 0x45c18748c58252 0x15436088c50db2 0x1cb41a58863009e 0x1cdc119882705ea) (w 0x1cec0c886110426 0xa8c15287bf10c2 0x4f40b7829d1022 0x129c02583410b82))) (q (q (w 0xd043dd872c90c3 0x21842e78431118f 0x226a430c4f30b6a 0x1ed4430489b822e) (w 0x2186025831f027a 0x204415188270e59 0x21842e485cb0862 0x209e27985b502de)) (q (w 0x173a430c4610f65 0x232e2da88c98862 0x222466c29d09e6 0x1eec3ba48cf80be) (w 0x22ca468c341119a 0x2c27388a10816 0xcee19d833d0066 0x2c459c40b0b65))))) (q (q (q (q (w 0x153c0e9816904c2 0x17ce27284e90be6 0x1dac469c8610dc5 0x218444886e891ab) (w 0x1b1c02a886291af 0x30c2e748638ee2 0x23662da84f3053a 0x2052431c8630e2d)) (q (w 0x2056025831f027a 0x205446ac8d711a9 0x236401488cf10c6 0x17cc30883c1076a) (w 0xd0446883690676 0x2334025835306e6 0x209c13481850316 0x16d418f84f309ea))) (q (q (w 0x223c3b54815827a 0x1f4a431c341116a 0x6c43188d501a6 0x184419d85f3102a) (w 0x62c134813d11a2 0xf041de837306d2 0x2334025831f06a6 0xd04413818509ea)) (q (w 0x16d42e584f30b6a 0xd4a19dc29d09e6 0xa7419d83751192 0x13cc025831f0b6a) (w 0x20f443984e48677 0xcf427445f38a9a 0x16cc133800b02d2 0x20562f9837b0bbe)))) (q (q (q (w 0x17cc40a840506f5 0x205616586e88be7 0x218e44888530e91 0x5bc43188530e85) (w 0x17242f986110682 0x6440e081cb039a 0x10c42e782a50096 0xd2c09e831f04d2)) (q (w 0x209c27a84f30b6a 0xd043dd45f38676 0x21ce429873e90c7 0xcec413816f10c6) (w 0x5bc42945f38be6 0xcec2f9874d10c7 0x34c082433b904e 0x209e11983108be7))) (q (q (w 0x9b2448c1230199 0x27408348b585b2 0x233629685ea9193 0x206c06982851165) (w 0xa1618f811d0fa6 0xa1436f82d90bdd 0xd4c1b983c110fe 0x16d414e85cf0862)) (q (w 0x13d4279804b063e 0xcec22f85e7094e 0x5bc2188872850b 0x101420380de90ff) (w 0x43c08e8873084a 0x72c1098211021a 0x21fc2e782a50322 0x21ce025813d02de))))))) (q (q (q (q (q (q (w 0x16d4242848d050a 0x21fe19d85d509e6 0x22d43e687c90db5 0x111c2d9824f0146) (w 0x84c10888730842 0x173c15281910396 0x179c025813d0862 0x1cfa210c5d504d2)) (q (w 0x175421084478f92 0xef421883528843 0x108414e82850b9e 0xd042da887f0f76) (w 0x13d4279804b063e 0x12ca142c33b0baa 0x16ca1a9c467022e 0xc4215cc2b9056e))) (q (q (w 0x1ef434944218462 0x19c46744f586ce 0x1ef6109807c8d27 0x74a439c0d3020d) (w 0xa8c2e7487f83d2 0x5bc42588109167 0x13cc2da84310b9e 0xa1446382850676)) (q (w 0xcee22f880e850b 0xc7c09e87b50509 0xa742e542858096 0x212e2ea87c88f6b) (w 0x16d42e448b5891a 0x233e14b85ca918f 0x43408483c11159 0x139a456c31f0f5e)))) (q (q (q (w 0x22ca468c4e9072a 0xed426348d58866 0x2366236886e91af 0xa2a46dc1110619) (w 0x11b42f748dd853a 0x9bc2cc84de91bf 0x238e23687b291c3 0x17e42d581e504ed)) (q (w 0x1cc04748e583d6 0x23a6236841091cf 0x16d428284d509f9 0x23b6203842691d7) (w 0x23be19687c10825 0x237a478c32509d5 0x12c14648f38baa 0x23de1df856a91eb))) (q (q (w 0x33247cc4d509f1 0x175430448fb8086 0x1cac39a87ae91fb 0xff443a84128f5f) (w 0x240624e84cc91ff 0x240e1f4849b0999 0x1402482c52d0bd9 0x13cc14649078682)) (q (w 0x940664909884e 0x16d428285ce9217 0x243e1f18360921b 0x62c144491180aa) (w 0x24562a185f89227 0x13f23f2c20d0fc9 0x16bc13b4917808a 0x246e2dd85009233))))) (q (q (q (q (w 0x1a48ec38f099d 0x16ec27e46318c62 0x13aa48fc4d50a06 0x1541b0492183d6) (w 0x24960c7828c9247 0xa32493c0730219 0x24a612e828f0422 0x24ae2cf85e103a6)) (q (w 0xa3a489c5bd1225 0x8c4367492d8b7a 0x84c086492f8466 0x242498c2ff050e) (w 0x174c2fe493387ea 0x1b4c11a879a926b 0x24e613c8804926f 0x13da49dc4850991))) (q (q (w 0x1754305493d89aa 0x25062d384ea927f 0xcb43c549438bee 0x1ef602387bc928b) (w 0x1792133c13f04cd 0xc8420545e58a52 0xcf618e833c8817 0x64219fc31d067d)) (q (w 0x14942b54191827a 0x155629185548ad7 0x5aa2abc5230aad 0x4ec0b4416b8276) (w 0x5b609d816c82d3 0x28a44fc5b9113d 0x16e446740a3856e 0x1f9609d87e4856f)))) (q (q (q (w 0x14ea467c52511ed 0x146c2a0453b8a36 0x14fe28d853e8a83 0x5ea29ec51b0a79) (w 0x4d40bc417b826a 0x96e09b825a82f3 0x5521a4c3170691 0x14742b041558266)) (q (w 0x134e28f84d28ac3 0x5620abc13302ad 0x16e446e41598266 0x1a4e094869291bb) (w 0x2002472c2e111c9 0x16f44274801863a 0x20be291882e909f 0xeb2456c1211159))) (q (q (w 0x16ec48443ad8926 0x1e9e09987a691ef 0x1a316c62d000d 0x197c0df40078c4a) (w 0x197e33081be8c4b 0x96a0dfc665037d 0x19ec1b3425b8cda 0x199633e83668cc3)) (q (w 0xd9a336c68106cd 0x1a141b3467b8d06 0x19f634d84d286cf 0x134a340c69f09a5) (w 0x1a7426946838d32 0x134e34b84d28d0b 0x1982312c6b70c49 0x1adc26946618d6e)))))) (q (q (q (q (q (w 0x193635c864c89a7 0x1a34bc6b90d45 0x1ae432f40078d72 0x199635c86648cbf) (w 0x193a341c6b90d05 0x1ad432b464f8d6a 0x19d635a86748caf 0x6fa33ec6b50cf9)) (q (w 0x1abc33641bf8d5e 0x190634a86408cdb 0x19da323c6950c8d 0x1a5434746778d2a) (w 0x18b634a862c8d1f 0x194a33dc6950cf5 0x19c432146538ce2 0x1976338865c8c87))) (q (q (w 0x192231ac6710c69 0x1d7400d46498ce2 0xdc61b8801a8ce3 0x6a190c3210035) (w 0x1be400d431d863a 0x1a663ad801a8d2b 0x6a189c3130035 0xc8c00d431f863e)) (q (w 0xdae1b5801a8647 0x6a1bbc3770035 0x1d5c00d469b8e2a 0x1a7e3b3801a8d3b) (w 0x6a351c75f0035 0x1cf400d46af8ea2 0x1ade3a9801a8d6b 0x6a35cc72b0035)))) (q (q (q (w 0x1b7400d46c58d8a 0x6600c837a8037 0xdea36ec6fd06f5 0x541bd400f801e) (w 0xdee38386dc802b 0x28a338c7070ce1 0x4c434a40a3827e 0x1a5638286988263)) (q (w 0xc8a189c6fb0625 0x4e434043238282 0x1a1609c86848d03 0x1a0a269c13909a5) (w 0x4e433e46838272 0x19f6377869a8273 0x1a7a34cc7030d39 0x1c24351469b8e1a))) (q (q (w 0x1a7e37f86ae8d3b 0x1ada351c6f70d69 0x1bcc35c46af8e02 0x1ade35e86c48d6b) (w 0xa1a00dc6d50035 0x144c15046b9909e 0x16662cc826e8543 0x138a35ec14b11c1)) (q (w 0x1f7413546c58296 0x1bb237cc14b0dbb 0x20aa37ec2cb059a 0x9b40a4825504a6) (w 0x643b1471584e2 0x1cae3c9800f002a 0x13f239ec2cb0621 0x1d4e0c287518b7a))))) (q (q (q (q (w 0x1d5e2a283ef0b0d 0x15562aa81f50bf5 0x1b623adc237061d 0x17da3aec2cd05a6) (w 0xfa426245558aaa 0x1d9e0c284f88ebf 0x1e4e4828595102d 0x1f223eec5590c15)) (q (w 0x85c043482b8bba 0xbc13b484f841a 0x10041ff882891c3 0x24261ef83609053) (w 0x15d24a3c7ff04d9 0x7c40b549498ab2 0x17ec2d58277005e 0x12243fb494b8bfe))) (q (q (w 0xf4c1ed8366929b 0x253e2d4842687a7 0x254628d851d0ae9 0x177c25084051075) (w 0x19ec35385409077 0x255612c827e92a7 0x12ca4abc453081d 0x256e22989598912)) (q (w 0x19ba4aec5e10bf5 0x25620dfc2db037e 0x121430642db88ae 0x128c250872a88af) (w 0x68426d85788cdf 0x257e033809092b3 0x18ea4b0c59504f9 0x12c42ad85dd08ba)))) (q (q (q (w 0x258e4a6860f0c1a 0x21a4b2c4510821 0x12da4b3c06f00d2 0x17b43ca496987b6) (w 0x24124b5c51b0a42 0x14842f5496d8baa 0x25c6251842292df 0x182a4b9c5d90bdd)) (q (w 0x183a4bac1fd03fe 0x182a4bbc1fd03fe 0x14fa4bcc5210a3a 0x25ee28d86610d42) (w 0x25844ba497d83b6 0x1a1a4b0c1fd03f6 0x146c4b746878cc2 0x25fe0ec85f092df))) (q (q (w 0x260629b83330c65 0x138a4b9c2c312e5 0x25f24c1c3850712 0x1474304497d8712) (w 0x177430649858a42 0xe2426e498785e2 0x12d41d386089313 0xbc4186498b891e)) (q (w 0x263e019831c931b 0x3c00c80150d31 0x25fe0ed897e9323 0x263a4c9c2ed0c19) (w 0x1214211498f8276 0xdfc1c18632932b 0x26661a08994932f 0x13724cdc48f0c19)))))))) (q (q (q (q (q (q (q (w 0x182a4cec51b0a3e 0x3d4046499f8bba 0x26860b7829081eb 0xdfe1bf83830f45) (w 0x268e33d86a70a79 0x19fa4d2c6b30ac1 0x26324d3c3490cea 0x8a4333498d8586)) (q (w 0x62c27c49a9843e 0x5434f49ab8aca 0x26b63b78019001e 0x18ea4d7c5bf0849) (w 0xffc20749b1930e 0x11f423a872a9367 0x26de2f085fc936b 0x67a4dcc5e10bf1))) (q (q (w 0x5435149bb82e6 0x119c16985ee937b 0x123c244867a937f 0x123c244867e9383) (w 0x255e1ff89569387 0x12d24e2c5590c1d 0x16b427e49c787c2 0x117c3a649c98856)) (q (w 0x273629686329397 0x1e3c00c80150d39 0x27461688310939f 0xc7c09f885506f5) (w 0xbd43d649d38646 0x13dc10a81908f5b 0x101c19049d589fa 0x27660f2808693af)))) (q (q (q (w 0x12d24edc3b90ad5 0x27761e683590752 0x14de194853709b9 0x5524efc34106b1) (w 0x10c42e6415583c2 0xdb424049e18b6e 0x8c03644818906 0x22a2011c08d011e)) (q (w 0x85c03e4483822e 0x173210bc109020e 0x3e403649e38c26 0x23c0f480290736) (w 0x14b42ba41e98112 0x12e625c84be93cb 0x12fe21985b913c5 0x24924f3c5430bed))) (q (q (w 0xcb41ae49258b7a 0x27ae21787c493d3 0x13b248bc043122d 0x14ac26e49ed8a8a) (w 0x27c61ef84b493df 0x109a4f9c6110b99 0x16444849f58b46 0x27de2a785fc9123)) (q (w 0xeac2ae85dd0c75 0x27e620c860f0c1a 0x27ee2a3816309cd 0x19f24fec5b50b95) (w 0x13e24ffc0a7015a 0x139a500c4f7050a 0x143c2e54a0389aa 0x141426a84e4940b))))) (q (q (q (q (w 0x28260c788ea940f 0x2802502c6111409 0x282e2da850509aa 0x28362da85050b95) (w 0xeca507c55b0c11 0xeb62ad8343075a 0xece2a187b71409 0x1382508c64f0cfd)) (q (w 0x16042094a13865a 0xb444bf83108b03 0x10dc21e841092ff 0x285e26a85b2942b) (w 0x217a3c9c2cd0f25 0x494264485f822e 0x21a6434860a9433 0x282a50dc2510b39))) (q (q (w 0xb4c4074a1d8ab2 0xbd41864a1f88da 0x10bc09384c69443 0x18541fa84ca9447) (w 0x235e24d88d6944b 0x289e18a83190825 0x9b2514c1a309f1 0x28b61288a2b8596)) (q (w 0x28be26683bb0219 0x5a2518c5bb084d 0xbd41854a3383e2 0x10941de8426946b) (w 0x1f1621687c4946f 0x172251cc231061d 0x182a51dc5b50a12 0x14144634a3d85ea)))) (q (q (q (w 0x29061a68422947f 0x13dc0c683c30ad5 0x185c2e44a4389fa 0x290c522c5b7085a) (w 0x16dc1a8842d0846 0x291e2a184e69487 0x20f4524c33d09d1 0x293609584c89497)) (q (w 0x1546274855102d1 0x944527c2f504fd 0x9ce13984e694a3 0x183a529c4510f65) (w 0x113406f4a5585ea 0x12144254a578bc2 0x167c2d4842494b3 0x247648e85fe94b7))) (q (q (w 0xc4252ec125099d 0x150c4dc4a5f8226 0x298624d8a409373 0x13a20fbc1f70aad) (w 0x125c3fd4a6389aa 0x299609284c68ff7 0x131a432c2d110c9 0x15da533c4790242)) (q (w 0x1732534c23707c6 0x10142124a6b8546 0x29be119857694db 0x10c4538c2a50b9d) (w 0x242539c5b70a1a 0x162253ac3f300d6 0x45c1864a778ace 0x21ae202886a94f3)))))) (q (q (q (q (q (w 0xa3253dc29d0b9d 0x98c1464a7d84ba 0x13a451984e494ff 0x17f2540c5ad1467) (w 0x18543eb4a839066 0x2a1e2df8290950b 0x682544c6110b95 0xb3437c4a8b8462)) (q (w 0x2a3e0c2828c951b 0x16fc021804513e9 0x2a46127826c93eb 0x12142634a938516) (w 0x2a5e2848a88952b 0x33254cc4510bf9 0x7bc0b44a9b8222 0x10941a889d6953b))) (q (q (w 0x29ea4ebc5bb0846 0x2a7e2df850f0862 0x9da550c20f0ad5 0xa22551c15f04be) (w 0x16ec45842898b7a 0xd9a552c4f909f6 0x2112553c389086e 0xbec31d48458b7a)) (q (w 0xcc0b44aa985f2 0x2ab627281ed1557 0x17dc2d38aaf89ce 0x2ac630885430fae) (w 0x26da559c4d50ea5 0x223255ac1d305be 0x10143fd488d88be 0x27dc0e947fb88e2)))) (q (q (q (w 0x27de17f82fd1062 0x74a55bc2b301bd 0x17ec2fb81f5055a 0x1e3c00789ce83eb) (w 0x9540108626939f 0x189e136827104a2 0x2aca55cc42f0845 0x72c1744ab38a0e)) (q (w 0x10420e42e98382 0x1e8255dc0b90502 0x79c0d84abd891a 0x2b06228880e957f) (w 0x4c605480b10261 0x23e2561c2d30619 0x63c0984ac58316 0x16f414a825d051a))) (q (q (w 0x4dc09a88128263 0x2b1e30989e0826b 0x4c609881350de9 0x114429582bd0bf9) (w 0x46425b85790622 0xd6209ac23707ca 0x114425843e5870e 0x2b2615189e08deb)) (q (w 0xcf2565c3df0aed 0xa8c4654acd872a 0x175424686089197 0x2b4629e85ec959f) (w 0x13e4569c3bf1161 0x16e414d85ce95ab 0x2b66165826a95af 0x9ba4b4c45d12d1))))) (q (q (q (q (w 0x4c43788133026e 0x4ce2dc87b48263 0x17ea09bc29d097d 0x16e453d44bf88f6) (w 0x1ed611d88e68de3 0x1672473c3b7099d 0x16f45624a7b8bb6 0xe241c08578958b)) (q (w 0x2b76130889c95b7 0x92256fc2cd0675 0xcc19e4ae183ce 0x15241f7858e95c7) (w 0x247623b891c95cb 0x2b9e09783f50999 0x28c06b85e50b65 0xc6c3424ae98572))) (q (q (w 0x4e618d81388d0b 0x134a340c31b0d01 0xc6c34144d38636 0x7de1ce81f68637) (w 0x1f12341c5b51401 0x16d450b47c58b6e 0xece30883b29403 0x2a9a3ecc5bf0fb1)) (q (w 0x11a44c04a178a36 0x254e28d89529303 0x13fa1d6c4930759 0x265a27dc4fb0b42) (w 0x143c55844ff8702 0xdfe234837e932f 0x1f521d6c3cf0759 0x11741b34aa78296)))) (q (q (q (w 0xd542704ab188a6 0x54e0a9826e95d7 0x172a576c3fd10dd 0x1a0a577c5b90536) (w 0x14545444af18ac6 0x2bce1ca85fe9513 0x2b8a3edc2970fb5 0x2bde2738af58726)) (q (w 0x9f257cc51515dd 0x2642155c2a90556 0xb842ff49918f0a 0x19ec3424afb8a96) (w 0x1740c181b495fb 0x4400480b495ff 0x43c08e80de9603 0x9641404b03821a))) (q (q (w 0x21ec2074281816e 0x75c0ac487b88d2 0xf7c1f086ce960b 0x13740f0853e960f) (w 0x1322584c59709c2 0x117c25848e791ce 0x2c3623d85fc9617 0x2c3e21c843d0961)) (q (w 0x2c460fd82030aed 0x254a507c593141d 0x2c4e2b9857703b6 0x2f258ac2d10bdd) (w 0x2c5e13f827d007a 0x275a58cc0450845 0x14c431d4b1b893a 0x4c427084df070e))))))) (q (q (q (q (q (q (w 0x2c7e0938106963b 0x131a590c7ab0c15 0x124c31d4b2392ca 0x3a592c1310922) (w 0x12ca593c3f107d6 0x1722594c4b50702 0x21da595c5b70c22 0x4c44b148778262)) (q (w 0x1c56098871492c7 0x1a310c1310c41 0x4c441440078262 0x18c609886309053) (w 0x18b2314c1310c51 0x4c4333462d8262 0xec609883b08ccf 0x1892331c1310cc5))) (q (q (w 0x4c432f46258262 0x26c609889b08cbf 0x26a231dc1310c75 0x4c40df49a98262) (w 0x27e609889f8837f 0x189a554c1311551 0xb3440741318262 0x2cb605387628c4f)) (q (w 0x2cbe02e8183036d 0x1372598c5b50b9d 0x2be2194c63b0652 0x2b43b14af98c22) (w 0x196c0bc4b33814e 0x18a43564b358c5a 0x20e41d583470ac2 0x8ae115863a8d5b)))) (q (q (q (w 0x13e259bc7a90519 0x2ce626a81850a0e 0x2cee3b5814b0e2d 0x12ca59ec3e10da5) (w 0x332243c48708a6 0x543574b3f80ba 0x2d063bd8019001e 0x26a25a1c63106cd)) (q (w 0x2d16186831105de 0x2bca5a3c407135d 0x9c0d94af38726 0x16ac2fb4027836e) (w 0x220609e88809693 0x15ca5a5c2951251 0x2d362ad8609074a 0x10625a7c32d0825))) (q (q (w 0x1f2a5a8c4930686 0x72c17347cb800e 0x5441354b538382 0x61c1a884fc82a3) (w 0xf344144b558b76 0xc9c19784b70822 0x2d660ff856096af 0x131a5adc46d117d)) (q (w 0x2d0a5aec399071e 0x16f45474b5f864e 0x241e0b78906951f 0x17e25b0c1850a01) (w 0x2ce25b1c5230a52 0x17fc3cb4b658b7a 0x2d9e291845108be 0x1e125b4c0451161))))) (q (q (q (q (w 0xc944ef4b6b89da 0x1d9e2de876693bf 0x2db641f81970fa9 0x28a25b7c14b0341) (w 0x28a629385250356 0x2dc627c804b09ed 0x14025b9c5270a4a 0x149c292818f11ea)) (q (w 0x16cc050867096eb 0x2dde293852911c2 0x2de605788e30dcd 0x1dea5bdcb630f2d) (w 0x45425b4b7d885e 0x14d629a863a822b 0xcf25bfc5bd0521 0x1545b74b818062))) (q (q (w 0xdd41b785031322 0x2aac2724b8386f2 0x148c0e38b8589ce 0x2c43384b878a4e) (w 0x1245814b898152 0x11c5814b8b8022 0x2a406f4b8d8022 0x12744584b8f815e)) (q (w 0x4bc2f78451098e 0xfd41ba8735059a 0x7340e3824b0492 0xdd44604b918baa) (w 0x1e5c14a8b909183 0x148c1fa85870c2a 0x6440e382490496 0x149c27c81cd16e6)))) (q (q (q (w 0x4bc0664b918a4a 0x5bc5c8819f009e 0x1c7c10e852709f2 0x7340e382490a4a) (w 0x4441fe8b229723 0xbd4425830f090a 0x16f42dd87470ede 0x18543cb821d1722)) (q (w 0x149429183f50b0e 0x7340e382490496 0x121408888429647 0xbd44258047061e) (w 0x13ec2de87470322 0x1e5c10e852709ee 0x148c1fa85870c2a 0x71c124824b0a4a))) (q (q (w 0x1244214b91839a 0x16f42dd88b11727 0x1dba5cac375039a 0x2e545b988c1085e) (w 0x2e4459184bb0982 0x148c29283f50b0e 0x7340e382490496 0xc941968b6a8977)) (q (w 0x20a420944c18a46 0xd64460c3d7079a 0x14402981430982 0x1d6428c819f0336) (w 0xdd44584b238682 0x1c7c10e8b2296d7 0x13e40b784bb0ef6 0x2daa591c5250a4e)))))) (q (q (q (q (q (w 0x16ec18084a51716 0xdd40e88b230b7a 0x2c8e25d81cd06f2 0x43e087811f01bd) (w 0x12940088047021a 0x16f42dd83010322 0x74429284f709f6 0x12ec293837906ea)) (q (w 0x12ee0e681c70492 0x44024810f1725 0x7340e8830106f2 0xc404e831e821f) (w 0x2dae0878aa4813b 0xc7a25dcb230975 0x2dea591c0ad014e 0x87418882bd05a6))) (q (q (w 0x1dec24e8ae69723 0x16141248b91022e 0x7340e3824b0976 0x92459186e68493) (w 0x2302591c3510e0e 0xd741ac805100a6 0x2c8c217877b065a 0x1c7c3ac85190682)) (q (w 0x92c25d85030f0a 0x1052460c1cd038e 0xc2c19682bd16ce 0x97414a828b05da) (w 0x8740cd814b0e6a 0x127455c4b238f0a 0x5bc591877b16cf 0x149c29288c10a02)))) (q (q (q (w 0x92c2c285030b7a 0x1c7c25d81cd038e 0xaf41668b7a8b0b 0x2c8e3e5841c9183) (w 0x1e145bdc3fd169d 0x12ec28185850ede 0x16160e681c70496 0x926124846116f9)) (q (w 0x9245bec0af0dcd 0x21bc2cd88128493 0x66c0a587350492 0x1dbc2dd850102de) (w 0x874293852516f6 0x140c3c285850e8e 0x7340e3824b0976 0x2d3c3c242498e3e))) (q (q (w 0x7340e3824b0a06 0x65c4094b918976 0xcb42cd859709c2 0x9241a0835d1722) (w 0x1e142c28747065a 0x71c12584bb0a06 0x28d2124c71f039a 0xbd4187424b843a)) (q (w 0x13e40c287470977 0x874246876f0b76 0x161629385250492 0x13dc1a084c106b1) (w 0x12343b785bb1452 0x149c2928585095a 0xd0444744c18492 0x1dbc2dd85010b0b))))) (q (q (q (q (w 0xf7c2938525091a 0x142c0d387850f1e 0x1dec12484c10a0e 0x14b42fb87968983) (w 0x187c258857908a2 0x142c3c2878f07be 0x148c294850d0a0e 0x13043bd8249043a)) (q (w 0x149c29287669453 0xdd45b584fa8ecf 0xbd418781190d9a 0x149451487670e8e) (w 0x9243bd821d0a4e 0x2dac0b788a696d7 0x1d9c3a384c105ea 0x204a260ca290492))) (q (q (w 0x6940d18a351132 0x696124821d02de 0xc3c0888b931549 0x14940d284fb05ea) (w 0x8742938375039a 0x2c3437341a584f2 0x226616682cb0f2e 0x14a4514c30b057a)) (q (w 0x69439a821d0a46 0x1dba0d2c2f50982 0xf2c263842f0fde 0x1b9c23d832d111e) (w 0x44416682cb0f2e 0x2a4087831e954b 0xd0455287350162 0x149c38385250a02)))) (q (q (q (w 0x9340d382790982 0xc3c0e381cd0a16 0x69418585070f0a 0x43e17a821d0492) (w 0x169413b88990e69 0xc2c15e810f0356 0x148c29481a5035a 0xbd42608249043a)) (q (w 0x6962d18424821f 0x6b40c284c1085e 0x43c3a387670b7a 0x28a439a41ab8492) (w 0x2dd4143825d05da 0x14040d681ab1162 0x1d1c2de81850ece 0x149429484c1021e))) (q (q (w 0x874293852306ea 0x264c143410f8492 0x1d1a0d5c10f090a 0x10642c981ab0f92) (w 0xd042428249035a 0xd443b7804b021e 0x1d1c17a86688357 0xd443b781ab0ece)) (q (w 0xd0408784850492 0x19540ee865e8357 0x176c0bc8b1d049b 0xf42ad855d0b22) (w 0x28d44c3860f0f92 0x146417a88a70f5a 0x12140c9821d0eb2 0x1e3c2838785021e))))))))) (q (q (q (q (q (q (q (q (w 0x2092260c2490a16 0x13e40b7810f090a 0x13042dd85250a4e 0xbb454d830e8cd3) (w 0x1d9c0d781ad050e 0x107c3348747030a 0x8741ba81ab1162 0x2d820d5c10f0492)) (q (w 0x6b629385250b7a 0x1d1c29284c109f5 0x20920d7c249035a 0x6b43a381af02de) (w 0x6ac08784850492 0x6ae14c8286821f 0x6be0ee81e309bd 0xec2124c2cd0615))) (q (q (w 0xbaa260c2bf0592 0x2d1a175c277015e 0x1c3e844df893a 0x45c5be466984b2) (w 0x1f4605386708ecf 0x20962eb84590bd5 0x9da44cc111061d 0x3943d945a58b4a)) (q (w 0x69c0d184ec9453 0x13e45b981908347 0x1a0c3bd41a78b6a 0x73429281a69537) (w 0x69e14e82a50a4e 0x2a6a552c5d50bd9 0x174429285270866 0x184c54d41a7834e)))) (q (q (q (w 0x2a6e2938525034e 0x2c7629385250d05 0x1cd45b0c2cd12d9 0x1e3c21985b51166) (w 0x1e5c58e877b0c2e 0x2e1a0d3c1a71536 0x22cc0d3878514e2 0x2c743bd84330b6a)) (q (w 0x2a6e0a18270834f 0x12c258ec9c10c19 0x2df61ef8b6b891a 0x2e460d3850d0e3d) (w 0x1e3c5cac509034d 0x5bc44a8734972f 0xbd43a38287113e 0xc3c5cb8b9105da))) (q (q (w 0x2e5c5c882330f0a 0x18ea44fc1a70a0a 0x1f42298c5310a5e 0x2bb25ccc8911216) (w 0x17142fb8b9b88a2 0x148c294876f1732 0x4643668111034e 0x171644f81170dce)) (q (w 0x1b3408884311731 0x227c08b86e70232 0x2c2c2e28796913f 0x12345cb83df0f0a) (w 0x69c282889f0ede 0x1b344488b888b8b 0x1cd43c2832d1222 0x10cc4f187970f26))))) (q (q (q (q (w 0x2e5c2e2877b0f0a 0x242c4eb45c59722 0xaf4185489f824a 0x14142da85c49723) (w 0x8cc18545c5834e 0x23045ca878f172f 0x1d1c38f873505ea 0x171c14e82a50546)) (q (w 0x12c20d3c1a70b8a 0x117c43645c588aa 0x13840aa84dc9183 0x2e5622c89b282ab) (w 0x18943504b99865a 0x2e7e4d48310973b 0x2e860a382290341 0x1382343c68707cd))) (q (q (w 0x267a5d1c14d066e 0xb8c5864ba585e2 0x1b9a5d3c5230a52 0x15bc49f4ba98596) (w 0x198c0ba86288adf 0x2eb611985789757 0x2ebe2eb84370bd5 0x2ec62ec82c70bd9)) (q (w 0x6b25d9c4630c75 0x2c345d44bb58682 0x114415e85fe9753 0x2ee60ec863a976f) (w 0xc2a5ddc185050d 0x2efe1688bbd845a 0x15ca1e9c3d30969 0x117425b4bc18712)))) (q (q (q (w 0x149c29184ea9787 0x2f1e32f8654978b 0x15ca5e4c3070aed 0x2f2e29985eb0702) (w 0x199a5e3cbc702f1 0x4325e6c2f705e2 0xbb44964bcf8f7a 0x8cc5c84bd1852a)) (q (w 0x6145ba871f16ee 0xa54146825d052a 0x2dde5e885bd04ba 0xaf436681130619) (w 0x18542c68b6307ea 0x14945bb8b638f1e 0x2e9c373810f0a46 0x28a41854b7797a2))) (q (q (w 0x1bc0824a29861e 0x7440548b8901be 0x8dc366812506f2 0x1e5c5d386e71452) (w 0xbd40e681d10602 0x2d8c3cb8b770e8e 0x1b9c08785230a4a 0x2ddc3a382f5174e)) (q (w 0x2c4eb4a298f2e 0x49424e810901be 0x1e5c5d383790e0e 0x10bc0e681d10602) (w 0x1e5c5bb8a290ede 0x16f45ba8b889453 0x2dd65bc8a2896c7 0x227e217849d113d)))))) (q (q (q (q (q (w 0x1c1c14a8b750ede 0x2e400e86288e0f 0xa0c140819b033e 0x1aac2b08b590406) (w 0x1d6428c867f0cca 0x2dd61fe887a8503 0xc041bc8b8f0211 0x4940e6c1cd03a2)) (q (w 0x1c1c3a3884b090a 0x2c6433847079452 0x2a62514c0cd1216 0x71c05387b305ce) (w 0x2a6629181d10a52 0x2f1416588070f09 0x2b401780310dce 0x2a645bcc67116ef))) (q (q (w 0x2a6614c871f0e6a 0xfd436682311705 0x149430a85890b1a 0x13e25c1c10f0a46) (w 0x145c426816f0b7a 0x149419e8bc50f0a 0x1c7c0d3852706de 0x2a64004884d82d2)) (q (w 0x2e0c3c78233038e 0x1dec38387350f2e 0x2ea254cc2990e3e 0x2e461858b8f857a) (w 0x71c0c982331099 0x2ddc426c56d0e6a 0xdd445881ad0e3e 0x6b620b87070e6a)))) (q (q (q (w 0x2e0c2c4850b0e3d 0x148c2928b778c2a 0x1e5c3838735021e 0x1740b681b09707) (w 0x16f40c78b730a0e 0x43c0e3884d0e3e 0x2a640d680090e0e 0x6b63bd8b830f1e)) (q (w 0x148c2948b8f1015 0x1c1c39a8797038f 0x6b60d687470ef6 0x1c7a26fc42f09bd) (w 0x2e2c55c484d96f2 0xde40e882ed093a 0x137c4268b911533 0x14a414c871f0466))) (q (q (w 0x137e38387350a46 0x27d433880a113d5 0x49426f80cd1216 0x1e3a26fc5bf085e) (w 0x148c29284df16ee 0x137e3838735021e 0x1d1c38381c70e69 0x1e5c0d6876f09be)) (q (w 0x11641b341ad8ef6 0x2c941d886090ab6 0x146418582f705e2 0x2c920e3c5d50eb2) (w 0x15c4304860b05e2 0x146443281c7044a 0x17b440783890eb2 0x5145e641c78baa))))) (q (q (q (q (w 0x8c402a830b0342 0x21365ad86e689bf 0x5bc5bf4b25814e 0x2dce18582ed033e) (w 0x1cd41668b250ce1 0x51438a4b258e0e 0xbdc3ac851904e2 0x1c525bbc0350616)) (q (w 0xd45bb822912ea 0x17543ac8519164a 0x1c7c3838735059a 0x2b44264b258532) (w 0x1c1c39a82cd164a 0x46c4c68b9e909b 0xd9c33d864909be 0xff4474845916a2))) (q (q (w 0x203c1c487590a32 0x6b416685d50bda 0x1c7c3bd87070e6a 0x19261768bba89bf) (w 0x26363058b590615 0x2d4433d86b10c92 0x1d6428c83fd08b2 0x17542f6880f0712)) (q (w 0x1cd416681c7109a 0x137c3bd81ad0e0e 0x1c7c118830a838f 0xfd414c8a990d9a) (w 0x131c51486710c32 0x2b424e8b470992 0x10bc5ad86e70256 0x11442f381c70ede)))) (q (q (q (w 0x1c1c39a82cd101e 0x71e0d681a70ef6 0xb340e3880b0e8d 0x1dec3838735035a) (w 0x71e1d58366835b 0x137e12e829516c5 0x2ca4187822b0d99 0x20e408881230756)) (q (w 0x183c4a681cd0406 0x1d1c17a88a70f4a 0x1d6428c898709be 0xde41ba84a7094a) (w 0x7360d6848d082e 0x148c2598bb70621 0xf6c4b1422b835a 0xc2c2ae82c913f2))) (q (q (w 0x14643d2860f129a 0x137e0d6848d0eb2 0xfdc338805f12bd 0x1b9c366806f01a6) (w 0xdbc11581170232 0x6b4253810f06ea 0x2eca115c109021a 0x203c22a88670ab6)) (q (w 0x1e5c2ea82cd159e 0x137c17682f70456 0x14642b682330c3e 0xdd425384a50eb2) (w 0x73439a841706f2 0x6b424681a7130e 0x1bc5bc41a78e3e 0x46437386cd01a6))))))) (q (q (q (q (q (q (w 0x1c7c39a81ad022e 0x11564ad863a8457 0x6b43ac85190592 0x18ec2ed887689bf) (w 0xf3426f83110452 0x42411584b51652 0x146417682f7021a 0xdd425384a50eb2)) (q (w 0x12344c3841706f2 0x1cd438f81a7035a 0x52c575422b839a 0x140c0b787851172) (w 0xd042de84f70a02 0x1e9430688390b22 0x6b424685270a4a 0x1c7c0e687350456))) (q (q (w 0x1cf2115c1a70f1e 0x48c37386cd0462 0xd821bac111023a 0xa0435683d70656) (w 0x2db40d388390756 0x5c43d2860f129a 0x1eb442982f5016e 0x1c7c1ba822b0e8e)) (q (w 0x1cd40d6848d0eb2 0xa645dd41a7839a 0x1e945da88388457 0x6b4246822b05da) (w 0xb240a7826a8457 0x5e432a865f000e 0x2dc05c860f0406 0x9443d6885305ea)))) (q (q (q (w 0x12344c387590a32 0x8ac3a3414f835a 0x1cd40d38193029e 0x140c5c3414f839a) (w 0x73608b84b6834f 0xc32115c45f10dd 0xa3c17681ad0ece 0x53c3b785bf052a)) (q (w 0x167458783668503 0x156c30183890d02 0xf7c56584b10af2 0x1d6428c826b0296) (w 0x14431444df835a 0x2dcc0b7819b0292 0x137c12782550522 0x1d6428c83b10cc6))) (q (q (w 0xbb40a7876f0b7e 0xa0439a89870466 0x93c4d044df85ee 0x137a324c26b0336) (w 0x16fc1198649028a 0x1cd4176814f0ede 0xa6454944df8502 0x16fc26f871f0d5b)) (q (w 0xa0439a814f0ede 0x1e1226fc78f05da 0x137c0d3c14b034e 0x137e38f82810e6a) (w 0x8a44c58b2908a9 0x9ac3248595060e 0x14644c382f709be 0x53c3b785bf0eb2))))) (q (q (q (q (w 0xa0439a81ad05da 0x1dbc2df86ad0e3e 0xbb41408735029e 0x22940d3826a88ab) (w 0x115418582330f1e 0x69e38f82810e6a 0x9b4338824f0fb1 0x45c37380a7015a)) (q (w 0x53c3b781ad061a 0x1cd422a81a70532 0x65413541a78502 0xa06128830b107e) (w 0x1b9c057880b0e69 0xbd40d6830d022e 0x69e0d3874708ab 0x2bc3b388a90dcd))) (q (q (w 0x210226fc735035a 0x16660a5832d0b32 0x12c41ef85030f1d 0x14a45c385fd08a2) (w 0x148e0d682bd0a46 0x9a429185990f09 0x137c0d382cd0f2e 0x93c42c45238e3e)) (q (w 0xa640c187d90362 0x14fa294c05d021e 0xf3435286631622 0x100441484dd0c52) (w 0x54c209845d0b2e 0x2f143c2832d10da 0x94441f87d50286 0xcf4294874705ea)))) (q (q (q (w 0x2b40538671006a 0x1dbc3ac851906de 0xb3415f82c9029e 0xdbe0d682cb0dce) (w 0x69a324c32f0829 0x69e29184df06de 0x1f0226fc1e30af1 0x1052291c86f065a)) (q (w 0x1b9c01a846116ae 0x1cd40578b890ece 0x1a960d687590a32 0x42406980ad0ce1) (w 0x69c24282ed06ea 0x2a1c2d8842a86eb 0xde40e88b8d1716 0x53c3b785bf090a))) (q (q (w 0x7461768375034e 0x28e21bac0ad0fa1 0x3b404343798232 0xdd402c806f020e) (w 0x4740d38485021e 0x1a940e883790d9a 0x215a087c1ad0e3e 0x14020d3ca2b0b36)) (q (w 0x5bc1ba85bb06a2 0x43c3a382f5107e 0x149435281a70dce 0x6b40a7876f0a4e) (w 0x1dbc2948374821f 0x11520a7c10f029e 0x1cd40a7874706de 0x2d5a087c10f015e)))))) (q (q (q (q (q (w 0x14645c48415006a 0x118408b81ad0eb2 0x53e0d6810f0dce 0x1b9c0a781a70e69) (w 0x15da087c1ad021e 0x1a620a7c3af074a 0x2f32055c0b30156 0x237a059c311059e)) (q (w 0x262420741ad85a6 0x10ec2ce41d18666 0xdd61d588fc86df 0x1156336868d08dd) (w 0x267a1b2c36508dd 0x14665e6849316b2 0x17b2292c4ff096d 0x7ec0bd45278a72))) (q (q (w 0x24fa294c19d0342 0x1040ce453985da 0x5640de825a8ce3 0x17f42e9860884b7) (w 0x1ab62ec8ad08d4b 0x5ea366c5d90bd9 0x2c140ac819f0376 0x15cc3c646e78a52)) (q (w 0x1ab616186ac8e0f 0x18b432a86510dcd 0x2c140cf471f800e 0x148445b4735833a) (w 0x2cc187473d8a36 0x1d1e16582708167 0xeac31d47598296 0x1d9e18b88fd130a)))) (q (q (q (w 0x124c2ea8b7506cd 0x10ec0e3476f8922 0x18b45e6860d0c1e 0x1e7c1038766838f) (w 0xb44293476791fa 0x1dee14a892c8a4f 0x63c3c2c0a90d5d 0x1e5e12b86668f1f)) (q (w 0x19fc32586570dcd 0x9ec39a47c18cc2 0x1974373427b8b3a 0x134e26986810c96) (w 0x1f02325c9c509f5 0x254269859d0876 0x10ec13d44d38e3e 0x18b41b386810ca2))) (q (q (w 0xd5426980b70c62 0xe1451383fd0686 0x10643d0832f007e 0xb0c366427b87fa) (w 0x1a5c356865e8877 0x8a411985290caa 0x840d0819d03f6 0x2d0a0fdc385003e)) (q (w 0x104a269c32f0686 0x2dec1fe841104f6 0x1a5e119895084f7 0x71a13dc98504f5) (w 0x43c49541c78c62 0x1b360c784fc8d5b 0x167c2e989930515 0x1f0614a874c8e3f))))) (q (q (q (q (w 0x1f46290851f0b39 0x289c20c803f0f95 0x51416482708fb3 0x68418188a4909b) (w 0x7c010826f04e2 0x104c4268385038e 0xeac2ed8366838f 0xec4454c60f0c1a)) (q (w 0x1152181c21f0606 0x183430785db0756 0xd540bd819e9257 0x24ac17b86630cae) (w 0x1fda181ca2b0606 0x5143d384d305f2 0x94405b87d50296 0xe143d08419007e))) (q (q (w 0x195e1fe84110826 0x71c12a830304d9 0x289c32b8987109a 0x179c3d08419007e) (w 0x10442098385130a 0xc0e347f787fa 0xfc51384110fee 0x26143d083fd0832)) (q (w 0x52432b400384f6 0xff43ec46578faa 0x157430747d98f42 0x9440a287a68fef) (w 0x25462a784ea8f4f 0xc0a3d3c14b0f4d 0x1e8420c803f130e 0xff42088413070a)))) (q (q (q (w 0x1d9a181c26d130a 0x9b41818459058e 0x5240a287d904aa 0x104c1c28419144e) (w 0x71a181c3fd0822 0xc0c0e3c26f04aa 0x106401f8a27130a 0xc0e1fe84110f42)) (q (w 0x1d9e28e88fd0f29 0xc3b386570605 0x132001ca2704f6 0xaa4306430380de) (w 0x80c30747678bba 0xd544bb819f179a 0x114c4c2867b0c76 0x9b41a1876708ba))) (q (q (w 0x5240a287d904aa 0x10442098419144e 0x289c20881c707fa 0xff420c803f130a) (w 0x289c13d86570f42 0x1982001c003130a 0xe14237868b0686 0x9ee342859c838f)) (q (w 0x19fa32bc3890a81 0xd923b3c46908b2 0x5243ea436586c6 0x257e12989a88fb3) (w 0x262615e8a9b1285 0x262e2a18a850c2a 0x26262a189890fad 0x134a4d0c03706bd)))))))) (q (q (q (q (q (q (q (w 0xd92269c327068e 0xb2c353848b0d1e 0x9c44c1853f12f6 0x104435e8a15109a) (w 0x19c2245c14b07fa 0xdc0ce46718076 0x19c6338841d007a 0xb2c515895f0615)) (q (w 0x19b45e6868d08de 0x262c3ca468d8cf6 0x1a343bc87830f1a 0x21342288325070a) (w 0x289c1fe84110826 0xc2498491091a 0x122e0018a270916 0x254c2bc84a90d19))) (q (q (w 0x104c50a884d070a 0x8cc0a786970822 0x257e56d84548d1b 0x13ac015c02b1539) (w 0x53c21b895e938b 0x289c1fe868c92bf 0xd7a245c48b0006 0xb54138468d80a2)) (q (w 0x95431842d5828a 0x1af41378337142e 0x27e60a584110826 0xcdc12a83a91645) (w 0xff4209826f13f2 0x52c338814b144e 0xc1fe848b13f3 0x107405b86208917)))) (q (q (q (w 0xe1423781c70d16 0x1e9c05b809a8d17 0x1f443ec82c501c6 0x1044128826d1576) (w 0x1a2a071c7d507fa 0x104c50a80e3091a 0x2aec3e887d90822 0xc51383fd04a2)) (q (w 0x53c29e40e38916 0x18c410f86a106ce 0x52442687150c42 0x122e136825504e2) (w 0x18ec02889a91375 0x87c31246218cf6 0xf429e819f0d42 0xebc20e8a6f006e))) (q (q (w 0x122c31083a9074a 0x25ac2ca82530bda 0x179c166884d04da 0x289c2088a1508d2) (w 0x2f34185448b87fa 0x38c24580028c43 0xc1fe89f901c7 0x122c55380e28917)) (q (w 0x10741aa86e681c7 0x14a21aac631012a 0x7c513867b0cb6 0x194432d83550042) (w 0x2854513867b06ce 0xff42088413070a 0x7c21485288917 0x2ec3e586390042))))) (q (q (q (q (w 0x122c1d4841d012a 0x10a61fe8413144e 0x1a3212dc65104b5 0x96c33d83a9074a) (w 0x10a400280010ce2 0x10442098a15070a 0x38c0018a2707fa 0xb8435685f6800b)) (q (w 0x1c1454285430c2a 0x1a5c3c6425b852a 0x11843bc825b0853 0x1b941fe841108a2) (w 0x1e0c3ca8745015e 0x1600280e30e66 0x2d4c2f0813b1031 0x19642ff85f71286))) (q (q (w 0x297a12dc10f0e62 0x289415e86cb0462 0x1ddc14a81251296 0x1ab2245c7430f0e) (w 0x2bec4f389430276 0x27da31cc3250a86 0xfac4e7810d0bbe 0x43c38483f100de)) (q (w 0x20407383108ce3 0x24bc367811300aa 0x1a7426583cb0ce2 0xa5431c80b1024a) (w 0xfa44de408188a2 0x177c265816707de 0x150c4f381251286 0xc9422880810e92)))) (q (q (q (w 0xa5431c4081821e 0x122c04087410efa 0x384192845104b6 0x1cbc30a87368103) (w 0x2c7c52b89f681cf 0x96e087806f021a 0x1b3c059c1130165 0x2c434e825b125e)) (q (w 0x1c243a48787024a 0x2ca245c0e10c2a 0x24c04040b38462 0xe1422a83670c62) (w 0x7c2944081944e 0x1aba294c65b0042 0x1b2414a80b11122 0x39c2458741086a))) (q (q (w 0x121420b85c10102 0x1154059845101c6 0x19ec29486310126 0x289c001849306ce) (w 0x180413d4081870a 0x254c0f081a084f7 0x9ec537857506ae 0x122e3e8867b0466)) (q (w 0x23c17e82ff10fd 0x1640378089021a 0xfd4058869b0026 0x1e04369879b024a) (w 0x122c040873b0e9a 0x2cc29486310126 0x124c33d836708aa 0x1f440718485144e)))))) (q (q (q (q (q (w 0xe140018a15000a 0x43c1fe84110826 0xe944d0841c8103 0xf420e40b38752) (w 0x19441a380510e6a 0x2ce00080b30cf6 0x104c50a83850102 0x289c1fe87d10822)) (q (w 0x123400280e30006 0x39418740058006 0x16721a3ca350103 0x140c272448b8c0a) (w 0x181605b89548a53 0x8a411985191351 0x18c4010801f0342 0x2cc33d83670d62))) (q (q (w 0xbd430289790926 0x96424586048a33 0x18e619786308917 0x122e1fe86850916) (w 0x104c1c28a150a31 0x146651383fd0822 0x5a2338ca6f0f35 0xe941ac46858a9e)) (q (w 0x38c28c80048d17 0x135429440058006 0x1cc432c87370a33 0x74e08781d28a53) (w 0x1ae232cc10f1001 0x43c150468d821e 0xb7e08782de8543 0x22b234bc10f1059)))) (q (q (q (w 0x43c3f246ad821e 0x1b9e08788308d73 0x52007c10f001d 0x43c00c4015821e) (w 0x1cd608789f68033 0x2ad20fac10f03e9 0x43c59347e5821e 0x43e08788809003)) (q (w 0x5660cd81e102b1 0x1d9a40cc00f0d69 0x2cc245482d8272 0x38c1fe876f0cf6) (w 0xc2498491144e 0x4e42ce448b88d2 0x7ea418c6630273 0x104423484130166))) (q (q (w 0x289c00180e3142a 0x2bf42ce41fb87fa 0x194c32e835510ff 0x7ec24985d50ede) (w 0x104c51380e30166 0x10442348003142a 0x2bc372400387fa 0x38c00180b38e66)) (q (w 0xbcc333400391c6 0x1044245841283f7 0x238c059800307fa 0xe0c9800501c6) (w 0xa002c3fd0455 0xe1fe8413065a 0x2ce00780190d45 0xff4071c9450825))))) (q (q (q (q (w 0x206040830a86ab 0x1a2a245c0190d35 0x5440c468b8752 0x151c27348198032) (w 0x19f2440c51102ba 0x55a456c00f0032 0x141c531494b89b6 0x3c00a848a92ab)) (q (w 0xafc16486668917 0x268616986d692f3 0x26ee288854309d9 0x1b824dec85f0db5) (w 0x1aea4fbc11d024a 0x17fa4fcc11d0246 0x47436b4a1785be 0x28a60af8954944b))) (q (q (w 0x2aca52bc073010d 0x2b43574a638682 0x90c0e94a93814e 0xbf40e94a99847a) (w 0x2bc3874a9d85fe 0x5400d4ab58dae 0x104a55dc00f0032 0x2b4622d83fd09a6)) (q (w 0x29a20a8c2c902a1 0x98c5474adb8ab2 0x2bf6165813095d7 0x2ca456c0151159) (w 0x97454740b3802a 0xbcc112830e960b 0x2a3c2d78752961f 0x1f540a184e8963f)))) (q (q (q (w 0xa260c282889647 0x2d2a592c20302f1 0x2a744964b278b7a 0x1bbc196871b02c6) (w 0x2c8459282829653 0x1b9c43e4b4385ea 0x2d0c38889311652 0x1c6409284850dde)) (q (w 0x29a2594c035091a 0x96c39086bf04f6 0x1b9c196871b150a 0x1c4405d8931012a) (w 0xd409284850dde 0x2ec05b86388177 0x1c9432d86371652 0xd433d866506ce))) (q (q (w 0x19f4228846b08da 0x2c43d984130dae 0x1c4c1fe80af0152 0x123438c84930922) (w 0x8b44af40bb8006 0xcd42b0840f15a2 0x1c32f86b30ede 0x5e432a865d0cca)) (q (w 0xa0c10182570082 0xff420e8b2104fe 0x1244246871304b7 0xc17a86050926) (w 0x1ace19784128c73 0x104c3b7c32f16bd 0x1244389895f87fa 0x18e405c80030926))))))) (q (q (q (q (q (q (w 0x2ec3f082f50c0a 0xcd420940bb8006 0x5e432a8665000e 0x229c2ed83ab0406) (w 0xbd43e480b70c1e 0xff420c803f0006 0x1cd449643358f42 0x1c94377832d0e36)) (q (w 0x104c36b845108da 0x974057871f0f66 0x2ec19a87e10e22 0x2ee00183fd0e26) (w 0x104c31cc3150edd 0x1234001825a8e6b 0x181451384930922 0xe041ac425b85ea))) (q (q (w 0x2b462ae860a8703 0x2c120d5ca9d0355 0x141c0da4b05853e 0x2d0e02e8b29830e) (w 0x2c1443c86a302be 0x104c05880a9053e 0x257a05dc0bb07fa 0x96c05c82f50c0a)) (q (w 0x124c51380bb04b7 0x1a0453d495f8922 0xc5c19a80ba94f7 0x2ee1fe895f0832) (w 0x1f1c54e815d1651 0x2b405386b500ba 0x257e379846d0db2 0x16f455988cf1671)))) (q (q (q (w 0xf2c2658615160b 0x1ca43b7803706be 0x2ec39780030e1e 0x68a594c3fd083a) (w 0x9042ba81ab0a56 0xf2c3608091043a 0x1cdc13d8b1314d2 0x184014802f1376)) (q (w 0x2ca404980950d6a 0x3845808a63083a 0x11444af873b08aa 0xc9c196867b0f66) (w 0x1f84092893110ea 0xc387872907fa 0x124424287270de6 0x2ec246872f0926))) (q (q (w 0x2d92014c7ef064a 0x298c43a40958ab2 0x1c9c01484190fde 0xc05d870f07fa) (w 0x1244249825a8053 0x2ec3948029066a 0x18541f484ca8053 0x17b40f081568177)) (q (w 0x74a0d1c2cd04e2 0x68a12dca9d10e2 0xcbc01480030baa 0x15d41f341a3865a) (w 0xdc089860706be 0x77c20e80e90616 0x134c06881e103ae 0x95412981570ede))))) (q (q (q (q (w 0xff41658a2b04e2 0x1a2424680290006 0x194c336863f0cca 0x124c248838506ce) (w 0x1154196832f062a 0xd9c329848d0346 0xc542498491070a 0x25d418540e98fde)) (q (w 0x77e07487b28347 0x9c40f080211295 0x15d213dc2cd0bda 0x193c13d43e78aba) (w 0xeac20985d50ece 0xff4513841911fa 0xa400183fd0822 0x4fc547427b83be))) (q (q (w 0xb2412a8830883b 0xbdc2ed81310f96 0xc541fe892b038e 0xcbc4c3803f070a) (w 0xc5457e41c7865a 0x7842bc44d3807e 0x134c0e3468984e2 0x77c3d083fd0832)) (q (w 0x55c13741c78052 0x1f2c32982c904aa 0xc0e38ab10262 0x1e8401f83150052) (w 0x10645a8832d065e 0x1fbc13d81df07fa 0x4c659f86a28053 0x55a014c0290f65)))) (q (q (q (w 0x9bc13681c783ba 0x20fc592860e83bf 0x1dbc3188a7a84f7 0xcd2269c32f065a) (w 0x10440148a2701d2 0xbb4144402987fa 0x3a628e85210c16 0x1c741968a290f05)) (q (w 0x104c19280030052 0xa26014873307fa 0x9443a2824f01d1 0x147c1fe85210b3a) (w 0xa4001871d0512 0x167412880030fce 0xa2428f83fd0a42 0x287c37540038052))) (q (q (w 0x143456a84fc8053 0xa2646784f881d3 0x233a19ac1190969 0x115228fc2870432) (w 0x2afc2d247cb870a 0x60c1468a9d02b6 0x2a43b1805d0f8e 0xc385825d0162)) (q (w 0x2d0409b848a8b4b 0xdac1b88861143e 0x2c4054801b06ee 0x974146813d0306) (w 0x169605785a50b72 0x6da25fc613097d 0xefc0e9824316d2 0x1ea43a98219119e)))))) (q (q (q (q (q (w 0x9842d782870a1a 0x7d23d4c5b9051a 0x105c3d4483185fe 0xc2d287390de6) (w 0x117c20845a5830a 0x24ae28689fc90e3 0x1ce24a5c15d1141 0xc2d2829b0526)) (q (w 0x257e2b284f88b4b 0x26ee1f583f10e55 0x1caa443c119110d 0x127c05d4a63893e) (w 0x29ee230886e8177 0x74a4b3c05b12cd 0x153c0e94abf8422 0x2bf643086ea95ab))) (q (q (w 0x1d8a592c20d0219 0x57c05480b11686 0x2ce645081d29653 0x2dec3c480031651) (w 0x246459c4b298006 0x6e410586e71546 0x1743dc4aa3836a 0x2a4058801b1673)) (q (w 0x1a6a59fc433143e 0x2cfc05480b11672 0x2cfe5948433015e 0xff411588d90dc1) (w 0x1a6a115cb3f015e 0x1bb246cc06100ba 0x8ac3c080af14f6 0x155a115c3fd167e)))) (q (q (q (w 0x2cfe27484e7072a 0x139a5a1ca1f0dc5 0x16842748b51959a 0x2d4e5a1851311aa) (w 0x21c41fe88e90dc1 0x2bc1fe80b116a6 0x2d0a438cb290456 0x8ac057887102be)) (q (w 0x17442d082a090e3 0xa86289843311aa 0x1bb415088570f01 0x1e2c05488d9015e) (w 0x2ca41fe822b10e2 0xa8621989e28457 0x2972438c45110dd 0x23a62aa85f7071e))) (q (q (w 0x184c219850d0ba1 0x297643086e893c7 0x2a242308b7d0f0d 0x2d4e05786e29513) (w 0x16d415087771512 0x2a261158b2916f6 0x2a8e0af87f11545 0x292a5abc83d0679)) (q (w 0x2a8c030805d0646 0x2a24289815f0152 0xf9a115c22b1652 0x14345984a4b92ea) (w 0x139c0188acc9513 0x9044b34aa389d2 0x14d6299853492cf 0x23fa566c12f0d81))))) (q (q (q (q (w 0x11e400c4b298456 0x10cc4864b3188e6 0x2d7e45a872e96b3 0x1cec2d2872716b2) (w 0xc11587391652 0xc115873913c6 0x282c2ac8a5493c7 0x123400187390e4e)) (q (w 0x278c39785a51652 0x80c305422b8456 0x278e5888b348b4b 0xc11581930f7d) (w 0x1efe19e86968457 0x43e0e9810f12bd 0x2ca623884771031 0x98c59780270ec5))) (q (q (w 0x1c2c0d58a8f0486 0x124c4254027830a 0xc5bd87888357 0x68e17b81a2965f) (w 0x2a2259ac22507cd 0x29c46c4b598866 0x2d8e0958433019a 0x1ea25b6c55909f5)) (q (w 0x2d6459747a9830a 0x1ba2597cb2f054a 0x57454e4b598256 0x2b43b187c715fe) (w 0x238c375870b014e 0x1e7459786190a22 0x216a5b9c2990006 0x2dd63a5885b84a2)))) (q (q (q (w 0x1e745b980030456 0x10cc56b4b738006 0x2b40984ad78a26 0x238c36d812b014e) (w 0x8ac21982a510b6 0x4c65b98b2f15ae 0x2d8c3a68a2d0dd9 0x8ac15284330de2)) (q (w 0x2cbc5b981310a26 0x2b5e196888c8263 0x186a446c3251119 0xb3456b461b8262) (w 0x2b7c5bd877695af 0x2b7c1154b2f8456 0x2cbe0988b2e96c7 0x1ea25b9c8f5063d))) (q (q (w 0x2de63868b77882e 0xcd659e83350da5 0x2dda597cb2f06a9 0x186c5bbc7010536) (w 0x1844174b7d8262 0x2b7c5be482f872a 0x216c1154b7d8456 0x2b7c5be81310e82)) (q (w 0xa6c5bc8b7d8456 0x123452a4b798c36 0x2cbc52aca0b0ab2 0x1e045bc874d0c36) (w 0x18ea098cb7d0262 0x14f230dc46908b2 0x142c0db4b2f973a 0x1f1c0c182fd1532)))))))))) (w 0x2b438580a70ec6 0xb798532 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,991319),(2,68726255525975),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(17,515044718053547161499015979150),(19,74962293191686817737678968),(20,136349911851128),(21,98967322140813),(64,51131451834397),(74,125906363687023),(78,896324638614970502),(81,100067639189659),(85,1026920231379976292),(89,981897982156128310),(93,9335137992517053178016),(108,9224371956933029240979),(113,138553766936658),(115,9482765963555997745204),(116,75264709087026106097516678),(122,547232368000732618430704918670),(135,609139345669346042641288339618),(138,436899746758762513),(152,141304156987479),(153,140754200363191),(154,1139548152262303761),(155,139104932864183),(156,1787996128986939442),(167,62128782958640),(168,55528894382125),(169,55528894382085),(170,88255311515560969450618884),(171,10773348923201055662084),(172,722989929860829607499663720452),(180,810742502202318980),(181,1026915284316102788),(182,1026919682631049348),(188,1324083581899038726),(189,1324087980348203014),(200,819750800968704134),(209,8187772975),(210,74357129233564150646890662),(211,6509994013),(213,68725315854391),(214,8389607453),(215,55531914371117),(223,307041168527758110209454997532),(227,10773348932546904498180),(230,53332488618013),(232,55531914543181),(233,102266259734690),(239,10773348928149529100292),(244,8154397717272777048200),(250,77380587633858430155210914),(251,138554573168781),(253,14905446627756328017964),(256,30239925592079),(267,8191282198221545406598),(277,11342110772),(292,68723637919792),(293,11878760503),(294,10884056418588134064165),(301,67102135280663800927486109),(307,837769598330101906),(313,71335183677961894706487477),(317,88859516008814518760439814),(320,279256165937225769),(322,136902553690209),(323,104465954168998),(324,74357793388414446549188774),(327,1107989974287311029),(336,1139547611433017528),(341,33539064520742),(347,1153058409375260853),(348,1108009767241474203),(362,29140078370845),(365,53332421115933),(367,1139514621251829917),(372,138551150149807),(373,76169189653278907144962212),(385,891803995416363143),(393,80273342496835),(397,26374602851),(398,887298196832829572),(399,896305396087570564),(400,950348591616016516),(401,124804368744580),(404,17946728128607861300258957993254961196),(410,1134986279256858718),(413,8389402684),(414,13691822212),(415,15302434948),(419,418868853897297949),(420,1468220762757849094),(425,68725987065885),(426,138553766936663),(434,12839492374438441771036),(435,15053020595190753755202),(437,923326993851793540),(439,441403896880578610),(440,932334193106534532),(442,68725785616455),(443,986377388634980484),(444,53330475032593),(445,119860593524899),(447,8389271629),(448,51132458647620),(470,7584014415),(472,1842030525603495980),(473,9335174030110769250488),(489,1010193228122421062065237540896),(498,59928753053766),(499,62129655119919),(517,119861130453138),(526,101167352062115),(528,32988100558865),(529,122060287959238),(532,16107003945),(541,8389492795),(547,963870384003465302),(548,1008928926440472731),(554,2515281263158786803703400460992540),(555,14966276158),(576,138553499295900),(577,6510329885),(579,53332421566496),(581,1135026966690889852),(604,9335178524913900683425),(605,3691380768),(607,9335178538108174434461),(608,1842030525804879918),(617,262468074185805578336913735686),(623,508950742452011053),(634,12950091770787864870978),(637,130857454583974),(639,6778658893),(652,132506990715076),(655,8855513625105282818214),(657,6778748964),(658,454916894853013536),(659,68727664844845),(660,7231934393004308856884),(664,2292182188181463838263381710028846),(666,2535581007852476998544656895000622),(667,68726255534157),(668,12818817134),(669,13429788193594314358860),(670,13429734148748914294828),(671,13429788193594314162220),(672,13429788191944442740780),(680,4807505549463016331527576549130372),(682,77380587633869427754893516),(683,1135039063399170220),(688,1648379043718479918),(693,131957436039342),(695,563012083143811134),(704,7248584772),(706,13355491408),(716,6778429481),(721,116010826260646),(722,67074370428967),(738,563003286044237904),(754,138555311210682),(761,855771900667912334),(770,47832917008403),(781,309517049787010571166598676524),(784,1819512527600877612),(785,1134992876326625362),(786,1751958533056086060),(787,8389361717),(788,1787965337157812228),(789,6174449700),(790,1823994134176776196),(791,3318039),(792,1842008532686258180),(793,59380406648900),(794,3350793),(796,3911115110478472429574),(797,262470492037476332793191841836),(798,3350807),(800,3318043),(801,3350811),(803,3318049),(804,753669),(805,1044943976341946430),(806,3219749),(807,3252517),(809,3350821),(811,13429788191944442880044),(812,77379554463061318557016224),(814,3350823),(815,1769972931565568044),(816,14352044320389790793794),(817,1783483730447679532),(818,14499618272979467206722),(819,1819512527466643500),(820,25994340339658275512434692),(822,14794766178158820032578),(823,1117015317564457080),(824,9298239945237286486057),(826,3252551),(827,3318087),(829,14942340130748496445506),(830,756685010740740136),(831,14610298737421724516418),(832,27381235811),(833,1121527164670066785),(834,76473302878739515617616004),(835,2271892347914856037619194541916176),(836,4169324481617454301229),(837,6375989316),(838,104465954169004),(839,3318109),(841,936835043887792261),(842,80273342496875),(843,76171182117838041390874820),(844,1026900988382969956),(845,1134987379439861884),(846,1080944183911415920),(847,963850593599782998),(849,819735405523927094),(850,9335115471767988977758),(854,1013422079700615325),(855,1008886589873487968),(857,671749),(858,810728206269186100),(859,657604719426961424),(860,105015844151461),(862,59380406329385),(866,486444289657053225),(870,9076843043636752343175),(878,454900949786730532),(883,1139514621721690274),(888,136904768684215),(890,121502545199184),(892,454900949786730537),(894,138548934582325),(899,1080924390957080656),(906,262463237818372264577114382342),(911,1130504673822130270),(917,1117012568181407864),(922,3911115112678099664902),(926,8389484597),(931,3557064733),(936,1044959371652948134),(937,1044959371652948137),(939,77380144857964065217847501),(940,55528894308381),(941,62126567981073),(942,98966516506685),(943,77380144799411771899838671),(945,1116972980930379896),(947,14610384314611744227394),(951,32039854985039649364393990),(957,12752183477),(962,1008905831326974048),(967,8264965603270698500192),(969,563012082606710825),(971,14905446623357811671084),(975,8389378110),(976,6308945942),(977,68726725247044),(978,6308913214),(979,17613609726801645568886776846857846788),(980,9187442420194966053026),(981,67624126308374),(982,6308683798),(983,1013432525396541492),(984,34088551882774),(985,753751),(986,7674633757517434462344),(987,1153060609405583580),(988,123709555146888),(989,6510272582),(990,113260906021007),(991,76171182117838041390874756),(992,1135008823070654518),(993,9335137996365948010692),(994,136904298914002),(995,855785096552456327),(996,8188051511),(997,2515281263158786803703399991230492),(998,104464141992078),(999,833251701023899676),(1000,7181320242),(1001,122056328036494),(1002,3691421732),(1003,9445872508951536042172),(1004,30240126869509),(1005,1153058408301519029),(1006,16040017982),(1007,9445872513898734067869),(1008,101708449873960),(1009,833251696594714652),(1010,76473265944715673285705885),(1011,101712006660136),(1012,101716167950390),(1013,9445872508950931939516),(1014,9445872508949925167261),(1015,712772),(1016,1044936279962443912),(1017,1153060607593250925),(1018,123709555400902),(1019,62128715710511),(1020,77380587593335931865440464),(1021,1139534415481462938),(1022,77380587521269540660576461),(1023,557107),(1024,1013429776952729733),(1025,968375087236792486),(1026,118209849352246),(1027,55529364168745),(1028,563012082607030332),(1029,4026982453),(1030,62126098292768),(1031,8389361724),(1032,136901613240372),(1033,3691397158),(1034,1080949679992578101),(1035,454896551270432809),(1036,981897982156111924),(1037,8265105224756295368846),(1038,9076816018191838306482),(1039,5570527285),(1040,13540387581146570522690),(1041,277332120402534598015944507438),(1042,8389492827),(1043,62126433837088),(1044,32039596730626465721270276),(1045,6308716599),(1046,37782843023115182938898498),(1047,623994324093810170665763152005),(1048,77380587633858430155284642),(1049,130299711848496),(1050,563003286044147789),(1051,32989040255012),(1052,53332153090118),(1053,139102919516317),(1054,9335097462319832735908),(1055,34088551882790),(1056,454917442998018089),(1057,999899184512630926),(1058,1126024165750956215),(1059,9076816018191838306487),(1060,68727664771125),(1061,8389378103),(1062,3557138473),(1063,7047444454062500708488),(1064,8389492828),(1065,3691421734),(1066,9335160511064878760114),(1067,6510231581),(1068,11073396786),(1069,8389058613),(1070,8855464076159572877366),(1071,62128917282845),(1072,6510272541),(1073,11207630901),(1074,68727664943149),(1075,563017031214342189),(1076,4612235519708495314993),(1077,135254628827351),(1078,827484),(1079,6778749010),(1080,14831886418),(1081,999887088743768206),(1082,125356405727284),(1083,4501510015423821234220),(1084,125356539945014),(1085,68727664689229),(1086,846777897297813668),(1087,2474716445160298565976895856853042),(1088,1085493419445690537),(1089,12818792558),(1090,8117414171977224265868),(1091,6510313489),(1092,8254881845),(1093,62128917102660),(1094,108310284738620),(1095,6778650694),(1096,118759605018759),(1097,6510116893),(1098,508962286787174438),(1099,4563836964),(1100,10805035056),(1101,7584096285),(1102,9224227824150620029085),(1103,123709488038050),(1104,9335097462319832473764),(1105,1613906),(1106,6308741171),(1107,51681207705638),(1108,123314344733815953424924734),(1109,68725987065888),(1110,981897982156013608),(1111,819740900598718518),(1112,117661570228358),(1113,1121531562716496053),(1114,68725987008567),(1115,68727664902197),(1116,454892702174330888),(1117,117661570228391),(1118,62870636653085369849487502),(1119,68725651243061),(1120,8389435489),(1121,72845455256526777146785932),(1122,594278926303732229409510375560),(1123,140754200363224),(1124,122056529305742),(1125,136904768676021),(1126,563017031214735452),(1127,131957435981998),(1128,1044961022799618212),(1129,1026906483659120727),(1130,1121531562716569781),(1131,68010194893611054185111712),(1132,1135000024628928636),(1133,10805035068),(1134,136901949841586),(1135,68727664508957),(1136,846777897163571333),(1137,8389320733),(1138,9445872477612233072813),(1139,9445746396616225054880),(1140,633901773896658352168423358680),(1141,136904567210150),(1142,1108004270018969747),(1143,827428),(1144,1062975421308764229),(1145,8389099549),(1146,9076694401758298259591),(1147,70427898954381372908036274),(1148,1108016365787979942),(1149,972878685790273671),(1150,8389509214),(1151,125356405874740),(1152,9445746394417134698656),(1153,77380144799408473029337248),(1154,563017031214735420),(1155,1108016365384032295),(1156,62128917086216),(1157,118759605141637),(1158,136904567357624),(1159,62126970511368),(1160,62126970707985),(1161,855785096552530095),(1162,9445872513900143747260),(1163,1108013066849689735),(1164,1022420481855627428),(1165,1071980970558144678),(1166,77380587521266241387331744),(1167,1085493418707697830),(1168,8449626707038779580580),(1169,43985028849681),(1170,101167352135815),(1171,999903582626250897),(1172,1107986675685302447),(1173,140754199969961),(1174,104465954169013),(1175,131951059410985),(1176,999900284628361376),(1177,72846082459336082153635976),(1178,1139540462862303355),(1179,9298239956233342033961),(1180,118209849516195),(1181,9445746396616224669791),(1182,1108016365787979974),(1183,8389509182),(1184,1130533264211607716),(1185,77380587570812985120686244),(1186,138553766936645),(1187,4563894325),(1188,131399223705648),(1189,9335097462319832473769),(1190,6510305342),(1191,1130538760897487046),(1192,9335083949869669654692),(1193,307042076661112988414421516332),(1194,125907236102308),(1195,6510305348),(1196,34155881006742070077235208),(1197,6510305312),(1198,1153060607593251003),(1199,9076883579333812543654),(1200,3691388975),(1201,2292174757820886732389191126466604),(1202,1810514),(1203,6383334645811997974663),(1204,62128917159968),(1205,16912310332),(1206,68727060865084),(1207,8389484636),(1208,118761685901510),(1209,8389361723),(1210,8187682863),(1211,6308634671),(1212,1819512527668027438),(1213,307042983687519092713074475052),(1214,307042983687532610109160570929),(1215,68725651120160),(1216,8389435469),(1217,55531578957860),(1218,876638),(1219,770107),(1220,77380587593330983257538613),(1221,76473450452716847795568693),(1222,13503566162687817138236),(1223,108312969494662),(1224,1026940575633997924),(1225,12818792542),(1226,118761685827679),(1227,76473745654667421699965096),(1228,118761684983879),(1229,67076719501374),(1230,7181475908),(1231,7382483003),(1232,756690507694317608),(1233,2271899778577775274351287710793772),(1234,1837530228068040750),(1235,262470492332633250670230126598),(1236,1819512527466668073),(1237,9076883579333812609199),(1238,981902380337037398),(1239,999917878962176183),(1240,262471701406026817888745537580),(1241,6174761028),(1242,9335169515514481582200),(1243,1139540462862303419),(1244,9445872508951535780027),(1245,9150598490336890331256),(1246,6715317466501063868470),(1247,68727664812061),(1248,14942340134597927993410),(1249,14610298741271156064322),(1250,71335072983970160288530573),(1251,53332622442513),(1252,9076843041438870061222),(1253,1135007168165814326),(1254,563012082607030340),(1255,1080983771162443888),(1256,68722698330144),(1257,5132058759699407531524040141357188),(1258,74357498213472275128451206),(1259,999917878961782916),(1260,52292129844532700460974216),(1261,131957436063918),(1262,53331616104480),(1263,13356277840),(1264,140754200223928),(1265,279798629830038617867136581636),(1266,563012083211083824),(1267,9445872513900143747292),(1268,6778568712),(1269,135255031472338),(1270,8892375604549394137252),(1271,130298906689604),(1272,62128917299232),(1273,9335174032860353593528),(1274,7969961814929762754695),(1275,10805313564),(1276,10804756496),(1277,8892375604550803300525),(1278,140754200363192),(1279,92369513922600),(1280,1126036811409932466),(1281,129757943210148),(1282,9335174032860353700024),(1283,136905037226180),(1284,1121522214585688199),(1285,136905171443809),(1286,140754200338616),(1287,62128715882575),(1288,10810269458237556883522),(1289,6778798116),(1290,778331),(1291,77380587570808034231074973),(1292,1153045214564942040),(1293,549493036112338997),(1294,136904566497377),(1295,1024029),(1296,4026982432),(1297,8302034753247283642513),(1298,92369781587996),(1299,67),(1300,125907236200617),(1301,3557179421),(1302,3691421725),(1303,77379554490087314904563872),(1304,118761685926086),(1305,70126147164355531113824388),(1306,4026982448),(1307,1108004270019068111),(1308,34087612186641),(1309,140754200436952),(1310,8188182583),(1311,140754200338648),(1312,999917878962151559),(1313,9187523508080821854343),(1314,1121528813937500375),(1315,9335137996365948010660),(1316,8560320698774405283972),(1317,67077793480751),(1318,9445746397716005191837),(1319,3691397142),(1320,3691421718),(1321,1810519),(1322,1121522207806906423),(1323,6494042131851214160008),(1324,14966300727),(1325,138003609223383),(1326,1080949679992873047),(1327,32988570296337),(1328,1013428677844263047),(1329,9150598493086273863800),(1330,1013431976714764496),(1331,8302034751047790600349),(1332,7584202769),(1333,1153058410315055285),(1334,1108007568822436055),(1335,62129789599785),(1336,1121531562716496041),(1337,16711868585),(1338,72845344589573134576918664),(1339,77380144848956864486310063),(1340,53330475188253),(1341,55531847434269),(1342,1107986675685302438),(1343,1107986675685179539),(1344,70126147096801536703266948),(1345,76473782453557429774450736),(1346,9335137994716412084412),(1347,968378385771675814),(1348,136903694680233),(1349,22542404427784),(1350,563005483322351657),(1351,101167352135849),(1352,12012978229),(1353,123155839500384),(1354,8302025743848535490655),(1355,1139547611433148600),(1356,1085469776657326242),(1357,11073454133),(1358,105015642783906),(1359,1121528813736091831),(1360,131957436039345),(1361,127558718603428),(1362,8389492796),(1363,55529028624425),(1364,262470492037476332793527459884),(1365,887308094182588581),(1366,584377824689863841435209760933),(1367,71335183677961894706446504),(1368,15053020599040051101762),(1369,125907370434729),(1370,92362466721820),(1371,981889732597473426),(1372,123709958054086),(1373,981897982155915292),(1374,6510272534),(1375,860289794953240738),(1376,14832083004),(1377,68723637747741),(1378,1071984270032429231),(1379,1139547610023649464),(1380,140754200223925),(1381,62129789739056),(1382,1013408883009814544),(1383,68726859505751),(1384,67077793103919),(1385,131406002446470),(1386,9335119980315284979874),(1387,68726255525941),(1388,29140413874205),(1389,16039944209),(1390,9224227824150620070045),(1391,8389402677),(1392,851277648030400656),(1393,13691822245),(1394,77380587593332632860598448),(1395,9445818456959444779153),(1396,623996137076612135549507182747),(1397,101167352062099),(1398,6778749015),(1399,1153058409375260841),(1400,9187564043776070115425),(1401,1153060606586691772),(1402,14832672933),(1403,8707908163813708112069),(1404,1139547611097129129),(1405,9445872508950931742893),(1406,1116978477548707927),(1407,8560118013149324804231),(1408,12080873607),(1409,8191336257911895769230),(1410,1080989816932647081),(1411,131951059804241),(1412,110016824881920224040419396),(1413,68725987065936),(1414,9335178530961348853917),(1415,62126098341920),(1416,62127776063527),(1417,2515298598550835422096582739853378),(1418,68727664771117),(1419,10256777048639016419346),(1420,999917878961578119),(1421,1013428677843894404),(1422,122408240718970080985628734),(1423,1044943977550635177),(1424,60477300727830),(1425,8560320698773867520053),(1426,999896435800670350),(1427,12282405039),(1428,9335065932723052249140),(1429,9335174030110970544343),(1430,1116979028244332664),(1431,277331515939669825596911108140),(1432,1013431426018943123),(1433,136349979033720),(1434,7584186415),(1435,9076870068532111925414),(1436,1013428675763576967),(1437,8412679160296561352741),(1438,1134986279256858705),(1439,76171182117838041390612644),(1440,1008926177124515936),(1441,125354795573348),(1442,14905446626106859135008),(1443,999917878961954963),(1444,1153060608667254963),(1445,135252212621487),(1446,67077793480783),(1447,827474),(1448,8560320698773935521924),(1449,125356473090076),(1450,1044959372793684103),(1451,76473118411324069235687556),(1452,1080987616432488476),(1453,68723503702045),(1454,8744770122914773704864),(1455,8264952061680121471028),(1456,68727060865077),(1457,92917121949783),(1458,130857253134505),(1459,15101255878),(1460,117661570228361),(1461,53332488675408),(1462,127556637737071),(1463,454892702644117512),(1464,1108016365787955335),(1465,609126650177158998776142250116),(1466,1116992771535601717),(1467,9187487455640543821911),(1468,74962292971002187914215544),(1469,827479),(1472,1671365),(1474,71335183677961894102401192),(1477,8191336262859966857351),(1481,8191250685120124027015),(1482,8389353540),(1483,62126568210473),(1484,8389435483),(1485,14831886423),(1486,1643872141999194156),(1488,55528357437448),(1489,55531914207237),(1490,901179),(1493,17613609726801645310645872814238875652),(1494,62129655382057),(1495,68726725271643),(1496,68726724976693),(1500,2150158270771006118243477641109550),(1502,62126568210477),(1503,68727060545581),(1504,508967237274173517),(1505,53331683287072),(1507,32038674249289998237229062),(1508,508967236401618977),(1509,563017031214809165),(1510,222108462866476),(1511,8191282214715092369552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691904,get4 s2691904 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691904 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b45bc805d1659 0x2de617f8b04965b 0x2b405387630f8e 0x1e645b087890532) (w 0x1e7447186eb165a 0x1e745ba822b0006 0xcf23e3c0030456 0xbfc1484b2d87de)) (q (w 0x2df61f784ce96eb 0x24aa577c51315dd 0x1f1c098892b854a 0x4ec09e81b28263) (w 0x3a62da80e88367 0x271a3e3c34116d9 0x86414349c78232 0x2c160c28b65160a))) (q (q (w 0xc5828511004d 0x2c1651586ea804f 0x141c3ea81431545 0x8ac3c48b6d89aa) (w 0x1e24013874b0006 0x1d6a013c00316f6 0x1f2c208475b8232 0xbd413d4b7f8826)) (q (w 0x8aa13dc0070caa 0x1e2401387e916da 0x74a013c00316f6 0xf4a3f4c2410476) (w 0xb2418283b1090e 0x121e458850087a7 0x2c120fdc2ef03f5 0x1ef41484b0588f6)))) (q (q (q (w 0x4c43098b7696db 0x13545ab4b77804e 0x14340a1877712aa 0x184c05687d516f6) (w 0x2e0e51586e096af 0x2ddc3a0825116ae 0x4c401386130456 0x1e845bbc48d16af)) (q (w 0x1ea614d87a8970f 0x9c14d8417083a 0x23ac1a78aa0883b 0x6d40f2816d1416) (w 0x31c3518187036e 0x2b4544850d014e 0x218420e86db054a 0x9c308822b04d2))) (q (q (w 0x9ea0b6cb570262 0x2ddc0c987ef065e 0x2e1c05b80b9144e 0x282a0b6c22b02da) (w 0x10cc266427b919e 0x2e405b8734869f 0x5b44958026883b 0xcb4318868082db)) (q (w 0x24ae209859d065e 0x5e2289c5130b91 0x1174208424d849a 0x5260a487a69543) (w 0x1c643d3c5b50541 0x2dde506877696af 0x210a5c3c0491161 0x2e262b483c3078e))))) (q (q (q (q (w 0x86410d881b11d5 0x248a5c6c56b042a 0x2bb43984b8f87c2 0x2e365c48b8c9723) (w 0x1392569cad313a9 0x34c2a788a1131e 0xf1c1e187d304b6 0x15a626a85050ad2)) (q (w 0x15ac458821511d5 0x147c50445698ad2 0x1c5228fc569031e 0x7b40b4456985aa) (w 0x2e9e05c841a973f 0x18ea5d4c18f0ec5 0x1a142744bb38aba 0xa2427e468589ca))) (q (q (w 0x26262288988976b 0x74a517c49f145d 0x1a0c2b2856306f6 0x152c2d385df0bc2) (w 0x16f459b4bb78a92 0x2b7656e81d2966f 0x281a2c7c1e50b1d 0x2bde28784d515ee)) (q (w 0x167c2d08aaf1229 0x168628786110a86 0x163e5c2858f09cd 0x2abe5c281e509cd) (w 0x2eee2ef84750bf9 0x4ca3e3c16f0f8d 0x2f463088bc58a12 0x1af429588710bfd)))) (q (q (q (w 0x17ea35ec61107fa 0x21c63088bb714a6 0x2eec2d38af11321 0x1b8c3f688710bf2) (w 0x142443086110d7a 0x201c40587428d7b 0x162235ec6bd057a 0x1af447f458993de)) (q (w 0x10cc51d46bd97a2 0x1af43088b7b0eee 0x139c5798ae28d7b 0x184448a85a709ca) (w 0x265a3f6c50f0a86 0x1af635e854315ee 0x1ec2c383b7020d 0x11d416f88ad0ace))) (q (q (w 0x215c36b80f708fa 0x172406584330e32 0x265c2d087ed140a 0x2dec38d85430a1e) (w 0xff430886bd0dde 0x162c2ac86a48b43 0xcc19e838b08fa 0x13942738aaf05ca)) (q (w 0x150c28184d5170a 0x1dfc43086eb091a 0x17262d08b7b0f12 0x1e241fe89650fad) (w 0x262a35ec61516f6 0x11ec1fe8413064a 0x1ce42e48b7b0f12 0x140c50147ed8b42)))))) (q (q (q (q (q (w 0x250c192894690e3 0x279c2f082e703da 0x2dec3c4854314a6 0x1ce435e82bd0c2a) (w 0x16862d085c90fda 0x17262dc829d0b99 0x1a322e6c121099d 0xa7406646bd953a)) (q (w 0x250e2d5871e8fdb 0x22524b2c62d12f1 0x178456a489582e2 0x153c54e8adc9317) (w 0x11f42fb4a038bfa 0xbdc1e94a058a9a 0xf4e15f8a27091a 0x214a529cb8d1415))) (q (q (w 0x15645374ad582e2 0x94c31d4add9416 0x2bde2198a3e95e3 0x1d0a5dbc38f0aa9) (w 0x10cc2e64bd1945a 0x17ec4c585fe8b9b 0x2d3c38d498b85be 0x2f4e1fe8433147e)) (q (w 0x2eb25dbcbb70bed 0xf7c5eac5f70a56 0x1c7a5ebc7b308a2 0x1dba38fc5ab053a) (w 0x2e9c30780b70ab6 0x1d0c17a8abd0fde 0x1ecc2298bd70e3e 0xff45a787830f0e)))) (q (q (q (w 0x294a38fca27091a 0x14144fe81330196 0x1c7c20b876f947e 0x2e3443184f88e3f) (w 0x2ddc09980cb0e82 0x16d451f850509aa 0x2d3c38f8777082e 0x154c2ff40cb87fa)) (q (w 0x2dd2099c2df03a6 0xcf434245538316 0x2e9c05b892a8e3f 0x121412885d30f42) (w 0x28fc264874311d2 0x10cc09b812b144e 0x32c1fe8b4f08f6 0x1b8c09b8bd090c7))) (q (q (w 0x2e005871e9257 0x2d3c4318af71255 0x2dfa065c0cb07fa 0x13aa431c4930922) (w 0x2dec3c341ed83da 0x27f630385769257 0x1c6a5bac9790615 0x105c38c8b7b0ede)) (q (w 0x2dde5bd871a8edf 0x32e0658bd30edd 0x13242e984850f91 0x47428f476f91d2) (w 0x47428fca53053a 0x1df45058709082e 0x1df443086e91256 0x2b2a474c0cb0c26))))) (q (q (q (q (w 0x19ec310492b8466 0x156c33d8979109a 0x114c495851d0aba 0x8cc51387b308ba) (w 0x14ac4518a068c43 0x228e11983fd0aea 0x2a6e1928a9b09d1 0x2d3c31088a30eed)) (q (w 0x59445048a387fa 0x8441b8884304b6 0x27dc3e9881b01a6 0xef4025870101c2) (w 0xb2c18543bd8782 0x106430383bd0dc2 0x13e41a0804b1162 0x1354451855909ee))) (q (q (w 0x8cc20b85b50a0a 0x2d3c30986210eee 0x98446e43bd87fa 0x23a2310ca9d03a6) (w 0x147a1dec0cb077a 0x1b5c3778417144a 0x25e228fc7191416 0x147c38d48a3844a)) (q (w 0xef438c886116f6 0x23fa065c0cb0c26 0x2b7447f43bd89ae 0x2bdc398451f87be) (w 0x147c39b43bd877a 0x1cbc30983bc8a3f 0x32e065870f0a3e 0x133c1a784770f5d)))) (q (q (q (w 0xef609284330c26 0x9aa065c5a10195 0xff4431451f828a 0xc1425948638bce) (w 0x114c5d9860e91d3 0x12343d983d308ba 0xf4e15f82c9075a 0x62c35689490a01)) (q (w 0x280c295854d05fe 0x16f426a847b161a 0x154e2de85528d5b 0x2ccc0c789930521) (w 0x1c2c35685ab0ba6 0x8cc1e9877f057a 0x1e443b085a10f32 0x2d3c3c482cb0dd6))) (q (q (w 0x32c1fe87390e46 0x112c20549498b7a 0xb2c43140a5814a 0x134c20943d387a6) (w 0x9445d387a1016e 0xff41d689490e96 0x1ce42d0879907a6 0xf4e06587910ec2)) (q (w 0x262c5ea85ab0aa5 0x187c37584510e96 0x21841ef87b31016 0x2d3c3c4870b094e) (w 0x154a225c79907fa 0x134e35682df1522 0x16ac148818f1665 0x1c2c18582ed09a6))))))) (q (q (q (q (q (q (w 0x2d3c3c487990466 0x1dfc37585bd07fa 0x1ce439183d30896 0x422269c0cb0b42) (w 0x1cac2d9849f014a 0x2c142388477049e 0x29415d46ad882e 0x28aa15dc261108a)) (q (w 0x74c2a98845849e 0x105c2fe854f0576 0x28420542bb89aa 0x16cc05281090932) (w 0x218e09285bd09aa 0xb9c192854f03d9 0xaec43182610826 0x135438584170d5a))) (q (q (w 0x16f41fe8b4f0f12 0xc2c09282ed01c2 0x1dfc3cc823309a6 0x1ce439183d30896) (w 0x67a0f6c0cb0b42 0x11ac33d42bb80a2 0x7545e687b308b6 0x16ac2f0855303a6)) (q (w 0x1d843c8830b03da 0x8cc26983ad0e16 0x1c8c2d0879907a6 0xf4c405874b0196) (w 0x1d8a0f6c0cb0e72 0x86c24342e780b2 0x2bfa03cc07b00f2 0x1854572407b8532)))) (q (q (q (w 0xf4e2de89aa8437 0x272218cc3191051 0x16fc0d2444b8b76 0x121e2f38528834b) (w 0x14d218ac3150f95 0x146c29844d38a36 0x1e610980788a53 0x22a2298c2f9133d)) (q (w 0x261443b4317862e 0x168608f89668a6b 0xc5a16cc2d916b5 0xb7c5014317930a) (w 0x1f2e2da8a968d5b 0x1b6a414cb4f0eed 0x44449d48638906 0x22a652e877c90ef))) (q (q (w 0x97414680b10f1d 0x2dec46987768f1f 0xbb4145493b815e 0x123450585590c1e) (w 0x16e43c7825d0b72 0x1e3e13488111276 0x1d0424680af10c5 0x9a440887a70f1e)) (q (w 0x218e15187ca8f1f 0x24ee55880530c61 0x234c1968aed1212 0x183c05c80b70a3a) (w 0xeb417a848d157a 0xff405788a91052 0x20a63c78863144e 0x234e2468a1d0c1d))))) (q (q (q (q (w 0x252631c85db0f91 0x50c5d683570341 0xc9427284e90a56 0x39420a49678466) (w 0x1b844b3830b061e 0x2bc454823311a6 0xbd4414850509aa 0x1e9a072c78f10c6)) (q (w 0x2dda072c0e50546 0x1d6c35f812314a6 0x1c6415187cb0e42 0xbd413c80e5082e) (w 0xa8c5ab478f8f1e 0x32c072878f094e 0x16ac14840cb82da 0x126453140e58b3e))) (q (q (w 0x32c01381ec8f1f 0x7b40578afc83db 0x1e9e065877f0196 0xa3447080a91751) (w 0x1c2c59385bd0dce 0x96a414c29504ba 0x1d2a431ca9d124e 0x20a606581ed1052)) (q (w 0x2bcc2c385650dcd 0x13940b3833d07de 0x185428184d510e2 0x9c39145878a86) (w 0x2dec2c38788804f 0x1e643d381ed0e16 0x2dc4a441ed8196 0xff420987a10172)))) (q (q (q (w 0x20a40f683ad0f22 0xff420e45878196 0xa0c0ba8734883b 0x161c248841d0c0a) (w 0x20a417a879107fa 0x9c06581ed075a 0x72c3f240278196 0x7b659288428197)) (q (w 0xec220ec6111475 0x22222c3c22d044a 0x1f1c3074605860a 0x1cd62468839114e) (w 0x9a3d3c38b0679 0x2ab443840278006 0x37422747c789aa 0x1b9c4ae81d281bb))) (q (q (w 0x222615f826c9053 0x2a1201cc03902f5 0x5ee28185430f8e 0x1af416f854b0bf9) (w 0x4fc09e828c9153 0xc34451830e924f 0xbdc56848a3979a 0x16f449386bc9293)) (q (w 0x249e03a810c8d7b 0xedc047495d893e 0x74a4b3c075021a 0xed42804993841a) (w 0x8b45e6499f93b6 0xc8c18f87529357 0xb0416786668ea7 0xc344d583109393)))))) (q (q (q (q (q (w 0x95612a809a9357 0x228c4d581bb12f1 0xaf41848a828377 0x26ae129826c9147) (w 0xc42501c50b0e6d 0x75e164827103ae 0x202a512c3df1759 0x1e9439a4a538592)) (q (w 0x100c20d4735891a 0x16544a444038922 0x1afa20dc26d0ad2 0x2baa2b4c233046e) (w 0x1bc0444a5d8532 0x27de16589f68113 0x2a224d2c3b11349 0x14ac4784a63854a))) (q (q (w 0x150c28187c691e3 0x414224810c8f8f 0x1b6a224c07312ce 0x177c4e749678596) (w 0x2a6453b81d29507 0x150c2d385e11296 0x2a0c2aa4a778a22 0x2a0e1dc84f68aab)) (q (w 0x1f5c4cb85a704e5 0x143c2a189e70766 0xece04586be84e7 0x6da414cafb1051) (w 0xda419e4a91848e 0x8fc01146858d0a 0x27245a24a978382 0x119623284b69533)))) (q (q (q (w 0x87c1874aad87ae 0x2a6654c82f315bb 0x2b72545c0551515 0x8fc0e94add85ee) (w 0x2bae2d485f895cb 0x7ea576c55305bd 0x7ee188830d045a 0x24221edc3db08c9)) (q (w 0x2a5a198c0530662 0xf3425a446580e6 0xb3c1148310952f 0x1824103856095e7) (w 0x2bee2c987a50ac3 0x14ac0a184d509d5 0x248c2bc81a1064a 0x1122491c23500aa))) (q (q (w 0x2c3c4e4423f847e 0x17fa0fdc67b03f6 0x14743834afd8c3e 0xf6c0fd47078a36) (w 0xe3c1c584e483f7 0x2226129888887b7 0x22ee27b88bb09f1 0x2bfe17882c10619)) (q (w 0x236a582c2f70615 0x189433548db857a 0xbc431d42398472 0x8cc4ac89088cd7) (w 0x46435d495987be 0xbd438846bb822e 0x1e341ef8706961f 0x2c9621886f08e0f))))) (q (q (q (q (w 0x1cca593c45f0bdd 0x148428d8295116e 0x1ccc29c828e968b 0x2d142df851d0e7a) (w 0x11f400745398f2a 0x69c372883b1152 0x1c140c5834b0e0e 0x1a542d5828f0e66)) (q (w 0xa2c13182870096 0x10ac21787790b7e 0x16c429c8485084a 0x220c4c285bf0516) (w 0x43239ec51d0a42 0x4942d88a2f16da 0x10bc4f5861515ce 0x2b434a48838b7e))) (q (q (w 0x46421048a9808e 0x16c406484248843 0x43406988a9150e 0x69c372811d0212) (w 0x121417688830ef2 0x1ccc4c2860b0852 0x14e439e82950fce 0x1d142df851d0a42)) (q (w 0x1cf6242860e8a73 0x10423f3c5631279 0x14e43b6481f903e 0xb4c233880e9107) (w 0x24f617a8b969153 0x22a439786170e6e 0x1cec387881105a6 0x22a615182a50db2)))) (q (q (q (w 0x22da517c1711755 0x185c3cd4ae78a56 0x1bf41364b458f02 0x2d6e454825116af) (w 0x2d6c3a682d90db5 0x20225adc8a9053a 0x12c0c84b6d88ce 0x28625bbc4f909ee)) (q (w 0x16043984a1988e2 0x8641804b7f90ea 0x2ea6013872c971b 0x26b25d5c5bf084d) (w 0x16b42804bb3804e 0x286624b8a1897a3 0x183a4a7c59f129d 0x147a5e9c48f0ab6))) (q (q (w 0x115c212451f85ae 0x115e2cf85a90ba6 0x109a51dc6171475 0x239c48e85a913a6) (w 0x6c23d812b097e 0x10b42db82bd0596 0x19f43c9869b0c26 0x201c34e8699054a)) (q (w 0x12fe34c82a50cfa 0x248a4e9c0270e7d 0x1aa42a0492387c6 0x185c3ed45418762) (w 0x141427447db8866 0x16e430e85ca97ab 0x86459b45cb853a 0x1a360e0818b0d1a)))))))) (q (q (q (q (q (q (q (w 0x2b3e3418559159d 0x13b229bc5370c75 0x9b40a1859515ce 0x1d4a276c2cd04e2) (w 0x6140da807b00c2 0x2d3a03dca5d0532 0x50427e47538b2e 0x143c5194a5d827a)) (q (w 0x1f742c88a129467 0xa44176832309f2 0x2b9e09f813d0b7a 0x246a5ebc47306f5) (w 0xbaa48dc141027a 0x73c09d813f0386 0x1c0c2828b3e85d7 0x4ec0e185e70f26))) (q (q (w 0x1f720e1c7090282 0x201259fc5d505ea 0x3400b86a3053a 0x2cfc27c48058026) (w 0x20142db8141027a 0x14340e1867c967f 0x4c00680170a12 0x1bcc15182ea97b3)) (q (w 0x2cfe2f38b3f17b2 0x6c380889b0e11 0xa8c0578ac713e6 0x16dc009800d002e) (w 0x14bc58e4bd98862 0xcb442084e30b22 0x225440b89790a5f 0x1a64286867d0296)))) (q (q (q (w 0x173c3808709121a 0x1c1437d8ac713e6 0x94417a84310b6e 0x340098bd90d6a) (w 0x1c02420c805002e 0x205c25f89790a5e 0x1bec26b814b112a 0x1ad412882f50e0a)) (q (w 0x19f4384880517b2 0x5c009800d054a 0x4f413d88ea897f 0x184c51f427b8392) (w 0x12fc381827b0e02 0x1c34420841d0862 0xbaa13dc431167e 0x9ec37f82a3004e))) (q (q (w 0x13e42b188b085d7 0x4f42da850909fa 0x4c385827b0282 0x4f400980e8897f) (w 0xa2447540e98282 0x9c38642898a0a 0x12fc074867d0386 0x9ec37f82eb0d6a)) (q (w 0x4c00680170e16 0x70e2a1887081d3 0x52c57387d50d45 0x9ee009800d002e) (w 0x204c509819713d1 0xbd43ee85950b22 0x16ec27e834109f2 0x24e2175c141027a))))) (q (q (q (q (w 0x1bcc17586a3052a 0x70c34c867d04f6 0x13e427e81c9119e 0x504013869f0b76) (w 0x3400b813b027a 0xa6449c427b8026 0x12fe02789e885d7 0x12a422a452f8fe2)) (q (w 0x21bc0e883590d16 0xa7c35a8a2b065a 0x16542c885930a5e 0xbd430787dd087e) (w 0x1a6413d82eb0d46 0x72409d88cf0386 0x13f41a087050df6 0x1a7c2dd84f90ab2))) (q (q (w 0x5c006870d004e 0x74609e81410026 0xa4413dc2f50d45 0x4fc00b843f85da) (w 0x16ec297c013001a 0x11e45eb470b827a 0x1564385893e8fbb 0x4f40a085bb09f2)) (q (w 0xc37f41d183a2 0x203a0e8c1d10e17 0xe141c047f18eba 0x4f409f843e8703) (w 0x4c006870b0b76 0x13ac3814805802e 0x131c1e587a7111e 0x15e447883589083)))) (q (q (q (w 0x19f4384823307be 0x3400b85070a06 0x1c260a0813b0026 0xc3c56e81d91361) (w 0x21bc25784a9061a 0x142c353867d1612 0xf3427f869d0cf6 0x1a64196835907be)) (q (w 0x3400b894d0e12 0x1c2638286fb0026 0xdec23b8b5d1081 0x10bc24e812514da) (w 0x3438687090e02 0xd042dd81410276 0x1e9c32c48418696 0x3428184eb0c32))) (q (q (w 0x125232cc1410276 0x1a645cc849589ea 0xdec43d8b5d0cb2 0x27ac0928a6d07f6) (w 0x4c00b8701085e 0xd2c2dd87050df6 0x12142f38417001a 0xb3405786f289eb)) (q (w 0x117c4df880f0daa 0x24fc3cf83af09ea 0x246c2e088410baa 0x13d640281d10e16) (w 0x5c21fc43f127d 0x4f4009800d027e 0x2c8232cc4ef0ab2 0xdf433246d585ea)))))) (q (q (q (q (q (w 0xf1c1a4837b0ce6 0xc043d58b03007e 0x1bec0e781c90d46 0x4c00680170e0a) (w 0x19cc5508664807f 0x72638286fb0692 0x8cc381891f0d39 0xec020819f1172)) (q (w 0xa5433e86b50392 0x101401f893905d6 0x164c24787090856 0x4f4305860f129a) (w 0x19645b38701082e 0x15640e884f109de 0x4c006801709ea 0x10609e852e807f))) (q (q (w 0x1043078485007d 0x13d40e884ef0ab2 0x9c21f870c807f 0x1564277803f0dfe) (w 0x4f409f81d109ea 0x3a4009800d002e 0xfe2a684ea8027 0x41a020c4010821)) (q (w 0x3a621182170782 0x234206fc0df020d 0x1e8a09fc1410276 0xa220a0c3270a66) (w 0xe3426441c98b6a 0xbd44348a34839f 0x1fcc26e41d18baa 0x2d9a10bc59708a2)))) (q (q (q (w 0xbae0098289863e 0x19ec1168b750d69 0x114422e89630fbe 0x1834258855d0ba6) (w 0x1a6c4a68bd30c1e 0x10c430f83df0f3e 0x1a542158427090a 0x2d04190831f0626)) (q (w 0x4c1bb836b06e2 0x45c55d85bb0ada 0xdc41bb82eb1682 0x9ea180c01306d6) (w 0x2bb42ff427b8b7e 0x14ac34d837b9692 0x12c42bc845108be 0x2aec218861f07be))) (q (q (w 0x121424e8b41022e 0xbd4351842b084e 0xdc418f83770ada 0xc1c009832106d6) (w 0x50213dc30104f6 0x27c45a0414188d2 0xdc41b5827b085e 0x109a13dc01306ee)) (q (w 0x9ec0098321063e 0x10aa13dc5bb090a 0x16ec180c321063e 0x15aa13dc01304f6) (w 0x10fe27e84f7042a 0x9ec4d682690455 0x4c1bb836b06e2 0x179415a828a8457))))) (q (q (q (q (w 0xdac1bb827b1766 0x9742d9829706e2 0xc8c00983210b72 0x14145bd869889df) (w 0xc7c19185b513aa 0x9ec4d6822b09de 0x4c1bb836b06e2 0x13be0b6867c8457)) (q (w 0x13ba278c4330b91 0x26b4013869b0f26 0xddc1b5837104f6 0x8ae11586b50026) (w 0x8ac4c885050d2d 0x9c18e83230ada 0xdac1b8827b135a 0x2482115c01306ee))) (q (q (w 0x61428b44ef83ca 0x26b227ac50109ee 0xdac1b8827b0006 0x8ac3b1801306ee) (w 0x53c2ad88fc8457 0x2f343fb86668a5f 0x156c1e78a6e8bcb 0x2a4058869e8cb3)) (q (w 0x17c02c869e8df7 0x1c263ff8a2a8e0b 0x922385c34b0fcd 0x7042b547a38466) (w 0xefc1e184228f57 0xd644cc84b08fbf 0x1fce26a87508fcf 0x297a402c06f13b1)))) (q (q (q (w 0x143c2e8484185a6 0xc944c445d18c2e 0x29b2434c4130822 0x13545ea487b892e) (w 0x112410583029173 0xc7a224c06f1036 0xc2a04fc02f013e 0xdfc25b48d18dfa)) (q (w 0x2704333437f88be 0xe3440c48f195ba 0x1eba221c443076e 0x1ebe26484cf07de) (w 0x1cec3f8c4730fe1 0xfbc1f48b291032 0x10cc09287af08a2 0x248642588109237))) (q (q (w 0x1cb449085d11721 0xd3c480873b090a 0x1ebc228891b077a 0x1cc21a7c1250866) (w 0x21bc39843bd919a 0xef62ea83bc8f5f 0x206248dc52d10a1 0x2ea2490c3f107d6)) (q (w 0x108a49cc73b13c2 0x262624d84c5076a 0x191632f86450235 0x275a32fc5b113d5) (w 0x1bcc056899994b2 0x243445488110e76 0x276657b86130866 0x141426a86170f7d))))))) (q (q (q (q (q (q (w 0x7224f0caf70c26 0x22c45c2804b0382 0xda426a8505072a 0x12c2a88a068097) (w 0x185c4f08369087e 0x10cc53185b515ee 0x2b44ec84d50a0a 0x2bdc309890d1152)) (q (w 0x2b4454404b8866 0x10cc46385cf0c26 0x185c1a741c98b6a 0x22c44ea434f8e6e) (w 0xe3c06084ce8aa3 0x16a44f545cf8bee 0x20642e781c90b86 0x24e45d489891432))) (q (q (w 0x72639d84330c26 0x170e24d834b0845 0x2ea22e7c3b516cd 0x1cec0e48b290b86) (w 0xb4c4b641c98866 0x1b6402581c90e62 0x1c3a0e4c34f015a 0x17436088751222)) (q (w 0x33405386b500b2 0x204402584330256 0x1d7448245c38392 0x12c39885d50b86) (w 0xb4430d45c394b2 0x25b42fbc55b0586 0xd3a454c23313ca 0x12745d4434f8b86)))) (q (q (q (w 0x275a1a7c34f0e76 0x23fc39645c38de6 0x12c0e4834f0b86 0x105c5d4404b8866) (w 0x233c59b41c98e76 0xc94243434f8d1a 0x724539872c8b87 0x21d41ef87e69163)) (q (w 0x72439685591416 0x724396843114de 0x22c4387873707be 0x22c4495870e918f) (w 0x2424028834891ff 0x199433983df111e 0x1ca4229845d10ea 0x156c50587310e66))) (q (q (w 0x72446388ff0ab2 0x22c6458870f0e6e 0x1cb445884310839 0x2d3a0e4c73b0392) (w 0x2df440c48b19612 0x231e50c89031652 0x23fe1f483ef1031 0x724482c04b0e5d)) (q (w 0x244656084ca8393 0x584273882f09d1 0xf7c58581c882c3 0xae605282b8905f) (w 0x15ca49cc257145d 0xfcc40c498987be 0x2960528ae893b3 0x1462385c5bb0e15))))) (q (q (q (q (w 0x16fc21549e18a8a 0x2966001872c93e7 0x2afc2804a5f885e 0x1bcc20788750a9e) (w 0x16a41fd85ad0bf2 0x43421580f70566 0x4442218451020e 0x16ec1dd83b50772)) (q (w 0x1b0436c83ed0c3e 0x129c2e08119022e 0x11441e584b71752 0x3dc5b3872e81ef) (w 0x73207bcba9076a 0x11d436c84510796 0x2ca4397838d1032 0x21bc2e140f781ee))) (q (q (w 0x1cb42dd89ea839b 0xe3440c84450006 0x136c49187308567 0x1540d0890f0af2) (w 0x8d639b870f046a 0x1764113822f0a6d 0x23342bc85910bae 0x16ec52c42278a5a)) (q (w 0x1cc426a850709ee 0xf2c3998729044e 0x1b041da83b90742 0xfac360823507d6) (w 0x1cdc22883cb0566 0x11fa113c0f70e76 0x89c1fb822f86e6 0x23fa113c0f7071a)))) (q (q (q (w 0x3dc39d84510fe2 0x2b41bb4227844e 0x1bcc2158351014e 0x11fc22184450b76) (w 0x89c07b8481071a 0xc9c20a40f794b2 0x3dc4828738844f 0x16dc2188a6c846b)) (q (w 0x11441e58b6a8567 0xe341174445846a 0x8bc1598818845f 0x7242f38235094e) (w 0x3dc39c838d0886 0x2e7207bc4450e5a 0x8be4bd853f0abe 0x8bc5e9855d0a51))) (q (q (w 0x8be26e84e103c2 0x2ea452f8125118d 0x8d639d81c90e72 0x1c2a1c6c0751031) (w 0xbdc1d844438a06 0xeac30786090bba 0x123c1e686a906b2 0x1ccc394897b0a7e)) (q (w 0x1052222c5e70ada 0x13740f0844508ba 0x1832222c9571426 0xeac1ac447f8ac2) (w 0x136e24783cd0c12 0x1cc443a87530889 0x14de02c8088888b 0x111439780e70469)))))) (q (q (q (q (q (w 0xd22073c56d0bce 0x8d61ac83610076 0x12c229fc11f10c5 0x1b22b0c48f079a) (w 0x141c5aa41f383e6 0x3dc264457989aa 0xd4451840f7899a 0x1c2e2df8a7e8b87)) (q (w 0x125e24b849b1031 0x1b23a9c1d9061d 0x1fc6045808f0252 0x252a431c2190ad5) (w 0xcf2466c4d50a0e 0x1602016c02d072e 0x1c922c0c32d0a5a 0x79c4c94905854a))) (q (q (w 0x27141cf41e7855a 0x18c1528a90855b 0x2b1410c8290921f 0x2a8a4a5c5bd0316) (w 0x16cc15a892d04ea 0x97426a85bd0142 0x74c0b18aa28143 0x28400b84d50316)) (q (w 0x139c2a38862925b 0xa4414681d304ea 0x28400b825d1296 0x24b427c8751077e) (w 0x2a8a00bc5bd09aa 0xdfc31d40a182ce 0x286050831e84eb 0x13e427b813d031e)))) (q (q (q (w 0x4f600b84d50b7a 0x63c3a8829511e9 0xdfe12e84d50b7a 0x15ec15b80030ec5) (w 0x1a7c18e843f09ca 0x16f41bf831f06e2 0x2c409e801709aa 0x8ac34e413d8026)) (q (w 0x16f41a886cc856f 0x1a76018831c86ff 0x1824180c4850601 0x59c19085b30ba6) (w 0x29742ac869d09d2 0x5c12e85bd09ee 0x1a7626a813d06fe 0x13541bf80170141))) (q (q (w 0x292200bc13d0d3a 0x5c006813b027e 0x101442a400d89aa 0x3c19c803e802f) (w 0x11b42f5403f82ce 0x2492050c7250dae 0xada09ec25d052a 0x34281813d0162)) (q (w 0x9c38b400d8152 0x4fe0b18950827b 0x1ce234eca5f0e71 0x9c3b946cd94b2) (w 0xe5c1c882ac8ea3 0x18ca156c39b073a 0x10dc4114397865a 0x182c0ff8571075e))))) (q (q (q (q (w 0x179c4b5830b0c1a 0x203c2ea88b70712 0x98435c41ff859a 0x7f41c1863a8737) (w 0x25cc188830d0be2 0xdb4252439d92fe 0x2bd40e1457186d2 0x18ea2f8c5430a32)) (q (w 0x204a319caff155a 0x185c51f46b98b2a 0x26341c4882090ab 0x10dc2ea880f0bda) (w 0x1e7c1d785d50bde 0xd2c5b34821927e 0x24b62638b2911eb 0x53c4a5c3d90929))) (q (q (w 0x1ccc3078acb0aee 0x25462ed84170e52 0x24b4400c87b1001 0x1bcc24e869d13ae) (w 0x1bd42fd492d8b82 0x24b4397861f07be 0x248c08882bd0d82 0x2d94387830f0616)) (q (w 0x17044a885590c02 0x1cc42e985bf0ada 0x74a300c5d50e76 0x75403985fd055e) (w 0x254c08681091652 0xf3c24e812712ba 0x1b04397852b07b2 0x29a456585750aee)))) (q (q (q (w 0x1bcc30082ed0c06 0x1cec2ed85d30e52 0x15042b941278baa 0x103a157c363079e) (w 0x18ec19383d91782 0x8943878095055e 0x176c0938233045a 0x1ccc2c985dd0baa)) (q (w 0x17b204ac7310e52 0x49e168830b03b6 0xe04428838307c9 0xabe10388fc845b) (w 0xd8e09284330fd9 0xf6617a82d30615 0xaca04fc13b013d 0x145448742b38942))) (q (q (w 0x17b6025869c87cb 0x29da099c47d0265 0x146c2a046018026 0x180e28e89a48a83) (w 0x7ea27ac5bd09e9 0x25bc1ce41fb822e 0x1a765688666873b 0x162c27c820b16ed)) (q (w 0x1bd600782b68b17 0x21fa3f6c0d701a6 0x57c5a847d18fa2 0x20da43fc4d51452) (w 0x20de16b8aa503c2 0xc7c1908bab0d45 0x175c21b85ee921f 0xfbc1f489908baf))))))))) (q (q (q (q (q (q (q (q (w 0x2576013876a92a3 0x29324b5c3d71785 0xd045b3497f88e6 0x57c3d3858a931b) (w 0x21c426a85bb02ce 0x28e24c9c5030a32 0xce428c49a58226 0x12740e78900938b)) (q (w 0x22a6454891a839f 0x28a61f5849b098d 0x23f21bac3a906e9 0x74a1d3c3a7074a) (w 0x22062d782611102 0x72251cc0030f39 0x4ac5ab4a4994d6 0x4c43924a5d84a2))) (q (q (w 0x10b45444a5f8eea 0x2416482872514be 0x106252fcb6f0f15 0x122c1be82f5062e) (w 0x2dc3188499093e 0x1acc3b28485174e 0x106624287a107fa 0xf8c486894506c1)) (q (w 0x2e6c3c546b380aa 0x1e6c5a285d10992 0x241425381250d66 0x1a6a359c4330832) (w 0xe3c53247a18152 0xc942288a070d2e 0x215428284130f66 0x10643c583fd09aa)))) (q (q (q (w 0x106621983fd169e 0x122a34bc05514bd 0xacc0e78901076a 0x73e092843316ce) (w 0x1ece14e84190e99 0x1dd420c84f10e99 0x139434b41cf839e 0xfc41c585c70da6)) (q (w 0x122c2d6889f16ba 0x10cc38682b30f8a 0x24142538b450466 0x173c0e784c3097a) (w 0x19404188c889e3 0x16bc28040658d36 0x276c0328043051a 0x1d345b485b91262))) (q (q (w 0x1ecc20c80cd1216 0x241430b84330326 0x1dd40e784c3097a 0x24942d7899e80cb) (w 0x23241b889310086 0x16d4066890b0e9a 0x1941dd87b30832 0x10cc38684f10eea)) (q (w 0x73c26184bd0c2e 0x1d342da8a7c80cb 0x10c3ba86d30d66 0x2a434d8b1900b2) (w 0xa8c21980cd1216 0x12f426180650392 0x10643ba4065839e 0x1a6c05388d08107))))) (q (q (q (q (w 0xbd448282330777 0x12f625381cf168a 0x1a6c52185ad0b85 0x2d6c2e380a7015a) (w 0x73c52e8433019a 0x299c1a587ec8987 0x242c02f8b5b01d2 0x2d9c24e8045097a)) (q (w 0x19430b84330986 0x19604181cf14ba 0x49448588fb0d35 0xbb4145828704c6) (w 0xff450480e28107 0x33402289f50eea 0x8cc48583bb053a 0xa740418125053a))) (q (q (w 0x10cc032874d0b72 0x241425381cf168a 0x1a6c02187b880cb 0x97414680a90162) (w 0x72415184330b72 0x2d9c3ba408380ca 0x2a434d80450832 0x1d3409280cd1216)) (q (w 0x1940e482a30106 0x124c31c40658866 0x11cc22740838922 0x19451c41cf81ae) (w 0x106605887a08777 0x28e41dd8a550f01 0x1e410c881a8923 0x243df4079919e)))) (q (q (q (w 0x135421f89d506d2 0x12f651788128927 0x1eec1a18ab110dd 0x2e41fe814d0c62) (w 0x148a0a6cabd016e 0x156429844c39562 0x5c427d83b109e3 0x14c0ce8ba102de)) (q (w 0xd041a184c30c62 0x53455e80b70172 0x1e54248878b0f76 0x1c941dd87810eca) (w 0x6820ceca390a12 0x1e2c0a684b11276 0x2dc1ef88d3075a 0x123455e82f50172))) (q (q (w 0x1e043b287950466 0x1e6c51c87250776 0x2bc311414d833a 0x124643086ec833b) (w 0x7241dd8781015e 0x245c4c744c39472 0x2abc27380a70122 0xb419e83950716)) (q (w 0x2b42dc84d51466 0xeec19a8780872b 0x9a40948394866b 0x1d3426180e3066a) (w 0x12341fe8a39029a 0x1e0424883bb0f02 0x38e51c85090776 0xd5219ac84d12a5)))))) (q (q (q (q (q (w 0x28e21aaca390a0a 0xeec0a6874d0b96 0x4c6098835501c6 0x53602f80590d35) (w 0x10aa1aacacb0f35 0xe5620285bb0942 0x2dca1ddc1231679 0x124612e80b10152)) (q (w 0x118408883bb096d 0x1e021ddc0af0dda 0xa7c06183bb1672 0x130e05880a90d36) (w 0x16e61ff84010c71 0x11840ce84150ac2 0x130c066842f0f02 0x1bb446c869b006a))) (q (q (w 0xa7c05780b10152 0x67609887750f2a 0x130e20a85b90821 0x16e601a87950ac2) (w 0x2c622e5c3ab06bd 0x1e0421780cd093a 0x16e609887750b72 0x10bc37684610f01)) (q (w 0x4c43ba80cd015e 0x247c49b83548b9f 0x97440143558756 0x25141aa89a68c47) (w 0x117459e8b8f06be 0x1dd43b2879508a6 0x1e021aac6d30262 0x114021835516ce)))) (q (q (q (w 0x16e42e7804f029a 0xd4008819d0e4a 0x2c6a1aac1310eea 0x1c341bc8781085e) (w 0x5bc1a883028b73 0xbd40988775114e 0xe44057806c8b9f 0x210c04780870382)) (q (w 0x173c242806f03da 0x16e4369814d052a 0x674392800905ea 0x1f0400881310eea) (w 0x2bcc319406d86aa 0x120c08b848f15ba 0x1b4c59e8114829b 0x1b60368418822b))) (q (q (w 0x1e7403287810776 0x1bb42308114833b 0x49408e81230f02 0xe2418c406d80da) (w 0x4561968415169e 0xd9c554863d162d 0xd562cd83ff0802 0x219211bc2371081)) (q (w 0xeac08a43918baa 0x2eb45378051111e 0x1ccc1ef89590662 0x14c02881148663) (w 0x1cec5b38ba88777 0xf3c1dd8b7e8833 0x10641a0835913d2 0x1cbc26b8733065a))))) (q (q (q (q (w 0x1bcc44f43318662 0x246c1f3861a8777 0x17541c8843b169a 0xcc429687290e66) (w 0x91457243318466 0xef430e85128723 0x72422f85e70ada 0x29c220cc04b0e5e)) (q (w 0x16dc20c87370a2a 0x1cbc22f81c88833 0x212c0e445138096 0x142430e45b9890a) (w 0x12c2f38b250b92 0x16e62dc87270392 0x1cc22e4c3310e6d 0x106438783310a0a))) (q (q (w 0xfec43745cf8e6e 0x173c2878731084a 0x143e2dc85130b6e 0x1eba2e7c4ad11e1) (w 0x144c20746318a26 0x16e42db842507f6 0x13a40178a808a27 0x16b43188513064a)) (q (w 0x10642db842507f6 0x2db220cc50f0b72 0x245c4ea450f85a6 0x12c5af451396d2) (w 0x204420c872d0392 0x1cb400281c88b5b 0x1cc4025872f0832 0x14d220cc5ad121a)))) (q (q (q (w 0x20441a186bd03aa 0x22d43dd882f0e4e 0x1cbc0e485d5091a 0x1064218872d0096) (w 0x72603488c28097 0xd0e02580030e71 0x21c220ccba50c75 0x151435a8b8502ca)) (q (w 0xe544f98819080e 0x1354281837f0886 0x16b624d8ab8872b 0x39e39880e70b91) (w 0x248c360812f1259 0x12c39c8ba90e6e 0x23d459480e702f6 0x5ee0c985bd1752))) (q (q (w 0x16de2a289c513ad 0x23d440c86f3093a 0x16e62de842f10f6 0x186436c812b01ed) (w 0x10bc2dc8a1f093a 0x1cbc0bd873b0096 0xd0e1a1872c81ef 0xe9c34340f781ee)) (q (w 0x27a41ac8b9900aa 0x20641a0837d10ea 0x23d424e887b0846 0x1cc419885ed0d9a) (w 0x1cbc0bd873b01ee 0x12c2de87290e66 0x1f9c2e7853481ef 0x1ca4399887509b6))))))) (q (q (q (q (q (q (w 0x1cc44c087310662 0x5ee07b85d508be 0x1a843cf82f70c49 0xdf42db853d090a) (w 0x1bcc39b84431032 0x1e7a2dcc4d70e66 0x2f3434e45cf91d2 0x16e429985cf1382)) (q (w 0x1ccc366886b02f6 0x25cc59385bd0e52 0x12c22f8851162a 0x255a0bdc0f70baa) (w 0xf5c41183ff039a 0x1834258820707be 0x158439487330c12 0x28142db861e839b))) (q (q (w 0x16a407388190db2 0x12244d7834b029a 0x21ac0e68485132a 0x16f439487330de6) (w 0x1cec5d480f7094e 0x1ab2073c04b02f6 0x7362d485b10aa6 0x28142fe87c70c3d)) (q (w 0x27407e45b78a9a 0x154c27982df09ca 0xab42db85ab01ca 0x109c51b88190a9a) (w 0x1bcc26a81cd0b86 0x21ac07b84a70326 0x4742de804b1752 0x1cc422285c8813b)))) (q (q (q (w 0xbfc22b86ac839b 0x2ea4379809d05da 0x25439b409d8e76 0x2ea422885f101ce) (w 0x73426b804b0e72 0x39e0bd873b01ee 0x5360a6811705b5 0x734073809d0db2)) (q (w 0x1ca4399817b0e76 0x181c187409d81ee 0x8cc1ef8a6f13e2 0x754411841881cf) (w 0x70c1928aab13ba 0x256c0738737090e 0x1ca43998add12d6 0x1ad2073c4d70326))) (q (q (w 0x140c019837f014e 0x2ea439b84870386 0x5620bdc4d509ae 0x1404339816f0c9a) (w 0x14c02883410692 0x5661ef890906b2 0x2ac422080990b39 0x199418d80071382)) (q (w 0xc6432a865b0cba 0x6840cd80510072 0xc9c19784eb0286 0x15742958159064a) (w 0x29bc5d6855b0ab2 0x5ec04a823307be 0x135c26a814d0db2 0x1ccc5d48027039a))))) (q (q (q (q (w 0x3dc2de82790e52 0x134a01cc04b0e72 0x2561ef8a6f0aba 0x268c1ca83410459) (w 0x121424480950e6e 0x1ccc21a85610b9e 0x2c9c25381930e52 0x117c4288b1512e6)) (q (w 0x3dc26b85d50096 0x25601c873b013a 0x117c04a886d0e61 0xe607b80390e76) (w 0x2d9459b83bd1405 0x117c176860b0ab2 0x9e43f085d5050e 0x25601c870f030a))) (q (q (w 0x142c222868d1101 0x9e43f08a8f0de6 0x218a04cc0390e1e 0xd0427a842b0786) (w 0x2de41ef8731111e 0x168c2d780990e6e 0x1cec5d48a8f050e 0x1f8402585bd012a)) (q (w 0xe4387818504f2 0x9e43f083ba812b 0xd0c04a872f0072 0x2561ce84b68073) (w 0x17aa04cc46705a6 0x27623184b10706 0x89c4d1835510dd 0xbd44cd894d0e52)))) (q (q (q (w 0x17bc2f581e30e66 0xe439385d508be 0x3de1a184170ada 0x15642dd850311f1) (w 0x164c4098a3d02de 0x104401c87270b36 0x39c39d414d888a 0x174c3e385fc81cf)) (q (w 0x114407384ab0f92 0x1c9c222814d0a86 0x1c3c39d83430072 0x18ea073c72f01ee) (w 0xc9c255895312e6 0x15740f1815912c6 0x2eb42dd84d50ab2 0x253418783df1596))) (q (q (w 0x8cc17a8a3517a6 0x1b3439387290e66 0x1cdc19887310006 0xe4387872f01ce) (w 0x682073c04b0e72 0x1cea00fc01f0042 0x277c27240f7916a 0x15642dd84d509ee)) (q (w 0x182c2c98aa0829b 0x1ca426b814d1626 0x56639b83df129a 0x9f413f803d0985) (w 0x158439984110b36 0xbd401c87270e5e 0x43a0bdc0390e4e 0x16ec26a88cd0196)))))) (q (q (q (q (q (w 0x43e1f689d88197 0x1cec23080cb0db1 0x5ec228872f08be 0x1cec22286f301ce) (w 0x32e397817b08be 0x117c39d85430889 0x32c2888444839b 0x5ec22f873b039a)) (q (w 0x269a065c72f01ce 0xec17a81cd97a6 0x1cc443a888f1212 0x117420b87290e66) (w 0xe4393817b08a6 0x1cbc065873707be 0x2b2a156c0e70a0e 0x14ac2a0814d03b6))) (q (q (w 0xbe426b873707be 0xbe601c872705f6 0x13dc2a6834b1031 0xbe42b98559029a) (w 0x1cec39b83df1076 0x25520a6c4d50b76 0x20641928017013e 0x13dc1a0834b06b2)) (q (w 0x564589854d0ab2 0x15e426a814d17a6 0x117439484d70b76 0x118436c873b08a6) (w 0xf7c073817b08be 0xab439780cb0e6e 0x1ca439981cc813f 0x242401d82f50e6e)))) (q (q (q (w 0x27c3988875111e 0x114c065873707be 0x1c9c20b817b08ba 0x3da04fc72f0072) (w 0x1c9c04f872d1752 0xe3204fc72f0072 0x18c048808f00d6 0x32e087811d048e)) (q (w 0x27a04cc1170131 0x1d7446f40e7824a 0x231a07bc6d90baa 0x27c5d48615085e) (w 0x32c07880e8821f 0x125c23988191482 0x1cec07b809f08f2 0x115c0e740cb821e))) (q (q (w 0x127426388ff080a 0xe439382f5013e 0x43c39d80f70196 0x39c025873914b2) (w 0x3de2f6809e8197 0xc39683bb013d 0x32c153804b0e72 0x32e025803901ee)) (q (w 0x275a087c7c70fad 0x3dc3fa414d815a 0x12c39c8a59013e 0x1ccc50a84948097) (w 0x156c04f84a70e52 0x105c3cf80cb0e6e 0xd0c0258341045a 0x56601c872705ea))))) (q (q (q (q (w 0x1c9c0ac82f5127d 0x2b3426341598072 0xd2c59483cb07c6 0x1cdc24e80f70096) (w 0x56439d8ba90196 0x141c272417b813e 0xfe4491838f0e1e 0x21d426a83250d82)) (q (w 0x131c1a0817b06b2 0x32c39b849d01ce 0x12c5d4834b1652 0x3dc04f81590e76) (w 0x1fec05180168197 0x39c26380cb1242 0x5ec1ac887509aa 0xd2c59480f7093a))) (q (q (w 0x56439d8ba90b76 0x12c1a0809f0072 0x1da424186de8073 0x27e30a87f88097) (w 0x32e23884771359 0x2b2c2ad894d0a51 0xbd41288817057e 0x28943a78233112a)) (q (w 0x3de05786de81cf 0x20340738039022e 0x135428189fa82b3 0x73630a87fc82f7) (w 0x1a62156c8b50e85 0x35406981d30892 0x1a408f87030f9a 0x1c0c54e82ac85f3)))) (q (q (q (w 0x126424f8990855b 0x128c25089908637 0x11404283c88663 0x1341da808e808b) (w 0x1a62022c20d008a 0x41417c80d300b2 0x1ac198831b023e 0x29c34c408580ce)) (q (w 0x212106c06700de 0x1e2c034820d055a 0x1dac18d8777004e 0x2272042c06b0662) (w 0x178c06c826501f6 0x1bc4c881d30d32 0x1a4381807500e6 0x434042806700d6))) (q (q (w 0x11206cc085023e 0x2a740e98b8d0422 0x72c42140458e06 0x1163818a9d008a) (w 0x1144c880d7020d 0x364042806b023e 0x21cc34c404580d2 0x214033811f008a)) (q (w 0xad407c844e808b 0x26440e986990812 0x1d4039806f0202 0x19c04280d9008a) (w 0x116381806900d6 0x1214042c3df1615 0x1ddc1f8853681af 0x1a64022811f01ae)))))))) (q (q (q (q (q (q (q (w 0xedc1fb40d7814e 0x15b406b831b0a6e 0x29c34c8045023e 0x1dac156810481af) (w 0xe44122833101aa 0x16429b808707e6 0x1bc022811f0e06 0x14da06cc0a70d32)) (q (w 0x1e1c06c877707ea 0x1a64022811f01ae 0x82c50b40d7814e 0x107c218804d0c3e) (w 0x82c16f85fc81b3 0x3641a8804d129e 0x1bc3818059118a 0xcc42b6847d0946))) (q (q (w 0xe3c24e80a70d32 0x1e2c013876b0662 0x47c022853701ae 0xe7a026c0a70d32) (w 0x1343c383f30a92 0x1dac198847d067e 0x11406b878b004e 0x1362e182b6808b)) (q (w 0xada06bc2591271 0x4c43ba40d98152 0x3ee24688aa81f3 0x2aa2080c499039d) (w 0x175441b879f013a 0x8264b08208839f 0x83608483c50209 0x1ea132c0030dbd)))) (q (q (q (w 0x2ec431d407b8a16 0x2a940f08270855b 0x9c3b442d785ae 0xc6e001876a85f3) (w 0x1d32198c4330e81 0x1d044cb83e11616 0x1b0c242856b148a 0x304062809113ae)) (q (w 0xcf41b483930716 0x7940f88b7709ca 0xbc01581690382 0x141426a85b51546) (w 0xa9448640c18dee 0x1354567874083cb 0xcfe3a6873f0a0a 0x16d45bb88cf0925))) (q (q (w 0x28fc30b850509aa 0xe6405280fc8687 0xba45c281f70aae 0x2d6c09583430382) (w 0x13542da833f0c2e 0x7944868a3f0a0a 0x2941348810814b 0x9a406040a5921a)) (q (w 0x79448680a51022 0x7944958710814b 0x1d043088749143a 0x2960528a3f0c26) (w 0x3062b581c11709 0x274a0f2c5f104e5 0x2920fbc0a50862 0xcc59642738662))))) (q (q (q (q (w 0xcc6282887e85d3 0x9cc28284d5159d 0x1cfa0fbc1f70e9a 0x2940fb82738862) (w 0x1bc421880f8814b 0xcfe4408a8e83ef 0xcfa1a1c50503ed 0xa6c577857f0366)) (q (w 0x6ce26a850507a6 0x28342bd888d09c9 0x13542828683053a 0xd0c0068039059a) (w 0xd0e28286f0867f 0xa741c1c61d1419 0x2e1219fc33f094e 0x10c41a1438d8aae))) (q (q (w 0xe761dc83f6872b 0xa6c0c2834f1565 0x594342434f8a0a 0x1af434688a10ad6) (w 0x1a0c006829d069e 0x29419f850509aa 0x184457c81e482cb 0x596052833f02ca)) (q (w 0x1514130881d001d 0x7965c281d302d2 0xcfe309842d1431 0x2921cfc339001d) (w 0x165445b4395872a 0xeee0328780876f 0xd0c14e84330705 0x10cc17c4383814a)))) (q (q (q (w 0x5941ca83430706 0x4ec3104343814a 0xf4c50388b90a8e 0x163a09dc4d50a0a) (w 0x2e02174c4e705d2 0x3430b82e90a8a 0x1da2174c4d50a0a 0x4ec19282e90fde)) (q (w 0x5940528343153e 0x2d940d9834e8277 0xa1a052c0a50276 0x2c7a09dc1850536) (w 0x143414d8219119e 0xa6c0c28b370276 0x5b439f413b8a1a 0x4ee09d81658862))) (q (q (w 0x298a0d9c9c10375 0xfc4267413b8276 0xa6e23d85fe8433 0x1c44174c5990e85) (w 0xd0e09d80a51022 0x4c21a7c7930071 0x2943a180270b02 0x4c44f43838e92)) (q (w 0xd0c1c1873f072b 0xf7c2c28426877b 0x1b0c09480cc878b 0x1b6c4848b8f009e) (w 0x1d041e283fb14f6 0x1cfc2188879077a 0x4ec38885b50706 0xd0c05287430e92)))))) (q (q (q (q (q (w 0xd0c14e83948687 0xe0c5bd87168707 0x8aa1c1c7930276 0x97405880a9124a) (w 0xf1616883b0877b 0xe0c01c88110779 0x29c11543838686 0x4ac14e89251216)) (q (w 0x22fc416859c8793 0x17541d683c9049e 0x1b8c1fe82cd0f06 0xa7444f43c991c6) (w 0xfdc1e4876a87ef 0x2bc5a143c98026 0x2941c183c90072 0xe0e2198a270686))) (q (q (w 0x131a1dbc3b704d9 0xfde24e83c99002 0x1b7a1fcc7930dc5 0x4dc0324409804e) (w 0x1c821c1c3430706 0x4dc03282cd100e 0x1ba220cc7870072 0x2bc032841f943e)) (q (w 0x2941c18419026e 0x362032c3430276 0xa5c06cc9250162 0x12343cf413784ba) (w 0x1e6c3be88dd05da 0xe0e013834300ca 0x93c20cc2cd102d 0x1e1c013879b0706)))) (q (q (q (w 0xd0c09b80390e42 0x104a1c1c0a50276 0xcb4213842d87f6 0x1b3c09486e88883) (w 0x121448589c715b2 0x1c2c0d282b7049e 0x11042798351051a 0x52c2da8431164a)) (q (w 0xe4390877d0f0e 0x4ec1a18065026e 0x4de1c18771014a 0xe0e026826311ed) (w 0x4de1a1829d026d 0x109a220c29d0685 0x237414385b1050a 0x1c2a213c4310b6a))) (q (q (w 0x11162da88ed050a 0x134115818f0b45 0x6941428422809b 0x3fc213418f8862) (w 0x1114026890b031e 0xd0c09b84410862 0x134203838281ff 0x9c56f878a809b)) (q (w 0x29407f85990ed6 0x4f40028724831f 0x2940c7871b0e2e 0x36207fc0ff0276) (w 0x110407f803904ba 0xef41a740d98686 0x1be207fc7190eee 0x2c94026890b13ee))))) (q (q (q (q (w 0x9c3b4832d0862 0x1c643bb80ff0f02 0xd0c09b83bd0072 0x36403280a50276) (w 0x2c92026c343053a 0x1343a080658a12 0x3fe1968a8c81b3 0x1da40c9802701c6)) (q (w 0x2943bb804d01b2 0x1c0453987a881b3 0x3663a080d90e32 0xa5c49280b10f09) (w 0x1d0406c803904ba 0x11e4239800e81b3 0x1342198a3a81c7 0x232c39f40d981b2))) (q (q (w 0x4dc20c8038826f 0x103c3a1859b07fa 0x36422f804d0a12 0x4de0528743065a) (w 0x2b5c01c81651165 0x36402685090b6a 0x4dc38880a50e86 0x4dc013874c826f)) (q (w 0x4dc3a6841d04e6 0x1345e28137809a 0x158c1a584fa8277 0x4dc032804c82cb) (w 0x63e56f803880cb 0x69606c813704ba 0x117c37d88490071 0x4dc14e892501b2)))) (q (q (q (w 0x6960d285d500ca 0x4ec30880650ee9 0x7da032c1a5009a 0x4ec30881370a12) (w 0xcec06c404d809a 0x1b8a09dc04d059a 0x249400283530156 0x364032848d014a)) (q (w 0x4dc14b825d009a 0x42a002c13b0072 0xa8c01c404d8242 0x13540b0833080cb) (w 0x219c15640a58a1a 0x3660b687688157 0xe4166880b0009 0x36428685b511aa))) (q (q (w 0x1da42198a6281b3 0x36606c83bb004e 0x143c07b410b96c6 0xa943b880a50ed6) (w 0x61c37d40a58bce 0x221c363412187ca 0x42c0c780a50242 0x1022052c0d908be)) (q (w 0x1022085c461015e 0x1dc408580af10be 0x50c3ea410b804e 0x4de03181b50243) (w 0x4dc0c380ad0d3d 0x1dc43ad86c7014e 0xe41288a2b0812 0x1417a850d0216))))))) (w 0x36401382a50f96 0x52c0a501f2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,991319),(2,2039862),(3,1769950938648330244),(5,626467786025566779028117192851),(6,15369429173),(7,119860593524869),(9,163),(10,119860593524871),(11,9335160511064878801074),(12,119860593524883),(13,702641815212294172),(15,37936372719621),(17,515044718053547161499015979150),(19,2072663),(20,136349911851128),(21,98967322140813),(22,1613965),(28,1474612),(31,76473007717344430653874309),(32,753683),(34,8412719686649853804644),(37,1008923974744916054),(38,8302034736750716469390),(50,16711622708),(54,16912916604),(60,609139043696145576909468131488),(61,1085468126852972706),(64,51131451834397),(65,3911137633424411607046),(66,68727060832350),(68,7674566190327542120583),(74,309514329667076999896671682592),(76,4612122917074501124125),(78,563017030140936269),(79,76473450493253093336817872),(80,9297915703657107390504),(81,100067639189659),(82,16711860393),(85,170161456479584663999728471862468642512942),(89,981897982156128310),(93,9335137992517053178016),(96,4868370111550362991480637937320104),(101,9335065932723589333078),(107,262463237633895815541051154436),(110,9224371956933029675195),(111,67103426606785558652010638),(113,1013431426018943109),(114,138001461469350),(115,529872492695226070266886397993),(116,67103352950413652873314438),(122,547232368000732618430704918670),(123,117659891580956),(124,16913186940),(125,68725987008544),(127,68726255165481),(128,1126023616599310493),(135,77380587593330983257407656),(138,4021867645159755268100),(144,11073413173),(147,68727664525357),(152,16912449623),(153,77380587431177754084917405),(154,1139548152262303761),(156,1787996128986939442),(158,139102583586856),(159,9335083949869669720237),(160,8389533773),(164,2150098843603716500108249126813702),(166,999917878961782941),(167,62128782958640),(168,55528894382125),(169,55528894382085),(170,88255311515560969450618884),(171,10773348923201055662084),(172,64681700768460213655625769),(178,1085495067975213222),(180,810742502202318980),(181,1026915284316102788),(188,1324083581899038726),(189,132506520559789),(200,819750800968704134),(206,138550612820088),(209,8187772975),(211,6509994013),(213,68725315854391),(214,8389607453),(215,55531914371117),(217,279806488991811963850456473632),(221,1819516378978623520),(223,307041168527758110209454997532),(225,139104396026020),(227,10773348932546904498180),(228,72845455256526777952116878),(230,76473450434700799750308045),(231,2535563673064706822519151753879605),(232,68727060529207),(233,102266259734690),(235,3557138464),(239,10773348928149529100292),(242,184101070680712360311499928179019540781633112517157026),(243,105016045478050),(244,8154397717272777048200),(246,999899184713957518),(249,918838238302544004),(250,77380587633858430155210914),(253,279806488991789446951831265309),(255,68723906428981),(256,30239925592079),(260,4058562949632722518030),(262,113812205469850),(267,77380587354569825738973252),(268,77379554481080115515359377),(269,9335137996365679403184),(275,753741),(277,80273342496881),(278,8389238854),(279,1382797305294131241638663877734593204490584122),(282,1468220762892124228),(283,68727060275217),(284,277330607474187983474303238160),(287,596754806677513955430055944328),(292,68723637919792),(293,11878760503),(294,262461726587279241499545739270),(298,369324308247527443),(301,67102135280663800927486109),(306,117658214146076),(307,837769598330101906),(314,20771337609744868921481371175398768672),(317,968354193227153521),(320,279256165937225769),(323,104465954168998),(324,8302003196159423725700),(327,1107989974287311029),(333,9445872506202488275101),(336,1139547611433017528),(341,33539064520742),(343,68725785485359),(345,16711901399),(347,131951194325124),(348,1108009767509909659),(349,26391030841351),(362,29140078370845),(363,8389042221),(364,8389042205),(365,53332421115933),(367,1139514621251829917),(371,9150242665829321703544),(372,1026920774222913577),(373,1013428123457339524),(380,139103255052384),(384,74356870735914802328141919),(385,891803995416363143),(393,80273342496835),(394,307041169819187842248950194204),(395,1837520330114523198),(396,3911083585281550499844),(397,125358687854692),(398,887298196832829572),(399,896305396087570564),(400,950348591616016516),(401,124804368744580),(404,17946728128607861300258957993254961196),(410,2515288692007837601090941061865513),(413,8389402684),(414,13691822212),(415,1139547610023682263),(419,418868853897297949),(420,1468220762757849094),(425,68725987065885),(426,262469283296133171598462476332),(433,136904298651784),(434,12839492374438441771036),(435,15053020595190753755202),(437,923326993851793540),(439,441403896880578610),(440,932334193106534532),(442,8389255239),(443,986377388634980484),(444,53330475032593),(445,77380587570808034835054749),(447,1044959372793798791),(448,6241755206),(454,5111761501465225093726588064071848),(456,1085469776657268881),(458,15101255864),(459,7248584796),(461,860288146155643045),(462,1080995317242536140),(463,1031444175261311109),(467,8389271631),(470,7584014415),(472,1842030525603495980),(473,515036255277526834930159779856),(475,68726724984885),(477,138555176222816),(482,15089999660526044921902),(484,4990029902619489874314807571783813),(489,1085495068713214127),(492,68723168116765),(493,1044961022799651021),(499,62129655119919),(507,609134509523300706301399670917),(508,68914527665196939723743260),(513,6107619350),(516,139102583488540),(517,119861130453138),(525,279806487847956192647444668422),(526,139104932995288),(527,131951865340016),(528,53330340814865),(529,122060287959238),(532,16107003945),(534,1728580),(541,8389492795),(543,9076879075734185427142),(545,132506520838351),(547,963870384003465302),(549,1044957173770666150),(554,2515281263158786803703400460992540),(555,138003206561854),(562,72845455396146612939227281),(575,1648384541343858766),(576,138553499295900),(577,6510329885),(581,1135026966690889852),(584,9076694401758298284194),(586,262472306053458114634320543810),(604,9335178524913900683425),(605,3691380768),(606,2150098843603716486599099780579332),(607,9194741830),(608,1842030525804879918),(609,58280290926598),(617,309519165997544756919495245870),(621,67076719501380),(623,508950742452011053),(630,1044961020785696821),(631,1031448572636569773),(632,16039501879),(634,74962256325244460224528567),(639,6778658893),(649,609136625364836948641389543561),(652,132506990715076),(655,562979093835259945),(657,6778748964),(658,454916894853013536),(659,68727664844845),(660,279807395833728110513388732462),(663,68727060684848),(664,7382458423),(666,549500733499228204),(667,936836693155217543),(668,14429282358),(669,13429788193594314358860),(670,13429734148748914294828),(671,8191178622027722629265),(672,37480722248663321169739820),(680,609136625364836948641389543558),(681,12282380463),(682,633901773527669423099382169712),(688,6510313551),(692,92368641335345),(693,131957436039342),(695,563012083143811134),(696,123160269340877),(704,8389533797),(707,1842034377115516977),(708,633898146676441593119226216516),(709,4990069521537040652816124321644712),(716,6778429481),(720,779215654804922503),(721,116010826260646),(722,67074370428967),(726,123709488226502),(737,118761685926023),(738,563003286044237904),(741,61028264697864),(742,9445854485756329459869),(744,9187564042126735638712),(747,68725852823612),(754,14905478176595635552300),(760,139104396026077),(761,855771900667912334),(763,309519166071403799054708613166),(768,77380587638373577205080233),(769,4132570614954423861292),(770,67624193400865),(781,309517049787010571166598676524),(785,968375087236817062),(786,1751958533056086060),(787,8389361717),(788,1787965337157812228),(789,6174449700),(790,1823994134176776196),(791,3318039),(794,3350793),(796,3911115110478472429574),(797,262470492037476332793191841836),(798,3350807),(800,3318043),(801,3350811),(802,262472304688200871703444946960),(803,3318049),(804,753669),(805,1044943976341946430),(807,3252517),(809,3350821),(811,13429788191944442880044),(812,7583948841),(814,3350823),(815,135255031472307),(816,14352044320389790793794),(817,1783483730447679532),(818,14499618272979467206722),(819,1819512527466643500),(820,25994340339658275512434692),(821,262470492037476332793527386156),(822,14794766178158820032578),(823,1117015317564457080),(824,9298239945237286486057),(826,3252551),(827,3318087),(829,14942340130748496445506),(830,756685010740740136),(831,14610298737421724516418),(832,27381235811),(836,4169324481617454301229),(837,6375989316),(838,127555698352303),(839,3318109),(841,936835043887792261),(842,80273342496875),(844,1026900988382969956),(845,1134987379439861884),(847,963850593599782998),(849,819735405523927094),(850,9335115471767988977758),(854,626473226191728011716364353693),(855,1008886589873487968),(859,657604719426961424),(860,8254840870),(861,85771571437601),(862,12349530284),(866,486444289657053225),(874,7382425622),(878,454900949786730532),(883,1139514621721690274),(890,8855419053362740609158),(892,454900949786730537),(893,117659891974230),(894,138548934582325),(898,963850594338021462),(899,16107004001),(900,4563836957),(901,968375087236694163),(906,262463237818372264577114382342),(911,626467786025566779028117192836),(917,1117012568181407864),(922,1044888445702881335),(926,14966177854),(931,3557064733),(936,139104865665144),(937,34088954470432),(939,77380144857964065217847501),(940,55528894308381),(941,62128917037073),(943,77380144799411771899838671),(945,1116972980930379896),(947,14610384314611744227394),(951,5192923328738667936555834258227255),(957,12752183477),(967,1117016417612955768),(969,563012082606710825),(971,14905446623357811671084),(975,8389378110),(977,563012079989465129),(978,6308913214),(979,14027366532),(981,131957436039341),(982,6308683798),(984,34088551882774),(986,7674633757517434462344),(987,1153060609405583580),(990,113260906021007),(993,9335137996365948010692),(995,9335137994713995837608),(996,8188051511),(997,139104932995256),(999,833251701023899676),(1000,302087596051906424127971934258),(1001,122056328036494),(1002,3691421732),(1003,9445872508951536042172),(1004,30240126869509),(1005,1121528813467394229),(1006,1013431426018992285),(1007,131406136795343),(1009,833251696594714652),(1010,76473265944715673285705885),(1012,837766848812695697),(1013,9445872508950931939516),(1016,515044718053547153251739172996),(1017,1044961020920389798),(1019,62128715710511),(1021,1139534415481462938),(1023,557107),(1026,52292129844532700326723719),(1027,55529364168745),(1028,563012082607030332),(1029,4026982453),(1030,62126098292768),(1031,8389361724),(1033,3691397158),(1034,1080949679992578101),(1035,454896551270432809),(1038,9076816018191838306482),(1039,6174507061),(1040,4612190479864199364668),(1041,277332120402534598015944507438),(1042,8389492827),(1043,62126433837088),(1044,77380587593326032837787810),(1045,6308716599),(1048,77380587633858430155284642),(1049,130299711848496),(1050,563003286044147789),(1052,53332153090118),(1053,139102919516317),(1054,9335097462319832735908),(1055,34088551882790),(1057,999899184512630926),(1058,12012920861),(1059,9076816018191838306487),(1061,8389378103),(1062,3557138473),(1063,7047444454062500708488),(1064,8389492828),(1065,3691421734),(1067,6510231581),(1068,11073396786),(1069,8389058613),(1070,8855464076159572877366),(1073,131957436039359),(1074,68727664943149),(1075,563017031214342189),(1076,9445872508951534911541),(1077,135254628827351),(1078,827484),(1083,9445746396616224137249),(1084,125356539945014),(1085,1108009218089877719),(1086,846777897297813668),(1089,7181353014),(1090,8117414171977224265868),(1091,6510313489),(1092,483381),(1093,62128917102660),(1095,6778650694),(1096,118759605018759),(1097,6510116893),(1099,4563836964),(1100,10805035056),(1101,7584096285),(1103,123709488038050),(1104,9335097462319832473764),(1105,76473782453516195873660961),(1106,6308741171),(1107,51681207705638),(1108,37783101304554910336270377),(1110,981897982156013608),(1111,819740900598718518),(1112,13429788193593777291332),(1113,1121531562716496053),(1114,68725987008567),(1116,136904567193764),(1117,9076870068534930751694),(1118,62870636653085369849487502),(1120,8389435489),(1125,136904768676021),(1131,68010194893611054185111712),(1133,12684894270),(1136,846777897163571333),(1138,9445872477612233072813),(1139,9445746396616225054880),(1141,136904567210150),(1143,827428),(1145,8389099549),(1146,15101255887),(1149,972878685790273671),(1150,8389509214),(1153,77380144799408473029337248),(1155,1108016365384032295),(1156,62128917086216),(1157,118759605141637),(1158,136904567357624),(1159,65289927088805083517845558),(1160,77379554490082913703403580),(1161,855785096552530095),(1162,9445872513900143747260),(1164,1022420481855627428),(1165,68727060865116),(1166,77380587521266241387331744),(1169,125901665017873),(1170,101167352135815),(1171,999912929481719953),(1172,1107986675685302447),(1175,131951059410985),(1177,72846082459336082153635976),(1178,1139540462862303355),(1182,62126433951785),(1183,8389509182),(1184,1130533264211607716),(1185,138001058816094),(1187,4563894325),(1188,8188207151),(1189,2292174757518692216020673917206594),(1190,6510305342),(1191,138003206561990),(1192,8892357587952733921380),(1193,307042076661112988414421516332),(1195,6510305348),(1197,6510305312),(1198,139103523487844),(1199,9076883579333812543654),(1200,3691388975),(1202,262463237855265752722788368388),(1203,819740898182479925),(1204,62128917159968),(1205,6510190624),(1206,68727060865084),(1207,8389484636),(1208,118761685901510),(1209,8389361723),(1210,8187682863),(1211,6308634671),(1212,1819512527668027438),(1213,307042983687519092713074475052),(1214,307042983687532610109160570929),(1215,9445746397715938082973),(1216,8389435469),(1217,55531578957860),(1218,876638),(1219,770107),(1220,62129789829217),(1221,77380587539282836839481501),(1222,15101255751),(1223,108312969494662),(1224,1026940575633997924),(1225,72846562344935914093330613),(1227,76473745654667421699965096),(1228,7969961802831712198711),(1229,67076719501374),(1230,7181475908),(1232,756690507694317608),(1233,2271899778577775274351287710793772),(1234,34087612162065),(1236,1819512527466668073),(1237,4027015221),(1238,981902380337037398),(1239,999917878962176183),(1240,262471701406026817888745537580),(1241,6174761028),(1242,9335169515514481582200),(1243,1139540462862303419),(1244,9445872508951535780027),(1245,9150598490336890331256),(1246,6715317466501063868470),(1247,68727664812061),(1248,14942340134597927993410),(1249,14610298741271156064322),(1251,6510329873),(1252,1819512527667970077),(1253,1135007168165814326),(1254,563012082607030340),(1255,1080983771162443888),(1256,68722698330144),(1257,139102583701558),(1258,74357498213472275128451206),(1259,999917878961782916),(1262,53331616104480),(1264,132506520756420),(1265,279798629830038617867136581636),(1266,563012083211083824),(1267,9445872513900143747292),(1268,6778568712),(1269,135255031472338),(1270,8892375604549394137252),(1271,130298906689604),(1272,62128917299232),(1273,999917328870719671),(1276,10804756496),(1278,508958990064410672),(1279,92369513922600),(1280,1126036811409932466),(1283,136905037226180),(1285,136905171443809),(1286,140754200338616),(1287,62128715882575),(1288,10810269458237556883522),(1289,6778798116),(1290,778331),(1292,9445872500154771898583),(1293,549493036112338997),(1295,1024029),(1296,4026982432),(1297,8302034753247283642513),(1299,67),(1300,68010194893611054184792209),(1301,3557179421),(1302,3691421725),(1303,2150098843603716459575852614696964),(1304,118761685926086),(1309,136905372737752),(1310,8188182583),(1311,140754200338648),(1312,999917878962151559),(1315,9335137996365948010660),(1316,9445854497300932427828),(1317,67077793480751),(1318,9445746397716005191837),(1319,3691397142),(1320,3691421718),(1321,3691421741),(1323,6494042131851214160008),(1325,138003609223383),(1328,1013428677844263047),(1332,7584202769),(1334,1108007568822436055),(1335,62129789599785),(1337,16711868585),(1338,72845344589573134576918664),(1340,53330475188253),(1343,1107986675685179539),(1345,9076843043637490737350),(1346,9335137994716412084412),(1347,968378385771675814),(1349,2751758353),(1353,123155839500384),(1354,8302025743848535490655),(1355,53332622827552),(1356,14905446623357140467741),(1357,8560320698765344735285),(1358,105015642783906),(1360,6510231629),(1361,127558718603428),(1362,8389492796),(1363,55529028624425),(1364,262470492037476332793527459884),(1366,53331481591837),(1368,15053020599040051101762),(1370,92362466721820),(1371,981889732597473426),(1372,123709958054086),(1373,981897982155915292),(1376,14832083004),(1377,68723637747741),(1378,1071984270032429231),(1380,140754200223925),(1381,62129789739056),(1384,67077793103919),(1385,609138741206436250720534855814),(1386,30240126918697),(1387,68726255525941),(1389,16039944209),(1390,3154452512),(1391,8389402677),(1392,851277648030400656),(1393,13691822245),(1397,1153060608667181244),(1400,2150158270771006118239079124811820),(1401,24741763350557),(1405,1648379042577670222),(1406,76473708756679523212951740),(1408,12080873607),(1410,4026925103),(1411,131951059804241),(1412,110016824881920224040419396),(1414,9335178530961348853917),(1415,100066832932904),(1416,62127776063527),(1417,2515298598550835422096582739853378),(1418,68727664771117),(1419,10256777048639016419346),(1425,8560320698773867520053),(1427,68727664812092),(1429,9335174030110970544343),(1431,277331515939669825596911108140),(1432,1013431426018943123),(1433,136349979033720),(1434,7584186415),(1437,8412679160296561352741),(1440,1008926177124515936),(1443,999917878961954963),(1444,1153060608667254963),(1445,135252212621487),(1446,67077793480783),(1447,827474),(1449,125356473090076),(1452,1080987616432488476),(1454,8744770122914773704864),(1456,68727060865077),(1459,15101255878),(1463,454892702644117512),(1464,1108016365787955335),(1470,77380144799410672119685280),(1473,1008892084880842802),(1474,71335183677961894102401192),(1475,117661570228367),(1476,131405532545184),(1477,8191336262859966857351),(1481,8191250685120124027015),(1482,8389353540),(1483,62126568210473),(1484,8389435483),(1487,851279296895164548),(1489,55531914207237),(1490,901179),(1494,62129655382057),(1495,68726725271643),(1497,1139530566855147724),(1498,9076879075734185164966),(1499,77380587633869427754893521),(1500,2150158270771006118243477641109550),(1501,1139540462795194525),(1502,62126568210477),(1503,68727060545581),(1507,32038674249289998237229062),(1508,508967236401618977),(1509,563017031214809165),(1510,222108462866476),(1511,8191282214715092369552),(1512,1108016364378439846),(1513,62128917176382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691904 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x366429816f0895 0x292085c73d13ad 0x157445440a594e6 0x4de1198a2713ca) (w 0x289c13f80d70505 0x4ee17a800481af 0xe40b0c0af0dc1 0x5820b6c2cd05a6)) (q (w 0x14405803911e6 0x10c417c416182da 0xd241ad416d883a 0x17ec1cc85f8831f) (w 0xd2c2d485c71682 0x275c21184251216 0x226421885b514da 0xca20d2c2bd0466))) (q (q (w 0x15742ad8529035e 0x183430785910bb6 0x1ddc0d284851056 0x143bc8a270a0a) (w 0x6be5538038834b 0x142da84311166 0x29b400789d683ef 0x183c5c284850a9a)) (q (w 0x2ed41a585590382 0x1ddc26a88eb09f2 0xe4429816f03ee 0x1da421881a51166) (w 0x1df400285b5004e 0x8cc185871902da 0xeec38c816d0efa 0x4ec00980a502c2)))) (q (q (q (w 0x11dc5db84c482c3 0x10941a585a9001e 0x24720b6c9d70846 0x205c15e82cb16b2) (w 0x7de4738554834b 0x9c3b8849b02d9 0x6940fb8471139e 0x9aa0b6c78704a2)) (q (w 0x52c0b6812b102a 0x5b612887210f0e 0x4bc0d2c569061d 0x15a418541f78222) (w 0x22b448e83f1057a 0x1f3c23d85cd11ce 0x170409e8a2d067e 0x1b8a135c6130866))) (q (q (w 0x23d42044273945a 0x9cc40b82cb1576 0x1dbc238847708f6 0x5b40fb826b04a2) (w 0x292451f841d0542 0x10cc2f385b50c26 0x9ec5d9416d800a 0x11dc00780150032)) (q (w 0x9ae166828083ef 0x294009816d0776 0x9ce0b080050276 0x10cc1398a3b0e41) (w 0x107a139c0a502c2 0x9cc01c8a3b015e 0x5840b683bb0866 0x9ce05280130276))))) (q (q (q (q (w 0x8cc4f2851d026d 0x4de11983d916a6 0x1c6c29680af0141 0x17541398005026e) (w 0x4c09d816d0776 0x584219890d014a 0x2d843d1871a8143 0x10cc48680a10072)) (q (w 0x5840b683bb04e6 0x28605280130276 0x284151885b0071 0x5840b683bb000a) (w 0x28605280130276 0xd442e1804317a1 0x4de05480cd056e 0x14da0b0c00f0e3d))) (q (q (w 0xbd4135416d8246 0xad4061810884e7 0x74c12f82b91402 0x102c30e85710aca) (w 0x5a415188b3141a 0x4c25380a50b6a 0x284505850509aa 0x22d4002410986da)) (q (w 0x42419e427b8142 0x5ec2bd8a0709ce 0x2b4c0048011141a 0x28450580a50546) (w 0x1413c84d50a0a 0xa8c506861d0b6a 0x9ec3b585e7094e 0x9cc00240118142)))) (q (q (q (w 0x9ec38b80110072 0x29438b8817014a 0x46166800504a2 0xe42ea89bf01ed) (w 0x4613d80a10022 0x10c400280131331 0x22e41fc40f78022 0x2b436b8031005e)) (q (w 0x3dc0508117014a 0x1874564402f8072 0x284253802f0063 0xe2017c0110bce) (w 0x187417a8ac904d6 0x294002802f0e42 0x442f380a1094e 0x2842538030805f))) (q (q (w 0x2882018c0110bce 0x140188039059a 0x232c008402f805e 0xdaa018c02f0a12) (w 0x1ac0b680f7814e 0xacc45680ad07e6 0x5bc35f86d702ca 0x44009885304d6)) (q (w 0xc3408c8a790a12 0xc401c82cd0142 0x14052802f0276 0x44409181a48023) (w 0x1413c82f51712 0x7bc450402f814a 0x874497808b0fe2 0xc444c8b888063)))))) (q (q (q (q (q (w 0x23ac4ea80430012 0x1c843c384d50a0a 0xefc1dc802f0f36 0x9e42da8563078e) (w 0x1417a8011014a 0x10c44ae402f86d2 0x4ee1a589708213 0x1e2c08480270ed6)) (q (w 0x284008802f1416 0x10744068786805f 0x1e2c002871b0212 0x275a0b2c0a50022) (w 0x1b8c36580ad008a 0x4c0b281170232 0x1e2c08480270ed6 0x302022c0a10022))) (q (q (w 0x13542da88b3083a 0x265c3d540c18a0a 0x72c5c54109970a 0x1f2c2b58863087e) (w 0x281c1c981090546 0x154407c8bb30a9a 0x129c13c85b5094a 0xbc0028011014a)) (q (w 0x114505850509aa 0x153406041098142 0x278419c810a8183 0x129c05280c10c3a) (w 0x156400282f50026 0x10c451f80a11416 0x3040b0848a8183 0x135428281091196)))) (q (q (q (w 0x44052802f008a 0xc3c0888078805f 0x10fc1ce80490062 0x4f419e8a070a86) (w 0x1544289800901f2 0x29425382790b6a 0xdcc00282f50022 0x141426a802f06da)) (q (w 0xc605080451416 0x15ac0e5800b04cd 0xdcc2da841d002e 0x282c26a802f06da) (w 0x29400282790142 0xc421885051196 0x2b8c503400b808a 0x2c30e857b09ce))) (q (q (w 0x282c0188431147e 0xdb402284d50a0a 0x2e05084a7005e 0x674017c5990071) (w 0x294392800b0b82 0x121424140318022 0x2c405789d70dd2 0x28439085990072)) (q (w 0x107400580a50026 0x2c409b40458062 0x15642cc80390546 0x16d440681110c1e) (w 0x114018841d0016 0xba022c00505ea 0x11424289d70162 0x6ba017c00b0026))))) (q (q (q (q (w 0x10b42e14045815e 0x1b5c05380ad0cfa 0x294017832d1126 0x2032017c0a10016) (w 0xbc09e8005022e 0x1e60508031014a 0x4f403c80450811 0x2c052802f000a)) (q (w 0x9c3b840458062 0xbc018841d008a 0xc60ac813c805f 0x1dc43e582a3035d) (w 0x3e409e800b0062 0x294008802f0862 0x3e401380a1000a 0x440178431000b))) (q (q (w 0x38c598831e8017 0xbe4d087248023 0x1bd2018c2d30dbd 0x862022c019002a) (w 0xebc24a4079825a 0x134a052ca3d0143 0x11f402240c18ab6 0x7e45da40e388ea)) (q (w 0x13b2084c16f178e 0xe2085c947064a 0x11e403c4137815e 0x101425080dc827b) (w 0x12c42448b1281bb 0xe20acc3df0ac2 0xdf4456416191c2 0xe9c24784b082cb)))) (q (q (q (w 0x69650c88ac833b 0x11fa0d7c0030e2d 0xf3425486650d56 0x86601788f28397) (w 0x2df2133c5e70dae 0x9ae48188ad08ee 0x99a0e6c3ef0399 0x117c3138039015e)) (q (w 0x128c45640af8e4a 0x75c578826c84cf 0x7f6186831103fa 0x79e07781e70209) (w 0x9ce2ae89750aed 0xe213dc9fd061d 0x9dc01c415b82b6 0xa16147803884ef))) (q (q (w 0xe205ac2690169 0x2c401c40a98152 0xa3e14f80388163 0xe2149c2930071) (w 0x97401c4295852a 0x97e12f803884bb 0xe214bc2dd0071 0x58c01c415f82be)) (q (w 0x59e0b3803882c7 0x5a214ec269054d 0xb8c01c416984d2 0xa861708038853f) (w 0x28a151c87d0071 0x239401c40a384d2 0xa9e3738038854b 0xe2156c9290071))))))) (q (q (q (q (q (q (w 0x9a458042b39232 0xae65a58038856b 0x1f1a16ec2691709 0x20a401c42e184d2) (w 0xbe63bd803885c7 0x2e7a194c7db0071 0x9a4015433184d2 0xfe01f80388057)) (q (w 0xe209fc13f0071 0x9a4087400d801a 0xce64c98038821f 0xe219fc6230071) (w 0x124401c406d80da 0xd3e37d80388687 0x1c7a0f2c26903c9 0x9a41c6435b84d2))) (q (q (w 0xe60bd803884d3 0x54e19b87ff02a5 0x2d344128a4b0155 0x5ee4c085d50a5a) (w 0x175430580a10f3d 0x67c483835e866f 0x20945a680aa86db 0x25d45dc40ab8baa)) (q (w 0x2d342ba8baf0552 0x2f2c47e893f154a 0xccc4e643738baa 0x14b4412861b0c76) (w 0xe0e16183c48667 0xe3651782bb0c59 0x243a142c2950509 0x9c09843938026)))) (q (q (q (w 0x16fc32f8a868263 0xe7627788bc8733 0x536217849d0299 0x1c121ddc2650dd5) (w 0x3da1dec0cd014e 0xe1c1aa40f7815a 0x2f1a1c3c411082a 0xefe444826d0592)) (q (w 0xb3436f829b0ee9 0x21da14dc2bd0596 0x2c3b943c588a2 0xf9609b86de878f) (w 0x19aa1fcc1431425 0x45c53c8add15e6 0x80c103883e8817 0x1066006873e840f))) (q (q (w 0x18944e082af1299 0x158435086a71346 0x99a157c5e90a7a 0x28f438842678942) (w 0x212c388441d8baa 0xaa40f182ae883f 0x2c9c22f8851013a 0x293204ec5d50f3e)) (q (w 0xbdc3fb42a9885e 0x109630a84ca855f 0x27c087820f05c5 0x140c1ed86150436) (w 0x127438b409f89aa 0xfdc03e410f8006 0xdfc09289d7021a 0x43c1768b0f07a6))))) (q (q (q (q (w 0x140c26a86ef0f3e 0x1c5c21784430b76 0x1f600587230006 0x1c9430a809f0349) (w 0x1c5c221842f00fa 0x2c39186ef0006 0xf6c0b689fe80fb 0x1b5c0168033067a)) (q (w 0x271c24185190d7e 0x27439285430386 0x1c4c38e807d0e32 0x140c2b684d509ae) (w 0x22b430c807880fb 0x3416c887b0dae 0x28a42f385bb0016 0x1c6420f812f085e))) (q (q (w 0x1f40d78721010a 0xe6203cc00b0e46 0x924176849d179e 0x212c388800d11ea) (w 0x15a411b86d70256 0x1c640d780790d7e 0x1c8c03e8721010a 0x156c3e840798016)) (q (w 0x2162fe86a50ba6 0x204c157803d077d 0x1c8438e82510f5a 0x120c55a409d80fa) (w 0xd2c0b28664813f 0x5e443d85010caa 0x176c2ac855b02de 0x1f2430788a7007a)))) (q (q (q (w 0x10bc58787ad055e 0x9e404e809f0e32 0x16ec26a87130e3a 0x1c8c03e8721035e) (w 0xaf45de409d8016 0x1e942ad80850c76 0x216157860f114a 0xe6426384f307b5)) (q (w 0x1354176849d024a 0x10bc43d88f5115a 0x176c042409f8b76 0x27c5b340858c1a) (w 0x261c1be854d010a 0x10bc47a887b115a 0x16ec26b87130e3a 0x1c4403c87250e42))) (q (q (w 0x1c8c03e81af013a 0x187c5a440858016 0x2c57e82df0aa6 0x1534133853e813f) (w 0x1afc36b809f0a9e 0x21438c89c70906 0x1c4403c87250dde 0x1c8c03e81af013a)) (q (w 0x107439240798016 0x2b7c006407d8ab2 0x1f6392807d010b 0x1c82042c0850e49) (w 0x139419c83251116 0x21456f88510a56 0x135403e84f70682 0x1f6392845f0b76)))))) (q (q (q (q (q (w 0x1a840ed8acb0a75 0xcf41be866112a6 0x14ac27284e70066 0x105c11a408589ae) (w 0xdf43328673064a 0x13940e18033067a 0x2144c487210a86 0x1c7438985e70912)) (q (w 0x1e4247807d09aa 0x340ea81e4813b 0x164c3058b0f179a 0x270404e84a9081e) (w 0xcc192833d06fa 0x15942a181c309ca 0x2144c487210886 0x1bbc38e8489091e))) (q (q (w 0x179c2dd80790e26 0x21626a807d0ab2 0x263c05388930dad 0x2dc427284e7064a) (w 0x2762dd808509aa 0x181c562827d0e21 0x3744c4824f03a6 0x22b439080170bbe)) (q (w 0x14ac2a7854d0a86 0x13e41a5816f013a 0x1bbc03e808509ee 0x1f62dd84d500f2) (w 0x22b400b824f1025 0x2162dd84d50a9a 0x8b41b988250141 0x1c4c38e80850e4a)))) (q (q (q (w 0x1c84295841700f2 0x2aa042c16f0e22 0x27611683730aba 0x15340e988471159) (w 0x16ec26a86ef0a9e 0x27c04e8724813f 0x1c84042800d158a 0x13e403e87130e3a)) (q (w 0x135427b834b0682 0x74a042c52b0b76 0x16ec26a8ac5108e 0x27e2d58100813b) (w 0x27c2d9844d0099 0x2740c882110426 0x2144202846d0dae 0x151c2a28725115a))) (q (q (w 0x1bbc29580850a86 0x1f438c8079090a 0x13e427b834b16e2 0xeca026c5bb09aa) (w 0xd641ae83e3009e 0x162c10582130e42 0xd0427c8b710322 0x10bc5a3408589ee)) (q (w 0xcc4c787a7010a 0x13942738325005a 0x1c6403c8485009a 0x16ec26a8b7100fa) (w 0x13621789ae8067 0x15f42b581c104d1 0x131c26483b907b6 0xb6436b842f0256))))) (q (q (q (q (w 0x135403c84850bce 0x216019807d0e32 0xb7204ec2e11509 0xf2c0e085730a56) (w 0x4bc51484c70ad6 0x1c842178a690d7e 0x12140428725013a 0x1f438c84d500f2)) (q (w 0xfa042c0330ab2 0x10bc3ef89d710f6 0x12142dd84d50dde 0xcc03e871900f2) (w 0x156420e407d810a 0x1c94042800d0066 0x228c392403380fa 0x10bc0ff830b08ae))) (q (q (w 0xf8c534827b0c0e 0x1f638986bf0ad2 0x10bc09783c913ad 0x140c390807d0b76) (w 0x1e400686ef090a 0x4d435f407d8066 0xbfc0c5853f01ca 0x1b5c392898b0382)) (q (w 0x1c6430f81a715be 0x1e424286ef00fa 0x2c01985030e42 0x7ec36b407d801a) (w 0x1c6457e8489053e 0x22b44eb854d085e 0x5c280834b007e 0x15641d7824f02de)))) (q (q (q (w 0x1b54528827f0506 0x121438986ef0e3a 0x1c842dd84d500f2 0x1c4400580330a06) (w 0x2ad2042c07d161e 0x1c64244848f03f6 0x1c8403c87130e3a 0x21ec1a5803e813b)) (q (w 0x274217842313ae 0x135403c84850dde 0x1c4401985030b76 0x2c3430f409d80fa) (w 0x2b444c5852b0ba6 0xefc15e81f9166a 0x94401e86d704da 0x21404e8853145a))) (q (q (w 0x1c84377871d0e4a 0x1c4400580330a06 0x1c62042c07d161e 0xbc33389c10552) (w 0x219430c8ad10586 0x179c0a085d503a2 0x1c4c38e8b0f010a 0x140c3908079090a)) (q (w 0x1f4388800b0066 0x1e633982348067 0x21a203ec7530619 0x6ba042ca2b0b36) (w 0x2c39140338066 0x4c2019c033013b 0x2684407409f943e 0x1c5a050c03308a2)))))))) (q (q (q (q (q (q (q (w 0x2c391800311ea 0x1c9423b8471115a 0x27fa050c0330142 0x22b424d842f1482) (w 0x284019847908e6 0x2ae001809c8143 0x28605580a10e2d 0x3762df84070855)) (q (w 0x55c1ff83271421 0x5dc41f410f8042 0xf43d8412f85f6 0x11443134135907e) (w 0x179c24081370066 0x207a0a0c0a10066 0x153c57541658596 0x96c4f9861f05be))) (q (q (w 0x5bc41f87110316 0x5642ac86070a02 0x13541a585bb044e 0x12dc24281110016) (w 0x1bbc2b683df0962 0x1c6422884d70e26 0x22b409887170142 0x1c94019847508fa)) (q (w 0x110c39041598282 0x11d423e88ad02b2 0x4c438b87250066 0x10c459541418282) (w 0x10542b0810e82b3 0x18ac40f81dd10ae 0x1c4c38e81410dae 0x1c64019845109ae)))) (q (q (q (w 0x25d4187410f8142 0x1c7408b8bcd1392 0xc9c33d8593059e 0x1c7442b83ff082a) (w 0x1c6401984510ac2 0x3aa0a0c7130142 0x3460de80d1022e 0x5040688bcd14f1)) (q (w 0xc9c336867b0c7e 0x215c20a840107fe 0x11442b087130e3a 0xce05087190066) (w 0x28618789611391 0x43c09b80330dad 0x34645a81308067 0x114423d891b0e49))) (q (q (w 0x1e2075c0330e36 0x283c5a740798cca 0xcc38d832d0d16 0x26cc21b8608821f) (w 0x15dc11285290bb6 0x4520a0cba50ae6 0x134450984dd003a 0x5042ac85bb09ee)) (q (w 0xd841ac803b0682 0xcc38d87130e3a 0x50624e8a22822b 0xf8c38c86bf01d6) (w 0x43c08a83cb07be 0x15b42e08517065a 0x27604e80330e36 0x174c2c889ef0bf9))))) (q (q (q (q (w 0x198435088b081d7 0x117407584db021f 0xaf44ab85e708a2 0x164426d4177882a) (w 0x69627184e112f6 0x19cc2c881cb0469 0x11744bd866509ba 0x6bc07584da835f)) (q (w 0x255c2f3841508a2 0x136c0e58078835f 0xe5c2c8845d00f3 0x6ba0dec95709ba) (w 0x164403c41af83c2 0x6bc27085231306 0x5dc4a3829f037a 0x105c389871d12ae))) (q (q (w 0x274019871b065a 0x28641354079815e 0x1854095842f015f 0xd244f441af8e4a) (w 0x19cc0aa8001003a 0xffc1b386650ca6 0x27a20aac5971426 0xd620dec3610746)) (q (w 0x251a0e5c375074e 0xcc38d832d059a 0x27439081af026e 0x1c5a03cc0790e32) (w 0x2ba03cc0790156 0x287c392842f024a 0x2ac38b80790dae 0x78404c897a813b)))) (q (q (q (w 0xf341eb852312ae 0x1c4c1968397096e 0x45c23080330e36 0x15b404cc0790dae) (w 0x27404c8718815f 0x2bc38c40998ada 0x185410c8724813b 0x27404c80790dae)) (q (w 0x1e444d86d68133 0x202204ec0990e42 0xcc38d8725005e 0x11b404c872100f2) (w 0xbe03c86d70e4a 0x1afc511845110d9 0x126c08a83cb07c6 0xcb428b87210742))) (q (q (w 0x1c64019871b0132 0x2c0558717013a 0x2be23881f680f3 0xf8c534855b0229) (w 0xcb439080ab0e2e 0x26401985170e36 0x26341ac41158016 0x27438c80ab0e2e)) (q (w 0xce019871b065a 0x1afc01983cb0281 0xbc03c80af022a 0x2ac38b809d0e32) (w 0x1faa017c0990e42 0x28c00b403388ee 0xf4418c40178ff6 0x8c03b81d280f3)))))) (q (q (q (q (q (w 0xe34333402386d2 0x85c2094077944e 0x257404cc32d082a 0x182c2ad8154813b) (w 0x114423580eb169e 0xcb409b886d0812 0xbd4013876d0ee2 0x18540c98a2712ba)) (q (w 0x2c40f9409d813a 0x1cc04387b507e2 0x44c10e86c700c6 0x49417a830d0616) (w 0xa9c14f82bd0dbe 0x276013809d0026 0x2f1a051c027078d 0x17943b840ab826a))) (q (q (w 0x11bc30a868b0d1e 0x14ac1c4829b08aa 0x10542cb83ff09ba 0x28ac13682bf169e) (w 0x179c2538a27065a 0xc6c04e825102a2 0x276013876d0146 0x1da057c599005d)) (q (w 0x20604082f305de 0x8cc4be81990379 0x284c26e81470102 0x165c20083ff1746) (w 0x4dc36f8b4f082a 0x9c3b6832d015e 0xbc18d85e7144e 0x20fa040c0a3013a)))) (q (q (q (w 0x5a204ec2fb0b4a 0x2a1a051c06b100a 0x7fa057c18905fe 0xc39f40eb85ea) (w 0x3c1cf89ec822b 0x51e01386c68283 0xa420a8c0810e7d 0x14441c88ae10416)) (q (w 0x26b41f787570b1a 0x182417685590176 0x174c2ef85e10c1a 0x1bfc4f387b71692) (w 0xa9a0aac6150a86 0x8742c680850ace 0x32c36f83e90622 0x18542a186ff08f6))) (q (q (w 0x5542234199857a 0x26b41f78425090a 0x279c2e985df0176 0x55630a81990177) (w 0xa9a05dc6150175 0x44c3638465103e 0x11dc06586df07d2 0x55405d845108f6)) (q (w 0x2ee09282bd0dfe 0x1b1c4d282f50831 0x4fa0aac02f0dbe 0xe440e9808d005a) (w 0x2140aa846500ea 0x11dc4dc86ff024a 0xfa423d86df0b4e 0x245454280cb0c02))))) (q (q (q (q (w 0x2d3a016c0bb0c2a 0xb43b58a2b0b36 0xc341768912810b 0x26415382bd04ba) (w 0x1854040873f052a 0x23637f802d0ed6 0xab406585490f6d 0xfd41c8802308ca)) (q (w 0xa8404681130d8e 0x1b7c04c8297054e 0x49437f8137052a 0xb43b580810e7e) (w 0x5f414640238c2a 0x1b7416f8b3b0532 0xa6c2ff87b71692 0x23623d876b0dfe))) (q (q (w 0x138c017814300f5 0x1b7c046852b0d8a 0x185437f8023010a 0x1dac19680810e7e) (w 0x48c4934023805a 0x1ee0dc802e805b 0xd52042c15f005d 0x74a046ca27033a)) (q (w 0x1740174099909e 0x2ee0da802e80bb 0xc4417882290761 0x32e56e84c1061a) (w 0x28f409fc3af0c05 0x6a0aac595114a 0x1e720afc6af022e 0x24920bec751143e)))) (q (q (q (w 0xd3a0ccc29504ba 0x2a421787630006 0xa5406683630162 0xd3c001872a833b) (w 0xdc41c983770652 0x2a4063836b056e 0x67400982790162 0x57a0ccc1110332)) (q (w 0x97409b80a9124a 0x57e0588199052a 0x21420ccc0030d3d 0x244422883050ade) (w 0x67608883cb0996 0x2bf2019c6150065 0x21c0e9839103d6 0x10bc07780d5109e))) (q (q (w 0x22443e9810d01da 0x2b4351805900de 0x1bdc0538129053a 0x434076884e835f) (w 0x2e4c02480590fa6 0x10c421180ad063e 0x4da0dac0a70252 0x6be37b81b5035e)) (q (w 0xb7c07b8059109d 0x1ac094810301fa 0x1d0c4a085fc8207 0x4dc0f380a30b32) (w 0x1bc04380090dee 0x4a4044838b071e 0x1fa4017805900d6 0x1bc043810501aa))))))) (q (q (q (q (q (q (w 0x40c035812900b2 0x1bdc41d84a30166 0x128c05986f701ee 0x3b404c40099076) (w 0x1f4c08685a101aa 0x1bdc4e98009035e 0x2603780590252 0x2405380ad0d45)) (q (w 0x11f423a80b28013 0x3541c8406f8012 0x17f417a84568133 0x1a7c2cc86990a86) (w 0x4dc05380c7004e 0x18c017805f00b2 0x26604c80908147 0x1c40e9854b1775))) (q (q (w 0x1c606d8391010e 0x1c400a83f30111 0x1c600980fd00b2 0x1a643eb858306b5) (w 0xc8c01781370b32 0xe4a043c0a7015a 0x29c05680a3018e 0xddc5d980870132)) (q (w 0x3f4056807101ee 0x1f0a038c013014e 0x4c18e40878a22 0x1c4228862a8113) (w 0x2a2c00d89f90d6e 0x50c198802b034e 0x21c2a184eb005e 0x1a6c0448323056e)))) (q (q (q (w 0x251a015c01306e2 0xcb4115869502ee 0x1a6c189802b0d32 0x25ac4ee810e8057) (w 0x28c2038c32d12ae 0xc7c01586af085e 0x1a6c1bb8bb30642 0xae009837106d6)) (q (w 0x4c2043c4a31481 0x1f74008409981f6 0x28e14a83428023 0x2cba059c01313ad) (w 0x2c27a40d58a36 0x3b628e882281b7 0x4c207dc51b1345 0x157406040fd8356))) (q (q (w 0x40e09483bc8183 0x68a087c2cd076d 0x16fc1fb41778baa 0x6ae28a802e8347) (w 0xba0d7c241005d 0x56c01741b58486 0x6e6288802e82b7 0xba0dec507005d)) (q (w 0x91c01741d58a16 0x78611e802e83b7 0xba0f2c23b005d 0x184017406380c6) (w 0x16e02d802e80c3 0xba0f3c299005d 0x6a401741f38526 0x5fe0bf802e8353))))) (q (q (q (q (w 0xba0c0c181005d 0x6140174187830e 0x5760ae802e830b 0xba0c1c183005d) (w 0x6c401741f7851e 0xbe0db802e8363 0x5aa0c8c1930321 0x64c0b4416b8326)) (q (w 0x64e0c9829c82d3 0x2eca0dbc99d045d 0xdac1b883770512 0x6a0fdc69b0026) (w 0x16fc09b83010906 0xdac1b883771766 0x6e34d802b0026 0x183c2c88aa1036d))) (q (q (w 0xcb43e487a5130e 0x16ec180402b85ea 0x255c00d86a30056 0xc4c19681fb1682) (w 0xdac1b883771766 0x6e34c869b0026 0x22415b85430a31 0xada00dc01b0d36)) (q (w 0x2d9c357402b8a06 0x27cc24288fc836f 0x13dc2ac82150322 0x6c19185bb09fa) (w 0x6460158321063e 0x22456f808509d1 0x6dc015801b0646 0x5a2015c31f0322)))) (q (q (q (w 0x22627284e903e2 0x5a600182eb0d3d 0x6c0b488c10d5d 0x1a64015819882d3) (w 0x1a620b4c01302d2 0x6e00d802b15ae 0xae0b4800b0ec5 0x5520b4c9750471)) (q (w 0x9fc14182570406 0xe942eb809482ab 0x6462598095896e 0xbd451e852702a9) (w 0x4b449941558baa 0x184385802a825b 0x79c146419983ce 0x123c55841b78b7e))) (q (q (w 0x18ea0fdc4b7096a 0x123c254820b84e6 0x74a107c5d508c6 0xaa0dac1b503c2) (w 0x18402e81a914fe 0x3c01541a983ce 0xa1a007c019002a 0x2a943ba40198306)) (q (w 0x84e1648bbc8423 0x6d210aca83098d 0x79c0db802f04c2 0x3340c980b0842f) (w 0x8965498b828433 0xba0ccc1850331 0x8ae143828d0736 0x2082116c85b0261)))))) (q (q (q (q (q (w 0x1dfa117c2f503a2 0xba11bc00b0006 0x1f52017c18503aa 0xb1c4d540218042) (w 0xb4c16186448473 0x8ae11580ba8477 0x6060ea818112bd 0x8f623b8471001d)) (q (w 0x1394523821b15c5 0x279c15885a7036a 0x6e42a180130fae 0x90624d875e8373) (w 0x6040f084d10b11 0xce20c0c1d50aca 0x207a0f0c543001a 0x240c00742438dfa))) (q (q (w 0x92645789bc848f 0x95e2a7815d09cd 0x18602e80610055 0x6a60f381a90199) (w 0xa8a12dc26300c1 0x60c19f415b82b6 0xa840ad426183e6 0x8dc3b4415b83e6)) (q (w 0x99e2c3836683e7 0x642134c1d909bd 0x1b0a0c8c2cd08be 0xdba037c6db00de) (w 0x1d4007426b8872 0x242400e87d484db 0x35408742738042 0x66411540d58472)))) (q (q (q (w 0x13541bf818503ce 0x184066410f837a 0x9cc1ef89e28333 0x2145514239944e) (w 0x9da139c4d5037a 0x6bc048427784be 0xc0a13dc11f00d2 0x16e1a8818700b6)) (q (w 0xf3c028834506bd 0xb1c2ec8b26830f 0xa261598aa284fb 0x167212fc25f1039) (w 0xc3a147c2590802 0x18e2148c7a302be 0x94428f429380a2 0x8a611489d08533))) (q (q (w 0xb4c1a984670129 0x6141434095822e 0xa760948a748537 0x27c414fc9690365) (w 0xa8441d879a8543 0xa7a0c8c1910e0e 0x6ca14fc9f10e0e 0x1c1c21583410702)) (q (w 0xf7c4f884b7090a 0x1d22150c5bb080a 0x43c0de84d51646 0x105443683250f0e) (w 0x16ec15086e908c2 0x10aa0c8ca270322 0x16fc1a681830b46 0xa7e513829e8543))))) (q (q (q (q (w 0x16bc21583c30a01 0x79c0c281b70b46 0x71a154c34b0b76 0x1f544058b4f065e) (w 0x1a4c19041c7846a 0xf2c583805b00ea 0x10ac1fd8407038e 0x19ec3288417090a)) (q (w 0x256c4b5867f0cea 0xd2c2dd878d0742 0xab600982a90e92 0x5bc25181bd0895) (w 0x1e3403888530f0e 0x1d2415681cf0696 0xa7c3c6895b0552 0x1ba2038c3a1144e))) (q (q (w 0x1c414f81cf834e 0x6ca038c191001e 0x1c41be89f10e0e 0x43c3a44191944e) (w 0x103419681c70f0e 0x105c25b82350b76 0x270c33a864f091e 0x71e1be878d144e)) (q (w 0x87429f84bb0e91 0x18c035809104f6 0x4740e383cb160e 0x74a0e3c013090a) (w 0x7940d782df110a 0x1ac09480910f36 0x2c1c228845f00c6 0x71c25a84b30796)))) (q (q (q (w 0x24600980710322 0x73c51381b313e1 0x244038837d0e0e 0x85c385806080e3) (w 0x5a2048c1d5030a 0xc3c11181df0b2a 0xafc4bc832f065a 0x75c0fe8235179a)) (q (w 0x193c33a896b12b6 0x15b420b89c31382 0x4a6247896b144e 0x148428e8a3d0a71) (w 0x18aa094c12902d3 0x193c43681d702ae 0x25ac4e184c30002 0x289c09484a9091e))) (q (q (w 0xc3a038c07102d2 0x19ec4d88bcd12ee 0x256c25a83cd03ae 0x1c44c2812992d6) (w 0x9b40474071944e 0x76c0abc11f053a 0x28f4441416980c6 0x3a0c8c5210a3a)) (q (w 0x76c53a815707da 0xc2441985fe835f 0x2436141b3857a 0x1a242f240098e9a) (w 0x71e33d81b304ce 0x4c0f388310031 0x2b4053801a83af 0x250c0eb81df8026))))))))) (q (q (q (q (q (q (q (q (w 0x170430f800903ce 0x2b7c22884ab094e 0x16c0ef41d78232 0x2b7c08c81d70da6) (w 0x81c126880a80b7 0x214c17a803d0c1e 0x261c1288a4f0faa 0x98c056802a807b)) (q (w 0x79c2df80190516 0x77e0c181de83af 0x1c2c03088590361 0xbf445281b503be) (w 0x240f381d705da 0x12ac4c2803d00b6 0x4c56f811908a2 0x130c01a801a80b7))) (q (q (w 0x158400980a7015a 0x1c420b819100b6 0xbec103860e8037 0x1054010800680b7) (w 0x289c09a8b170c6e 0x8d2003c04104a2 0x9bc33b868109b2 0x25c32d865d0b3a)) (q (w 0x9442ee823902f2 0x43c37140219622 0x16fc08b84ab10da 0x2f4c2ad8bc8812f) (w 0x170430f86e9038e 0x5e64c38117094e 0x6d630486050c1d 0x11740bc81db005d)))) (q (q (q (w 0x289c22884af08a6 0x18c08b8adf0dda 0xc143d2402f8d76 0x25c017881f0822) (w 0x220c08b87e30db6 0xbe038801b082e 0xbd401e84ab000d 0x1c420b81170dca)) (q (w 0x1f9200dc02f0036 0x128c29f402f84ae 0x20f40a18896807b 0x1c60448325067a) (w 0x153c41d803d0089 0x82a01ec0130a9a 0x164c1ff82c5064e 0x215c40f84150ac2))) (q (q (w 0xcd2022c46105aa 0x135c5d68a6f0ab6 0x179c1ef845308ba 0x144119836c8113) (w 0x122458984c30ab2 0x135c2b084b1044e 0x22404bc3df09aa 0x16ec20b8883144e)) (q (w 0xcd2044c01b0bce 0x156c04b845308ba 0xf7c26b8671175a 0x6c513808915be) (w 0x2262dd84171106 0xf415e84210d9d 0xbfc0728b490bf6 0x4c4c5818b0aa6))))) (q (q (q (q (w 0x16a417285f881cb 0x10ac01e853f02f3 0x221c251834b0d9e 0x187c072845101c6) (w 0x4c2dd84a70b82 0x2b7c3cd40e58036 0x396044874901ca 0x254a0c5c01306f5)) (q (w 0x12c424486070426 0x156c0c58451044e 0x16645d68a6f0a56 0xf7c25385c10c3e) (w 0x39451382e90bce 0x16643c541c78036 0x39400d81c715be 0x1be40f181a4838f))) (q (q (w 0x148c4c184e312ae 0x1e1c56b814b065a 0x39400d8a27038e 0x1161ef804481cb) (w 0x11404485990dc5 0x105c441801b144e 0x11607281cf01ca 0x28541d482050c75)) (q (w 0x1fc15f82c906be 0x1541f089c712d6 0x464118842106f2 0x41c0f680f480ff) (w 0x1bc25183ed00ea 0x27e43a686c30012 0x105c4418adf00fe 0x11400d8a2701c2)))) (q (q (q (w 0x12ac0658ab08013 0x32c1b3406f891e 0x22624483d7095a 0x32e1ac829306bd) (w 0x1354281837f01ed 0x52c29140e58026 0x394571851881eb 0x26a072c1c30a86)) (q (w 0x165415d8639017e 0x2bec11a863b0406 0x33c42681b508fe 0x18f435889a90ce6) (w 0x2ac433d86650c86 0x12bc4c3845d08a6 0x26e441806f0252 0x18a405f80cf04a9))) (q (q (w 0x1034028862f0c82 0xd7c3338663065e 0x6d41d5855f06b2 0x12bc04d8883109a) (w 0x114c0378129130e 0x2b4190409b9106 0xfec2078639006a 0x32c1a0842b01ba)) (q (w 0x16fc24284890112 0x5144d840898026 0xaec02881730342 0x261c33d89a90986) (w 0xd5c0a281a080a3 0x25344ab8535060e 0x12c41eb80510bb6 0x1042b080890252)))))) (q (q (q (q (q (w 0x220c00d8a270136 0x384022856d082e 0x118404d40098012 0x15b420b801b144e) (w 0xc9420a4051808a 0x90c37185430a32 0x11400480f5034e 0xd7a004c01b00a2)) (q (w 0x13041878317095e 0x1f541408197032a 0x2b5417a885300de 0x11622e8a270e0e) (w 0x4a407684af0b95 0x1bc3ea860f032e 0x2b540c882f510a6 0x289c20b80450ada))) (q (q (w 0x117422980090036 0x105c17a8006808b 0x2592004c009008a 0x2b5417a8281026a) (w 0x19ec0dd40458322 0x14622e845317a6 0x183c185855d0981 0x114c5e98ab104ce)) (q (w 0x2cca044c4ab08ba 0x4cc337872b0542 0x20ec0eb82ff05fa 0x129c005861f0137) (w 0x1e6205fc1e70026 0x4c04d40cb8016 0x12ac41580888137 0x2c3a5405180a2)))) (q (q (q (w 0x14651380510113 0x1c1c02882f50111 0x6ba028c0cb017e 0x6ac0ac4089823e) (w 0x123c2af860e817f 0xf340fd40cb85ea 0xb2444484c10c76 0x88c18740cf9016)) (q (w 0x24c03081af0da2 0xba049c11d017a 0x4c0ea854309aa 0x4bc41d8092805f) (w 0x94413f82f5082e 0x32c558863d05ea 0x2fc3b08791019e 0x24e229845d00a2))) (q (q (w 0x1b44031883b035d 0x24c05ec1110232 0x2fc3a58051017e 0x4c048409380a2) (w 0x79c02880930123 0x5a436840518126 0x1baa049c3cb07c2 0x146005805108c2)) (q (w 0x146028845f0f39 0x14205fc1bd09cd 0x27c43cc40518016 0x1d843c8806e8197) (w 0x63430f898a80df 0x2ccc1a880590606 0x1bc06581190da2 0x129c22885990f12))))) (q (q (q (q (w 0x1bac22f879d00a2 0x225a02cc01308c2 0x150c28c8143064a 0x1442cc87890386) (w 0x2c02c845f0f3a 0xfac1f8800e80a3 0x21ec2cf810080b3 0x4c0a6406f880a)) (q (w 0x144005877f0197 0x2864120800e819f 0x10bc24e8615039a 0x227c41381e681bb) (w 0xb2c405874b0026 0x16ec43d40e18f32 0x44c26386d11376 0x37424e80e10222))) (q (q (w 0x10bc06786eb08a2 0x146028800b0efe 0x1bac028846d0f39 0x295a028c00b019e) (w 0x117c3cd40cf83ca 0x804588820881bb 0xc9c07d40e185f6 0x104420a85eb07fe)) (q (w 0x40600981d281f7 0xa9a088c01305bd 0x4c0fa41138026 0x47e0098a9c8233) (w 0x262a094c0130265 0x4c356412f8026 0x516009853e8267 0xe420a5c01305c5)))) (q (q (q (w 0x4c051414d8026 0x4e00980f68147 0x59207bc1e70729 0x2420acc6eb00a2) (w 0xc0c3b1409183ce 0x213c0478067076a 0x41c42181ed01a6 0x4742518075005a)) (q (w 0x4444428128805b 0x26d4395806b019e 0x1b4441d8063005a 0x214c3ad879d02de) (w 0x4743a582f515be 0x79c04d402d82b2 0x189c3ce406382b2 0x144016806300cf))) (q (q (w 0xb630f877f0f32 0x18e06680a700c1 0x2f441d8093096d 0x144033815900a2) (w 0x24e0658158811f 0x1dfa04dc42f14c1 0x18ea016c02d011e 0xafc1ff832717a6)) (q (w 0x213440f8411082a 0x1d8402882f515aa 0x23e3cc877f0f22 0x128c21581790289) (w 0xf40c580e30696 0x23c3a5861f0b76 0x1e2444386d102b2 0x19c028877f0b32))))))) (q (q (q (q (q (q (w 0x1d2a01ec02d00a2 0x1e2407281c30242 0x3d201ec159007a 0xb601e802d00a2) (w 0xb43ce8adf0efd 0xd2c24d8214805b 0x24c016403d8b76 0x135405f402d8016)) (q (w 0x19e3a8879c80a3 0x18ea047c2330521 0x157404782f1106a 0x175443388fd0b8a) (w 0x96c115408f87be 0x16f40ea8185051a 0x17c173409383ce 0x1dcc19d813080bf))) (q (q (w 0xbfc11f40bd805a 0x2f41668066817f 0x1cc2f94067805a 0xb41168772817b) (w 0xb40be40cd8e96 0x5740de80ba819f 0x38c4b6878881c7 0x2ccc0c18287023e)) (q (w 0x1dcc09882cd03ce 0x18c06380cd005a 0x1dfc09580cd03ce 0x1e6406786eb00ce) (w 0x4e2031c0cd0126 0x189c4928767049e 0x1e443b08b330192 0xb43b9813107fa)))) (q (q (q (w 0x135456d836c818f 0x8cc02a83e30b7a 0x1e4c1d680c681c7 0x27c37585d5019a) (w 0x1dcc03187990262 0x26ec26640f5805a 0x1b4409e878f12fe 0x18643c9878901c6)) (q (w 0x27c375812b01ea 0x1e6406680670efe 0x1dcc098802700c6 0x33c375409f805a) (w 0x1a4122812c819f 0x17e053814500be 0x1e742ea84d7018d 0xb406680cf0ea2))) (q (q (w 0x27c1f484c70742 0x19c3bf80cf0256 0x2e1c3de87f280d3 0x1a418582ed021a) (w 0xb345b787890a06 0x1e74368823100aa 0x33c016812b0ea2 0x19c3bf8063013e)) (q (w 0x156447e4069819a 0x1e2428184d51176 0x16f4242849f16de 0x1e74368823100aa) (w 0x18c04f802d0ea2 0x15606680670efe 0xb3402a8ac100d1 0xb601687510f3a))))) (q (q (q (q (w 0x1e3c035816d1665 0xfd406780cd00be 0x27c033877f005a 0x8841f3402d8016) (w 0xfcc007405592a6 0x18e0bb871480bf 0x382033c2cd0215 0x1822034c251040e)) (q (w 0x23a04fc55b091e 0x289c166880f0956 0x18ea047c5d5013e 0x164c5a7405580aa) (w 0x53c2ed894a813f 0x25844a4806900b6 0x2f1c15f880a80b7 0xbd4109813500b6))) (q (q (w 0x6e202dc2511026 0x1d32063c6150be2 0x2a5c33d40cd93a6 0x45c55682db1382) (w 0xbd40558852819f 0x5bc242864a8157 0x36617a885301b2 0x2142070c1310ed9)) (q (w 0x1e7c4a680c1041e 0xb3403140e3927e 0x35616b80d480c7 0x4441208033001d) (w 0x3d630a8a1908f6 0x43c085c0930ee1 0x8c3ba41218b7a 0xfbc54a412983e6)))) (q (q (q (w 0x442ac800f0c1e 0x1bb427c887b0256 0xd444298a2b02de 0x1d3417a825101b2) (w 0x16ec26a8443018e 0x13c427c4011885e 0x214c09a816f0212 0x1d24063c2f514a6)) (q (w 0x16ec26a80110f1a 0x42c075873e8023 0x4263b88129144e 0xe5406582d90fc5) (w 0x1b6a085ca2701d6 0xcb4384818101ea 0x10bc3a1874d0c2a 0x92a07ac0910b76))) (q (q (w 0x4b6019821b057a 0x28b409680130dd9 0xd2c1a8887b001e 0x10bc08580f501b2) (w 0x1ba207ac1d50b76 0x3dc3a48a2d0196 0x1b22065c10901ea 0x20ec044841300f2)) (q (w 0x13c27f81350ef2 0xcb41ae835902a6 0x3643c086e10682 0x289c17a80eb145a) (w 0x1ddc048874103aa 0x13e08480cb0efa 0x1e60f388450519 0x1840f881eb0361)))))) (q (q (q (q (q (w 0xb942d582630bfa 0x16f40f386bd051a 0x1e436f847b030a 0x2d843ba85bd030a) (w 0x1dd40a881f30ed6 0x13c3b581f316c2 0x27ac1fd8b4e80c3 0x18407b87430b76)) (q (w 0x226513805a80f3 0x1e602780790322 0x218c06d83510449 0x6dc143824f0b5e) (w 0x15b40f381850552 0x24402d87408123 0x1de4030804f144e 0x42c008404f80f2))) (q (q (w 0x42402781bd0242 0xbb40f3829a8023 0x289c07581ff0e7e 0x6143468bb480c3) (w 0x13540de81e70b7a 0x1cfc3b6808880f3 0x13c008856d00f2 0x19e0de806680f3)) (q (w 0x1b6c4b38a9b0e11 0x3c1a880128113 0x4ac23d803d087e 0x19c3a680170112) (w 0x3dc2dd81bd085e 0x6f40c880c709aa 0x15b402784d50b76 0xba008c0790022)))) (q (q (q (w 0x5bc3be895f0be2 0x214c3c0805b0dc2 0x1de4513885b145a 0x43c3a084d5037a) (w 0x4402781f30b76 0x182008c02d0006 0x1daa00bc011116a 0x2ac0e1809d013e)) (q (w 0x1cd43ea88890286 0x3e407082f514a6 0xbe00881d5002e 0x8422e80690c75) (w 0x1dc400383df17a6 0x204c09a894d004e 0x38417a8a5314a2 0x289c017801701f2))) (q (q (w 0x4400d801104a2 0x2b7c0084017805a 0x221c09181468043 0x4645da84510352) (w 0x70430f85ab0b5e 0x1af40498287051a 0x3340f381850b7a 0x170421a802101f2)) (q (w 0xb400884a7002e 0x4601680110036 0x5e016885b0229 0x104c1b2826b0629) (w 0x2a9c20080410d02 0x130434887d9008a 0xbd442d8a2d0502 0x1d043bc825115aa))))) (q (q (q (q (w 0x240088417144e 0x24016401b805a 0x130c1d080148013 0x4410f8b048043) (w 0x16c40578132805f 0x1e0423e85c30b52 0x1664031800f0eee 0x289c5498035010e)) (q (w 0x21ac20b82791106 0xf6008884d0b7e 0x18ec5a681c30ef9 0x195c193845b008b) (w 0xb64384881f0f02 0x1ddc0a183b10d52 0x1d643a3802f0b2a 0xf437082cb1456))) (q (q (w 0x289c0048889109a 0x6c13c88830022 0x1504022403d882e 0xc9c0a1845b0eee) (w 0x94c42687590f02 0xbc138881f0b2a 0xb2c51582d90e12 0x82017c011144e)) (q (w 0xd4228847d08ea 0x16ac0c481328043 0x187a022c28b050e 0x11417f812f01ca) (w 0x1ddc03187810042 0x2a4c4268599006a 0x2401786e10192 0x9e42df8883007a)))) (q (q (q (w 0x4451385c10036 0x1862004c02d082e 0x1324263800f07de 0x10bc01685c111ae) (w 0x2c3400dc49d16ce 0x41c23c8b5d01de 0x1bc0248a5b002a 0xac04d8b67093a)) (q (w 0x10bc09580a7015a 0x64c1ca40158012 0xb400880090b82 0x6c22882428043) (w 0x10bc01085bf10f6 0x6e0048125002a 0x43454383c10f79 0xbe5a380e9156e))) (q (q (w 0x1640f480750479 0x2d4012802f0346 0x13443d85b1056a 0x6c01085bf168e) (w 0x4945b38015085e 0x70a004c009093a 0x2407c87d50286 0x54553831a802b)) (q (w 0xb408a80110ee2 0xeac41c40158012 0x20ac30787a50c06 0x542468a5305ea) (w 0x7cc08a801115aa 0x45442d802d0012 0x1dc200ac02d0012 0x86004801b8252)))))))) (q (q (q (q (q (q (w 0x5425380f9004e 0x2400b40158012 0x117402a4015802a 0x25345e98007057e) (w 0x294c17a80e70502 0x5408a8011144e 0x24016876d03e6 0x14cc0468a1a800f)) (q (w 0x5ec1d888510d02 0xa642ea845f04fa 0x289c3b68ad5000e 0x7cc00a81150022) (w 0xb4001802d0012 0xf741ea8054800f 0x46c2e985db1146 0x2a9c0a48681051e))) (q (q (w 0x25e423d86470faa 0xc3c20482bf0982 0x28b407c81750502 0x294c42982f50466) (w 0x54513876d10b6 0x4540038ad5094e 0xc01680110012 0x1c1405f4007805a)) (q (w 0xaf408884210d8e 0x47400481f30022 0x44513807e802b 0x55a00bc00903e6) (w 0x1784038814d0b06 0x1f5c2fe80c50b4e 0x962a180111776 0x44400a811f0179)))) (q (q (q (w 0x83200ac11d05ca 0xfb40e4811f01e2 0x9423e8bb300ea 0x40c05680151776) (w 0x47400b8147086a 0xb4004876d0b82 0x166418d40158a86 0x440038015002f)) (q (w 0x243ba8409005a 0x25c228818a802b 0xf7c5d6852b0b7a 0x187c3b88409144e) (w 0x7cc01680110b82 0x243ba876d002a 0xb40088017000e 0x240f981a70012))) (q (q (w 0x964918010802b 0x15340a284991765 0x5b4009402f8a9e 0x2eec02c8bb300d6) (w 0x512009c009005e 0xfac03a833d073a 0x13540098369093e 0x4e003812b015a)) (q (w 0x3cc349816d0055 0x1264082805901a6 0x44408f814500e6 0x940a3801305ca) (w 0x4ac2538021000e 0x5400487750812 0x440168009002e 0xe1422d80548027))))) (q (q (q (q (w 0x106c384881f030e 0xb2c1298759109a 0x129c01080131456 0x1db40088a27002a) (w 0x118c06a40138012 0x135c1668177101e 0x201c3b540158026 0xb340048011002a)) (q (w 0x5600481f30026 0x44166808f104d 0x7cc009876d000e 0x352003c0150012) (w 0x203c234817701fe 0x560098011059a 0x54119852f09a5 0x11a40bb833705e2))) (q (q (w 0xb34108880f08b2 0x445138007094e 0x4c2f380090eda 0x102a003c02d0006) (w 0x1c12f40099392 0x1c14b89b88023 0x9fc0b887968027 0x289c33d8aa90506)) (q (w 0x5620180d70656 0x40200bc00703ed 0xa940bf811304ee 0x1c02e807b0176) (w 0x84058802a8043 0x372010c0070152 0x179c40789cb03a2 0xb60038136804b)))) (q (q (q (w 0xe1a017c00704e5 0x8bc428856105a2 0x1c036845f12de 0x33c54c4035944e) (w 0x26dc080403d822e 0xb6c56e8008808b 0x12608b80cf155a 0x124026c02d0db5)) (q (w 0x15940898044809f 0x70c0b185f103c2 0xd600380350a86 0x1b404a81370db5) (w 0x122022c007144e 0xb436d88af0ac2 0xbc51380350e8a 0x1db401e83e4806b))) (q (q (w 0xbc51380350e7e 0x25cc0604035800e 0x12622f8851127e 0xb0c07180dd01f5) (w 0x1754012899b024e 0x1b421484d705ea 0xe1a012c007144e 0x2eb413481b308a2)) (q (w 0x2f4c187805587be 0xf43748233172e 0x94253861f005a 0xbc17a8429144e) (w 0x156c0274025806a 0x1d143a482331596 0xd40178a27004a 0x105c0688114804b)))))) (q (q (q (q (w 0x3443a54035804a 0x960058025006a 0x174201ac0070511 0x9c011403d8866) (w 0x4c080856503c2 0x1c01c806d0c2a 0x8e00380a88027 0x972027c0070161)) (q (w 0x1c0b34059800e 0x17600382a280b7 0x6fa030c0070225 0x1c0b04063800e) (w 0x1a6003814a80cf 0xfa035c00705f1 0x1c006403f800e 0x1be0038338801b))) (q (q (w 0x1b2038c007067d 0x1c051406d800e 0x1d6003834e80e7 0xa5201cc0070071) (w 0x1c0324079800e 0x1ee003808480cb 0xae203fc00702bd 0x1c0f04085800e)) (q (w 0x226003815a810f 0xa12046c00704c1 0xbd41a34007800e 0x24650f83ba811f) (w 0x24d201ec0650079 0x15642b2860b00c2 0x1962a180870be2 0x180c00881f90201)))) (q (w 0x14ac2a2843b001e 0x49c2ac83af00de 0x1b42ea893f1096 0x110c2dd82f500ca) (w 0x1df40f984d50072 0xb4409f400f804a 0x20843cf893f0586 0x23))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,991319),(2,16711860348),(3,16510337207),(4,67128163962743809989046682796995977245),(5,249),(6,1876151),(7,1031447472184885303),(8,4612190479864199364654),(9,132506520920188),(10,2150150843130512133527098328686614),(11,1515560),(12,855785096552177704),(13,963838497495187542),(15,37936372719621),(16,9445872504000713359400),(17,147),(18,15369420897),(19,2072663),(20,136349911851128),(21,9798992004),(22,157),(23,1876008),(24,963856090553565245),(25,1139543211977056444),(26,1044961020249309348),(30,136905372770529),(31,9335083949871146320005),(32,753683),(34,138550679707702),(36,4612194978517635055678),(37,1008923974744916054),(38,12214255644),(39,133),(40,129757741350952),(42,2854839769944739367907883060307758827870429217),(44,1499315),(45,15369281669),(46,103366442541220),(47,1085487370991157393),(48,16980091054),(49,37480611392548597035008028),(51,103366442500229),(52,1153060609002799278),(53,1556663),(54,2064508),(56,118209849516198),(57,16510410935),(58,14362394710),(59,2150079035656135283372299070357508),(60,1515703),(61,15369281576),(62,4161118240),(63,1499169),(64,1139536065151549495),(65,3911137633424411607046),(66,16510279855),(68,139100503253032),(70,118209782013992),(71,51130982072349),(72,136353804419197),(74,68725986836509),(76,6510272544),(80,122105418770077888763133981),(82,2474716443951557249836198843138103),(89,122060287959172),(96,37783101327077308130410554),(103,1824016129711423517),(111,67103426606785558652010638),(118,33854018531760832929873966),(124,16913186940),(126,5839118391),(138,117659958976566),(143,12819292332),(152,1015895),(157,14497276111),(160,72846340952475784269037701),(170,563011532850913302),(181,1026915284114505769),(193,100616522227752),(199,98530627498903811488022534),(200,876630),(204,972878685320396840),(206,77379554490037280816373793),(214,8389607453),(222,15638241320),(229,8389255236),(230,9335137992517187469517),(232,68727060529207),(243,12416639016),(264,1135024761089998908),(268,74961370629289953597628457),(276,68722496970784),(283,15033172055),(285,309517049897614463419134779408),(286,139103322218702),(291,633898146196763218805878522016),(292,819740901672493110),(306,117658214146076),(314,20771337609744868921481371175398768672),(323,104465954168998),(341,33539064520742),(365,53332421115933),(409,2535581006945598112343154783273004),(411,309517049897745089800708833342),(435,15053020595190753755202),(441,4612194985665668923458),(449,1842040974185308206),(451,269902968493020949617033273388),(472,1842030525603495980),(482,9445746394409080692769),(483,14362280022),(492,68723168116765),(508,11073790050),(529,122060287959238),(545,132506520838351),(577,6510329885),(604,9335178524913900683425),(606,2150098843603716486599099780579332),(607,9194741830),(609,58280290926598),(639,6778658893),(658,454916894853013536),(659,68727664844845),(663,68727060684848),(664,7382458423),(704,8389533797),(726,123709488226502),(763,309519166071403799054708613166),(781,309517049787010571166598676524),(794,3350793),(804,753669),(812,7583948841),(820,25994340339658275512434692),(829,14942340130748496445506),(832,27381235811),(860,8254840870),(936,139104865665144),(941,62128917037073),(975,8389378110),(978,6308913214),(996,8188051511),(1031,8389361724),(1033,3691397158),(1040,4612190479864199364668),(1043,62126433837088),(1061,8389378103),(1064,8389492828),(1070,8855464076159572877366),(1077,135254628827351),(1078,827484),(1084,125356539945014),(1085,1108009218089877719),(1089,7181353014),(1095,6778650694),(1111,819740900598718518),(1114,68725987008567),(1133,12684894270),(1143,827428),(1146,15101255887),(1149,972878685790273671),(1156,62128917086216),(1169,125901665017873),(1182,62126433951785),(1183,8389509182),(1190,6510305342),(1191,138003206561990),(1192,8892357587952733921380),(1197,6510305312),(1200,3691388975),(1205,6510190624),(1211,6308634671),(1216,8389435469),(1219,770107),(1224,1026940575633997924),(1229,67076719501374),(1248,14942340134597927993410),(1262,53331616104480),(1292,9445872500154771898583),(1299,67),(1340,53330475188253),(1362,8389492796),(1368,15053020599040051101762),(1372,123709958054086),(1377,68723637747741),(1384,67077793103919),(1390,3154452512),(1412,110016824881920224040419396),(1418,68727664771117),(1447,827474),(1459,15101255878),(1482,8389353540),(1483,62126568210473),(1484,8389435483),(1494,62129655382057),(1503,68727060545581),(1513,62128917176382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2691904 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x21ac059805b0281 0x110c281842f093a 0xb401840398b76 0xc63b682f51042) (w 0xe401e802d0121 0xd2009c00f0026 0x1440de80210bea 0x2ca010c07b002e)) (q (w 0x135424e887b007e 0x10bc09d85bb085e 0x3c0018771006b 0xfe009800b0f32) (w 0x1214028c04f0165 0x10bc01f806d1096 0x2c3cc80030ee2 0x1832007c00f0026))) (q (q (w 0x1d22009c5db086e 0x3c01287410072 0x45401e874a8073 0x3c3a087490072) (w 0x166c25e400f804a 0xb0432484110082 0xb4370808f059e 0x1b40108233172e)) (q (w 0xbd40078779144e 0x8ec1874021804a 0x74401789230466 0x8449f855d177e) (w 0x943bc800f05ea 0xd603680350043 0xbd40b886b915a1 0x14c00f818e8073)))) (q (q (q (w 0x167412c80770002 0x1a045d680c1087a 0xb0c1c1819d0cf2 0x12145cb8bbf061e) (w 0x1e7c297851d0aba 0x135c2e0893f0c32 0x8420b856d144e 0xbc11982f50bce)) (q (w 0x600780350baa 0xf64005802d0dd5 0xd401782330002 0x143a84001801e) (w 0xb4132400581f2 0x7c04784c2803f 0x7e32c823302ea 0x14c12c81dd00ed))) (q (q (w 0x67c409819b0556 0xe417a8b97003e 0x4017800f0466 0x43b980010eda) (w 0x186c041840e803f 0x17541fe80390f92 0xb0c05b80b901fa 0x3c3c88a2705a2)) (q (w 0x43a880f9005e 0x103a010c01f0006 0x8401c80150c36 0x3f449e82c305a2) (w 0x1e4407c83fd05ea 0x289c00f80030ea2 0x2c007802f0002 0x3e21780508003))))) (q (q (q (q (w 0x43a08015893a 0x6b436d401f804a 0x45400285d5005a 0xaa000c001003e) (w 0x1b82002c04f0046 0xb4014401f805a 0x22c1f6805e8043 0x60068000804b)) (q (w 0x45c06780a114f1 0x3b4298400d85ea 0x34371402980c6 0x2584014402f8002) (w 0xc3403e896b13ba 0x3417a894d061e 0x12ac3d24029865a 0xbc014886d169e))) (q (q (w 0xe1a014c2f5005a 0x117c58a85eb1336 0x289c0c880290baa 0x2c24207402985ea) (w 0x13fc33d86a710f2 0xb6c24184b7091e 0xb445786db022e 0xa43a180450bce)) (q (w 0xa60008a270322 0x1e92017c02d0dc5 0x4c5a78593014a 0xcda009c2f508d6) (w 0x4c00f40359302 0x43bc877710da 0x7e5cc80348027 0xa4009c0130e81)))) (q (q (q (w 0x744774029944e 0x2ac401d863500ae 0xcb4436888f1212 0xb41ef800d0dc6) (w 0xbd43ad8bd30322 0x15403640358002 0x8cc5cb8049061e 0x289c2b6861f006a)) (q (w 0x25340148bd30322 0xb4124403585ea 0x289c0098029006a 0xa622e85248027) (w 0x1e7c4bb81d900c5 0xc3c18689870906 0x16fc02c828b05da 0x234002403580fe))) (q (q (w 0xd603c8034800b 0x8a440782c304e9 0x101406f403b88be 0x10ac02381c50186) (w 0x174015816b0846 0x8c030804f00e6 0x16fc03c808500e2 0xec036803d8002)) (q (w 0xb401a8485091e 0x289c0028add12b6 0x4c13c888300fe 0x7bc2508024806b) (w 0xac0b58043008e 0xf4011806700ba 0xb43708ac300da 0x8c415e877d0d92)))))) (q (q (q (q (q (w 0xc3c186821d0466 0x1c03882ed000a 0x1fc2df805900f2 0x1600980350002) (w 0x1d3c016800d0dbd 0x3600287690eda 0x47c143818300e9 0x1b7c04a806d0112)) (q (w 0x4e3a78079005a 0x12c24789c10011 0x2b74014802d0dbe 0x1db43b5874f0026) (w 0x43b4807f12b6 0x2c002800d0e7e 0x1445a8131000b 0x1d2c03f80988013))) (q (q (w 0x2600480050006 0x22006c1e70031 0x8dc00240098016 0x236c01940058012) (w 0x8f44c88951099e 0x185421788f51432 0x1e1c00282f50002 0x8f2004c0010ed6)) (q (w 0x21403480730b5a 0x1d0c2df80050c2a 0x1e1c3c5876b0012 0x43c580270002) (w 0x2084169802e8013 0x243c1875505ea 0x2b0c01740138002 0x16fc00382ed00fe)))) (q (q (q (w 0x4c3a180090002 0x2600180010ed6 0x4004800b0f11 0x49401181988013) (w 0x14009c42f002e 0x185450c8246802f 0x5600a80048033 0x6e00284a70036)) (q (w 0x127409281cd0031 0x129c00f4019885e 0x963b6801f800a 0x36176800d00e9) (w 0xc408a8009004a 0x5e00d8a27002e 0x204c00e80370cd1 0x87c0b8819f0336))) (q (q (w 0x289c17a801102aa 0x2400ec1910036 0x7e0c8801e804b 0x26040e58b9506cd) (w 0xbdc17883b110f2 0x6442ea8527003e 0xbb400840278002 0x1fc2df8add000e)) (q (w 0x6c5138025004e 0x4600480170322 0x5e004801d002d 0x45400f82ed00d5) (w 0x245138011002e 0x643cc40098036 0x46002806d0016 0xf1c008800b0041))))) (q (q (q (q (w 0x12fc10c40098012 0x5e00180088023 0x5c00480210261 0x5e00080808013) (w 0x5a004c00b0011 0x1340368005002a 0x19240208076802b 0x23c0c882cf0582)) (q (w 0x8cc17a8039172e 0x1400b80130012 0x2ca00ac01500da 0x4c5b383410022) (w 0x1cfc24e8125085e 0x400280150e86 0x203c1e2830c8023 0x12009c0050f3e))) (q (q (w 0xbd43cf8485001e 0x562ae85f6801f 0x14b449f821110a2 0xbd4007876b0eda) (w 0x2400885e7144e 0x54552400f8002 0x220c42e885106e6 0x4451380090ada)) (q (w 0x23ea007c00f0002 0xac55c894f0972 0x1c4030804f00e6 0x10bc2df80850046) (w 0xfe2008c079000a 0xaf4209805d0b2e 0x209c0064017865a 0x1fc0048017061a)))) (q (q (q (w 0x3c008876b00f2 0xccc371400d8002 0xb0c168855d0ab6 0xbb4009893f05a6) (w 0x10bc2df8007005a 0x160008009000a 0x844428801506e5 0x289c004876b0a5a)) (q (w 0x1b400782791106 0x1b40028001001a 0x9e4441800d0c32 0x289c004856d001e) (w 0x1e09880058016 0x1e22001c0030009 0x1c00480030b02 0xb0002))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u51 := (R u115 Z2594 115)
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
  have u151 := (R Z3536 u205 205)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2691904 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1141 21),(R u57 (R u42 Z2074 42) 57),(R u63 Z3225 63)⟩,⟨(R Z379 u136 136),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2378 u106 106),Z3666⟩,⟨(R u79 Z764 79),(R (R Z1601 u96 96) u127 127),(R u115 Z2646 115),Z4000⟩,⟨(R u115 Z969 115),(R u37 Z1907 37),Z2900,Z4139⟩⟩,⟨⟨(R u1 Z45 1),Z1189,Z2207,Z3317⟩,⟨(R u74 (R u65 Z441 65) 74),Z1435,(R u79 Z2421 79),Z3810⟩,⟨(R u79 Z807 79),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2720 21) 37),Z4030⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1958,(R u121 Z2936 121),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z104 1),Z1220,(R Z2299 u173 173),Z3447⟩,⟨(R u76 (R u74 Z603 74) 76),(R u32 Z1503 32),Z2480,Z3901⟩,⟨(R u85 (R u65 Z875 65) 85),Z1765,Z2778,Z4056⟩,⟨(R u85 Z1060 85),(R u101 Z1997 101),Z3052,(R u85 Z1060 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u121 Z1274 121),(R u42 Z2342 42),Z3519⟩,⟨Z671,Z1544,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3952⟩,⟨Z925,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R Z2829 u51 51),Z4097⟩,⟨(R u21 Z1083 21),(R u36 Z2029 36),(R u121 Z3138 121),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1154 u151 151),(R u121 Z2109 121),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z401,Z1389,(R u63 Z2385 63),Z3690⟩,⟨(R u79 (R Z773 u75 75) 79),(R u32 Z1620 32),(R u115 Z2678 115),Z4010⟩,⟨Z979,(R u37 Z1913 37),Z2907,Z4145⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R u32 Z1193 32),(R Z2221 u75 75),Z3321⟩,⟨(R u76 (R u74 Z488 74) 76),(R u21 Z1449 21),Z2437,Z3817⟩,⟨(R u76 Z814 76),(R u36 Z1724 36),(R u101 (R u85 Z2746 85) 101),Z4036⟩,⟨Z1025,(R u37 Z1969 37),(R u121 Z2940 121),Z1025⟩⟩,⟨⟨(R u65 Z127 65),(R Z1229 u96 96),(R u101 Z2317 101),Z3475⟩,⟨(R u76 (R u74 Z607 74) 76),(R u32 Z1511 32),Z2484,Z3909⟩,⟨Z897,(R Z1791 u51 51),Z2793,Z4061⟩,⟨(R u85 Z1065 85),Z2009,(R Z3099 u122 122),(R u85 Z1065 85)⟩⟩,⟨⟨Z287,Z1288,(R u42 Z2346 42),Z3525⟩,⟨(R (R Z692 u10 10) u142 142),(R Z1548 u96 96),(R Z2591 u122 122),Z3957⟩,⟨Z930,(R u101 Z1889 101),(R u115 Z2851 115),Z4124⟩,⟨(R u85 Z1105 85),Z2045,Z3178,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1166 85),(R (R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58) u170 170),Z3301⟩,⟨Z405,(R Z1393 u75 75),(R u63 Z2394 63),Z3749⟩,⟨Z777,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2686,Z4018⟩,⟨Z983,(R u101 Z1935 101),(R u57 Z2923 57),Z4156⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u32 Z1199 32),(R u76 Z2259 76),Z3327⟩,⟨(R u76 (R u74 Z499 74) 76),(R u85 Z1482 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3824⟩,⟨Z830,(R u36 Z1728 36),Z2766,Z4042⟩,⟨Z1036,(R u37 Z1974 37),(R u121 Z2944 121),Z1036⟩⟩,⟨⟨(R u36 Z151 36),(R u57 Z1239 57),Z2329,Z3495⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1515 32),Z2488,Z3915⟩,⟨Z901,(R u115 Z1811 115),Z2798,Z4084⟩,⟨(R u85 Z1073 85),(R u36 Z2018 36),(R Z3104 u122 122),(R u85 Z1073 85)⟩⟩,⟨⟨Z332,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2358,Z3613⟩,⟨(R u74 Z704 74),(R u63 (R u32 Z1557 32) 63),(R u115 Z2626 115),Z3983⟩,⟨Z941,(R u101 Z1894 101),Z2863,Z4129⟩,⟨(R u85 Z1109 85),Z2052,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1170 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3312 u96 96) u127 127)⟩,⟨(R u1 Z423 1),(R u76 Z1428 76),(R u79 Z2412 79),Z3767⟩,⟨(R u32 Z797 32),(R u37 (R u1 Z1677 1) 37),Z2700,Z4025⟩,⟨Z1001,(R u101 Z1939 101),(R u57 Z2927 57),Z4162⟩⟩,⟨⟨(R u1 Z91 1),Z1205,(R u37 Z2281 37),Z3427⟩,⟨Z532,(R u85 Z1493 85),Z2465,Z3868⟩,⟨(R u21 (R u1 Z849 1) 21),Z1757,Z2771,Z4047⟩,⟨Z1041,(R u101 Z1987 101),(R u121 Z3029 121),Z1041⟩⟩,⟨⟨(R u76 Z172 76),(R u57 Z1251 57),(R u42 Z2335 42),Z3503⟩,⟨Z651,Z1519,Z2551,Z3944⟩,⟨Z908,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2806,Z4092⟩,⟨(R u21 Z1078 21),(R u36 Z2023 36),(R u57 Z3112 57),(R u21 Z1078 21)⟩⟩,⟨⟨(R u79 Z343 79),Z1341,Z2370,Z3651⟩,⟨(R u74 Z715 74),(R u63 Z1566 63),(R u115 Z2642 115),Z3990⟩,⟨(R Z959 u51 51),(R u101 Z1901 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4135⟩,⟨Z1129,(R Z2060 u100 100),(R Z3206 u122 122),Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1142 21),(R u57 Z2076 57),(R u63 Z3226 63)⟩,⟨Z386,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2381 u106 106),Z3668⟩,⟨(R u79 Z766 79),(R u32 Z1608 32),(R u115 Z2674 115),Z4002⟩,⟨Z970,(R u37 Z1908 37),Z2902,Z4142⟩⟩,⟨⟨(R u65 Z62 65),(R u32 Z1190 32),(R Z2218 u75 75),Z3318⟩,⟨(R u65 Z449 65),(R u76 Z1436 76),(R u79 Z2426 79),Z3811⟩,⟨(R u79 (R u76 Z808 76) 79),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101),Z4031⟩,⟨Z1016,(R u37 Z1959 37),(R u121 Z2937 121),Z1016⟩⟩,⟨⟨(R u65 Z117 65),Z1221,(R u101 Z2304 101),Z3449⟩,⟨(R u76 (R u74 Z604 74) 76),(R u32 Z1504 32),Z2481,Z3902⟩,⟨Z883,(R u36 Z1770 36),Z2790,Z4057⟩,⟨(R u85 Z1061 85),(R u101 Z1998 101),Z3087,(R u85 Z1061 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u121 Z1277 121),Z2343,Z3521⟩,⟨Z681,Z1545,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3953⟩,⟨Z927,(R u37 Z1873 37),(R u115 Z2838 115),Z4098⟩,⟨(R u21 Z1085 21),(R u36 Z2030 36),(R u121 Z3150 121),(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1156 85),(R Z2112 u106 106),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z402,(R Z1390 u75 75),Z2387,Z3742⟩,⟨(R u79 Z774 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u115 Z2680 115),Z4012⟩,⟨(R u115 Z980 115),(R u101 Z1932 101),Z2908,Z4146⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1196 32),(R Z2222 u75 75),Z3322⟩,⟨(R u74 Z491 74),(R u21 Z1452 21),Z2439,Z3820⟩,⟨(R u76 Z816 76),(R u36 Z1725 36),Z2753,Z4037⟩,⟨Z1028,(R u37 Z1970 37),(R u121 Z2941 121),Z1028⟩⟩,⟨⟨(R u65 Z130 65),(R Z1230 u96 96),(R u101 Z2320 101),Z3488⟩,⟨(R u76 Z610 76),(R u32 Z1512 32),Z2485,Z3910⟩,⟨Z898,(R u115 Z1808 115),Z2794,Z4062⟩,⟨(R u85 Z1066 85),Z2011,(R Z3100 u122 122),(R u85 Z1066 85)⟩⟩,⟨⟨Z288,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u42 Z2347 42),Z3545⟩,⟨(R (R Z694 u10 10) u142 142),(R Z1550 u96 96),(R Z2592 u122 122),Z3958⟩,⟨Z932,(R u101 Z1890 101),(R Z2856 u127 127),Z4125⟩,⟨(R u85 Z1106 85),Z2046,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1167 85),(R (R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58) u170 170),Z3302⟩,⟨Z406,Z1422,(R u63 Z2399 63),Z3752⟩,⟨(R u32 Z791 32),Z1659,Z2688,Z4020⟩,⟨Z989,(R u101 Z1936 101),(R u57 Z2924 57),Z4157⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1200 32),(R u76 Z2268 76),Z3328⟩,⟨(R u74 Z502 74),(R u85 Z1487 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3825⟩,⟨(R u21 (R u1 Z836 1) 21),(R u42 Z1729 42),Z2767,Z4044⟩,⟨Z1037,(R Z1983 u167 167),(R (R u121 Z2945 121) u122 122),Z1037⟩⟩,⟨⟨(R u36 Z157 36),(R u57 Z1242 57),(R u42 Z2330 42),Z3496⟩,⟨(R u79 Z645 79),(R u32 Z1516 32),(R Z2511 u51 51),Z3916⟩,⟨Z903,(R Z1813 u100 100),Z2799,Z4086⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2019,Z3105,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1325,Z2359,Z3644⟩,⟨Z705,(R u32 Z1558 32),(R u115 Z2630 115),Z3984⟩,⟨Z942,(R u101 Z1895 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4130⟩,⟨(R u85 Z1110 85),Z2053,Z3186,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1171 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3313 u96 96) u127 127)⟩,⟨(R (R Z429 u10 10) u137 137),Z1429,Z2413,Z3769⟩,⟨(R (R Z799 u12 12) u15 15),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37),Z4026⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1940 101),(R u57 Z2928 57),Z4163⟩⟩,⟨⟨(R u1 Z92 1),Z1214,(R u37 Z2284 37),Z3428⟩,⟨(R (R Z533 u12 12) u15 15),Z1496,Z2467,Z3896⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1759 u100 100) u106 106),Z2774,Z4048⟩,⟨(R u21 Z1044 21),(R u101 Z1988 101),(R u121 (R u115 Z3039 115) 121),(R u21 Z1044 21)⟩⟩,⟨⟨Z173,Z1256,(R u42 Z2336 42),Z3505⟩,⟨Z654,Z1525,Z2560,Z3945⟩,⟨Z920,(R (R (R u36 Z1841 36) u52 52) u164 164),(R u63 Z2814 63),Z4093⟩,⟨(R u21 Z1080 21),Z2025,(R u63 (R u57 Z3117 57) 63),(R u21 Z1080 21)⟩⟩,⟨⟨(R u79 Z346 79),Z1355,Z2371,Z3661⟩,⟨Z717,(R u63 Z1571 63),(R u115 Z2643 115),Z3991⟩,⟨(R Z962 u51 51),(R u101 (R Z1904 u69 69) 101),Z2887,Z4136⟩,⟨(R u21 Z1130 21),Z2064,(R Z3207 u122 122),(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1143 21),(R u121 Z2102 121),(R u63 Z3227 63)⟩,⟨Z392,Z1378,Z2382,Z3670⟩,⟨(R u79 (R Z771 u75 75) 79),(R u32 Z1609 32),(R u115 Z2675 115),Z4007⟩,⟨(R u115 Z971 115),(R u37 Z1910 37),Z2903,Z4143⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),(R u32 Z1191 32),(R Z2219 u75 75),Z3319⟩,⟨(R u65 Z450 65),(R u76 Z1440 76),(R Z2429 u127 127),Z3813⟩,⟨(R u79 (R u76 Z810 76) 79),Z1712,(R u101 (R u85 Z2742 85) 101),Z4032⟩,⟨Z1020,(R u37 Z1960 37),(R u121 Z2938 121),Z1020⟩⟩,⟨⟨(R u65 Z118 65),Z1224,(R u101 Z2307 101),Z3470⟩,⟨(R u76 (R u74 Z605 74) 76),Z1506,Z2482,Z3905⟩,⟨Z894,(R u36 Z1772 36),Z2791,Z4059⟩,⟨(R u85 Z1062 85),(R u101 Z1999 101),Z3095,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z190 u100 100),(R u121 Z1280 121),Z2344,Z3522⟩,⟨Z687,Z1546,(R Z2588 u122 122),Z3955⟩,⟨Z928,(R u37 Z1879 37),(R u115 Z2839 115),Z4099⟩,⟨(R u85 Z1103 85),Z2031,(R Z3155 u127 127),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1157 85),(R u42 Z2122 42),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z403,(R Z1391 u75 75),(R u63 Z2388 63),Z3746⟩,⟨(R u79 (R Z775 u75 75) 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u115 Z2682 115),Z4014⟩,⟨(R u115 Z981 115),(R u101 Z1933 101),Z2909,Z4154⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1197 32),Z2255,Z3325⟩,⟨(R u76 (R u74 Z496 74) 76),(R u85 Z1475 85),Z2444,Z3821⟩,⟨Z818,(R u42 (R u36 Z1726 36) 42),Z2764,Z4040⟩,⟨Z1033,(R u37 Z1971 37),(R u121 Z2942 121),Z1033⟩⟩,⟨⟨(R Z139 u75 75),(R Z1232 u96 96),(R u101 Z2322 101),Z3489⟩,⟨(R u76 (R Z616 u75 75) 76),(R u32 Z1513 32),Z2486,Z3913⟩,⟨Z899,Z1809,Z2796,Z4063⟩,⟨(R u85 Z1068 85),(R u36 Z2016 36),(R Z3101 u122 122),(R u85 Z1068 85)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u42 Z2348 42),Z3560⟩,⟨(R u74 Z702 74),Z1553,(R Z2593 u122 122),Z3959⟩,⟨Z934,(R u101 Z1891 101),Z2859,Z4127⟩,⟨(R u85 Z1107 85),Z2047,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1168 85),(R (R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58) u170 170),Z3304⟩,⟨(R u1 Z420 1),(R u76 Z1423 76),(R Z2404 u15 15),Z3756⟩,⟨Z792,(R u37 (R u1 Z1666 1) 37),Z2691,Z4021⟩,⟨Z990,(R u101 Z1937 101),(R u57 Z2925 57),Z4158⟩⟩,⟨⟨Z88,Z1201,(R (R Z2270 u100 100) u106 106),Z3359⟩,⟨(R (R u74 Z510 74) u106 106),(R u85 Z1488 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u21 (R u1 Z842 1) 21),(R u42 Z1730 42),Z2768,Z4045⟩,⟨Z1039,(R u101 Z1985 101),(R u121 (R u115 Z3027 115) 121),Z1039⟩⟩,⟨⟨(R u36 Z160 36),(R u57 Z1245 57),Z2332,Z3500⟩,⟨(R u79 Z647 79),Z1517,(R u121 (R u115 Z2516 115) 121),Z3942⟩,⟨Z904,(R u36 Z1822 36),Z2802,Z4087⟩,⟨Z1076,Z2021,(R u63 (R u57 Z3106 57) 63),Z1076⟩⟩,⟨⟨(R u79 Z335 79),(R u74 Z1328 74),Z2365,Z3645⟩,⟨Z706,(R u63 (R u32 Z1560 32) 63),(R u115 Z2636 115),Z3985⟩,⟨Z944,(R u101 Z1896 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4131⟩,⟨(R u85 Z1111 85),Z2057,Z3199,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1182,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3314 u96 96) u127 127)⟩,⟨(R u74 (R u65 Z437 65) 74),(R u76 Z1430 76),(R u79 Z2415 79),Z3773⟩,⟨(R u79 (R u76 Z804 76) 79),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),Z4028⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1941 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4165⟩⟩,⟨⟨(R u1 Z102 1),Z1215,(R u37 Z2287 37),Z3430⟩,⟨(R (R Z534 u12 12) u15 15),Z1500,Z2469,Z3899⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1760 u100 100) u106 106),Z2776,Z4052⟩,⟨(R u21 Z1046 21),(R u101 Z1995 101),(R u121 (R u115 Z3040 115) 121),(R u21 Z1046 21)⟩⟩,⟨⟨(R u76 Z175 76),(R u121 Z1265 121),(R u42 Z2340 42),Z3506⟩,⟨(R u79 Z660 79),Z1533,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3948⟩,⟨Z922,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u63 Z2815 63),Z4094⟩,⟨(R u21 Z1081 21),Z2027,(R u63 (R u57 Z3118 57) 63),(R u21 Z1081 21)⟩⟩,⟨⟨(R Z349 u69 69),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2375,Z3663⟩,⟨Z721,(R u79 Z1591 79),(R u115 Z2644 115),Z3992⟩,⟨Z967,Z1905,Z2893,Z4137⟩,⟨(R u21 Z1131 21),(R u57 (R u42 Z2067 42) 57),(R Z3209 u122 122),(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1144 21),(R u121 Z2106 121),(R u63 Z3231 63)⟩,⟨Z400,(R Z1388 u75 75),Z2383,Z3689⟩,⟨(R u79 (R Z772 u75 75) 79),(R u32 Z1614 32),(R u115 Z2677 115),Z4008⟩,⟨(R u115 Z972 115),(R u37 Z1911 37),Z2906,Z4144⟩⟩,⟨⟨(R u65 Z64 65),Z1192,(R Z2220 u75 75),Z3320⟩,⟨(R u76 (R u74 Z486 74) 76),(R Z1442 u96 96),Z2435,Z3816⟩,⟨(R u79 Z812 79),(R u42 (R u36 Z1723 36) 42),(R u101 (R u85 Z2745 85) 101),Z4034⟩,⟨Z1022,(R u37 Z1961 37),(R u121 Z2939 121),Z1022⟩⟩,⟨⟨(R u65 Z126 65),Z1227,(R u101 Z2316 101),Z3473⟩,⟨(R u76 (R u74 Z606 74) 76),Z1507,Z2483,Z3908⟩,⟨Z896,(R u36 Z1774 36),Z2792,Z4060⟩,⟨(R u85 Z1064 85),(R u101 Z2000 101),Z3096,(R u85 Z1064 85)⟩⟩,⟨⟨Z284,Z1282,Z2345,Z3524⟩,⟨Z691,(R Z1547 u96 96),(R Z2589 u122 122),Z3956⟩,⟨Z929,(R u37 (R Z1888 u5 5) 37),Z2842,Z4100⟩,⟨(R u85 Z1104 85),Z2035,Z3158,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1159 85),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z404,(R Z1392 u75 75),(R u63 Z2390 63),Z3747⟩,⟨(R u79 (R Z776 u75 75) 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2684,Z4017⟩,⟨(R u115 Z982 115),(R u101 Z1934 101),Z2911,Z4155⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1198,(R u76 Z2256 76),Z3326⟩,⟨(R u76 (R u74 Z497 74) 76),(R u85 Z1481 85),Z2450,Z3823⟩,⟨(R u76 Z821 76),(R u42 (R u36 Z1727 36) 42),Z2765,Z4041⟩,⟨Z1034,(R u37 Z1972 37),(R u121 Z2943 121),Z1034⟩⟩,⟨⟨Z141,Z1235,Z2325,Z3491⟩,⟨(R (R Z642 u5 5) u15 15),(R u32 Z1514 32),Z2487,Z3914⟩,⟨Z900,(R u115 Z1810 115),Z2797,Z4083⟩,⟨(R u85 Z1069 85),(R u36 Z2017 36),(R Z3102 u122 122),(R u85 Z1069 85)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2353,Z3602⟩,⟨(R u74 Z703 74),(R u32 Z1554 32),(R u115 Z2625 115),Z3982⟩,⟨Z936,(R u101 Z1892 101),Z2862,Z4128⟩,⟨(R u85 Z1108 85),Z2051,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1169 85),Z2170,Z3307⟩,⟨(R u1 Z421 1),Z1424,Z2409,Z3765⟩,⟨(R u32 Z793 32),(R u37 (R u1 Z1672 1) 37),(R Z2699 u100 100),Z4024⟩,⟨Z992,(R u101 Z1938 101),(R u57 Z2926 57),Z4159⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1202 32),(R u37 Z2278 37),Z3424⟩,⟨Z528,(R u85 Z1490 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3866⟩,⟨(R u21 (R u1 Z847 1) 21),(R u42 Z1732 42),Z2770,Z4046⟩,⟨Z1040,(R u101 Z1986 101),(R u121 Z3028 121),Z1040⟩⟩,⟨⟨(R Z162 u12 12),(R u57 Z1248 57),Z2333,Z3501⟩,⟨(R u79 Z648 79),Z1518,Z2541,Z3943⟩,⟨Z906,(R u36 Z1831 36),Z2803,Z4088⟩,⟨(R u21 Z1077 21),(R u36 Z2022 36),(R u57 Z3111 57),(R u21 Z1077 21)⟩⟩,⟨⟨Z336,(R Z1336 u122 122),Z2369,Z3649⟩,⟨Z707,(R u63 (R u32 Z1562 32) 63),(R u115 Z2641 115),Z3986⟩,⟨Z953,(R u101 Z1898 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4133⟩,⟨(R u85 Z1112 85),(R Z2058 u100 100),(R Z3205 u122 122),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1187 32),Z2201,(R (R Z3315 u96 96) u127 127)⟩,⟨(R u74 (R u65 Z440 65) 74),(R u76 Z1434 76),(R u79 Z2417 79),Z3774⟩,⟨(R u79 Z805 79),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37),Z4029⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1957,(R u121 Z2935 121),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z103 1),Z1218,(R u37 Z2290 37),Z3446⟩,⟨(R (R Z537 u12 12) u15 15),(R u32 Z1501 32),Z2471,Z3900⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1762 u100 100) u106 106),Z2777,Z4055⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),(R u121 Z3041 121),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u76 Z178 76),(R u121 Z1268 121),(R u42 Z2341 42),Z3517⟩,⟨(R Z669 u69 69),Z1536,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3951⟩,⟨Z924,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u63 Z2826 63),Z4096⟩,⟨(R u21 Z1082 21),(R u36 Z2028 36),(R u121 Z3137 121),(R u21 Z1082 21)⟩⟩,⟨⟨(R Z378 u136 136),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2376 u106 106),Z3665⟩,⟨(R u79 Z760 79),(R u79 Z1596 79),(R u115 Z2645 115),Z3998⟩,⟨Z968,(R u37 Z1906 37),Z2894,Z4138⟩,⟨(R u21 Z1133 21),(R u57 (R u42 Z2070 42) 57),(R Z3210 u122 122),(R u21 Z1133 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
