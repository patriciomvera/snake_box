import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2732746 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449468967) (lf 68725718605853) (lf 3277077)) (node (lf 9731956871) (lf 12819341499) (lf 9445746396616225063072) (lf 98965710602256)) (node (lf 990879889489084556) (lf 5839052807) (lf 13429788191944845393964) (lf 139650057355316)) (node (lf 96218610196615) (lf 16040714383) (lf 8523849851) (lf 96218610196615))) (node (node (lf 106501) (lf 3288670225) (lf 139103322218701) (lf 3260715)) (node (lf 7674638256168252850316) (lf 8389107765) (lf 1062977070778040516) (lf 123155772080156)) (node (lf 999903581619536014) (lf 5369282628) (lf 16040911055) (lf 138552827412566)) (node (lf 101716705222823) (lf 5839151123) (lf 68727664902204) (lf 101716705222823))) (node (node (lf 4765048839) (lf 12550840499) (lf 12913288357932669026382) (lf 3162443)) (node (lf 1237015) (lf 516155) (lf 131407143297191) (lf 15033720928)) (node (lf 29140078370853) (lf 1053962173398220994) (lf 17248886961) (lf 15772467302)) (node (lf 876603) (lf 52232641470487) (lf 69827176546366) (lf 876603))) (node (node (lf 139273) (lf 3422871575) (lf 17114587351) (lf 3342687)) (node (lf 12550643867) (lf 1630403) (lf 1117020816129425576) (lf 125355600674856)) (node (lf 99517413499013) (lf 15906480269) (lf 2056371) (lf 99517413499013)) (node (lf 7315234853) (lf 16711950553) (lf 17249050873) (lf 7315234853)))) (node (node (node (lf 1106053) (lf 11879702671) (lf 68725718491165) (lf 3326235)) (node (lf 11745222791) (lf 12819325107) (lf 8634112179769926238370) (lf 125353990062096)) (node (lf 10805797007) (lf 12027736550504854511622) (lf 16980484301) (lf 15436636262)) (node (lf 783718705347707014) (lf 6510223437) (lf 8523833403) (lf 783718705347707014))) (node (node (lf 11074084997) (lf 11879702673) (lf 14832738461) (lf 3211569)) (node (lf 188435) (lf 68723570810925) (lf 1062977070777794724) (lf 15771861020)) (node (lf 15100813457) (lf 745551) (lf 16040714415) (lf 15033262176)) (node (lf 101716705222821) (lf 1794259) (lf 141304224768189) (lf 101716705222821))) (node (node (lf 13355835527) (lf 1482805) (lf 15101321435) (lf 3293515)) (node (lf 5838659591) (lf 8523341871) (lf 1071984270166769830) (lf 15436374118)) (node (lf 55528894341157) (lf 7315529805) (lf 1153052362329948336) (lf 16643981419)) (node (lf 1433763) (lf 47834259308566) (lf 140204578824415) (lf 1433763))) (node (node (lf 92918464454789) (lf 3355754518) (lf 53332622934096) (lf 3162479)) (node (lf 14698111123) (lf 6778626117) (lf 876643) (lf 136350717116456)) (node (lf 8412526040113757855906) (lf 6376005711) (lf 137454121795762) (lf 8412526040113757855906)) (node (lf 15906250925) (lf 6241869907) (lf 1157564759124410592) (lf 15906250925)))) (node (node (node (lf 1204359) (lf 16040583343) (lf 139103322218715) (lf 3326245)) (node (lf 927837190414786694) (lf 9224227824150620029082) (lf 59380406698052) (lf 138548129792016)) (node (lf 14966841505) (lf 127008023044231) (lf 130307497500845) (lf 16913031292)) (node (lf 22542605918217) (lf 123709085573265) (lf 17114816731) (lf 22542605918217))) (node (node (lf 13221798021) (lf 11879653521) (lf 53332690034775) (lf 3178821)) (node (lf 12013723795) (lf 139100906021021) (lf 61029808136231) (lf 11274616867)) (node (lf 319523) (lf 1679555) (lf 140203773255855) (lf 139653010145376)) (node (lf 6789194545579406164104) (lf 14832787653) (lf 1153060609606910172) (lf 6789194545579406164104))) (node (node (lf 7305658333200028598407) (lf 101716973740197) (lf 140202833862863) (lf 3277139)) (node (lf 14429642899) (lf 139650796044462) (lf 128108608659625) (lf 16912449571)) (node (lf 88255274378863047984037892) (lf 14027432133) (lf 1007699) (lf 17046683755)) (node (lf 1925307) (lf 999917878962176198) (lf 1153061708313116862) (lf 1925307))) (node (node (lf 112709673787525) (lf 16644513972) (lf 141302345490641) (lf 3309935)) (node (lf 4093878285) (lf 15369609413) (lf 1925347) (lf 117659824472116)) (node (lf 3154452519) (lf 7449862223) (lf 141303956054201) (lf 3154452519)) (node (lf 15906349229) (lf 14967087323) (lf 3227907) (lf 15906349229)))) (node (node (node (lf 1597587) (lf 3288719401) (lf 139103053766813) (lf 3326247)) (node (lf 97316510998665) (lf 8389107771) (lf 125909316706469) (lf 92369446043676)) (node (lf 14966841487) (lf 5436399685) (lf 69826438291503) (lf 126458199326806)) (node (lf 26391030841352) (lf 15101206673) (lf 2072701) (lf 26391030841352))) (node (node (lf 2617319431) (lf 3959857203) (lf 69825498701903) (lf 3162439)) (node (lf 237573) (lf 139100905906333) (lf 60480052314150) (lf 1597603)) (node (lf 1368227) (lf 1794255) (lf 17248936169) (lf 136354743648356)) (node (lf 8560118009301034123400) (lf 14497235140) (lf 1153060608667254972) (lf 8560118009301034123400))) (node (node (lf 73735) (lf 103366442524850) (lf 14967070935) (lf 3293533)) (node (lf 1269787) (lf 4161241136) (lf 16712016101) (lf 98967321215016)) (node (lf 125905692598437) (lf 15906480325) (lf 679987) (lf 139654889193596)) (node (lf 4094042157) (lf 999917328870719638) (lf 141304359002337) (lf 4094042157))) (node (node (lf 112711552966797) (lf 4094124083) (lf 8302034753247350751392) (lf 3219847)) (node (lf 121506572230797) (lf 1630279) (lf 68726792429613) (lf 12080472116)) (node (lf 56627600613383) (lf 14966972615) (lf 140754200232120) (lf 56627600613383)) (node (lf 3288719399) (lf 9224371956933029675162) (lf 3326211) (lf 3288719399))))) (node (node (node (node (lf 155653) (lf 7449600047) (lf 68725987057741) (lf 3293461)) (node (lf 11745239183) (lf 12685107379) (lf 1859683) (lf 13087408144)) (node (lf 990895282853224602) (lf 6912794631) (lf 16980484325) (lf 14362894422)) (node (lf 127005338443943) (lf 8781650092566125265038) (lf 8389615707) (lf 127005338443943))) (node (node (lf 303109) (lf 11215841098488869093392) (lf 123709890863261) (lf 3309867)) (node (lf 7674638256168252850312) (lf 4094009373) (lf 1062977070778040484) (lf 125354795368476)) (node (lf 999903581216882830) (lf 4698177544) (lf 16040911023) (lf 139652339056726)) (node (lf 128104984289447) (lf 6107586579) (lf 68727664771132) (lf 128104984289447))) (node (node (lf 10134560903) (lf 12148170899) (lf 12913288357382577635406) (lf 3195211)) (node (lf 188435) (lf 8523341883) (lf 1071984270166999238) (lf 15301640227)) (node (lf 55528357437477) (lf 1679437) (lf 1153052362330144976) (lf 136354877866086)) (node (lf 10994736881380318609442) (lf 52232641372183) (lf 69827176415294) (lf 10994736881380318609442))) (node (node (lf 2751602697) (lf 4228177943) (lf 17114587343) (lf 3178861)) (node (lf 14698127515) (lf 1728707) (lf 1925227) (lf 126455112319016)) (node (lf 125906229502117) (lf 8707854109071898083468) (lf 1859795) (lf 125906229502117)) (node (lf 7315365933) (lf 136354476007638) (lf 141304224751841) (lf 7315365933)))) (node (node (node (lf 1204357) (lf 12819226791) (lf 12839366271999406604316) (lf 3178789)) (node (lf 13892706439) (lf 12819325083) (lf 1876069) (lf 126453501706256)) (node (lf 12819112091) (lf 127008023109831) (lf 16980484269) (lf 1597547)) (node (lf 1035923583015338118) (lf 53331750395921) (lf 17114833147) (lf 1035923583015338118))) (node (node (lf 13221568645) (lf 97318390276241) (lf 16980353181) (lf 3326257)) (node (lf 417811) (lf 95509714816837451367415836) (lf 1892455) (lf 136349911810076)) (node (lf 123705863938193) (lf 876635) (lf 140203773452495) (lf 15772418144)) (node (lf 128105521160357) (lf 1728659) (lf 139105067049149) (lf 128105521160357))) (node (node (lf 11208417415) (lf 4094074917) (lf 123710025162959) (lf 3342667)) (node (lf 712727) (lf 8523341883) (lf 1071983720075411622) (lf 1335403)) (node (lf 55528357404677) (lf 6241755205) (lf 1153052362061512880) (lf 16644923512)) (node (lf 1532079) (lf 51682885550102) (lf 1153061709118554334) (lf 1532079))) (node (node (lf 92368171745412) (lf 4161060886) (lf 6510329948) (lf 3211631)) (node (lf 14698373275) (lf 5167947781) (lf 1007723) (lf 138549740404776)) (node (lf 8412490009117514285188) (lf 7449747535) (lf 2039929) (lf 8412490009117514285188)) (node (lf 12684992677) (lf 8255152219) (lf 3162371) (lf 12684992677)))) (node (node (node (lf 1335431) (lf 16040452239) (lf 123709890977949) (lf 3211559)) (node (lf 1187857) (lf 1548349) (lf 59380406698020) (lf 139647641436176)) (node (lf 12819062935) (lf 963883583311200390) (lf 9298226494919463764140) (lf 17047249022)) (node (lf 26940786647049) (lf 14027448465) (lf 17114816699) (lf 26940786647049))) (node (node (lf 882795696314450053) (lf 797232803100295312) (lf 69825498701915) (lf 3227973)) (node (lf 945853788618670227) (lf 103915996946589) (lf 60480052543558) (lf 11275624488)) (node (lf 417827) (lf 1794253) (lf 9372022478413690945710) (lf 126459138850916)) (node (lf 8560118009301034123428) (lf 14832836805) (lf 1153060609606910140) (lf 8560118009301034123428))) (node (node (lf 1122313) (lf 103915996995749) (lf 15101321423) (lf 3342675)) (node (lf 14429642887) (lf 4228358193) (lf 16712016103) (lf 16912769148)) (node (lf 88255274414894044026257412) (lf 14832771277) (lf 1007667) (lf 17047576702)) (node (lf 1053944579064430754) (lf 999917878962176150) (lf 1148555359906676926) (lf 1053944579064430754))) (node (node (lf 95118293082253) (lf 16644513960) (lf 141302345441489) (lf 3342703)) (node (lf 6241624093) (lf 13758931077) (lf 2056427) (lf 123157382692916)) (node (lf 56628003282983) (lf 14027448519) (lf 136904835801273) (lf 56628003282983)) (node (lf 15906218125) (lf 14832853203) (lf 3252619) (lf 15906218125)))) (node (node (node (lf 873787397950718084) (lf 3288719377) (lf 15101305037) (lf 3162411)) (node (lf 6493974569610265067656) (lf 68723570860085) (lf 130307766132933) (lf 98966515908636)) (node (lf 999887088542466190) (lf 4765294601) (lf 13503516619794991923246) (lf 14362173526)) (node (lf 26391030824968) (lf 1008921229322190992) (lf 68727732019261) (lf 26391030824968))) (node (node (lf 4764803079) (lf 3557187603) (lf 69825364451415) (lf 3211591)) (node (lf 434205) (lf 851282596235411612) (lf 131407277777095) (lf 14362001443)) (node (lf 1466531) (lf 1925327) (lf 17248936113) (lf 138553766936676)) (node (lf 8560118009301034107016) (lf 14765670596) (lf 2089087) (lf 8560118009301034107016))) (node (node (lf 1140924421) (lf 101167217918116) (lf 17114587355) (lf 3211615)) (node (lf 1270064574820999186) (lf 507952) (lf 15638241449) (lf 13087604776)) (node (lf 99517145063557) (lf 13758931085) (lf 67076786634802) (lf 99517145063557)) (node (lf 3288702989) (lf 15101272279) (lf 17249067257) (lf 3288702989))) (node (node (lf 918828891648401540) (lf 8254890043) (lf 9445746397716005191840) (lf 85771570872336)) (node (lf 121508719730843) (lf 5839118407) (lf 59930162339885) (lf 15772057652)) (node (lf 6912598055) (lf 16040714439) (lf 136904768684216) (lf 6912598055)) (node (lf 4228259887) (lf 1810525) (lf 3350935) (lf 4228259887))))) (node (node (node (node (lf 155655) (lf 11879702695) (lf 53332555702301) (lf 3326229)) (node (lf 13892722831) (lf 12685107355) (lf 6913040483) (lf 117657408552976)) (node (lf 990895282651873420) (lf 56630687948871) (lf 15906676941) (lf 15033983072)) (node (lf 127004935774343) (lf 1712209) (lf 8389615675) (lf 127004935774343))) (node (node (lf 565253) (lf 97318524493969) (lf 139103322218653) (lf 3326251)) (node (lf 7674638256168252833928) (lf 8389107757) (lf 1044961022799544484) (lf 126454307012636)) (node (lf 10805813393) (lf 5369282568) (lf 17114718415) (lf 125359358771296)) (node (lf 101716168335497) (lf 1522266157846519826) (lf 68726725247036) (lf 101716168335497))) (node (node (lf 11208302727) (lf 12550824083) (lf 123710025195735) (lf 3244363)) (node (lf 5838659603) (lf 516143) (lf 1071984270166999206) (lf 15302156388)) (node (lf 55528894308389) (lf 5436448837) (lf 1153052362330144944) (lf 138553901154406)) (node (lf 1433773) (lf 51682885648454) (lf 69826371108926) (lf 1433773))) (node (node (lf 335881) (lf 4161159206) (lf 1843297) (lf 3309933)) (node (lf 120409073885339) (lf 1859779) (lf 893035) (lf 11275165736)) (node (lf 125906229436549) (lf 1695823) (lf 1859763) (lf 125906229436549)) (node (lf 11879686309) (lf 1794139) (lf 17249050849) (lf 11879686309)))) (node (node (node (lf 1335429) (lf 11745419407) (lf 12839492372788972978204) (lf 3227941)) (node (lf 113811198697607) (lf 12550824091) (lf 59930162520133) (lf 15771762704)) (node (lf 12819112087) (lf 118211393151111) (lf 15906480301) (lf 1925315)) (node (lf 1384489) (lf 6510223377) (lf 16980599003) (lf 1384489))) (node (node (lf 11074117765) (lf 11879686313) (lf 9298167940976811278492) (lf 3277117)) (node (lf 679955) (lf 103916399665309) (lf 61029808365607) (lf 138548935098396)) (node (lf 1335331) (lf 1486246157188972620) (lf 140203773452463) (lf 136354475212896)) (node (lf 128104447385737) (lf 14698602707) (lf 141304224522429) (lf 128104447385737))) (node (node (lf 13355901063) (lf 32988906012708) (lf 140202833862871) (lf 3162451)) (node (lf 5838659603) (lf 17114325179) (lf 15638257893) (lf 1925283)) (node (lf 55528894275589) (lf 7315497029) (lf 1153051262549885104) (lf 16912449643)) (node (lf 1925295) (lf 122610110881991) (lf 1153061709118554302) (lf 1925295))) (node (node (lf 42334217805837) (lf 136901614280873) (lf 6510329936) (lf 3244399)) (node (lf 981886983818403986) (lf 6778560517) (lf 1941739) (lf 139649252048936)) (node (lf 8412526037914533249156) (lf 6375989319) (lf 141303956185305) (lf 8412526037914533249156)) (node (lf 11611185293) (lf 6376087635) (lf 3187075) (lf 11611185293)))) (node (node (node (lf 1597575) (lf 8781505959783715618958) (lf 16980353243) (lf 3227943)) (node (lf 360297316978098184) (lf 4094124085) (lf 55531914428452) (lf 10469269532)) (node (lf 14966841499) (lf 1035941177349128326) (lf 1957999) (lf 123159664394326)) (node (lf 26391030841380) (lf 15101206733) (lf 16846119099) (lf 26391030841380))) (node (node (lf 1105927) (lf 1466419) (lf 53332690001999) (lf 3293509)) (node (lf 237587) (lf 139100905971885) (lf 60480052543526) (lf 12080021539)) (node (lf 811043) (lf 1925325) (lf 16040960233) (lf 15301697636)) (node (lf 8560081976655523119240) (lf 120960776290500) (lf 1153060609606779068) (lf 8560081976655523119240))) (node (node (lf 1140924423) (lf 103916265447589) (lf 17114603743) (lf 3178845)) (node (lf 188425) (lf 4161241136) (lf 15638257833) (lf 17046683683)) (node (lf 99517413531813) (lf 15906513101) (lf 811091) (lf 138555109113976)) (node (lf 1417261) (lf 972895731106496662) (lf 141304359002361) (lf 1417261))) (node (node (lf 112710479126669) (lf 1531963) (lf 141302345375905) (lf 3252619)) (node (lf 414364153013288972) (lf 15369543813) (lf 1941613) (lf 125356405981236)) (node (lf 2751782919) (lf 14966989007) (lf 140754200363224) (lf 2751782919)) (node (lf 8707709976289488437388) (lf 16846135515) (lf 3260675) (lf 8707709976289488437388)))) (node (node (node (lf 1089541) (lf 3288703017) (lf 16980386013) (lf 3195179)) (node (lf 7674566190327676371080) (lf 4094074925) (lf 128108474179749) (lf 13087506460)) (node (lf 999903581619568790) (lf 5436399625) (lf 13503584176538449985582) (lf 15772336214)) (node (lf 101716168335525) (lf 1728595) (lf 68726792364093) (lf 101716168335525))) (node (node (lf 2617434119) (lf 483379) (lf 69825364418639) (lf 3227975)) (node (lf 434181) (lf 1135011022429847708) (lf 128108608413863) (lf 14362632278)) (node (lf 1859747) (lf 1794243) (lf 17248919729) (lf 139653278580836)) (node (lf 483373) (lf 14765719748) (lf 69826438225983) (lf 483373))) (node (node (lf 2751537157) (lf 103366241173668) (lf 140202699579599) (lf 3244383)) (node (lf 1270064576834265106) (lf 491568) (lf 136904835899561) (lf 117659019165736)) (node (lf 125906229469349) (lf 15906611405) (lf 2056419) (lf 125906229469349)) (node (lf 7315267629) (lf 16711885015) (lf 141304358969569) (lf 7315267629))) (node (node (lf 918828892453707908) (lf 8254906427) (lf 9445746397716005126304) (lf 10939924496)) (node (lf 121508719763613) (lf 6912860231) (lf 68726792233005) (lf 136351522422836)) (node (lf 6912532487) (lf 13893165199) (lf 1153058409375531192) (lf 6912532487)) (node (lf 7449485359) (lf 68725987057755) (lf 3326223) (lf 7449485359))))) (node (node (node (node (lf 1161947396767268868) (lf 12819243183) (lf 68725987057693) (lf 3244315)) (node (lf 113811198713999) (lf 16845873339) (lf 15504023779) (lf 123154966773776)) (node (lf 990895282853224588) (lf 56630687883271) (lf 15906676909) (lf 15302418532)) (node (lf 127005338427527) (lf 6510223439) (lf 8523833435) (lf 127005338427527))) (node (node (lf 9463472261) (lf 11879702697) (lf 16980353229) (lf 3178801)) (node (lf 1204243) (lf 8389107741) (lf 1062975421309026468) (lf 10469859356)) (node (lf 15100813469) (lf 5369266184) (lf 17114718383) (lf 126458870415456)) (node (lf 128105521160359) (lf 1761491) (lf 141304224768221) (lf 128105521160359))) (node (node (lf 13355786375) (lf 837768498751226002) (lf 140202833862875) (lf 3260747)) (node (lf 188423) (lf 1040447) (lf 1044962122311188646) (lf 15435874339)) (node (lf 55528088969221) (lf 6241787981) (lf 1071986469257216176) (lf 139653412798566)) (node (lf 1925293) (lf 51682885648406) (lf 141304358985967) (lf 1925293))) (node (node (lf 92918464454791) (lf 4161159190) (lf 53332690051153) (lf 3342701)) (node (lf 12550627475) (lf 1613893) (lf 909419) (lf 15771959336)) (node (lf 6641602578041397330052) (lf 5436465223) (lf 1728691) (lf 6641602578041397330052)) (node (lf 12685025453) (lf 6376104027) (lf 17249018081) (lf 12685025453)))) (node (node (node (lf 1597573) (lf 16040452263) (lf 15101305051) (lf 3309861)) (node (lf 13892968591) (lf 16845856923) (lf 59930162274341) (lf 136349106503696)) (node (lf 14966595727) (lf 127007486173319) (lf 139104127590573) (lf 16644595832)) (node (lf 26940786663461) (lf 15101206735) (lf 16980598971) (lf 26940786663461))) (node (node (lf 13221601413) (lf 11879686289) (lf 1826911) (lf 3350935)) (node (lf 1812127763) (lf 139100906021045) (lf 56631493189671) (lf 139648446742556)) (node (lf 303139) (lf 1695949) (lf 131407143362735) (lf 138553498501216)) (node (lf 128105521160329) (lf 14430134419) (lf 139104127525053) (lf 128105521160329))) (node (node (lf 13356032135) (lf 103916265447603) (lf 15101321431) (lf 3227987)) (node (lf 5838659591) (lf 17114325167) (lf 136904835916005) (lf 16644333688)) (node (lf 88253503491431971867082756) (lf 7315628109) (lf 1007715) (lf 16913358972)) (node (lf 1532067) (lf 119311441649815) (lf 1153061709118423230) (lf 1532067))) (node (node (lf 86321394720901) (lf 12416614568) (lf 6510313552) (lf 3285391)) (node (lf 1286173) (lf 1459221259950268420) (lf 1958123) (lf 13087703092)) (node (lf 1368103) (lf 7449731143) (lf 141303956185273) (lf 1368103)) (node (lf 15906218149) (lf 8255168603) (lf 3195139) (lf 15906218149)))) (node (node (node (lf 1335443) (lf 1450033) (lf 14832853149) (lf 3309863)) (node (lf 360314359609655304) (lf 4094124061) (lf 59380406452260) (lf 10940022812)) (node (lf 14966841495) (lf 1035945575395639430) (lf 69826438291535) (lf 125358687682646)) (node (lf 22542538801160) (lf 14027432081) (lf 9372081034554964132026) (lf 22542538801160))) (node (node (lf 1543577607) (lf 434227) (lf 69825498701911) (lf 3342661)) (node (lf 434195) (lf 139100905971869) (lf 56631426072614) (lf 12080930868)) (node (lf 1351843) (lf 1695939) (lf 17248936173) (lf 15772450916)) (node (lf 8560118005452542083208) (lf 14765719762) (lf 1139548160517701820) (lf 8560118005452542083208))) (node (node (lf 2751537159) (lf 846777897163571364) (lf 140202699612375) (lf 3277149)) (node (lf 180232) (lf 507964) (lf 136904835915945) (lf 17046986878)) (node (lf 95119098552453) (lf 14832738501) (lf 811059) (lf 139654620758136)) (node (lf 3288703013) (lf 999917878962077846) (lf 17249067261) (lf 3288703013))) (node (node (lf 95118293049477) (lf 4228358203) (lf 9445746397716005191888) (lf 3187075)) (node (lf 103914386186381) (lf 1026932878448541828) (lf 68726792429645) (lf 126455917625396)) (node (lf 6912548903) (lf 16040730831) (lf 140754200363192) (lf 6912548903)) (node (lf 1433647) (lf 16846151899) (lf 3293443) (lf 1433647)))) (node (node (node (lf 73733) (lf 3288702993) (lf 15101304989) (lf 3244331)) (node (lf 7674638247921714299016) (lf 4094074909) (lf 130307497435301) (lf 117658213859356)) (node (lf 999903581619568782) (lf 5436383241) (lf 17114718439) (lf 136353804124246)) (node (lf 92919941079177) (lf 6107619411) (lf 68727664902236) (lf 92919941079177))) (node (node (lf 4764917767) (lf 417811) (lf 12913153249393756520526) (lf 3293511)) (node (lf 1243022086335774724) (lf 1564735) (lf 127008828350631) (lf 15033172003)) (node (lf 1351717) (lf 1925339) (lf 17248886993) (lf 15435915366)) (node (lf 876589) (lf 1761367) (lf 69827176546398) (lf 876589))) (node (node (lf 73733) (lf 103366442524836) (lf 14967038159) (lf 3318163)) (node (lf 10537361555) (lf 1614019) (lf 16712016041) (lf 123156577386536)) (node (lf 125905424130181) (lf 14832738445) (lf 2056403) (lf 125905424130181)) (node (lf 4094009381) (lf 136904298930391) (lf 17249067233) (lf 4094009381))) (node (node (lf 1216014783430647814) (lf 4501284810151336230938) (lf 9445746397715736690848) (lf 92368640737296)) (node (lf 846764701413228684) (lf 6912925767) (lf 13429720636300764741676) (lf 138550545711156)) (node (lf 88859811084653856798556166) (lf 16040845519) (lf 2056315) (lf 88859811084653856798556166)) (node (lf 4228243495) (lf 53332555816989) (lf 3227925) (lf 4228243495))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf123adc2ff0789 0x97a182c305086a 0x97a3aec1610566 0x16042e1475f82b6) (w 0x1d8e2a885c28ec3 0xf2a3b2c45d07a1 0x100c235476785fe 0x1dae2af85ca8ed3)) (q (w 0x35a3b6c3a9076d 0x154c133476f80c2 0xd023b9c5c30ee3 0xf1a3bac4530892) (w 0x157c1db47778ab2 0x99a3bdc5b10ef3 0x162c2d8477d846e 0x1bfc28186f48eff))) (q (q (w 0x1e0e24284b28f03 0x1bac37085030efd 0x19e432147858dda 0x1e262c585b48f0f) (w 0xf4a3c5c2cf03a5 0x15442df478d889e 0x1e462c585b28f1f 0x5540ae873703a5)) (q (w 0xb1c2e14793826e 0x1e5e0c280508f2b 0x74a3ccc5d90f11 0x140c2dc479b82aa) (w 0x188c32f86488f3b 0x9623cfc1c3065a 0x17ec31247a18486 0xe9c1db46258386)))) (q (q (q (w 0x1e962ab84948f47 0xb6a3d3c2b70b69 0x10ac1db47a9857e 0x105c21483408f57) (w 0x1b3c387801a8f5b 0x1ebe13685768e1f 0x170a3d8c44f07ad 0x140c2a147b38b0e)) (q (w 0x1ede21084768f6b 0x1e62311c6230385 0x6140dc47b9883a 0x1ef621287a68f77) (w 0x1efe1f883570681 0xeda3e0c763078d 0x144c2a347ad8f5a 0x1f1610b82dc8f87))) (q (q (w 0x1efe1dc87bf076d 0x9923e3c5810b45 0x169c1db47c9858e 0x16542b445a78ad2) (w 0xcb43c3866a8f97 0x6523e7c51b0f9b 0xe9c3d647d1827e 0x1f4e02782e10626)) (q (w 0x1f563e485530f29 0x162c2e547d7886e 0x187c33a85f08fb3 0xad40e947db800e) (w 0x1f7e1fd83ba8fbb 0x96a3eec2af0fb9 0x8dc126479b8f36 0x1f8e2a784928fc3))))) (q (q (q (q (w 0xb6a3f2c4370789 0x10641fc47e7858e 0x9040e947e981c6 0x1fb614982d88fd7) (w 0x9923f7c55704c9 0xae40e947f1846e 0x51424a42b18562 0x46c14582d08573)) (q (w 0x17ec2fc428b8242 0x17ee12180b28bf3 0x1fce3af87a10035 0x1fc23fac5810b3d) (w 0x14341a047f7858e 0xb842a5854506e6 0x1fee065826a8ff3 0x150a3fec1a10ff1))) (q (q (w 0x15d20f4c54b03d2 0x7a428947ff87ba 0x1ff42bb48018a86 0x624279859103a6) (w 0xc4a3fec04f0272 0x1ff42e5880386f2 0x13c170820b059a 0x200c2e847fd877e)) (q (w 0xefc02782e10ffa 0x74a3fec4c1097a 0x172c10288038b26 0xdcc1bc854b03d2) (w 0x1ff43ff871d0626 0x12f4027813905c2 0xa8416e47fd8982 0x152c0d08188900b)))) (q (q (q (w 0x8142a541a18272 0xb8418983730342 0x68625e84c1009e 0x10dc403c0cb0795) (w 0xc4c1b9854a9013 0x8d43e4480b85c2 0x12f43ff81a0901b 0x203e22c83d28343)) (q (w 0x35a408c0650649 0x6842bb48138182 0xe1423741a1897a 0x17cc2f88006902b) (w 0x152c1aa85128be3 0x19419145f38a8a 0x2066070811c902f 0x19ca3e5c3ad0f95))) (q (q (w 0xd342cf481b8c4a 0x207e10b82da903b 0x74a410c0650331 0x1f6c0e148238306) (w 0x20961c6846e8fb7 0x209e09f82e70949 0x20a62c982450ad1 0x70a415c5db0e01)) (q (w 0x153c248461f8c3e 0x1916322832c905b 0x20be15982ad03a5 0x1aba418c26d0fe6) (w 0xa1c3cd48338bb6 0x168a143c4f30ac2 0x17843ac479b8aa2 0xfe241bc5db106b)))))) (q (q (q (q (q (w 0x164422d883981c6 0x20f628184a29077 0x1aa41fc1250149 0x7ac12c48418052) (w 0x21161fd846e9087 0x972423c07303e9 0x3841484849846a 0x194030867e9097)) (q (w 0x213e28784a2909b 0x15d2428c5e10aed 0x154c2e148538bc2 0x9aa42bc7c910ab) (w 0x17ac00348598182 0x32c1e445eb8bda 0x216e41782588bdb 0x174a401c4f31005))) (q (q (w 0x217e2c8885d88b6 0xb5a430c42f08d5 0x20c40c44863854e 0x31c06b48318272) (w 0x219e2c585cc90cb 0x1ffc434c2e10625 0x146c161881a90d7 0x206e2df85c30406)) (q (w 0x65a436c23704d1 0xfec1db486f828a 0x21ce092810690e3 0x6a43ac5e10341) (w 0x159c12183bb0056 0x5540f3825b0376 0xeac00d48778fe6 0x1fac12d856902b6)))) (q (q (q (w 0xcec418842d10ee 0xf74189832f0672 0x9b43f9857b050e 0x13c25f84bd0306) (w 0x622143c2e10272 0x1fce02787eb8272 0x20c61e4855904d1 0xf7436e80cb05f2)) (q (w 0xa1c25e816f0af6 0x1bb243bc87508ca 0x21e636e87d70bb6 0x174c11a87c90dd9) (w 0xd5c1a083f50ad2 0xe9c3df83b70772 0x13040b782e10616 0x47a43dc6e7097e))) (q (q (w 0x3ee1db80fd01f6 0x624105887b10f1 0x5bc0d088770ae2 0x21d41438139009e) (w 0x15c407d40fd88ca 0x13042af85970ba2 0xc4c1bc833910ea 0x129207dc04f05c2)) (q (w 0x6c3e1887785ea 0x3ec2b483ab10f3 0x12f41278255057a 0x21d409c84bf0982) (w 0x82c10681cb038a 0xc4c1b9832f040a 0x3ee02781cd05c2 0x96c43cc24310f1))))) (q (q (q (q (w 0xb841898373065e 0x1f0e0b287c290f7 0x15a41d5887d8036 0xb841898373065e) (w 0x81407d887b04a6 0x12fc43a81c5039a 0x4e402784bd0982 0x21fe03280d690f7)) (q (w 0x15dc43d85db0b2d 0x72c43a84bd01f6 0x73417083130672 0x1eb415e40fb809e) (w 0x3ec18583dd074e 0x72c0e2887505c2 0x19440940fb839a 0xe9c3df83d30f5b))) (q (q (w 0x3f4170830b07ba 0x15c440540fd839a 0x1efe02784c1097a 0x96412f824310f9) (w 0x21e612888789017 0xeac1dc849f0a8d 0x9743e1801b02d6 0x12f440587bf10f2)) (q (w 0xa1c09c84bf0982 0x8140e2846510ea 0xc4c1b9832f01f6 0x13c0e682e101fa) (w 0x4e423282870312 0x11aa07dc875009e 0xa842d040fd886e 0x1efe0b787f6850f)))) (q (q (q (w 0x21a23e1c0df0205 0x1cc050480b809e 0x202c1ee87d290f3 0x2c17b83b88fa7) (w 0x15a40ce82470946 0xc4c1ee83a70af6 0x624027813905c2 0x74419a84ed09e6)) (q (w 0x13c09c87d3039a 0x20c20c4c4bf097a 0x176c391819d8196 0x5bc17c81890616) (w 0x20ca0c4c7bf01f6 0x62605d81890f7e 0xef2189c38d08d9 0x119c19044bf85ea))) (q (q (w 0x202e09286928f7f 0x21ba419c0bb0d5d 0x10dc376487b80ca 0x1f5c380487d8dba) (w 0x5bc0c486f10bb6 0x174a440c30b01f6 0x200c0e98883859a 0x68644081a0910b)) (q (w 0x101c15387c71055 0x1bec3e9869b0dfe 0x21ac07d88750312 0x3ee02784bd0342) (w 0x152a0c4c23504b5 0x38c08141a18bc2 0x20ae1d383d28fa7 0xa36147828d0ad1))))))) (q (q (q (q (q (q (w 0x196a147c22105b9 0x110c3c3c32d0f0e 0x21d62c9888290d7 0x10dc440c5810f29) (w 0x221e22a85ca9107 0x1cc4444c3e10ae9 0x12f625e80fb0ffa 0x12f407d85e70e61)) (q (w 0xee225ec4bd0bb6 0xa9c16e47fd874e 0x22362ab84929117 0x223e2a583550a89) (w 0x12ca448c3dd0af5 0x15e2449c3c90aaa 0x20c051489587c2 0x226622583d0912f))) (q (q (w 0x226e1d6844507a1 0x1e7a44ec4550b9d 0x12da44fc5170a32 0x13d42d948a18aaa) (w 0x1bbc37d87749147 0x22961c7847e8eeb 0x229e1c7844b08fd 0x22a62da856104b1)) (q (w 0x12da455c8a10791 0xf6c41548ad85f2 0x22be17384949057 0xf22458c5030b65) (w 0x11c26348b385fe 0x22de2ae85cc916b 0x1f245cc56504b5 0x17e400348bb86c2)))) (q (q (q (w 0x121c26684c68bf3 0x22fe0318326917b 0xaf2460c0810145 0x121425a48c38396) (w 0x210e421825a918b 0x292463c44d07a5 0xb408348c98732 0x233624284b69197)) (q (w 0x2141c148cf85fe 0x234e20e83b691a3 0x170246ac4870985 0x149c40148d78b02) (w 0x1a9246cc5d10b9e 0x236246dc745054e 0x1e2e28f88750f16 0x200c0e982cd0b9d))) (q (q (w 0xb40f6816a91bb 0x4ec12348df826e 0x165e2798596848f 0xc52299c4ef0a65) (w 0xb94244431585c2 0xbde16f82f68913 0xc5a0c5c1390315 0x13b4289431785c2)) (q (w 0x5ae09b816a8a27 0x5b20b3c13702cd 0x4dc0b4416d826e 0x1406272850082d3) (w 0x5fa27fc4e509fd 0x4bc0a7417f8262 0x1476273851c829f 0x54228dc4e70a35))))) (q (q (q (q (w 0x4bc0a94151825e 0x22562f1889482a7 0x227a3fcc1c70ff1 0x17dc003489f89ce) (w 0x17be2f780068bef 0x70a003c5f5000d 0x18740e145f58c36 0x70e31081c28c37)) (q (w 0xcb230ec6410659 0x191c19646218c86 0x190e324832c8c83 0xe92196c64b0659) (w 0x19441d246478c9e 0x192e32983a48c93 0x18e21d2c64d0749 0x19dc33446398cee))) (q (q (w 0x17d633b85f48c9b 0xe9230ec6770c39 0x19e42f743a58cee 0x186e33c861a8bdf) (w 0x17fa310c6790c41 0x19d430645ff8cea 0x185633a86148c1b 0x18f2319c6750c65)) (q (w 0x19d4323463d8cea 0x1e33780068c8f 0x19020e1c66f0385 0x197c30146418cde) (w 0x18d632f86348c07 0x196231fc65f0c7d 0x197c2fb464f8cbe 0x190e32f86428bef)))) (q (q (q (w 0x18422fec62f0bf9 0x18bc30446118c5e 0x186631786188c13 0x18aa302c62f0c09) (w 0x1c3400d462b8c5e 0xcde19b801a8c5f 0x6a171c2e30035 0x1c2c00d42df85be)) (q (w 0xb86170801a8ca3 0x6a172c2e50035 0xcf400d43318662 0x194e36d801a867b) (w 0x6a32cc7070035 0x1c4c00d465f8e22 0x19be381801a8cd3 0x6a33ac7090035))) (q (q (w 0x1bbc00d46778e0a 0x1a0e341801a8cf3 0xd0200dc69d0035 0x1ae41a040198032) (w 0x3e00783408d3b 0x1a7200ac0150681 0x1b3431743418d9a 0x122609e84888c5f)) (q (w 0xb92328c6cb0ca1 0x1acc32942e5827a 0x196636286588ca7 0x19a232fc6d30cbd) (w 0x1af433746698dae 0x19d636486748cdf 0x19e233bc6c10ced 0x19f434146798d6e)))))) (q (q (q (q (q (w 0x6e34b801a8d07 0x149400a800f05c5 0x125a34ec3ab0ed6 0x1e9412646b9828a) (w 0x6438746cd828a 0x1b6e3a5800f002a 0x150a377c88d0499 0x16d2381c505072a)) (q (w 0xaf412c470583e2 0xaf62b085931086 0x13940ee834d0f3d 0x1bda383c493092a) (w 0xc042f8470985fe 0x1c2e1e383cb0742 0x1c3615082a70d35 0x1144388c38f08ed))) (q (q (w 0x1d2e21585b88e27 0x1e523d2c2e70775 0x11843ec488d8b12 0x238e46f810691c3) (w 0x2396249854f0b3d 0x1f6a473c3dd0af1 0x173a0b9c17302f2 0x90412c48e98b16)) (q (w 0x23b606185f091d7 0x36a3d9c4330f65 0x5dc46240af815e 0x212e120884a81b7) (w 0x23be06b82630331 0x9940a3823d0fb5 0xeb43f448f1832e 0x2ca3f4c58d08b2)))) (q (q (q (w 0x90c479c3af01a2 0x1bc32c88f581be 0x17402b85f891ef 0x8f4061826691f3) (w 0x5d40b886250bf2 0x66c0cc81470286 0x23f611f826691f7 0x23e447d48ff8186)) (q (w 0x10cc23548f991fe 0x240623088e891f7 0x99a481c4570db5 0x11842e949058ab2) (w 0x24262c785b4920f 0xaae15581c30c59 0x23ea316c0070c01 0xd6c03e48fb87fe))) (q (q (w 0x243601882f69217 0x5dc25b490f86b2 0x244e1ae85b49223 0x245622f84590db5) (w 0x29248bc0b50bed 0x154c132491980de 0x3c00a86689237 0x124c39e491d8ea6)) (q (w 0x4d424986c2923f 0x31c4764921825e 0x13ac2d0874c91db 0xd740fa492389ca) (w 0x74c007810702c2 0x38c070865911ee 0x47404080850106 0x23d439b86c50242))))) (q (q (q (q (w 0xd6c01782f691ef 0x167a492c1070776 0x160c435492789d6 0x168a494c7c70b46) (w 0xa9c355492b8b0a 0x344069870e925b 0x7ec0fe85c0925f 0x24ce139825e9263)) (q (w 0x15c06b803d032d 0x18743318500926b 0x13940ee8349126f 0x24de27289369273) (w 0x246c498493b83ba 0x125a48dc1fb03f2 0x63c132493d804a 0x24fe24884970aae))) (q (q (w 0x1f624a0c1dd0a01 0x13a424949438bae 0x17e409f832d128b 0x24fc14982ed1266) (w 0x31c49082c705ae 0xe2406b89390152 0x10cc1b4818d00ca 0x251e2eb88e8927f)) (q (w 0x12342f581330ab5 0x36c184881705da 0x18e432682190a3a 0x24dc33183ed07de) (w 0x2a41b481dd0a02 0x123603280d7018e 0x196c24882ed0bdd 0x1936435844309d2)))) (q (q (q (w 0x18043118297017d 0xbb416b80070bee 0x2a40cb849704c6 0x25261608622800f) (w 0x63c0a388f10bee 0x874326832b000e 0x31c24689210432 0x1941c480d70152)) (q (w 0x11ac1b48249127e 0x146c2e0400788de 0x12362ab84b68657 0x19360fd81f904d5) (w 0x249a478c147032d 0x14542a4492789ca 0x85c16985e90b82 0x24fe2c085bb0b32))) (q (q (w 0x252e098812f032d 0x1f1c2cf84f5127d 0x11bc1c284650b02 0x25360ec85a4927f) (w 0xa64495494f89f2 0x252e032894a9257 0xbb440b80db0611 0x20b42cf40db8002)) (q (w 0x2fa4a8c4f7068a 0x160c2d182a701b6 0x19406b879f0152 0x180c31f86730a3a) (w 0xda449386230c4a 0x36e495846f12a2 0x253c12482191296 0x18b631680be92a7)))))))) (q (q (q (q (q (q (q (w 0x1e003893f12a5 0x11aa4a9c13f1265 0xfc25b4007800e 0x7f40fc88c492ab) (w 0x2566242849292af 0x256e1b683710965 0x51c06b80a90bf1 0xf44aa495d8326)) (q (w 0x257e15f826492ab 0x12424b0c51f0a95 0x51c49e4963890a 0x25961c38644927b) (w 0x259e1a5834f092d 0x17c432b80b50819 0x16d24b4c6450c82 0x24ea4b5c25d0ac2))) (q (q (w 0x19ac195496d869e 0x13a43cf86210586 0x259c24989590a9e 0x1f2413981888657) (w 0x2484195813f031e 0x6341f3843912da 0x62610e8219000e 0x13944a086250ccd)) (q (w 0x13ac27385be8657 0x25c61ff80be92df 0x18044b883870f3d 0xa4c16b82c30386) (w 0x51c06b80a91266 0x92409f812f0326 0xd1c10e8219031a 0x1eca0e1c96f08da)))) (q (q (q (w 0x1806195896d0586 0x124c4ac854f1035 0x124a300c96f0c02 0x16fc161854f0656) (w 0xd1c300836b0b8a 0x62423681c31296 0x62610e8219000e 0x25520e1c34f0921)) (q (w 0xe9c1dd4601890a 0x205c4b9c2e712e3 0xa4c16b4975807e 0x1d442eb890092ef) (w 0xafc160861f0e9a 0x17c412f829305ae 0x51c06b80c3018e 0x87410c813f0326))) (q (q (w 0xb5c14b862c92f3 0x124c27486230582 0x17e42fb86671282 0x25ee4b3821d0432) (w 0xca44bec309102d 0x199431c864f081a 0x5dc05c89410cc6 0x1740128197092e)) (q (w 0x259c43f80c312f6 0x9241398979126a 0xca60c48007031a 0x175c2c584f50b61) (w 0xca436886d51242 0x62600383fb0312 0x10e4236836b0b7d 0x18e627289448653))))) (q (q (q (q (w 0x248627c81d90b41 0x12524a2c2c305ad 0x25e6097813512e6 0x16824bdc48f064d) (w 0x25d4316482d905a 0x64c0a380d70152 0xfec20389790492 0x25fe054862c92eb)) (q (w 0xb5a4c0c03105bd 0x65c24b82630b3a 0x21fc4bf805d004a 0x101c4bc8249126a) (w 0x1c0c4897507f6 0x6261c68326800f 0x1f8e27c87e31241 0xc24490c177032d))) (q (q (w 0xfc4bf863d0046 0xc8c1c380d70c8a 0x25c41738065064e 0x92420183fd080e) (w 0xfec00386c30e6a 0xadc092892492eb 0x252416b4983874e 0x1a8c05c80f30bee)) (q (w 0x21fc06180c71306 0x88410c821d0d12 0x3ce1fd86c30e6a 0x1cea4a4c05710c9) (w 0x3ce003897501e6 0xe24191802505dd 0xe9c1ec82f900ca 0x54c49a85f892eb)))) (q (q (q (w 0x184406b80250152 0xbe431b80650646 0x9243d683d912ea 0x65a49ac3a70d86) (w 0x260e0bb89758046 0x11bc217821d1269 0x5432c493588d6 0x167a4c2c00f0032)) (q (w 0x7744a6498789fe 0x1c0798934929b 0x3ce28f85d2800f 0x1760a3805d0335) (w 0x66a49ac51f0991 0x238c499495392a6 0x260609b898091c7 0xb6a4c4c42f07ad))) (q (q (w 0x254a477c06511de 0xbe44c44953831a 0x262e1d389249313 0x12424c6c4390b85) (w 0x17024c7c4e509d2 0xd5c21649918b12 0x14943ec49938772 0xad42858790932b)) (q (w 0x8a447581d2932f 0x3e405048eb845e 0x5422f83930236 0x28207cc0d30102) (w 0xe0a4ccc0850726 0x2141c985210616 0x175c3c4499b88be 0xa4c0328952933b)))))) (q (q (q (q (q (w 0x146a003c00705ba 0xd243cf49538ce6 0x5bc47885ee933f 0x147c18484cb0c76) (w 0x168a31dc2f90956 0xb744a083ff0b06 0x17e41498667065a 0x4fc0a3893312fe)) (q (w 0x1c642428491092a 0xfc1b383890c76 0xb9c2b18323064e 0x63412483bd076e) (w 0x18ee054871b0d76 0x25fc2fc88fb0659 0x10cc49c48f18152 0x121440d8467127e))) (q (q (w 0x24f424a821d0a9e 0xe24478814700ba 0xc8c193803f06ce 0xef431d82e70e46) (w 0x11941f1806501ae 0x1c5c38d86bb0492 0x87406d463b800e 0x24ca478c46b0432)) (q (w 0xa9406d81ff0fa2 0x23c416e82db0526 0x1f4614c894481b7 0x23c610c821d0c45) (w 0xb6c15282c90f3d 0x268615b8932928b 0x25124d1c2c905b5 0x1f1c4958951127e)))) (q (q (q (w 0x11bc1b4871b0d76 0x1c38b846b0866 0x63412480da927f 0x234206dc46b0d76) (w 0xc8c00782f90a4a 0x1941dc82e705ee 0x10bc38e846507c6 0x1a741c68685070a)) (q (w 0x1c8421384150bae 0x11bc35e871d01b6 0x18ec1fd846b085e 0x36e2dd80070e2e) (w 0x146a4a2c5d7132d 0x19c416189910c02 0x1e7c05480b90be2 0xe2406b86450c86))) (q (q (w 0x1aec10e821900ca 0x10cc23783690e36 0x10ac34f83fb08d6 0x1c8c49f88ef0e42) (w 0x1c5c31d83fb01b6 0x543374007800e 0x36e38e8019001e 0x2fa31dc467064d)) (q (w 0xe2423748ef8152 0x26960328326927f 0x3e446f88410149 0x49447189330852) (w 0x210616282da81f3 0xb5a07cc8eb01f1 0x18ea475c2990582 0x13dc2cf463b80ca))))) (q (q (q (q (w 0xb6c10c821d0f3e 0xb1c2c084390866 0x15742e949a79256 0x26ae1d383d89353) (w 0x1e7a4d6c29705ad 0x163c2db49af911a 0x26ce17683229363 0xbda4dac4850929)) (q (w 0x26de1db83b906ae 0x49404e49b98016 0xce40428393085a 0x26f62c785b29377) (w 0x23724dfc36908d5 0x265c47487d90422 0x270629184c8932f 0x74c3ee850b0b65))) (q (q (w 0x271617383229387 0xbda4e3c0151301 0xd5c48649c9801e 0xeda486c3b704ba) (w 0x272e1dc89c906ae 0x147c2e5855d0989 0x130a4e6c4d30bb6 0x3ec4e7c5cb0aba)) (q (w 0x176c26989cd0a3e 0x172c28a88c4939b 0x274e16788d893a3 0x168a4eac2b3105e) (w 0xf624ebc407054e 0x10cc32149d9915a 0x18ec4d349db8872 0x25244ae81968c77)))) (q (q (q (w 0x86442048f991f2 0x10e421986449083 0x269e3d9864492bb 0x27764ae846d070e) (w 0x9ac17682e911da 0x23e419649df858e 0x27861c4832691f3 0x10e421988f913be)) (q (w 0x23e61638857058e 0x11b24efc8ed01ad 0x277c4ee49e3870e 0x277616382ed05d2) (w 0x10e44ae863d12f9 0x5d44ee817713c2 0x14542e2497d91f2 0xe1416d82170a96))) (q (q (w 0x21124bec97d08da 0x98c06b4845871a 0x1d4c00c891c93bf 0xe9c1ee83b8923b) (w 0xe9c1ee83b693c3 0x279e2ed87fe93cb 0x205c17c881307a9 0xe9c1ee89e105ce)) (q (w 0x24424f4c065000e 0x17543c849eb890a 0x27be1c5846e93db 0x1d4a4f8c40708d5) (w 0x95a4f9c4f30b96 0x27ca12bc13b026e 0x158412d49f389de 0x27de17c83d893eb))))))) (q (q (q (q (q (q (w 0x237c07f49f98182 0x8a405049fb84ba 0x1dce163877293fb 0x131c261820f0fd5) (w 0x1226278848893ff 0x165a451c2931145 0xebc1714a0187ea 0x28162c085be9407)) (q (w 0x200c0e982cd0b99 0x1a12503c22f0452 0x36c4478a070626 0x147c217846308b6) (w 0x176c35e871d139a 0x20062928800911f 0x10a420b80db0726 0x8a42f94a078e3a))) (q (q (w 0x20bc15985690b92 0x494492824f13aa 0x172603a8106849f 0xea409289d50d3a) (w 0x45429385cc8be7 0x1d40838101105e 0xea42f9846301b6 0x494503824f0abe)) (q (w 0x21aa127c6bd0e3a 0x11ac23783870712 0xa9c20385a30b06 0x100c1fe886a8be7) (w 0x27ac236846f05fa 0x1a7c1278685071a 0x16ec38d87210be6 0x1c5c00385db0aee)))) (q (q (q (w 0x162c4e8424f93d2 0x1424213877e940f 0x118c22d80db1413 0x12240bb824f140e) (w 0x1c5c2ed888f0e32 0x15d2127c9e9000e 0x15844e84a078bb6 0x282505c9d504b2)) (q (w 0x494506c2290106 0x97c507c685105e 0x26d4236813f071a 0x1c74173835b06a2) (w 0xb3c2e64a118d7a 0x9644178a138a4e 0x28441dd855f0ace 0x118c22d80db0852))) (q (q (w 0x1c742b98a0b085e 0x134c38c81770d7a 0xee42b0890c9417 0xb9c4da490d93a2) (w 0x974214813f077a 0x24342b383a90d3a 0x97234ec17713aa 0x11b409f838d141e)) (q (w 0xb9c1ad8351136a 0x272c2148567077a 0x10bc231845b01b6 0x1c5c35e871d0d3a) (w 0x1c842f9869f1416 0x1c642ed85bb0e36 0x1c5c127800709a6 0x14d42e645f393d2))))) (q (q (q (q (w 0x270c3ee82cd13da 0x1c742f9858b1426 0x27a412785db0d7a 0x16044eb424f800e) (w 0x160431d87948a6b 0x19438d86bb13ba 0x27a412787230e2e 0x1c6c35d897c8be7)) (q (w 0x1784163871700ca 0x1c8c00385f30e42 0x23e22f9c9e9049e 0x17cc269871902ee) (w 0x19438d86bb000e 0x27a412787230e2e 0x93e040809a800f 0x17ce46f856704b9))) (q (q (w 0x62231dc24304b9 0xdb4236418980c2 0x211c0e9469d8642 0x12242b4824104a2) (w 0x149c28f85c7105e 0x18440a745c78a8e 0x77c248832d05da 0x23942d2854f0b06)) (q (w 0xe1c34e48478b3e 0xb5c0fd82228d3b 0x23e627c859d05ba 0x20b409f82931265) (w 0xcb431588f9092e 0x25c417381890d3a 0x1b941fd840307fa 0xc7c47780d6921b)))) (q (q (q (w 0x16406b48ef85da 0x27461b4886a92fb 0x253c4eec2a505b9 0x2040378674929f) (w 0x49447a80a3014a 0x1a2c49488db13d3 0x249c235846f06d2 0x156c149884893db)) (q (w 0x21ac2c183ed1252 0x11ac23783690b76 0x27b42428849924e 0x11bc1c6846f12a2) (w 0x283e18e80d69417 0x2846162895705b5 0xba450ac4f70921 0x8c306814e942f))) (q (q (w 0x13540d58a0a9433 0x17a429f8541035e 0x221229fc27308ca 0x8c4113868d0cfa) (w 0xb8a33ec547045a 0x19c03485c711ea 0x27b4364868b11b6 0x19f429d851f09de)) (q (w 0x11bc1c2846b085e 0x12cc1308a0e910b 0x221446284850ab6 0xfb4494867d0a2a) (w 0x211c43584f50b06 0x249c2dd80070492 0xda42178951070a 0x17a4237838d08d6)))))) (q (q (q (q (q (w 0x14fe29f827308ca 0xf42442c61502fd 0x1e4c12e49ed85f2 0x99447b8235059a) (w 0xb6c32681f90182 0x4942fa81f7058a 0xa9c27f86a30cc6 0x167c2d181e30526)) (q (w 0x21ac34485830462 0xe241c68387085e 0x1b0c495846f08d6 0x17a42dd853f0e6a) (w 0x1a2a29fc27308ca 0x124247bc6a513d2 0x18a42ff88f911de 0x100c20386210c8a))) (q (q (w 0x263a505c38d07fa 0x135447b498f92e6 0x53a0d7c541035e 0x125c19182a500be) (w 0x23e447782f9105a 0x18a42ff860d0986 0x282c31086450906 0xe341fe8403080e)) (q (w 0xd6417b4a0f8a3e 0x23dc2e3802b1437 0x1b244b88231074e 0x283c352868b0e82) (w 0x101c4c78249035e 0x6be1c6838507f6 0x9240d784851415 0x11b20d7c3fb131e)))) (q (q (q (w 0x16ec00381af10d6 0xfec4c783fd0806 0xb04162861a835f 0x167447c82d70c52) (w 0x25cc34e45c789f2 0x6be1fd81af11ef 0xc8247cc95b08d9 0x287e1c38a1d85fa)) (q (w 0x9cc23281af0bd1 0x69405141af8a7e 0x149c04182cf042a 0x8c40928925105e) (w 0x1b141c2838d0d12 0x1a7443541a58e6e 0x25c417381a508da 0x6bc39a86a3074e))) (q (q (w 0xfec203840307fa 0x11942f485bb0a7e 0x236c49441a584e6 0x6be3998951124e) (w 0x99229fc9bf08dd 0x9a246dc2c502f6 0x17dc47689bf82fa 0x12ca510c6230c3e)) (q (w 0x23e4511c36b06ce 0x24a414980f891f3 0xe34435867f07ca 0x11bc23583850712) (w 0x1acc2dd890d0a7e 0x69437086e70dca 0x3e600384650bd2 0x11bc2c184f713a1))))) (q (q (q (q (w 0x101c23585a30b4a 0x1b8407c8699054e 0x17a42dd80070dca 0x13d442340f988ca) (w 0x249c1c2838d0cfa 0x10bc26a851f12a2 0x211e28e88c48cfb 0x23d44f480670ce9)) (q (w 0x962486c68b0462 0x2434242855b046a 0x160c1f682930ebe 0xe14493886b1252) (w 0x11ac237838d12a2 0x2896335851c93a3 0x16ec124867d13a1 0x1c29f846b08de))) (q (q (w 0x196403388c093a3 0x4942d182930ebe 0x23d434485830462 0xe141c4838d10d6) (w 0x1cd429f846f08d6 0x283a460c5bb13a2 0xa4c3af49d189aa 0x153c24285a1121a)) (q (w 0xe344e885c71416 0xe141fd89790492 0x23041fd898f000e 0x23dc43545c7870e) (w 0x16ec4c785c708da 0x23041fe840307f6 0x47c07b80a08b8f 0x249441782cf0106)))) (q (q (q (w 0x11b42308125070a 0x1a74344823110d6 0x1cdc36285bb0312 0x25c417383a70e6a) (w 0xfec20183fd0b8e 0x9c05040f79182 0x147c2a340278146 0x87c16e45c789aa)) (q (w 0x23061d385688ebf 0x4fc30188ef0929 0xa9c34a88490c46 0x6bc2428a111252) (w 0x9244a7867d12a2 0x11bc2358369000e 0x267a0d7c92b124e 0x11bc4a681fb0b06))) (q (q (w 0xb5c49585a30b4a 0x1a8c153853f05ba 0x6be0d787350d86 0x282c4e884850d49) (w 0x180e20386a7070e 0x11b443587a50d39 0x1a9c35183a70c06 0xfec203840307fa)) (q (w 0x16ec0038249035e 0x17a40d280f901ee 0x115c1e840f788ca 0x6960f0814e81f3) (w 0x13120d7c5150969 0x16ec26184bd897a 0x12ec1bd83148c07 0x19f616382d68977))))))))) (q (q (q (q (q (q (q (q (w 0x16c234ac5dd0af1 0x10741de46c38bca 0x23be28185b09093 0x22d247bc4bb0b95) (w 0x13d424848b5808a 0x24a6269857a921b 0xc524a7c5e10af1 0x25e61ea83d306f2)) (q (w 0x267e018849d02d5 0xeea4e8c0730149 0x22843ad4a0b8752 0x141c0b184a2941f) (w 0x28a62698576944f 0x28ae26180fb0989 0x15da516c4870945 0x28c62ed8a2f89b2))) (q (q (w 0x28ce26784870941 0x28ba51ac3a707a9 0x121c5154a2f8bc2 0x3242fc4a37899e) (w 0x1914196870b018a 0x1e8e1ed87a29473 0x11aa51dc41d0b71 0xb7251ec3fd0862)) (q (w 0x9924a6c2a5129a 0x15a251fc1310266 0x90c4c04a41890e 0x290e1dd825f04b2) (w 0x1742522c0e30575 0x84c0904a478a4e 0x4a423c4a498ba2 0x29361cc847c9497)))) (q (q (q (w 0x147c2e54a4f8bca 0x294e029832294a3 0x295629284510ba1 0x174252bc49f0775) (w 0x118c2e84a5988aa 0x10ac2db4a5b8a4a 0x1ef62c587bc94bb 0xf5252fc58b1425)) (q (w 0xf4a530c3d306f2 0x17544744a6387ba 0x299e1f088d294cb 0xd5e1db83570771) (w 0xb5a4c9c993076d 0x134c2ba4a698542 0x29b615387c694d7 0x15d2537c2c70b81))) (q (q (w 0x17742ba4a71899e 0x29d6094847e94e7 0x29de1e8804d07a5 0x29e6069830d07ad) (w 0x29ee1d383dd14ed 0x29f602982310369 0x15d253fc0d307b1 0x11ea540c3df0bce)) (q (w 0xb1c1334a83824e 0x128a543c237150b 0x114c23b4a8984aa 0x2a3606582689517) (w 0xf623ebc1770fad 0x22c0904a8f861a 0x2a462af8a768117 0xeda549c44d08ed))))) (q (q (q (q (w 0x140c4de4a958756 0x2a5e1038548937b 0xfe254cc2c705a9 0x174254dc4470b22) (w 0x16c254ec37506ee 0xd441aa83b50abe 0x2a7e0658a8686ab 0x29da53ac45514e9)) (q (w 0x135c2bd4aa1875a 0x2a9615085a49547 0x292553c2a10499 0x297a554c39700ea) (w 0x175c4cb4a5f8bae 0x2aae2948544932f 0x1522556c31507a1 0xeb44074aaf953a))) (q (q (w 0x2ac615f82d4901f 0x16c2559c5e50f39 0x2ad62c585030bae 0x15da55bc2010a39) (w 0x13c18a4ab98bb6 0x2af6110819a9577 0x1dfa55fc41d0769 0x2142560c41d0bb2)) (q (w 0x11342e54ac389a6 0x26562288994958b 0x2002563c5990bd1 0x20062ef832f071e) (w 0x212a564c77704d1 0x200c417884b859a 0x2b2e117822903a6 0xf5c1e983111405)))) (q (q (q (w 0xc4404087969407 0x108c03a81008f2f 0x60c11381b8959b 0xd3c1f3832c959f) (w 0x2b4e018816695a3 0x128c56ac4a103d6 0x140c3ce85b10aba 0xac44d84ad78bc2)) (q (w 0xeac2fd49b183a6 0x157c2ec889c8bf7 0x1dde3bb8266913b 0xa040e94ad98196) (w 0x2b6e2da85b103e2 0x168a07cc3ad01f1 0x14442534add8552 0xb1c21b87c08a23))) (q (q (w 0x4bc0998aa68f83 0x252c358412f8d6a 0x252e15f82d68d6b 0xf1a457c8af0775) (w 0x13d42494adf885e 0x1e3e3c783c695c3 0x96a571c7c90da9 0x4c45464ae58ace)) (q (w 0x6341394a8d8266 0x28fc15f890095cf 0x2ba628f88669203 0x2bae09981310f91) (w 0x1b5406589010d75 0x4cc09887c904d2 0x1e5e03387969203 0x1b52576c5d71201)))))) (q (q (q (q (q (w 0x2bb65768aef95d6 0x1922578c34d0641 0x134c5404af38c82 0x2bde21785d095eb) (w 0x9b435a4af98a2a 0x174c2af83d895f7 0x1c26f86b095fb 0xefc51885db0aee)) (q (w 0xf7c34a46b195f6 0x1a5435886be8d2b 0x4c40998ae315f6 0x1a5454686ba8d2b) (w 0x160421b85be8d2b 0x147c25a86c68d63 0x4c42ef85d10a2a 0x2a3435d8461026a))) (q (q (w 0x128c283880295c7 0x13342ae815d0306 0x3dc26684c50d6a 0x147c2e985d10aba) (w 0x118457686d1025a 0x2b8c35f8a8d0d76 0x2bac36a8a3f057e 0x4c40d7412d8d2a)) (q (w 0x157c4ec41af826a 0x118409a81af0ba6 0x28fc15f8a8d0d76 0x4cc09882690182) (w 0x1b1a098caeb0daa 0x2702096c131025a 0x3041ec41318306 0x4d61bd88688267)))) (q (q (q (w 0x4b409741af898a 0x4be28f8602825b 0x201a34ac5e31111 0x1aee21b86b585fe) (w 0x225a35fc55f0775 0xd1c20646c7844a 0xd9c2a887e48dab 0xe1423649c18652)) (q (w 0x28a251fc42f13b3 0x134c0974a8d8bb6 0x15341bb8532825f 0xe542a64ae38a8a) (w 0xf6c4694aeb8a12 0x24043684aed874e 0x175c3684901825a 0x4b64808aef025a))) (q (q (w 0x2ba2368c3a714c5 0x177c38949018bae 0xd561a983548e27 0x2b3a3cbc0d30f2d) (w 0x4ac5664a6389aa 0x2b3e2728ad0959b 0x1db2098c4d50261 0x162c15e476d882a)) (q (w 0x200619d8800857b 0x26ea3f1c1d70fc5 0xeac4dc49bb865e 0x2b4626c8ad69373) (w 0xae24a8c34712a1 0x2e448b42b9890a 0x157c52b4917825a 0x10ac2da85b912d6))))) (q (q (q (q (w 0x644e34a57856e 0x157c48783ba938f 0xadc3d3896b0b72 0x25543ed47a78856) (w 0x9340fd82770152 0x8dc3f88269032a 0x9323edc12d02ee 0x8dc3ed819503b2)) (q (w 0x65a0cac01f02ee 0x1f620bcc17900ae 0x177c52647db8bb2 0x214626f8850921f) (w 0x29361d080c50791 0x9e41324ad785fe 0x1fbc25a427984ee 0xbda3f7c1fd03f6))) (q (q (w 0x12ca574c031093a 0x2bee2428aef85fe 0x16e24c2c7371309 0xf1a15ac50b056a) (w 0x196c2204aff818a 0xb9c1904b018c42 0x8fc1344b03877a 0x75c0a94b05819a)) (q (w 0x2c1e29685d282a7 0x1a0a584c025064d 0x1a3400a800f0032 0x2c362ea87d89617) (w 0x108e1ca842308f9 0x192255fc3db157d 0xa942d1464987da 0x10c02383d6961f)))) (q (q (q (w 0x161c21d85be9623 0x2c563b885c09627 0x4b421d843d0f3d 0x2c662b183ba962f) (w 0x2c6e236834708d5 0x227a40dc12d1035 0x4b40b9489f825a 0x1c1e096870682e7)) (q (w 0x17ba2f5c12d0bd5 0x4b42fc45ef825a 0x17c609685f08bf3 0x188a2fbc12d0bed) (w 0x4b43124623825a 0x187e096861e8c4b 0x186a2fac12d0be9 0x4b4385461b825a))) (q (q (w 0x26be09689ae8e17 0x23c23cfc12d0f3d 0x4b415548f1825a 0x25a609689688557) (w 0x25fa316c12d0c59 0x4b4195497f825a 0x23b609688ec8657 0x28e2510c12d1441)) (q (w 0xe142a6412d825a 0x185c0bf4a39842e 0x190432b4b1d8bee 0x188a58fc6d50caf) (w 0x17c43364b218bee 0x1f941b783010a36 0x51436e4b238eb6 0xe343484b258e2e))))))) (q (q (q (q (q (q (w 0x5442fb860e964f 0x3c00a867682a3 0xcb2594c72b0032 0xb044784b2b8bf2) (w 0x1e7a596c2d705ba 0x16942c2858309ee 0x4e44114b2f8b46 0x102a598c4c91047)) (q (w 0xf5a599c61d0caa 0x54259aca03062a 0x131a0a8c24d0046 0x191259bc1850622) (w 0x146a59cc4350862 0x32c1334b3b83fa 0x16ca59fc237167b 0x21a25a0c4ed09e6))) (q (q (w 0x13342624b43808e 0x2d1e0a2819a968b 0x2d26262804f0985 0x29fa5a5c4f109de) (w 0x2d043a74b4d8622 0x2d460bb87f0969f 0x2d4e53d83a71559 0x23025aac1770331)) (q (w 0x1322460c4f109e6 0x32c5644b5785f2 0x13c427784c296b3 0x2d7652e86a896b7) (w 0x13cc2d84b5f8e9e 0x2b4c2504b6189da 0x2b42ad4b638946 0x7345a587ea96cb)))) (q (q (q (w 0x2d9e27784f1098a 0x2da602680490515 0x2da4091812501d9 0xcfc008804d0092) (w 0xb460e681d105a2 0x93414982a1169d 0xb4219fc237028a 0x21a41e2842f0b96)) (q (w 0xcec27784f305f2 0x2ac42e642d18e3a 0x13bc2798a990ea6 0x2ac65b38541042e) (w 0x1443cf839f05a1 0x25441c3816f02e2 0x1bc23482650c5e 0x1cac11a83fb0132))) (q (q (w 0x17ec08180ff0e3a 0x464230845513f6 0x45c2178111022a 0x13cc2e685cb057e) (w 0xa9411984e309de 0x1d3c15386a90532 0x1bec55882931682 0x15042668737067e)) (q (w 0x1b9c0e681c716ce 0x4463f387528133 0x135404cc2170132 0x1cdc3c984a2822b) (w 0x13c427681d1039a 0x44610b8110822f 0x13cc08887a90ba5 0x17b208cc21709de))))) (q (q (q (q (w 0x74606581c7920a 0x201a119c3a7157d 0x1c7408c82f9085e 0x118408c42d18622) (w 0xcfc3ea8752867f 0x13140b78119085e 0x21a408a84ef09e2 0x132208cc33b05a2)) (q (w 0x130a08ac4ef022a 0x13c427781150346 0x1f9a04cc1190132 0x6a412e4115842e) (w 0x2d7a08cc29304b2 0x13cc149829f0542 0xb143cf41a389da 0xb1c483875285a3))) (q (q (w 0x85c0d182dc867f 0x1e4e1e1826a8c5f 0x99c1608a190c3d 0x63427181df0196) (w 0x1154236872a8f53 0xb1c3a985d3085e 0x254627784f3057e 0x1f1408c82351679)) (q (w 0x27ee31786fb0e3a 0x78c30d8a231449 0x124c16082c712a2 0x236c57787a913f6) (w 0x1c743e28119046a 0x1bec08b848509c6 0x46604c87410c5e 0x13bc27982bf067d)))) (q (q (q (w 0x77c0f18492867f 0x85c19f82da8c5f 0x13cc56241198232 0x177444347a989de) (w 0x1caa443c4ef09e6 0xe9c38e49518bce 0x28662f8895c93f7 0x1f22558c43708d9)) (q (w 0x2d52246c177091a 0xbfc5074abf80ca 0x1b9c10b8abe941f 0x26608c80990e82) (w 0x46618380cf1155 0x13cc2e682bf103d 0x26604c854109de 0x207e0a7860d0c3d))) (q (q (w 0x22ae27782bf14b1 0x4423d8c0c10f61 0x1940cd40998132 0x296617f81d08223) (w 0xb1c246879310ad 0x257c2e9479382ee 0x2b16312867292bf 0xb7259ec2ff0e39)) (q (w 0x13b42514b4f8496 0x2642a24b5589e2 0x16825afc4ed09de 0x17845af4b678b02) (w 0x2dae2ed8b5e96d3 0x1c742a3843713b1 0x13bc1f088910e56 0x15ec3a9809909da)))))) (q (q (q (q (q (w 0x10dc2e149d996d6 0x1b9c0038b6d858e 0x1d3c2c089d904da 0x2dbe5b5875316d2) (w 0x151c1c28ab10ea5 0x13b4277809916d6 0x2dce43887c696e3 0x2dca5bac1450499)) (q (w 0x2dc438e8b73874e 0x122c5b786fb0542 0x1d4c3a789d90ae2 0x2dbe5af8b6b16d2) (w 0x9442b48b6d13f5 0x1d3c2c089d909e6 0x13c45b5875316d2 0x27665b7873716aa))) (q (q (w 0x1bec4fdc2a10fc1 0x1cdc5aa813f13b2 0x25445b4874f16de 0x137c373495196be) (w 0x5dc46749d992a2 0x136439b89d916ab 0x254426987410e3a 0xbb424a4b5f91ce)) (q (w 0x19142f88b69828e 0x324062846b07fa 0x138c03280d70ed2 0x276421b86b10a2e) (w 0x1cac2698741090a 0x1d3c2ed87530bce 0x136439b8b5f0bc2 0x8d412646b192a2)))) (q (q (q (w 0xa840a283a70ad2 0x13c427980070df6 0x1d3c2f3872b13b2 0x136439b8b5f0bc2) (w 0x1ac6358871d12a2 0x11b2443c8870e55 0xe144f989d9885e 0x15bc04c84ed0a92)) (q (w 0x221c4a884ef0d62 0x27645a948878ea6 0x15cc19d8ab10e3a 0x15bc2778549070a) (w 0x134c04c84ed0d62 0x1f9a4ecc88712a2 0xe643468b5f8442 0x152437389d90e56))) (q (q (w 0x26427684ef09be 0x221c4a886b10ade 0x221e02483148d63 0x1843d48b3d0649) (w 0xcec19a868d0736 0xf6c1eb47a9870a 0x304065871d089e 0x276605b8a2092a3)) (q (w 0x11a259ec3d70e39 0x138c4ae864507fa 0x17c411f8b6496d7 0x17c25b2c32705da) (w 0x2db619382ed016e 0x69624a81a50921 0x18345b2805f0636 0x160418182fd16d6))))) (q (q (q (q (w 0x932306c485142e 0x145c2df4b658472 0xafc2e94b6b8872 0x13bc27982a105ae) (w 0x1ac407b871c96df 0xf8c58140f78b32 0x122c07b83bf05fe 0xfec5b786fb022e)) (q (w 0x16642f4846d085e 0x2c0e358846f08ca 0xc0c5b8c02512fd 0x204406b832716ef) (w 0x2dbc58186e700ca 0x11b4237842f080e 0x13b42778547070a 0x166423285e90132))) (q (q (w 0xc4c1114b038d62 0x2dbc310842f0c52 0x285c47c8b2f07fa 0x136c39b84850fc6) (w 0xb5c0fd84e3031a 0x2dba597c2a105ba 0x241a5b7c46d085e 0x241e15f84ef09e6)) (q (w 0x2de62fc863705dd 0x1c7417f80c90646 0x2a45b78389120e 0x19424580bd01ae) (w 0xb5c59786e709c2 0x241e35884ab0542 0x14743358a3d0c41 0x3dc4678afb0402)))) (q (q (q (w 0x1cdc2428a1711f2 0x17a42dd84e309b6 0x1bec358859908ca 0xc9c2038b7681ef) (w 0x2cbe032846f1022 0x19142ff8983017d 0x260e27183fd080e 0x18942c18667130d)) (q (w 0xafc16d82190f3e 0x2534495842f0ba6 0x13bc279898308d6 0x32c38e498389c6) (w 0xe241c3898296df 0x122c06b80a9165e 0x3dc37384e100ca 0x17a42558b03120e))) (q (q (w 0x3de358859908ca 0x45c092848b1315 0xa9c37d83fb0d52 0xb5c3f8846f0526) (w 0xe6c434816f067e 0x130c5a584c5070a 0xcd427784d50b8e 0x26427884ed0676)) (q (w 0xbe4408433f88ca 0x13bc2a384c3070a 0x241e04c84f109da 0xa84437826305ad) (w 0x1a4c1c06501ae 0x1cdc4c186fb0196 0x19406b8907099a 0x3dc3a0833f0dce)))))))) (q (q (q (q (q (q (q (w 0x1ac42cc84650bd2 0xbe417f8b3c81ef 0x244145433f864a 0x1d04065871d166e) (w 0x18406b80c1067e 0x11d423983990d1a 0x13bc2a3838508e2 0x13c4276833b039a)) (q (w 0x2db2048c5df0132 0x88c03080d70c02 0x24c430f861b0c52 0x13e427187d105ba) (w 0x7362c082a10b42 0xa2e22783db08f1 0x35c19282f912a1 0x11c63f18b20867f))) (q (q (w 0x235c16d88ff0a32 0x11ce3e884e3058e 0xcfc23ac05f00b2 0xa2e20f828a867f) (w 0xee417b801d08e5 0x180419a83db074e 0x35c5b7873701ae 0x1d0439b872b08ea)) (q (w 0x1d4c04884d509b6 0x2c82048c72b0bbe 0x10416480230152 0x66c3e880d7054a) (w 0x88416e882105b6 0xe141cc88110d1a 0x198a239c06509c6 0x77427f89310bea)))) (q (q (q (w 0x1f1c2d082dd069e 0x11d63e8858109c6 0x9446b84b10645 0x65c0cd817305a6) (w 0xa9437d8933027e 0x2a423a82930542 0x1ac427187d101ae 0x138424586e700ca)) (q (w 0x11cc2a386b10956 0x26439587530dce 0x23c2169c4ed09de 0x2f416e803d0bee) (w 0x2a427182a110de 0xb7223ac06501ae 0x18b42fb82a711e2 0xc9c01f82ed08f3))) (q (q (w 0x2a403284e31022 0x5bc47888208d63 0xefc18484cb0c7e 0x1d0427884e309de) (w 0x8740cd463f85f2 0xf0c38e41438286 0xfc1b3863f1036 0xf6c3fe463f89c6)) (q (w 0x1c740648478920f 0x205c17382ed120e 0x2a423a86b10c7e 0x160427187d101ae) (w 0x1d0426687370286 0x13bc04c84730a8e 0x1b9c169806509da 0x1cac2ef87530122))))) (q (q (q (q (w 0x23c40cc409181ee 0x22ac16d40f782e6 0x11cc34687530442 0x13b427785490732) (w 0xdb432242d38132 0x11bc23683fd0806 0x942f882d30e56 0xc9c06b803f0152)) (q (w 0xe14271881100ca 0x26427684ef0a92 0x1ea419f875285a7 0x13543a083850732) (w 0xb4c37384db0e6e 0x13bc04c85450a92 0x1834190433f89da 0x10dc38e897105ce))) (q (q (w 0x11bc1fd846d039a 0x1cac236842f13e6 0x136c3a08737067e 0xe1416986e709aa) (w 0x13bc04885450a92 0x2d72048c09909da 0xb0c16b8293052e 0x11ba0e6c4ed09e6)) (q (w 0xb4e1c483270696 0x138c4ed88f1157d 0x11ce149867c867f 0xcfc23583fb0b6e) (w 0x1d4c27684f3039a 0x1b9c03282d30bae 0x2443a785e50e56 0x17c401e886e839b)))) (q (q (q (w 0x24dc003893d0df6 0x10cc21c843712ba 0x1cdc054806509c6 0x26bc47889a2867f) (w 0xe1c40d85870c86 0x50c19f888d08da 0x7343a084cd0e6e 0x35c2eb875309c6)) (q (w 0x1cac373806505a6 0x736048874f0bca 0x11b401f80251431 0x151c1c28811064e) (w 0x35c05482d3039a 0x17943a9872b00ca 0x13b427184ef0bae 0x1b9c048874f0132))) (q (q (w 0x92c07882aa839b 0x25c13b81df0592 0x138c16e82db0336 0x1fb45a040978442) (w 0x88404b87531156 0x1d3c1cc868d00ca 0x15241c286e70122 0x26427684ef039a)) (q (w 0x11bc1fd8b60812f 0x15241c280970e56 0x26427684ef039a 0x125204bc0910e9e) (w 0x2a42f882ed0046 0x3c624280d70c02 0x1bec35482b714b9 0x1642f880b7016a)))))) (q (q (q (q (q (w 0x13cc4ae80f100be 0x11ba0e6c4ed09c6 0x70e1c482e90386 0x9de11a88c10e39) (w 0xfac1f4855b0eb6 0x1644b4433f88d6 0x191407883e980be 0x70c0e6846b067e)) (q (w 0x1d3c271848511f2 0x10dc13b824c81e3 0x1bec09f846d0346 0x151c08b84a3070a) (w 0x13b4277873709b6 0x18a208bc09909e2 0x88c02f80590bde 0x246c0ec83250347))) (q (q (w 0xb6c16b88ff05f2 0xe6c1638b5b0126 0x1d0426a8547070a 0xcd4277811701e2) (w 0x63404c84ed0676 0x179439585d70ea6 0x8cc38e40f18e9e 0xc9c19282e705fe)) (q (w 0xe141cc868d00c2 0x11bc1fd85b0822f 0xe143a081170e56 0x3c42a2854909aa) (w 0x13cc048874f012e 0x24604c84ed09de 0x189204bc2c31321 0x5d42f840998402)))) (q (q (q (w 0xf9c2cf40f18c3e 0x3242fc41178b06 0xa6c2d041cd818a 0xe441842778b0a) (w 0x184a19ac0cb0076 0xcfe0bf833b8c36 0xe6e16482c30c45 0x93223ac16f04d5)) (q (w 0x153c25a447983ae 0x13b6201893e89c7 0x2bda277c40313dd 0x33c2f844f1857e) (w 0xb540c787f089e7 0x4660be81188c1b 0x18fe0ff82030969 0x6c20c7c18f0499))) (q (q (w 0x65a0d8c16f027e 0x6560a28485032a 0x7342fc83070791 0x1d143de8746860f) (w 0x2812346c7270d4a 0x115448746a986de 0x1b9e02b80d68d63 0x65a37dc4f90b41)) (q (w 0x32402b83c90082 0x1cae2c285a08e3b 0x54e0cb81530331 0xa1a39bc4b104d5) (w 0x1b9a3a0c4e509d6 0x2ce419685f1039a 0x1bea3a7c431086a 0xb3c43346fb854a))))) (q (q (q (q (w 0x9ec2ad47538a5a 0x1ef600f89748f53 0x1fb600f80230335 0x204627584e90ab5) (w 0x2352028c08100a1 0x1d32455c4cd0a3e 0x2d92460c9230542 0x16bc253493d8536)) (q (w 0xde01b8324927f 0x5dc5a885bd0971 0x121c28f8b4492a3 0x262e0bb84b892eb) (w 0x1f6a4c8c55d0941 0x133425049ef8a5a 0x23f606688fc93e7 0x1bd438089750ded))) (q (q (w 0x27ce24389f29433 0x2afe37a86f70f02 0xac20e9c09103a5 0x24441742b18122) (w 0x1e2e048878a905f 0x23723eec0910fb9 0x24400748dd8122 0x560488014801f)) (q (w 0x265a00cc0910031 0x2444e149978122 0x272e04889ca9387 0x27224eac09113a9) (w 0x24442d49c98122 0x2b6e0488ada90b7 0x26c2565c0911595 0x2444e349b18122)))) (q (q (q (w 0x2bde0488b30938f 0x156a048c0911045 0x8f43d44823847a 0x2c0e493874c8f53) (w 0x1b1436b89750d91 0x16144114b2f8272 0x2cc600786789047 0x197a59ec2c50c45)) (q (w 0x5433a4b418032 0x24d25a2c00f0032 0x545984b4b89aa 0x141c2514b318032) (w 0x4dc12d4b5b82b2 0x141c2544b5d8276 0x194a5b0c4db02b2 0x23725b2c00f0032))) (q (q (w 0xb3c5234b6d9426 0x74a5bbc7dd16df 0x1bc0194b7b859e 0x2dfe2a9824c96fb) (w 0x2d0600780151681 0x2e0614a829d0c45 0x168a5c1c2a70d31 0xc041e44b8596fe)) (q (w 0xb3c5244b87819e 0x2e26093847c9493 0x1742583c2cf160d 0xac43c44b8b8a2a) (w 0x175c5bb899c8f13 0x2dde14c82d6933b 0x35a3c4c5d90f11 0x8b40e9405580aa))))))) (q (q (q (q (q (q (w 0x3840e94b8d844e 0x41c0818073171f 0x149c2a44b918562 0xd4c15787dd171a) (w 0x162c28485b10b66 0x6400a801a9727 0x116c2318b95801e 0x1a5c2eb8b93133a)) (q (w 0xb664ab82d89727 0x52614e81490499 0x11542128a490f11 0x545b247898bb2) (w 0x2d9609f84a49493 0x23f45cbc1ff02fd 0x75c16e4b99960a 0xd1c1904b9b83be))) (q (q (w 0x170459d82d4868f 0x2e7e1c7847c973b 0x24c416a4ba18bca 0x264628189909747) (w 0x131a5d2c8ef09b6 0x13742bd41af835e 0x2ea62ed85ce974f 0x3fa5d5c4df0af5)) (q (w 0x135c2bb4bad80ee 0x213e0ac884e975f 0x13125d8c0610d1d 0x200c4254bb38a46) (w 0x114c36d484b83a6 0x2ede2298ba0976b 0x16bc11385290a91 0x116c36d4bb98fba)))) (q (q (q (w 0x2ef61a483209777 0x128a5dfc5e511dd 0x1d6a5e0c50309b6 0x20bc4254bc3885e) (w 0x2f162ea87ae9097 0x97c120815503a5 0x2f264178bc784b2 0x174a5e5c33501ad)) (q (w 0x109454145318a62 0x274e4e988dc9507 0x2f3622384510db5 0x2eea5e7c4871781) (w 0x10bc5b64bbb88c6 0x2e8e1648ba296db 0xb425e8c5150991 0x5bc1344bd38582))) (q (q (w 0x2066166881897ab 0x4025ebc3950901 0x185459c4bd981c6 0x2f4617c8bd097b7) (w 0x8ae115822503a5 0x1b6a5eec5d70ead 0x21a42654bdf86ee 0x2cf61608b3c97c3)) (q (w 0x16d25f1c38d0649 0x4dc5e04be58562 0x25464a883c497cf 0x2fa626182f90791) (w 0x2fae1bc837308f9 0x124a45fc38d117d 0x23a25f6c485028a 0x2fbe2c585cd06fe))))) (q (q (q (q (w 0x74a09ac13513fd 0x12c2634bf18112 0x14b629684c497e7 0x14b25e7c15d179d) (w 0x2472296c1d30122 0x74a5fac51f0a42 0xb340e94bf78a16 0x142c0f3854497f3)) (q (w 0x225e114889697f7 0x2ecc5fec2050a89 0x14a42a14bff8a46 0x2ff61078bfc9803) (w 0x10662c684190b6d 0x2dea5e8c16f17a1 0x13345164b7b859a 0x300e0938480945b))) (q (q (w 0x1e7a602c5f71701 0x116c5a24c0783ee 0x302e14082ba9813 0x2f82606c1410499) (w 0x2f8604780890426 0x2652485c02f1215 0x179457549958bb2 0x1ac609486b095d7)) (q (w 0x2f9a145c1270515 0x11844cb4be7827a 0xcae0ee832a932f 0x2afa5a9c3dd16a5) (w 0x2d745e44abf8b32 0x95e12b8bc69793 0x2f823c4c1270f11 0x5ec3f7420d841a)))) (q (q (q (w 0x160028b988fdf 0x286a40dc96f1035 0x127c5218b998012 0x15842db85670776) (w 0xadc12f842b04b2 0x1e9e52b87a69487 0x23a647489ef15b5 0x270a4f7c487025d)) (q (w 0x1b141678a57859a 0x163c5fb4bc78b16 0x2f8615885b50b72 0x2f825dac4491769) (w 0x11544ce4bf796de 0x1d4c52b8900981f 0x1e42608c5d70b16 0x14a40e949139226))) (q (q (w 0x30560bb826a9827 0x1494293834111b9 0x14c260bc5d50fb2 0x25d2298c463059e) (w 0x180a60cc9010416 0x180e24384cf0a56 0x19460dc0cb01ad 0xe461c8847c983b)) (q (w 0x307e0938bb508f9 0x95a610c5e114d5 0x2b545164c238fba 0x1fe42964ad5890e) (w 0x24240e94c25971a 0x147c26249098fba 0x309e09c813d0dae 0x148c5318b4315ed)))))) (q (q (q (q (q (w 0x3c1724af78396 0x5425a1c0150032 0xf1a0a8c1bd052a 0x2b545594c298192) (w 0x2922615c4cd0a06 0x1eaa616c415084e 0xe6c16d4c2f8756 0x1c143bf4c3191e2)) (q (w 0x10ac34b47058b16 0x30ce14a88f08d2f 0x179461ac5d70e61 0x30e60378106986f) (w 0x30ee20a84270db5 0x2e52103c20703a5 0x10ac61ec415084e 0x121c0af8876987f))) (q (q (w 0xa5c15186229883 0x31161a882f69887 0x162c2ec845511d1 0x311e10d82da91d3) (w 0x2c5428a8b5703a1 0x11d606584750196 0x20245648bd10f1d 0x47a3c7c4370196)) (q (w 0x10ac5f24ac9971e 0x1bbe0a286ee96af 0xb7a5a7cb4f0335 0xbc41a080150032) (w 0xb8c1dd4b8f85ea 0x5400789c90032 0xf8c1db49c98682 0x1ecc1648b2297cb)))) (q (q (q (w 0xe1c096839f1626 0xd141914c49886e 0x1b9e06486e69897 0x20e2626c0c912f9) (w 0x20e6215858d0752 0x11d23e0c0cb0f81 0x186a627c2c709aa 0x146c032866b0286)) (q (w 0x133411e81710dea 0x99c1358b15087a 0x313c36c877308ea 0x12ac54f86f9058e) (w 0xb9c4864c518196 0x314e1f08c20921b 0x23c262ac2e7102d 0x315e16e82d70586))) (q (q (w 0x23a262cc4d30f1d 0x1d4c5ab48e9883a 0x2e0459647538b16 0x31761b3896898b7) (w 0x31342fb8c5b1639 0x8dc59f826903fe 0x314425587510196 0x2cfa62dc0b7017a)) (q (w 0x316c4808c5f857e 0x31862318b0c98b7 0x118c631c4271661 0x29445098adb08b6) (w 0x162c35b85d71202 0x316c628870118cb 0x318e20a8c6298a3 0xbdc017802b0139))))) (q (q (q (q (w 0x31a61cf83c698cf 0xe8457f4c6b8876 0x2e460928b9095ff 0x2c6c23688fb12c9) (w 0x1c9427a86ee92cb 0x1b32377c8ef0b62 0x18944a947a58f4a 0x31b614f8b7492a7)) (q (w 0x9a2637c16b04b9 0x21a2638c23702ee 0x4e409e84cb06f2 0x133456a4c738026) (w 0xe4c2a44ad58a06 0x32c6384c758d26 0xe742aa88ae98ef 0xb361668a5a915f))) (q (q (w 0x26745b78c3b03a6 0x1b3c50489451776 0xd041d485689877 0x15a263cc13b027a) (w 0x540e982e30506 0x12241a08019001e 0x29944808a5b08b6 0x305a141ca5f0b16)) (q (w 0x2b6c63c833908c6 0x2ad438285b50506 0xa0e52f8a090b16 0x30f260bc52518c1) (w 0xa0c60b842b0176 0x162c1678ada8507 0x2fb44518b7498c3 0x1aec39e48a3846e)))) (q (q (q (w 0x276616089d88d77 0x23bc5d2858d171d 0x2e3c2c688ee974b 0x28dc51985210766) (w 0x22ca5f6cc210a06 0x31ee0bb82690ab2 0x1f743f5800918dd 0x1acc5b64c6f8416)) (q (w 0x25142c58c7b0d6a 0x2e641dd4b6d8196 0xde461688690efe 0x15942b18c6f126a) (w 0x2734269812f1202 0x21fc4a283bf0dc6 0xecc2544b998196 0x13644588a0704aa))) (q (q (w 0x9562c58ab50a06 0x2e6409e812f0d91 0x95612a8a309733 0x95612a8b6d1731) (w 0x1bbe3d2855f0ddd 0x13d41dd82e70d71 0x16d42dc86b98abe 0x1bbe377829316db)) (q (w 0x157c2ab8ae10d85 0x51420e87a516ea 0x28ec35c85b48f4b 0x1ae620e87a50526) (w 0x29423d2cc770e65 0x31541dd4b99888e 0x1bb43a38c5585fe 0x23bc2af8c2b156a)))))))))) (q (q (q (w 0x30443934c2b883a 0x1b7c39286c116aa 0x31ee2318b6e98df 0x8842a483930d0d) (w 0x303c3764c7d842e 0x303a63fc41d0d66 0x21fc63f4c81883a 0xbfc1914c7f8196)) (q (w 0x150c26687471907 0xb9c5c7838f0a52 0x2424032855f0776 0xad42cc87850dae) (w 0x16342818ab50916 0x1d6a642c41d11de 0x297c5f04c87873e 0x1bcc36080bb0d42))) (q (q (w 0xe7456f876a9913 0x149c06583bf17ca 0x1b043828c891212 0x2f9605d86f295bf) (w 0x152c393837514a1 0x4fc0d581a912b2 0x1e4412084f504ba 0x31ec3ee8c231386)) (q (w 0x308e29286c10b16 0x322620a84271651 0x213c5c68aab03a5 0x136c281855d0b1e) (w 0x1dec28489c8909f 0x2dbc0e94aab8eda 0xea42238a9b050a 0x1537)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1324114371378741267),(3,1026920227353051177),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(19,7674638256168252850309),(27,43985162919943),(40,7305658333200229924999),(42,1476534279),(46,55528558764037),(69,8191286718314249896071),(72,1040433780048076967),(75,8523726907),(76,15089936610131060293671),(87,1270064574820999191),(109,981902380337037398),(120,262460819450183666109136388100),(121,1148555359436914878),(123,8194355954295583227463144491253764),(124,1148538315999994054),(125,1121523314164293729),(126,69825498677335),(136,3221561380),(138,1450111),(139,68726725271643),(140,6912925703),(150,32040002613045330979684356),(151,140204444541154),(152,127006881996969),(153,999917328870719511),(154,72241878051680067519840390),(161,55528357437448),(164,55528894382125),(167,10773132750418941878276),(168,30225322444884697820577798),(169,88255274414892394825711620),(179,810742502202318980),(180,1026919682631073957),(181,1026915284316102788),(182,1026919682362613892),(185,262474420308376188456381071364),(188,56627600588807),(191,10847144907794660253702),(196,6510116881),(197,126455515504774),(199,2213848007116476194855),(202,3911173669916938412070),(206,5839044646),(208,9335174028461703037104),(209,14811038588914363713847305),(210,88255311515560969450618884),(215,8560329705974331129990),(216,6789194545577391874085),(225,55531914666061),(227,47833453936662),(230,224855966539780),(232,5839044670),(233,102266259734690),(244,1153052362061512877),(259,860289795288826018),(262,1040455773099253903),(277,837766848812695697),(281,139103322169540),(291,102266662445202),(295,6493974569610130817159),(298,633902378470289130479564890199),(299,846777897163538601),(315,68726724976693),(316,4094124070),(321,1153061709319970869),(323,68727664902197),(325,123709488234653),(326,124258908332187),(327,4026867729),(341,307041168527758110209454997532),(344,1139514621251829917),(346,1153060607593193645),(348,463926291520200745),(350,1148555906038276252),(358,140754602811579),(360,32039854985043497454092332),(361,6510190600),(364,463926291117604911),(367,887298196832829572),(368,896305396087570564),(369,950348591616016516),(370,124804368744580),(379,125358017388676),(386,463924093772251215),(387,15089900570890291265540),(393,6510329873),(394,126457663250566),(395,126458200121478),(404,69827176439887),(405,4575283464424686755886),(406,1837526928123871308),(408,923326993851793540),(410,5838544903),(411,932334193106534532),(413,1328620168083259436),(414,986377388634980484),(415,262474118076930293647676858374),(416,119860593524899),(419,51132458647620),(426,1153060607324987597),(427,14497235149),(456,77379554490089513927573649),(461,1819524075560099884),(466,1751949738842415122),(500,37480611536681379444654089),(524,1139540462795194525),(529,9445746397714998100125),(568,2535563674272304291895293711007748),(569,1548415),(570,1044962115666501694),(572,270245118056210477),(580,15436906723),(582,69825901150249),(605,131407277514886),(606,75264413966151874183225470),(607,125908847100037),(625,67627347927078),(630,8389402701),(631,68725986926609),(632,1153061708312076351),(633,1787976882365546500),(639,1639370194458083372),(640,1639378441399271468),(648,8449626711987856973988),(649,1135037413527748780),(653,1648378493358686254),(654,1648386740299874350),(662,631419546256495266526410383522),(664,140204511453359),(665,1144045712428351662),(666,69827377766429),(671,6510313551),(715,1144052860663316666),(723,9482765988851745439922),(739,9408902454111483855017),(740,8117490733720645378193),(757,213856219611140),(758,5839142982),(759,216055242866692),(760,218254266122244),(761,8412665660499171803277),(762,1751958533056086060),(763,222652312633348),(764,224851335888900),(765,99516138307731),(766,3350799),(767,3252501),(768,56631627014151),(769,1148554809681158351),(770,3350805),(772,3350811),(774,279256165802909733),(776,3350821),(778,3252519),(780,3350823),(781,1769972931565568044),(782,1751958535203831884),(783,1783483730447679532),(784,1769972933713313868),(785,1819512527466643500),(786,1842030525603495980),(789,3350833),(790,234202574994063364),(791,55531914371117),(793,3252549),(794,3318085),(796,7181475876),(797,103366241058963),(798,3252551),(799,56631426015279),(800,1806001730732277836),(801,1824016129241759820),(802,1783483732595425356),(803,1787978535861379090),(804,1801492083522560018),(805,1837518131762454546),(806,3288719382),(807,3318109),(808,80273342496875),(809,756685010740740136),(811,1571814550109012044),(812,1026900988382969956),(815,1134987379439861884),(820,1143994578694602878),(823,963850593599782998),(826,1035908187637710950),(827,1008886589873487968),(828,810728206269186100),(830,1040444),(833,657604719426961424),(838,633894820027031418338370387996),(842,139104932921569),(843,139103053307932),(846,6510207044),(852,572025878461669447),(856,140202833838225),(858,6912983127),(860,9445872500146851717161),(861,9371972866791053205591),(863,16846127300),(865,1139548160517742812),(867,7674633757517434462344),(870,454900949786730537),(872,136904097587350),(874,12839492372788973019164),(877,1117012568181407864),(883,5838807047),(887,633901772937337518515332489257),(893,68727664844845),(897,9445804950009323200717),(898,1153061709319733421),(899,250093509938992619872183500836),(900,1035926876180766772),(901,1787980734951243780),(902,98966516506685),(903,1116972980930379896),(904,9445746397716005191887),(905,1148541614803321039),(910,391858250309730311),(917,68726724984891),(923,499956188252192790),(928,8389484597),(933,1153060608666992797),(935,262472608284899501992690466820),(937,9445881522747994292381),(941,56631157776466),(942,828761848849604741),(943,4026900497),(944,69827377741886),(945,69825297276990),(946,9408812373322977894598),(947,56631157776406),(948,68725987065933),(949,1153061708313116883),(950,16980336856),(951,180241),(952,8254898198),(953,8523595798),(954,1013432525396541492),(955,51682885484566),(956,16846127320),(957,1153060608667255000),(958,4161183766),(959,1153061709319864540),(960,1067452076055625780),(961,60480052568134),(962,77379369779402714337017896),(963,1580821749363753036),(964,9408979012003527106710),(965,9445881510652762488994),(966,1013428677844287638),(967,1044962115666583639),(968,1153061709319864508),(969,69825901289513),(970,8523825246),(971,1040449722765156487),(972,1148557008301686972),(973,68725651431484),(974,1153060608197492924),(975,32039854985043497118449708),(976,103366442524819),(977,15101296855),(978,8486529149602854510633),(979,140754468380829),(980,53881573187643),(981,139102718148765),(982,1237033),(983,1153058409375244457),(984,1013428677844189207),(985,69825498669118),(986,9445872507302470000848),(987,77380587521269540660576461),(988,140204712927420),(989,70126220762169645747732615),(990,2751774725),(991,436901396898955332),(992,8523620439),(993,990895282853224595),(994,1450044),(995,69827377725500),(996,8523235366),(997,1017933926738911410),(998,1652879343401680972),(999,33551602663466231273193518),(1000,8523849787),(1001,990912327162527901),(1002,8523595814),(1003,572013784035156009),(1004,1153061709319880926),(1005,1148557009174143198),(1006,1139514621721690274),(1007,14094467165),(1008,4026966052),(1009,68726255132717),(1010,572010484829143110),(1011,1040432),(1012,139102919516317),(1013,95668787273862),(1014,3221561349),(1015,6912614447),(1016,4161183782),(1017,109413085282471),(1018,69827377856604),(1019,8523259942),(1020,77380034150470326601253037),(1021,5838979110),(1022,14497276100),(1023,140754200363223),(1024,9408974512256620175567),(1025,1148555905367113890),(1026,8389042224),(1027,6308945990),(1028,69825498636358),(1029,1144002826575265808),(1030,12013527078),(1031,120411020517526),(1032,7181320242),(1033,1237000),(1034,14026547292),(1035,4698177577),(1036,9408839379524223475862),(1037,4686022489958167199788),(1038,563017029805252677),(1039,262460819671553603842240454660),(1040,3221561382),(1041,68726054076475),(1042,6510313489),(1043,1044961022798503973),(1044,1148542163887808659),(1045,123709958054038),(1046,563009333827764284),(1047,851279847053607069),(1048,47833453740054),(1049,139648446742581),(1050,1157564758922084476),(1051,141303955308668),(1052,139103120875677),(1053,1148538865957093533),(1054,1139538264443338916),(1055,7674638254518985392264),(1056,385065),(1057,101167217918125),(1058,14831853585),(1059,110621361538171436483854374),(1060,139103322177732),(1061,9408654724793481052317),(1062,11275468809),(1063,77380587638366978658607266),(1064,139104932528297),(1065,139104932921560),(1066,69825297104947),(1067,69825297104934),(1068,10133946406),(1069,6789217068525882196125),(1070,1148555359906652350),(1071,140203706245310),(1072,14966071388),(1073,8389115933),(1074,65543),(1075,1153061709319880894),(1076,117661570228358),(1077,38085074455495893823635532),(1078,3557081110),(1079,454892702174330888),(1080,14497235037),(1081,990895282651799692),(1082,140203706269883),(1083,1044961022799282309),(1084,62870636653085369849487502),(1085,55528894308390),(1086,9371909852130196578344),(1087,335894),(1088,8523849822),(1089,69827377766487),(1090,14647174186978827886598),(1091,126457663250575),(1092,140754200363233),(1093,8389001245),(1094,8523595835),(1095,77078208523943438749278294),(1096,136904768676024),(1097,495452589698629654),(1098,139104932864184),(1099,936844940499099784),(1100,8302007728900404797638),(1101,1013430327178879174),(1102,1148557008301613246),(1103,38387490413869084560539692),(1104,56630419439654),(1105,77380587633794102684196905),(1106,9445746397715736682656),(1107,9445746394417134690464),(1108,9445872497403912192181),(1109,140203236565190),(1110,109408319979558),(1111,120953057730596),(1112,1153060609606852796),(1113,56630687973398),(1114,1044962122310688903),(1115,1153061708313157822),(1116,124806919266468),(1117,1067447680156934276),(1118,127008962560166),(1119,53330877685777),(1120,16912310325),(1121,1135011021691650204),(1122,60480052568102),(1123,9408852906269715611798),(1124,8301827554674377588872),(1125,8117414159882596360325),(1126,56631627399206),(1127,56631627538470),(1128,8781650092566125265041),(1129,139103322177746),(1130,1071984270167023814),(1131,69827377872958),(1132,9445881505702812680354),(1133,6912622639),(1134,9445881505701738938530),(1135,125355601207437),(1136,1153061709319880919),(1137,614087176374680818892150145181),(1138,563009333827960868),(1139,140754200223928),(1140,1148557008704381090),(1141,1024059),(1142,26642407428),(1143,1153060609606852828),(1144,1819512527466668073),(1145,118209446625427),(1146,118209647976595),(1147,77380661420841873899577478),(1148,56631426293839),(1149,69825498669085),(1150,5838979091),(1151,507923),(1152,140204712976574),(1153,77078171589914098054824056),(1154,5570543638),(1155,15101255876),(1156,77380587498728999716487330),(1157,108313439338637),(1158,130305349165154),(1159,9408852909568585629841),(1160,56631426072617),(1161,9445881522749269713084),(1162,1117015317564457080),(1163,27179327494),(1164,62870636594536924620849285),(1165,8523227183),(1166,1144034165945630846),(1167,9371972879435973804068),(1168,56627600588808),(1169,16912310332),(1170,8412706204990915739805),(1171,8389484636),(1172,136904701575352),(1173,8389361723),(1174,1116978477884440637),(1175,1117010915222388856),(1176,69827176046639),(1177,1116996073828974756),(1178,1148545463832068262),(1179,4575283472122610548780),(1180,4575283472122811891761),(1181,4575283472122610548785),(1182,68723436593188),(1183,76473007717346079250292900),(1184,1639378441399271473),(1185,140204713033950),(1186,140204712566957),(1187,140204712902846),(1188,335879),(1189,1564732),(1190,8389361709),(1191,139104932790456),(1192,38387195193901912720580649),(1193,33551602663459632861003820),(1194,56631425687559),(1195,56631627227183),(1196,59380540940324),(1197,56631426277455),(1198,14610393321811267543116),(1199,9408965508355496230950),(1200,9445881511203122577584),(1201,59380540940356),(1202,14610393321811267534877),(1203,55531578957860),(1204,307041169708493860410606272516),(1205,9445872497403912167588),(1206,4575283473772683313201),(1207,8523702366),(1208,14765711556),(1209,14765711429),(1210,140203236565158),(1211,1548350),(1212,8486475169637499846790),(1213,490947890089598984),(1214,180231),(1215,234202575329607684),(1216,108312969494662),(1217,68726255165481),(1218,1026940575633997924),(1219,110016861820443818581393452),(1220,972895727079120967),(1221,60480052314153),(1222,572024229395554366),(1223,120960708337765),(1224,1139548710005153988),(1225,9298167939327409668252),(1226,140204712927439),(1227,1148557007630278818),(1228,932341890627543180),(1229,127008023109777),(1230,9408979010358152175778),(1231,1049447026616762533),(1232,9335169493521698947229),(1233,8523218991),(1234,5369266217),(1235,119688342092277902572355646),(1236,1148548762098712766),(1237,122060220711062),(1238,4161232925),(1239,314468809981099630207420448812),(1240,76473265944715673285705885),(1241,55530034888709),(1242,56631627382820),(1243,125358822801540),(1244,15302590611),(1245,76170591772475986719899784),(1246,1153060608197230779),(1247,56628204453895),(1248,572010484829134927),(1249,77380587633839737786450082),(1250,13221019656),(1251,981897982156251301),(1252,1026941675950948556),(1253,1026940576305135822),(1254,1148554809681100897),(1255,77380661366798129219485894),(1256,62870636653085369849487496),(1257,1153061707238965410),(1258,77380661294716892325626013),(1259,68727664812061),(1260,262474420492884166538395222020),(1261,14942434715138039472204),(1262,8389001261),(1263,4228177928),(1264,16711868612),(1265,6510329935),(1266,16711909591),(1267,140204444549335),(1268,4665486585927598045061330173493350),(1269,56631627399209),(1270,999917878962176071),(1271,140204444541157),(1272,68725987065885),(1273,129757876101316),(1274,138001058799780),(1275,999917328870326343),(1276,999917328869679127),(1277,8389042212),(1278,7674633752568625479820),(1279,8560329705973257404550),(1280,1144052860663341242),(1281,69823657410009289765077124),(1282,69827377872990),(1283,140204444549336),(1284,140754603188429),(1285,14765744324),(1286,936844940499099788),(1287,56631157776422),(1288,6913040431),(1289,140754603163823),(1290,563005485335814212),(1291,68726255534157),(1292,6641575533349660557364),(1293,130307430326404),(1294,56630218186820),(1295,56631359037508),(1296,262474420308403212803259908100),(1297,56631426162767),(1298,1765480330611507246),(1299,1044961022799421613),(1300,140754200355000),(1301,9187550532977523703905),(1302,129757876101284),(1303,139104932896952),(1304,140204444524728),(1305,1121526065091354820),(1306,118761685827734),(1307,1121527164602982497),(1308,1153051262548844593),(1309,1153060608667295932),(1310,68725987041367),(1311,14966988897),(1312,1126026915805282482),(1313,139100570427549),(1314,8080525186881019019419),(1315,1153061707239112879),(1316,981897982156013608),(1317,8302034753247350751377),(1318,5839044627),(1319,9335065933273747423377),(1320,1153061709118496990),(1321,9194487876),(1322,1153061707440578750),(1323,633902378470293639577623445666),(1324,6912925758),(1325,140754602811582),(1326,1139548160517439645),(1327,17114833071),(1328,972895731106570390),(1329,1040432680737775752),(1330,1148557009912316094),(1331,139104932864210),(1332,8389115957),(1333,140754200355032),(1334,69827377725469),(1335,8523825262),(1336,1153058409308528856),(1337,1148554809748234456),(1338,9445881507353825247377),(1339,999917878962176135),(1340,999917878962151559),(1341,136904097587335),(1342,8560050449808729710601),(1343,999917328870719623),(1344,136904768757975),(1345,9445872500154973225117),(1346,8523235350),(1347,8523259926),(1348,71335183677961894706487477),(1349,9445746396616225063119),(1350,140204444541112),(1351,8191322758109539254407),(1352,1130525566757953671),(1353,77380661308244735987212496),(1354,14765719699),(1355,9445804952206936891567),(1356,8523317296),(1357,633902377437140878854767083682),(1358,1153061706366836926),(1359,8523538485),(1360,999919528296767623),(1361,1121523315305283753),(1362,68726725247029),(1363,68723033915428),(1364,7563957791726800871560),(1365,9445872501804106449102),(1366,69521425955105635693084806),(1367,77380661366800326631866544),(1368,69825498636368),(1369,1139536614907412668),(1370,140204712960220),(1371,1648386740299874343),(1372,140204444549304),(1373,126457663250599),(1374,22542404427784),(1375,9334935305786890158132),(1376,140204713017569),(1377,139104932913336),(1378,1652879341253935148),(1379,1157564758855778429),(1380,549702807839382182799021940878),(1381,9408654726442077364369),(1382,1013422626637562001),(1383,1837528577726980174),(1384,9335174023513095176360),(1385,887308094182588581),(1386,9335092958717722132648),(1387,6912925715),(1388,6308945982),(1389,77380587633858430155210914),(1390,563017029805056045),(1391,633902378470284650522927169623),(1392,130298906689572),(1393,77380624464302782478155950),(1394,116010826244260),(1395,16644513833),(1396,128106796458149),(1397,1139538264174731440),(1398,16980386007),(1399,60480052543575),(1400,59928753053766),(1401,32039855021076143770533906),(1402,136904701649111),(1403,574474001590633498625774551209),(1404,1153061705090981983),(1405,60480052568151),(1406,77077802650529023699435670),(1407,6308945939),(1408,38085074460002242498510924),(1409,16912310364),(1410,5838782483),(1411,1148555359436914863),(1412,5368774661),(1413,981897982155816976),(1414,1148557009912447198),(1415,68727664771117),(1416,999917878961578119),(1417,69826371084375),(1418,69826370846742),(1419,314468810017979606455237853228),(1420,15235514564),(1421,6510329933),(1422,30829305680793252013326340),(1423,307041169708493862060008505372),(1424,32038674249289996760563716),(1425,2576140871672403003661194046357508),(1426,8412679160296561352741),(1427,1134986279256858705),(1428,1008926177124515936),(1429,32039854985043494433767428),(1430,222108462841897),(1431,89618654216292),(1432,981897982156111924),(1433,32040076413534073967443996),(1434,549710667369995814319500083332),(1435,8560329705974398263431),(1436,14610298741271156154444),(1437,1648378493358686257),(1438,222108462866476),(1439,5838979125),(1440,1135026966690889852),(1441,124809201172684),(1442,1035947774888738918),(1443,454892702644117512),(1444,1071984270166999175),(1445,1148544911861424294),(1446,1040453574143393927),(1447,29140279697416),(1448,56629010014249),(1449,1121522765952377038),(1450,56631627538473),(1451,9445872513895646904477),(1452,6308945958),(1453,1044961022799356073),(1454,12349513891),(1455,8523161617),(1456,125907236135081),(1457,71335183677961894102401192),(1458,1044961022799544357),(1459,69827377856572),(1460,55531914207237),(1461,572024229798355023),(1462,77380587498732843107262505),(1463,140754602934447),(1464,310776963470123014),(1465,972895725535862844),(1466,454896551270432809),(1467,8389115963),(1468,3689691126247949647876),(1469,140200551743650),(1470,7231862353554427674757),(1471,67623992074276),(1472,1819512527668027438),(1473,756690507694317608),(1474,563000534983155748),(1475,5839142919),(1476,9445746397716005126301),(1477,1153061707239112815),(1478,102266461036706),(1479,125908712800453),(1480,9335043388883439165585),(1481,77078356043825342087135260),(1482,981897982155915292),(1483,10847144917140509089798),(1484,9445881521098727366875),(1485,368677),(1486,110621398517228526578942012),(1487,9445746397716005118112),(1488,9335065933273747808416),(1489,69827176136751),(1490,9445872502353862181033),(1491,1121522215793655977),(1492,1148555360644874430),(1493,136903694680233),(1494,6936754982421794078853),(1495,1153058409308160169),(1496,136349106503689),(1497,1044962122311000230),(1498,1117016417612955768),(1499,1139534415548506272),(1500,5192923322995532342541559224672418),(1501,1148554259388268664),(1502,59928551669828),(1503,1139548160047980764),(1504,1139536614974103716),(1505,122602459422802),(1506,9408979025202364457129),(1507,77380661434349921922097252),(1508,828761848916811933),(1509,5838651399),(1510,9408956494009484279928),(1511,1139537714687156393),(1512,1044962114592628775),(1513,3911115110478942560300),(1514,11207589910),(1515,9445746396616225038496),(1516,990912325283455116),(1517,10884056438381826728012),(1518,1157564209099161720),(1519,9150661540731674001528),(1520,9445872497402972487837),(1521,53331011706888),(1522,123157382692893),(1523,139103590228131),(1524,71939646596776401702633494),(1525,9445746396615621009568),(1526,9445872513349716844641),(1527,1153061709319626942),(1528,837764099563708551),(1529,8560329705973257265287),(1530,1076487319165960318),(1531,77380661434346625333215389),(1532,1148522920018280610),(1533,9445872507302469673133),(1534,1153051262549614759),(1535,9445795942810202685615),(1536,9445795942808659026095),(1537,9445746396616225063069),(1538,32038784961280735921094660),(1539,52894415723250505335914540),(1540,9408875428115539132518),(1541,860291444757594268),(1542,270245118056177705),(1543,9408979012007419617442),(1544,1148557008704020642),(1545,1076474122878681250),(1546,56629009915926),(1547,140204713124047),(1548,1148557008704413871),(1549,712712),(1550,712745),(1551,633900261816956547207403905144),(1552,139104932913368),(1553,5192928284427686336785652072095840),(1554,348491517697194590451075377167460298203298),(1555,127558852305022),(1556,51682885648391),(1557,633901773121827520686106591319),(1558,1139532215585407016),(1559,139102717714579),(1560,14905541226988002705449),(1561,14905446626656480796713),(1562,1157564207488548960),(1563,141304223744096),(1564,8117414157133615865989),(1565,9445881522749135298680),(1566,1139532215585308700),(1567,139103053660188),(1568,1044962122512277637),(1569,1819512527667970077),(1570,125358352932996),(1571,4161134609),(1572,314468810091766585500062859268),(1573,44535388880904),(1574,712711),(1575,127004935446615),(1576,139103724535895),(1577,139104932913377),(1578,990907373655351337),(1579,1819524075560075305),(1580,1121523309331882071),(1581,1139537711398051893),(1582,2515281262251981717994489828655108),(1583,12818505781),(1584,9445881522747256332450),(1585,1139532215585505332),(1586,1148557008704012340),(1587,68916446482411162749247630),(1588,51683154124822),(1589,69825095983126),(1590,454892702778335261),(1591,631425893006358768939017437271),(1592,56628405936150),(1593,1071983719874216099),(1594,633902075685373372110017118224),(1595,56630687735849),(1596,137452779569315),(1597,140754602811567),(1598,633897239908253894097582301225),(1599,9335065910730269114455),(1600,1148557008301367458),(1601,56630687858696),(1602,633901773121827521235862405207),(1603,56631157809239),(1604,1139533865859792992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732746,get4 s2732746 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732746 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dc05e83350bed 0x1c1454d87989917 0x107450489c9083a 0xfe41428a448e0b) (w 0x1b0c2da850b0892 0x291620e858d0752 0x135428a8afb0e8d 0x2e3454dcaeb0a92)) (q (w 0x14241ca86c30b1e 0x1c1439e8a45123a 0x2c74134458f883a 0xb9c2488557090a) (w 0x2e405a83350776 0x13d4382c0cb01ae 0x6342c683a90d86 0x1e9c35781f7083a))) (q (q (w 0xe5454d4a458e7a 0x1cf4522891d0a12 0xad448482271902 0x322c3114a45883a) (w 0x52406b82c50582 0x2a6e11b80cb167e 0x114c5d081271065 0x2e8620e89950e02)) (q (w 0x73418383ed0e15 0x19ac339866d0c42 0x1e0c17682e90a3a 0x121417f849115ae) (w 0x303c39e87510e8e 0x15242a584f509aa 0x24240fb82270a52 0xc1e15a838f06ca)))) (q (q (q (w 0x2e8418389950dad 0x142c15d4307883a 0xfe436185b5050a 0xa1620e858d0752) (w 0x67215dc84f1749 0xbfc0ce46c382ee 0xc3c265470b82ee 0x2e2a0c3c52f030e)) (q (w 0x32c0e88893057e 0x2b442ae8a888a5f 0x140c4778a2f0f3a 0x24344244a8989b2) (w 0xf84242841d0ef6 0x243435c86e2921b 0x11da486c3e11842 0x2aac1ce838f1786))) (q (q (w 0x299e1f0841d14ce 0x2aac545c38f1515 0x136434a4aab883a 0x2e861a082e29717) (w 0x2564174862f126d 0x12140a282b916ea 0x320615a89089787 0x2542645c2310371)) (q (w 0x22860bb82ff1142 0x14bc4a8c42f0795 0x5dc0ca452f8196 0x31be63786f2832b) (w 0x16be2d78c6110cd 0x10ac6168c0b1539 0x2fec2d7877f0a86 0x2fe22d7c6b30492))))) (q (q (q (q (w 0x30b43bfca5b18f6 0x16bc3c885b50a16 0x228c3598afb0a2a 0xafc57c450b8b16) (w 0x5dc5a8898b141e 0x138428586e105fe 0x2612270c4ab0ad6 0x1a92285c46308b6)) (q (w 0xa4c14f85b50856 0x29222d7c6e316ea 0x116c6308c3d18da 0x147c639875308c6) (w 0x162c2d78a511202 0x142c52845af9412 0xefc11b85af0e66 0x17da285ca090b16))) (q (q (w 0x8ec01288f10e3a 0x2dd436685590472 0x142a11cc1450c72 0x10c4643423b89c2) (w 0x70c28e866b0c42 0x233c57d817b11f2 0x16ec5aa84850dca 0x142e2318c0889c3)) (q (w 0x10544e182cd1689 0x1bdc285899d16de 0xb36504858b0d92 0x147c6398c1118c9) (w 0xefc27082cd14a2 0x116c4ce44e18b16 0x2f1c52d8985082a 0x282427086c50dea)))) (q (q (q (w 0x1d8a11dc23b18de 0x283c3b3875b04c6 0xefc270c6ed10fa 0x51431c81948b5f) (w 0x1c742d786de8e3b 0xe7c28b8bc28b5f 0x1c763ad8afb0ab2 0xa7c357842b16d9)) (q (w 0x8dc3768b750526 0xdbc10089529147 0x22343b185c50fca 0x10dc4b782c70fee) (w 0x8dc2d781491146 0x8e416a45af8476 0x1c7457d829f0b7a 0x314421587270d42))) (q (q (w 0x16bc36f86ef0e62 0x8e6124823b0b32 0x1cca2d7c8a10dc1 0x8e439e85af18a2) (w 0x2c8a11cc23b0492 0x215c2a7820116d2 0x1e5457f87630b8a 0x1c042d7c437058e)) (q (w 0x80444246ef8db2 0x171442b89650eb6 0x1dcc16380cf0ec6 0x1b94376887d0d32) (w 0x7dc62140cf877e 0x190c15a8909165a 0x2c6c1c383fb07fe 0x2cb215ac46d08d6)))))) (q (q (q (q (q (w 0x1014237471d9886 0x86416d44058712 0x1c76420871c8ec7 0x10d421884050c86) (w 0x1d4436b86af056a 0x1bbc3d380cf0b5e 0x16be3ad881a819f 0x33a377c39f0b0e)) (q (w 0x2af2067c23b0472 0x245c618477380c6 0x19406b80c90286 0x26b20a1c6df0e52) (w 0x1a840a1c1430586 0x33c37987310f4e 0xb72067c2390476 0x320447881f71886))) (q (q (w 0x23ec1c383fb0c86 0x223458d846d08d6 0x1cf43d384370d46 0x1cd436286e10dea) (w 0x8ec11c80cf0e4a 0x296c63d8a56819f 0x245c62142398b16 0x1d8e16487628477)) (q (w 0xefc3c2887d0f29 0xbfc40b48418afe 0x1522442c74710af 0x11b416e8385042e) (w 0x10dc2df85151143 0xb9c42088851203 0x16641248ad50776 0x157c2818ab50916)))) (q (q (q (w 0x1e7414988ef0afe 0x85c1108c749083 0xeec5c7852905ba 0x1e1438086d71902) (w 0x2ad4281848b0b32 0xa4c477858d0abe 0xa4c42089010f3a 0x140c477879d0afe)) (q (w 0x21062e7891c8f0b 0x152442085251065 0x85c15f842f070a 0xb7416b846b08de) (w 0x10ac28185ab0526 0x1e141fd8427082a 0x16ac3c888328b57 0x3f43c2842b0a06))) (q (q (w 0x2aba2d5c78507f6 0xb7416b8217057e 0x140c3808b310a4a 0x13c445048418526) (w 0xd043ee852705ae 0x13c61498503123a 0x14a429286d70fb9 0x85c40a8548910b)) (q (w 0x13c444288a185ba 0x10541fd85031082 0x1e142d58293084e 0x10c41c4879e89e3) (w 0xa8c14b846b08de 0x7dc29487511142 0x9741b2816303a6 0x1b5c357891d0e02))))) (q (q (q (q (w 0x22c44de87910ac2 0x10ac1fd850309e2 0x16ac3c28427082a 0x33c3c283fb01fa) (w 0x8e6360823889e3 0x296c39382bf16a1 0x322411c86f315aa 0x33c2818ab50f22)) (q (w 0x74a11cc4f10dbe 0x315439345ab8452 0x13c436f824915aa 0x1e1606788ef0abe) (w 0x1e462948c7d05b9 0x1bcc3ee83bb171e 0x23bc2af858d0f0a 0x1b7c36080cf0a06))) (q (q (w 0x1a823c2c29309e2 0x1f72420c6f30176 0x10ac64488410f22 0x33c28182930f0a) (w 0x1e1627886df0d82 0x2bbc25c8557031d 0x1454290872705fe 0x140c14f82dd18fa)) (q (w 0x31f43f3418f8d42 0x9740b181d30a52 0x10ac644818f0de6 0x22c44de879d0ac2) (w 0x1b7c11c87310f0a 0x33c28184f10d82 0x64172893e819f 0x105400a800f171e)))) (q (q (q (w 0x1bbc321418f884e 0x11b458d839b1382 0x10dc16e821d05ae 0x23ec4e086428473) (w 0x8741cd846d1636 0x13c621b82dd05ae 0x2704377c0b90259 0x21f447d8b1b08da)) (q (w 0x1b941df85d70dda 0x1e4623280cf0f0b 0xe7c2c3829d0b5d 0x210618c84968b5f) (w 0x16bc15581df03c6 0x11b44e0888d0dca 0xe7c3f287b30592 0x2f459141df8dc2))) (q (q (w 0x4fc4204885818a 0x221436c82b71266 0x15ac0ef82dd0656 0xb24589888d0d32) (w 0xe7c1e387e50f66 0x2c6c23689c1163e 0x1bb407e87910dca 0x33c2eb887d0b32)) (q (w 0x77e37083bf08ca 0xcae49285f3020d 0x259c206c6570819 0x35c02b89688be7) (w 0x24ec24b4057839a 0x176176814700ba 0x2704236412d825a 0x195e4b78750828f))))))) (q (q (q (q (q (q (w 0x2e41c380570659 0x11ac236865707fe 0x73443f40579636 0x2e42028791865a) (w 0x10d421888418ea2 0x16642eb8057086e 0x15e0ef8465019e 0x195c0ef85990259)) (q (w 0x4b623280cf0bae 0x4b41cf80cb078d 0xadc471412d93c6 0x2c6c09648858856) (w 0x17602e8790825b 0x4fc0a289a10e01 0xd241a284968f23 0x1743c885f308de))) (q (q (w 0x10d421887510d5e 0x16642eb812d086e 0x77c23280cf0ad6 0x23ec4d7405780ae) (w 0x13c40a382a30ec6 0x10dc0a3405d886e 0x1fb410e881a825b 0x11b40968c490eb6)) (q (w 0x51e21b83c7018a 0x10dc09685af0471 0x4fc3b986888473 0xadc4428933024a) (w 0x11ac20682390dea 0x4b421b856b0b32 0x175c39e805d0d46 0x77c39a8465019e)))) (q (q (q (w 0x87416e405d80ae 0x2c6c02e412d8546 0x33c2eb873d086e 0x11ba02bc05708ca) (w 0xffc235405d869e 0xe1c37741df8862 0x11b40ef85d70cae 0x8e623280cf1636)) (q (w 0x77c2eb88410f09 0x33c11c8435086e 0x1f04376423988ca 0xa8e23280cf0bae) (w 0x11b42cc83870819 0xb7a278c6571636 0x30bc25f8b8f030e 0x1abc1de8b91090e))) (q (q (w 0x51c3498747165e 0x11b4245838d0eb6 0x195c23583fb1636 0x11942b583bf07c6) (w 0x13c41cf83eb07ca 0x33c15185d708d6 0x15e11c805708ca 0x35c1e189c50779)) (q (w 0x15ac1df83e300ca 0x175c357842b08ca 0x8e402b82a3086e 0xcb202bc465019e) (w 0x8dc23c41478712 0x33427942398446 0x139c57d873e819b 0x18841008a248547))))) (q (q (q (q (w 0xf0e1518afb119e 0xb7225fc2170a99 0xfec149846f1472 0x162c55a85d71162) (w 0x13ce26d84f18a06 0x14ba265c55d0995 0x2dc2fc45af85fe 0xc741e545f3817a)) (q (w 0x101459c86ef88da 0x1e1600f80b50be2 0x1b523c8c5d717ed 0x11b423583c7073e) (w 0xbfc28e88928dab 0x19ac32a86d5086a 0xcd458e85ef0bd6 0x9a405e80b7058a))) (q (q (w 0x16640658b3f01ae 0x8dc2dd8057031a 0x256439a46558176 0x3044279814f059a) (w 0x6fc37c860f0bae 0x1e1448b84e50d96 0x35c00f8057031a 0x1adc5ab869a837f)) (q (w 0x1e9c61e8b92859b 0x175c5b78a5b059a 0x18b447f82bf0b16 0x1bbc217801f037e) (w 0x195406580d7066a 0xe7c62e41bf80ae 0xf1c236846b1636 0xb72166c6570796)))) (q (q (q (w 0x2c745108b8108f2 0x9a40a882c50bee 0x8dc54d8b3f016e 0xd0c5fa41518196) (w 0x135430984c90c42 0xbe456b8747000a 0xe8458285ed02de 0x10c441c81510c5a)) (q (w 0xb34357842f086a 0x1d4419a801f0f0a 0x6fc06587c101ae 0x15e02b818d0b32) (w 0x1f620a8c0bd0bed 0x63c5dc852506ea 0x5745f38ab51162 0x1bca0c7c5d70b16))) (q (q (w 0x1c9c36f8725032a 0x228c39e41958e52 0x1bdc5aa86f4837f 0x2a1c0df42cd8db2) (w 0x1b8c17f80cb0a5e 0x6fc35c87a4837f 0x15c0ca85e5059a 0xbfc2468c36832b)) (q (w 0x15c39380cf0dbe 0xb3616381d0837f 0x19f463f447985fe 0x15ac13988a90526) (w 0x6540df85e5083a 0x12365db8b8e832b 0x140c2f284731475 0x6fc0ca85e51856)))))) (q (q (q (q (q (w 0x139433e8c8489cb 0x6fc2f28a3b0526 0x22120cac1950a06 0x318444e41bf824a) (w 0xea441d44e58bb2 0x14be384852e89e7 0x291232ac9051165 0xa1232bc5e5060e)) (q (w 0x308c5f242859072 0x2b7c2158c890d42 0x1c942b58c370e62 0x1b5623c86cb80ae) (w 0xa8c56b80bd1441 0x1c02151c2370292 0x16bc36b452f8a5e 0xb04151852f0cae))) (q (q (w 0x18fc0ca86d50bca 0x9242c742a3890a 0x2962183c5e5060e 0xc1c37a42a38546) (w 0x1b5415186c50cae 0x17c4d942a3832a 0x14be0128322860f 0xb5a151c4790545)) (q (w 0x2efa2c7c5f71702 0xaee5f3841d0576 0x1b1644982630971 0x1cc215dc5e50575) (w 0x1a842158479156a 0x1bca36ac0570176 0x63e02b86d5031e 0x15c0c784790e61)))) (q (q (q (w 0xbac02f8322831f 0x1104580865b0bde 0xf2c1cf84e706e2 0x32c08c85ed1126) (w 0x185a220cad705fe 0xaec0c7465b922e 0x1e420c7c1950546 0x1b2405d86a508aa)) (q (w 0x15c0c78727083a 0x1c12151c18f0e8e 0x1a343ee81f709ca 0x1e6427a82a30dee) (w 0x16643a38ac10bb2 0x10743648195031a 0x63c39980570e4e 0x4a436342a3953e))) (q (q (w 0x35c34580530732 0x1b242f28c810ede 0xa8c37b80cb083a 0x15c0c78727032a) (w 0x63c39381950576 0x30d4067418f80ae 0x15c392814300ae 0x4fc3b98686819f)) (q (w 0x1a8444289a1024a 0x15ac36f8c51019e 0x63a067c057031e 0x1b2c067414398a2) (w 0x33e067818f189e 0x33a0cac2c708e9 0x22a4149867d18fe 0x179420e856b04e6))))) (q (q (q (q (w 0x195a151c143019e 0x63c15184d5184e 0x13540ca80cf0286 0x1b7a067c2a3031e) (w 0x15e02b82a3983a 0x33c02b8bcf0285 0x140c5ff4057831e 0x1f742f28487099a)) (q (w 0x15c0a180cf031e 0x33c02b841d1566 0x50c60e86b28287 0x15e06780570576) (w 0x1ce43748b550e85 0x1f5c5ee40cf80ae 0x50e39686e90e86 0x63e37b870b0db1))) (q (q (w 0x1396393870b0dbd 0x1b8a067c283019d 0x1aea141c3bf09c2 0x1d1a270c177119e) (w 0x139414184e1153e 0xa0a067c0cf0507 0x15c06781430baa 0x17d431340cf831e)) (q (w 0xf120c7c2230287 0x7341968283873e 0x243437044e18172 0x13962f280570dd2) (w 0x1ce232bc5e514cd 0x179427286570d72 0x2432272c0cf00ae 0x13943a187330bc6)))) (q (q (q (w 0x1bda272c0cf00ae 0x33c27286fd0cae 0x15c61d40cf80ae 0x15c36186e889cb) (w 0x954376465785fe 0xbfc36f880904ab 0x195e06786570e16 0x1a3c0df84e10d55)) (q (w 0x11b41c38389071a 0x1d5c21b806501ae 0x175c39687490dd2 0x195c17f80cf0bc2) (w 0x307437140cf80ae 0x1c2c37440cf819e 0x2aaa0dfc0570e86 0x179406781bf07c2))) (q (q (w 0x6fe62880cf819e 0x1b3c3a484370569 0x1d5c02b87a70d56 0x6fc02b86e909ca) (w 0x31420dfc0570e5a 0x139606782b58492 0x49432bc3130d1d 0x15c21582b70656)) (q (w 0x310c16b468d886e 0x23ec321839b0ec6 0x4b455883870712 0x1d2434686ab025b) (w 0x1bf402b87570dd2 0x1cb40df85d709ca 0x316406741bf80ae 0x952272c1bf0546)))))))) (q (q (q (q (q (q (q (w 0x314427282a3183a 0x6fe06781bf0bc2 0x1bb212ac48f0335 0x314c06742a3858e) (w 0x307437440cf837e 0x281a067c0cf00ae 0xf7c539448f89a6 0x1cd40a2863889cb)) (q (w 0x13a427384b28c73 0xe9c1ed83d089d3 0x1ae629088d48d1b 0x2fb235dc42b12e1) (w 0x2f42f846c38bc2 0x3c60b880f08d8f 0x13fa364c5e70e5d 0x23b4134434d869a))) (q (q (w 0x8dc05b80bd01e2 0x1b560bd88c48d97 0x1b8626287f30985 0x1bbe06b89f90649) (w 0xb5c5b782c70e45 0x16d435e87dd0526 0xa1402b858d0822 0x15a2142c76d07b6)) (q (w 0x1af2382c13b027a 0x7e40cd477380ae 0x66e0a2806510de 0x15223c2c37b0429) (w 0x5418a479986f6 0x105c27947a586e6 0x14ac18584c289e7 0x1fb600f80d68faf)))) (q (q (q (w 0x27720a5c14b0925 0xa6458b47f3843a 0x13bc196483b854a 0x86c3128ad9086a) (w 0xb5c16d82a50532 0x24ac30f421b947a 0x133c2614841929a 0x13c4ba486f890e)) (q (w 0x106c1da48859156 0x22861548c0c913b 0x228e0b288b910ed 0x12da454c3fd0659) (w 0x180406b80390076 0x238e32682da91ab 0x35c11e80391641 0x238c133826b0fda))) (q (q (w 0xb8c1e8490191fe 0x179c535490585c2 0x24361fd89709213 0x171c49dc5e90a99) (w 0x112414245c789aa 0x24fe26784a4850b 0x1b724b3c5130a8d 0x115c598496f800e)) (q (w 0x15c378498588ba 0x26862818a2c933b 0x6ba4d6c3a70e09 0x6be09e81390026) (w 0x2cca1a3c34b068d 0x162c4d649b3869e 0x270e0ec89ae9383 0x1f6a3c3c787087d))))) (q (q (q (q (w 0xb1c58a47db889a 0x283e2c88c7893bb 0x289609e81370945 0x22c250eca231439) (w 0x129a511c58b0bae 0x28e609e81370a06 0x2bf2522c5170f0d 0xe06090837d0702)) (q (w 0x27b252bc3150d19 0xdcc18a49ed885e 0xce41fb8b5294cf 0x97435b43f78b2e) (w 0xce41998a0e8b2f 0x2a6e226882a941f 0x165a54ecb5d0d6d 0x4dc09d82930542))) (q (q (w 0x2aae207847a8b2f 0x111452b4aaf888a 0x107c3d14a578672 0xe7c21d8c289563) (w 0x2ec05b840b0bee 0x21a2205c64f017a 0xf7c1e8464f97d6 0x1cc07f4abd889a)) (q (w 0x2b561e0846c81ff 0x2b7e20f80bb0035 0x130a57cc44514ed 0x15742c88593184a) (w 0x177c528851f09aa 0x15462a883c895fb 0xb62580cb7101ad 0x18b216cc4850c7e)))) (q (q (q (w 0x207a582c8fd167e 0x9f4383819303ae 0xc16c82dd05ae 0x6444234193890a) (w 0x1604339860b029e 0xc15586250bea 0x166c249400384f6 0x18bc50882ab0006)) (q (w 0x20441f7819304f6 0x35c05b80ab0ab6 0x2ba41dc4003890a 0x2f6c57f40ab86ae) (w 0x9b45d5414f800a 0x64e26f8c8a8323 0x35c02980610d26 0x9b4065819d02de))) (q (q (w 0xf7439182ff0e02 0x64e136819284fb 0x1eea16ccc1b0e45 0x2ce423543ef80ce) (w 0x101c1358b3d00da 0x1abc20380dd01ea 0x24442d860704ea 0x298c2f885f702de)) (q (w 0x14c02c805f0372 0xfbc33480a705b2 0x1b5c41b8231147a 0x1c8c06584d70ea2) (w 0x9b45d782930d26 0x56c12987310eae 0x6441ee83e102aa 0x6140c9406d8eae)))))) (q (q (q (q (q (w 0x1b43d0866900ce 0x1d5c136815b0d26 0x9f43a380cb0ede 0x1c040c883dd0e46) (w 0x3074391406d8eae 0x1a0c8c3dd01bb 0x1bb20c9c0651836 0xb66060827d90fe)) (q (w 0xfbe1f085e70af1 0x1bb22cdc57f13ad 0xc2c35c41918322 0x117c53d86688c0f) (w 0xfd44c98b8f11ea 0x12642ba85690b4e 0x58c0b283b9133e 0x1c8c00389e5074e))) (q (q (w 0x9f22d3c4650dda 0x9442d3827d8196 0x18be38587468b4f 0x7bc571470794d6) (w 0x169a3d0c1c503ca 0x1d1a2d3c7010322 0x1bb43ab870b1252 0x1c26c88908f77)) (q (w 0x64437687bb0e46 0x1d5c380806d0b4e 0xe9c38387228b4f 0x1bb41f7856f0156) (w 0xfbc2f3888887df 0x1b40c885a70e62 0x1364444406d8eae 0x5b21f7c5e70323)))) (q (q (q (w 0x20ca2d3c031093a 0x22242d383bd083e 0x1c1e1f082490bce 0x10ac3ac82a11709) (w 0x4fc3ddc0bb0d5e 0xfec3dd481f87f6 0x20ce01883bc8f77 0x41c092828f0d25)) (q (w 0x1bb405d82a10d5e 0x7ac0f68ad10eb2 0x207c419816d02ce 0x1e8240fc7570492) (w 0x1eec58c484789b2 0x28cc423856d0942 0x2fd2423c1ef027e 0x215c3a38a2b01c6))) (q (q (w 0x41405d86af0e62 0xecc2d3849905e2 0x7ac0f6884705ce 0x1c8c383824902ce) (w 0x1bb405d86af07ba 0x2141c9809c8b4f 0x3c1478693024a 0x2c641d484a10a0a)) (q (w 0x1eec26c82f50776 0x211e05d86af0542 0x211c3ac842b15a1 0x9242d38029005a) (w 0x1bb409f80bb0d5e 0x10a44dd800e805b 0xa3c3498873082e 0x1d640f580290542))))) (q (q (q (q (w 0x237c0df816902da 0x92405d86af005a 0x1bb41ee87230e0e 0x136428284a08053) (w 0x1d5c014881e805b 0x5a610f8b3c8053 0x5ec2fb8b810fc1 0x224a0dfc8cf0232)) (q (w 0x10d41e541eb8196 0x140c4fd8758843f 0x1cf40f585150a8a 0x6fe17f8751037e) (w 0x1d1c6288aa70eb1 0x1ffc0d48723037e 0x2dc05e84df0aee 0x6a6124813f046e))) (q (q (w 0x6fe06880d30cd1 0x4fc3f082a11069 0x1d5c03680290352 0x1b622f8b8e8053) (w 0x24720d4c0bd1809 0x112c2228b8f113a 0x106c3d241eb874e 0x169e23d847f081e)) (q (w 0xf541f88379171d 0xf42383c3a71406 0x6fa40fc4c306fe 0x20d61d383b90062) (w 0x151c03282310dd9 0xf5c17c837b0646 0x11bc2358385085e 0x1a4c1fd8415171e)))) (q (q (q (w 0x150a423c2e70312 0xdfc1eb489d8bd2 0xe4c44e48cf86f6 0x262423448df8d26) (w 0x2c4404f49898642 0x8a41098b3500fa 0x14cc20b83f1038a 0xe1444e88cf138e)) (q (w 0x62434988471312 0xb9c1ab856b08ca 0xa405583fb093e 0xedc01888350e0e) (w 0x1f636b83a70772 0x1f439881eb1055 0x194490407d906a 0x17c05385f083d7))) (q (q (w 0x8c449d421380b2 0xc8403283850dda 0x62434982f90646 0xb9c2b583d90e62) (w 0xa403e83db093e 0x27dc1914835874e 0x24861d382e7108f 0x21c112878507b1)) (q (w 0x5bc20c89b1171e 0x1df413486af057e 0x1f8406a80bb0526 0x1c041d386d7046e) (w 0x194376815d02b2 0x127c09f88351242 0xb9c0c486930766 0x21e03e83db0e62))))))) (q (q (q (q (q (q (w 0x8d4129824d0e01 0xe142a685a90ad2 0xa4c16e846d042e 0x16340364225827e) (w 0x1cc41d382250b6e 0xecc24f849907b6 0x1bb2036c07d085e 0x89610b82310222)) (q (w 0x271a20cc37f11bd 0x127c2b5841908b2 0x1b439882e70312 0xbc41ed8029010e) (w 0x1584059406d80fa 0xe242218468810f 0x764312879f0cc2 0x1940cb811103f2))) (q (q (w 0x57455287008167 0x24741b280b30dda 0x161415386af082e 0x1d642cf85a50b06) (w 0x4fc3a884f50a06 0x1b44b883fb077e 0x2ce03e83db0e62 0x106602c803d01ad)) (q (w 0x19b420c80b70d8d 0x12dc25982010a3a 0x10bc4ad83d905f2 0xe9c0ae870108d6) (w 0x7ac376441987f6 0x27cc24187470832 0x25c409f80b30942 0x1f41ed873100da)))) (q (q (q (w 0x10bc4fb84b28167 0x1d1c44e846b0a2a 0xd4c25089f30906 0x15ac059842706ba) (w 0x1b44b883fb074e 0xa403e83db0e62 0x940548b7880db 0x1940bc832301ae)) (q (w 0x136c1ec86ed05f2 0x11bc2358389085e 0x1cc424583a7027e 0x25c41fd807d07b6) (w 0x1bba059c06d093a 0x2cc3a3441980ca 0x1bb2036c06d099a 0x5940af870118e2))) (q (q (w 0x2ce03680c1037e 0x1c04263823717a9 0xf3c060815d09a2 0x1d1c243807d00da) (w 0x2fcc4ff44438166 0x1d1c2218487099a 0x1f403683cf0166 0x10a420b800e80db)) (q (w 0x2ce185889880fb 0x5b2221c3bf000d 0x26d43a3416d800e 0x1bb41df816c8933) (w 0x1eec4b8416d80da 0x5b401884430e02 0x5b603686ed027e 0x110e1ed83a70f19))))) (q (q (q (q (w 0x5b616c816d0e62 0xc416cc3a7136d 0x6e42fd8270893b 0x27c05284c10212) (w 0x14c26a82250a8e 0x62434982f90646 0x27c08780a48213 0x6b40cf84c6821f)) (q (w 0x4241ec8231021e 0x1a4c3a387970cd2 0x12540c48483090a 0xb9c1d3856b027e) (w 0xd440df87310062 0xf6c17b8a1b06b6 0x426018873d093a 0x5b20cfc4990e79))) (q (q (w 0x426014806d0212 0x106c5eb41b98ffa 0x109c1ae85c68933 0x8941f2899b123a) (w 0xe341c4886b0d26 0x11bc2358385070e 0xefc2b5875107f6 0xb72112c9710e62)) (q (w 0x11ba24ec1e303ba 0x35c2ad831f07d6 0x17dc11f80c30746 0x2ddc28043a38c86) (w 0xe8c3328623167a 0x235417482ed093a 0x1214508895911f2 0x1d441128747033e)))) (q (q (q (w 0x6e41ed8731027e 0x1b40b681090e7a 0x164432406d8052 0x5b648b871c8213) (w 0x3720dcc625159d 0xb040a1422580da 0x18432681438446 0x13e406b82dd05ae)) (q (w 0x1f84380815d0e7a 0x1d6409f87510b3a 0xe8e37680cb00ae 0x1c042a7815d123d) (w 0xfae09f87e10b42 0x125c1e4831b01ad 0x1c040ae873d115e 0xfec1d183eb0542))) (q (q (w 0x32c02b8759027e 0x57438043a38dda 0x4fc4728aa50e7a 0x9ac020862c87d7) (w 0x12de06581d111fa 0x17dc3098ad70009 0xb1459e861b0212 0x2e5a25bc2ed096e)) (q (w 0x9a45c382c50676 0x12ac2ab855504ce 0x1cf43a8819f092a 0xcee15384b6833f) (w 0x160c3b882fb17a5 0xcec3cd85a30792 0x1cf427c84f7033e 0x4fc3a8824902ba)))))) (q (q (q (q (q (w 0xe8c1f5892b0196 0x15c3ac82250dda 0x1c04014806d0e46 0x1c8c02b875913f6) (w 0xa609f802900da 0x186c3098bcb172d 0x99c16282c104d2 0x154111406d8196)) (q (w 0x186c2fb86290192 0xb7416b81fb0c46 0x326203882480ab 0x11da0cfc34505dd) (w 0x24fa112c38f0bce 0x11645c7433b890e 0xe8e05b85f6868b 0x214a1f5c417076d))) (q (q (w 0x12f443744b789b2 0x177c4b044bd890e 0x103c1ed83b68983 0x276c3114585875a) (w 0xce4216459d8ec6 0x13643ff45a9865e 0x91a2e3c6ff0baa 0x2cc41448a6101a2)) (q (w 0x122421384150ad2 0x162c13784d7076e 0x1bfc2ea88e70ffe 0xa262e383a707ba) (w 0x115c5988427076d 0xe9c1448a6517de 0xa2637f85d507ba 0x10bc6288709100d)))) (q (q (q (w 0xa2437886ff14ca 0x171e35b8c608513 0x17542e38c1718c5 0x74a144c2890dfe) (w 0x43423f45c78422 0x184e26f826e8bf7 0xa2614487c10e01 0x186e1ee84df10a5)) (q (w 0x193637f82890de2 0x272a299c9990a65 0xe9c1ee866194c2 0xf7425b876d0f5a) (w 0x1b6414486f10dfe 0xe1419342898c9a 0xe3c1ca8b30864f 0x33c57686f08c9b))) (q (q (w 0x1bfc14486f3031a 0x76416b46c78916 0x1a5626f86948ee3 0x1bcc37f86c70db2) (w 0x2e2c37f46c78512 0x1b1c37a82890de6 0x1b1e1fd89e48513 0x157c54884bb1579)) (q (w 0x152c0f885c68f0b 0xc8a2e3c2810a9a 0x22dc515478d8606 0x1e6e0718b308f2f) (w 0xfd438380b10ad1 0x121c1d383b70772 0x2e3c28289f28163 0x3a404383f887eb))))) (q (q (q (q (w 0xe9c1d98b8f08b2 0x16043ef859e810f 0x1284383c6ff09ea 0x20a429647bb957e) (w 0x201e00580b08a5b 0x1eec043c0d1010d 0x1c0430384ab0916 0x310433c83a70a5a)) (q (w 0x121c2668b5b166e 0x2e3c3dd48298d6e 0x12ac24588290162 0xe9c29687010c0e) (w 0x2d6c59b8c410cf2 0x14b635b8487099a 0x2cc4043c087100d 0x2d8c0b38505094a))) (q (q (w 0x133430384870d6e 0x2e3a3ddc00b0a5a 0x1eec28384a1010e 0x133430384870d6e) (w 0x65c4138322810f 0x22ac0b782f900ca 0x12ac24587011432 0x27ca3ddc4cd090e)) (q (w 0x12ac2458abf0e0e 0x75c48d861e8e0f 0x6640cb80970c7a 0xd9c0b785150612) (w 0xc8c4d288bd0986 0x19e401a831100ca 0x1be438382e705ea 0x121c25583a7077e)))) (q (q (q (w 0x1b643dd8087099a 0x2a8418a40358a5a 0x204c1eb408781f2 0x194173832305f2) (w 0x233c1d985b68613 0x170406082930afe 0x14541638b1505ae 0x1a0411883930a8e)) (q (w 0x1bcc27887010312 0xd9e26d82e70576 0x13c602f80590be1 0x21a2296c3fb1029) (w 0x1f1a31ec8ab110a 0x20408d47078e1a 0x201e3b587648f77 0x1bcc326840f0de5))) (q (q (w 0xddc1b98806902b 0x14b6296881486ef 0x8602d80210129 0x16e1ee83a707a1) (w 0x26fa04ac4170e0d 0x2614528480792aa 0x116422f8b30902b 0x20a61fd8860904f)) (q (w 0x250a41ac4610e01 0x181a430c52508ba 0xdbc1904607899a 0xdbe21c83870b7e) (w 0x11a22dfc64d08ed 0x125a234c439070e 0x246224bc49d1736 0x134459b486580d2))))))))) (q (q (q (q (q (q (q (q (w 0x14b423d4899890e 0x2b4579489d88fe 0xc441ea40ad87da 0xd9e3c0836687ab) (w 0x1ffa3c0c4290e19 0x209a457c8e70c26 0x1a02467c3a706ae 0xac01789bb104a)) (q (w 0xa242cc8b31136e 0xd5c45785e70de6 0xe9c1db83fb0772 0x22bc19c8b52915f) (w 0x34417048af919e 0x1adc02d8a7b0da2 0xd5c1dc82f5104e 0xf52457c8af074e))) (q (q (w 0x2cc21eac3a701a6 0xa2402d830b012a 0xd5c1db882707f6 0x23ca04ac3a7115e) (w 0xd9c63140e781ce 0x24ea1b3c48b0dfe 0x16642dd823109b6 0x1a041b387f509ea)) (q (w 0x25418481890db2 0x1bcc29683fb05ce 0xc26092870c812b 0x1b6413a859d08d5) (w 0x824117823103a6 0xbc1848c67014a 0x62417b86810056 0x1f1c17386b70df2)))) (q (q (q (w 0x1f1c3fa81e309ee 0x125c49b41e38dea 0xe244cd86f712c6 0x318c34d846f11f6) (w 0x1a040f186ff0856 0x25437a818908d2 0x233c37983fb0a5a 0xee41d383b705ce)) (q (w 0x1c1c37f4095874e 0xfec20f83a711a6 0xd5c1d383b7012a 0x23b43224095874e) (w 0xce0ab803283c7 0xb6a0abc41717b1 0xb1c480867d03b2 0x9d637c80c10413))) (q (q (w 0x48408e80850f35 0xc2415f88fe8613 0x35c02c862d0d36 0x9d43b786810fda) (w 0x1dbc340869b024a 0x125e4ae896486cf 0xd9c05a84050be2 0x1be43f680d700b2)) (q (w 0xd9e04a83db0de6 0x2572296c0e911e5 0x35416986f911da 0x2541ed86f306ce) (w 0x1c1e4e289708b3b 0x25941fd85f1007e 0xf6c37986f908d6 0x2a405c859d012a))))) (q (q (q (q (w 0x2c022cec36701aa 0xe340c48325007e 0xe1c15f89a68f37 0xc942ff81250612) (w 0x1be4000803f017e 0xfe34d80a901aa 0xfc184cb01108d 0xb4c2ce879b0d02)) (q (w 0xe9c13a836701aa 0xfe04a83db0de6 0x35406083a70611 0xc264be8275818e) (w 0x20c33c803303a5 0x29404d83510102 0x49408080e10456 0x1b6405380750d6e))) (q (q (w 0x14c00f80650c5a 0x10a413a830901ae 0x35a00fc03f0d36 0x125c2f8805911da) (w 0x1be400f80b50172 0xd0c04a83db0de6 0x25cc0c4401f807e 0xe3423783fb0067)) (q (w 0xf6c379801f0d02 0x8044e1401f812a 0x1f5416d87b30b8a 0x10bc37c82c70cfa) (w 0x7c41383870686 0xfe04a83db0de6 0x11b2052ca0d1721 0x1bcc00f842f007e)))) (q (q (q (w 0x25c200fc09507b6 0x764480403f85ea 0x8ae00f8834812b 0x1f6213ac5d71411) (w 0x162c2e78adb0422 0x7c13a87008423 0x177c2df43098dfe 0xfec00f870107b6)) (q (w 0x8c436c43678456 0x11c0248817013e 0x1a041d38a7f05f2 0xc8a024c22b0312) (w 0x167627880d713f2 0x19140248679014e 0xbcc1ad83510d3a 0x1bcc1fe897105ce))) (q (q (w 0xd0c1d386f906ce 0xc241fd822b0666 0xc342798b308093 0x8c409288648613) (w 0x205c19086d9070a 0x2664598433385f2 0x1b6411884f3024a 0xccc1ec80c110fe)) (q (w 0xbdc01781890d02 0x1c041d3897105ce 0xfec1158049003e 0x842199c6f30916) (w 0x167432245bf8bae 0x19e417380a70d3a 0xe9c37c803f12e2 0xf62053c3fb0456)))))) (q (q (q (q (q (w 0x1bd405380d30612 0x1bcc20183fd0666 0x16fc37f8049074e 0x7c38083fb0456) (w 0x205452b40a78d6e 0xd9c2ef8a770b22 0x1c041d380a707b6 0x29e1158049003e)) (q (w 0x1bfa184c0d3151d 0x1c0437984070b7e 0x1adc1fd822b003e 0x1614199c0a70d36) (w 0x2d4278864486cf 0x1bfc06b84090802 0x2cc41b2837b0fb6 0x1a6c02486f906ce))) (q (q (w 0x304115868d014e 0xe9c00f8701118e 0x1c02024c33307b6 0xf7400f80a7940e) (w 0x184c2ed85788457 0x1c0437e83dd0456 0x6c424a422b803e 0x1bd437b8485119a)) (q (w 0x6c636c84db09aa 0x35c43f8053063e 0x14c03281b08667 0x17c442041b18646) (w 0x1bd437b86011422 0xd9e37c84db09aa 0x210408b821904a9 0x1be437a88ed0c8a)))) (q (q (q (w 0x18d407b42198db2 0x122c01a819f0dee 0x941b386d90432 0xccc0d8831f0152) (w 0xe1c1c486f905f2 0x25342a0846b08de 0x1242eb86ff1256 0xcca01ac01f0e02)) (q (w 0xf6406080d7063a 0x11bc1d38541006a 0xf342e940358092 0x255c46a8b2081ef) (w 0x79c10341b1890a 0x2ec34f42078502 0xf0a12ac6f10433 0xdcc4b342818956))) (q (q (w 0x89c0988af7065e 0x2244515856510b6 0xd8a098c26d09be 0x2682038c2f300e2) (w 0x144218fc6d3026e 0x2e3c250433382c6 0xdc41f387ce86c7 0xb542e185c103fa)) (q (w 0xa1c1a785991246 0xd9e15087c70b02 0xf0e207841b1491 0x1e7a1e6c2211115) (w 0xb5c2d281fb0692 0x12564a6892b05ba 0x17c2288c31d08dd 0x29c22a0c0b90dce))))) (q (q (q (q (w 0xd3c3e645798bce 0x16043e385a1173a 0xdc42c085a307ce 0x12f22c2c8d70ec2) (w 0x165c16b44bd899e 0x15c4e0866e8b3b 0x184e009800d002e 0x1e6e4668ab70f05)) (q (w 0x16723e6c12b121d 0x1f5630986d3057e 0x20561338b9704d1 0x209e59d891b1589) (w 0xa944a982010ff5 0xb1c37c85850532 0x1bc42c0879506e2 0x2ef23cac99d0dfe))) (q (q (w 0xd1c2fb87f505d6 0xbae28c889f0c46 0xa9416a81dd0b41 0x208c256826485ab) (w 0x10ec17583c1047a 0x139c3b088fd0caa 0xbaa1e0c11905fe 0x16f457f875b073e)) (q (w 0xbfc08c83c10596 0xbb419042eb89ce 0x139c321836b09fe 0x1fd41a48af08783) (w 0xdc2f8443b868e 0xe843cf83c106d6 0x28141e583c5073e 0x189430f8b170cce)))) (q (q (q (w 0x38408f40378c46 0x195620e8c888783 0x39a3fdc4d11881 0x133435c40e7848a) (w 0xeb61d68af8848b 0x213a1bbc45d06ed 0x118c1c046b997ce 0x207e185881e8703)) (q (w 0x254a2e3c2070b8d 0xbec10f482389ce 0x20d616288e2843f 0x1252420c9271081) (w 0x2a643914495924e 0x213e0658be8908f 0x151c26282050dc1 0x177c2c88b9890cb))) (q (q (w 0x104c2248b88915f 0x237e27a8b66919f 0x2bf23afc2a50ebd 0x81426248e388aa) (w 0x230a102c55d1006 0xf9c2d148c3838a 0x75c24948e58b06 0x23f6385872691e7)) (q (w 0x278419d890f8e2a 0x91219dc16505ea 0x121c0168015061e 0x24662268a76848b) (w 0x2a8a48ec4d91501 0xe644fe491f84da 0x249e278861e9243 0xd543b6838f1689))))))) (q (q (q (q (q (q (w 0x15c3a183e10bc6 0x10942f18c030e32 0x1c6402b874307c2 0x1794541844f1277) (w 0x24fc1ed893a927f 0x1aa61b686a89277 0xdae1b583691409 0x28341178b7b1591)) (q (w 0x15c375493f8142 0x7fc10184b89287 0xc940cf832283ff 0x254e2248aaa833f) (w 0x2d042e883770bf5 0x29ec20d840f0976 0xf7c4f2805b0da2 0xdde272844d0bba))) (q (q (w 0x222225dc0610d21 0x1bac26f84650d92 0x17ee1f0890889cb 0x18f24abcc1d09c9) (w 0x21641eb46038c06 0x5dc46682f9089e 0x29ac48e87450e76 0x1d6416383df09ca)) (q (w 0x1b244ab872106ee 0x104c1fc437788ca 0xb0448044e581c6 0x1e5a0dec1c1037a) (w 0x173a0e0c5db0a3e 0x8ea364c59108b6 0x82406387e71236 0x19cc59d47978cfa)))) (q (q (q (w 0x25c4c6817f0c32 0x5fe155827b04f2 0x235c14c898d104d 0x5fc0ec82c70b02) (w 0x82406381a903b2 0xb1c47f87e71236 0x20820bfc7970cfa 0x31c2fb88f101e2)) (q (w 0xbe440b80250152 0x24ac235842f07b2 0xe9c06086f9129a 0xd8428940f18092) (w 0x264339427b83e6 0x13c462583248133 0x1474335866d0c42 0x1a6c1e6868086c3))) (q (q (w 0x1dd21e6c1270252 0x204c46346198932 0x7c1d383db0e02 0x19ce25587088cdb) (w 0x2274093870d05ad 0x1c041638881085e 0x179c14483e1140e 0x8bc2d5469b89be)) (q (w 0xa241e686188b57 0xf8434d86d90bce 0x1b641e682888c33 0xf8430c889d0d36) (w 0xc5407c43cd8bce 0x23da07cc339091e 0x137c503456f8ade 0x15ac11546198e02))))) (q (q (q (q (w 0x1bc43f280a68457 0x29e1e686f30456 0xf34379831908dd 0x29c1ce83b88633) (w 0x2ce2053c2e70632 0x25fc27080c50a82 0x1bcc37c86e710fe 0x136437a82ed079a)) (q (w 0xc642378389070e 0x1bcc11586f1014e 0xfec1de40a7879a 0x1862053c2e7014e) (w 0xf3437982891106 0x1b64062c22b0de2 0xe6c3b040a7814e 0x3f41fe83290c86))) (q (q (w 0x1bec21b87690df2 0xa241e686f30b02 0x205a18cc22b0de2 0xc64380848f0e12) (w 0x31436c86f1014e 0x1fcc3cf40a78456 0xe7c21b846d0712 0xb0c3b186f90fca)) (q (w 0x28dc37b8b6b0ec2 0x1bc421b8a050a2a 0x136450387010b02 0x31436c80a70dea) (w 0xf3437982890456 0x281428a8a370e12 0x13645038701086e 0x1bcc14480a70dea)))) (q (q (q (w 0x29e11586f1079a 0x2b62062c4d9140d 0x27340e0842f057e 0xa2437888830e02) (w 0x8ac26983cd0de6 0x13861ee86f08633 0x121442b83070349 0xa0e21882828a83)) (q (w 0x285419686110a81 0xa0c24286f90a7e 0x14fe1e686f30512 0x35a2a0c43508d5) (w 0x19140e68ad709e2 0xbb42a08611865a 0x1be4141853f05d2 0xc92174c3cd0de6))) (q (q (w 0x100c308453f88ce 0x1bcc17483fd0df2 0xba61838289079a 0xba42a0c43513c5) (w 0x1bcc11586f10e12 0xc6437b86f5079a 0x2d844a888d88457 0x1adc52d86c9171e)) (q (w 0xafc0e342e98bb6 0x32c518826f05d2 0xba4441870085d3 0xf3437982890e12) (w 0x29c270822b0632 0x8ae24e8b66814f 0x21fa144cc1d0de1 0x19433686f301e2)))))) (q (q (q (q (q (w 0xba6040867881e3 0xa9c18cc49508dd 0x218463143cd880e 0x1a3437844958b7e) (w 0x12e2270c2f90e12 0x7fc16d81f903fa 0x184616285f48973 0x3c636c80f10511)) (q (w 0x7c38084610929 0x29c37e86b7133a 0xa2407886fe8513 0x267444186fe81e3) (w 0x1bf4379801f0de2 0x15043794289814e 0x17e42888a4c8c33 0x32c06b83350fda))) (q (q (w 0x28f430c86f9028e 0xefc4ce86ff0de6 0x1bcc23780a70dfa 0x53c3398a4c828f) (w 0x35c3f683350c5a 0x32c0a38403080e 0x1bfc078818d0df2 0x29c37e83bf133a)) (q (w 0x22cc0a741478de6 0x33606685f90742 0x74a0a7c4310799 0x124235451193a2) (w 0x18660a386f10de6 0xa2438086b70929 0x51c3788619085e 0x23943c08b30892b)))) (q (q (q (w 0x1f0c174466d87ca 0x2cc403a8071127e 0xa2438086b70cda 0x45c27a83e5085e) (w 0x239438681250526 0xd42a340718c32 0x13d403885250a92 0x1a04118886b022e)) (q (w 0x3c437c8389071a 0x9c421782890e02 0x18642378369070a 0x1bc402484950dfe) (w 0xd605386f3028e 0x1e52038c1f31175 0x160416a8a6f05d6 0x7c378899d0dfe))) (q (q (w 0x51e05386fd058e 0x29c37e87db1339 0x13843c14289806a 0xba637b8035089a) (w 0x11342ef86b711b9 0x1140c542eb806a 0x136c0ac81b30376 0xba437a4495845a)) (q (w 0x29c13882eb092a 0xba6293851501e2 0x1bdc01a84650881 0x16ec17482eb8de2) (w 0xbae2dd82ea85d3 0x152427a80490b3d 0x164c2c88b8d0c9a 0xbac22685cb0afe))))) (q (q (q (q (w 0x177c17482890dfe 0x12607880350d6e 0x235c144c73703a1 0x1bc44ce80cb0dfe) (w 0xb1c00f80a70dfa 0x7e37b80490e02 0x7c0a388e30e01 0x7e01a86b701e2)) (q (w 0xa4201ac37d110d 0x17943da40498b2a 0x3c62288b9e814f 0x51e208842101b5) (w 0x125a148c34b1039 0x133451342e985a6 0xf6c55742eb890e 0x8f4165827e8823))) (q (q (w 0x23b443f427f8b12 0xb2e03282e90172 0x1f4a174c5e50f6d 0x18343f04421882e) (w 0x125e22e8902892b 0x12f215ec2bd003d 0x112427244e18a3e 0x132e26585d28893)) (q (w 0x1c62272c35d0a25 0x15c38b459f80ae 0x1d8c5c08c568c1b 0xfae1d483ea8c33) (w 0x2012326c3770e5d 0xfcc520466d842e 0xfec3e343f38b2a 0x19ce124826e8b2b)))) (q (q (q (w 0xc9233cc2a50c49 0x1a06032846d13da 0x22da34dc007003d 0x41a097c12f0a3e) (w 0x9bc44846b7905e 0x1b9e29181308db3 0xbee40d82fb006d 0x1862378c6430c31)) (q (w 0x1f41db415182a2 0x19a237ac9b70de7 0xa8436646f7916a 0x1be60c18bb28d9b) (w 0xf3225ec5370979 0x7c428946fd91ca 0x61445a81b483e3 0x14ec5fa82f305c6))) (q (q (w 0x158c1d583a9109e 0x1b5c1db8575073a 0x135c4f287230052 0x1bfe02980d68a77) (w 0xa843e287018376 0x32c1248c510eb2 0x1bde01586f68e13 0x6dc0dd81e70121)) (q (w 0x97c12082430dee 0x1c2400f88b904b6 0x24626b80290ae2 0x9a40b786ff0369) (w 0x314411b87590cda 0x79e3d781b7803e 0x135c065853b0122 0x279439180290dda)))))))) (q (q (q (q (q (q (w 0x2444f280dc8123 0x3762188c688123 0x14ee185845f00b5 0x12f624384bd0945) (w 0x12f2336c5370945 0x7a25ec4d30052 0x64e39e89830326 0x160c3218b3d05ad)) (q (w 0x2a942d184f909ee 0xb140a144f98542 0x1f41b284f88287 0x247c00f80bb0d5e) (w 0x1cf44db81930dda 0x29ac3988837097a 0xecc1fd87511212 0xed2048c0910762))) (q (q (w 0x1bb20c9c3a707ba 0x1c8c065802903ce 0x32c43f84d30ffe 0x79e26987ff0e46) (w 0x6da048c09113c1 0x32c01484d7123e 0x1c8c13e80910e46 0x9f439141b78122)) (q (w 0x2e34380427d8122 0x7c36b825b0482 0x15c42b680290e12 0x1c8c0db80cb03ce) (w 0x35a048c27d0122 0xb141348b1d0072 0x2dc11b80cb167e 0x42c0824039817a)))) (q (q (q (w 0x4162148079020e 0xb1c1e8842f0b89 0x6de15084948217 0x16da06cc0d901e9) (w 0x10541d48a4104a6 0x175410840f58b1a 0x20c167811e83cf 0x212c41780fe823f)) (q (w 0x2e8207fc0df023e 0x29b4350411f801e 0x202461342538c9a 0xbe417086770cde) (w 0xb3e5c186ea84fb 0xefc29b8a25000d 0x134c53581af098a 0x194c17282e101f6))) (q (q (w 0x1b7a07dc91f0cee 0x20244b741af902e 0x6bc515856f0122 0xb9c17a837906f6) (w 0xe9c1de8ae510d2 0xedc419855f0ac6 0x2a5448f82f901f6 0x158c26989fe81f7)) (q (w 0x3ee07d891f076e 0xec636f8c1d0e29 0x123c0484495923e 0x123e48f896f0f1e) (w 0x87c51e82d10435 0x1b94375867f11d6 0x123c24a42d18196 0xf5607d83d509a6))))) (q (q (q (q (w 0x9162908b8f0489 0xf5443783b70752 0x2e3c1de43d581f6 0xb9c24781ae892b) (w 0xc4418783a9092a 0x247c1ea82f901f6 0x3ee1db83bd09a6 0x2b920d7c58114dd)) (q (w 0x1a7a187c3b71066 0x242407d43d5854e 0x25bc38a40fb803e 0x74c12883f2891f) (w 0x14dc5128a2d06c6 0xbac24384d30a46 0x94451b825284a3 0x176c04885a907f6))) (q (q (w 0x1bac16787c687e7 0x94c3c78007092b 0x29ac2ed809107e6 0xfec49484d31842) (w 0x7c48f80fb1212 0x11ac217805a84a7 0x123c0038a490616 0x244269891f0f1e)) (q (w 0x2192003ca6b0bb6 0x1b841b981c509ca 0xee21f9c5210986 0x158c12e89b70062) (w 0x1f1c14983f30aca 0xfec003864d1652 0x244269891f1212 0x2902003ca6b0bb6)))) (q (q (q (w 0x72c12183ab1402 0x14845a486e10cee 0x134c36f833b1652 0x14841284031890e) (w 0x15ec0038031146e 0x247c2698a6b0bb6 0x2ac12e40079212 0xc62e5876b0ac2)) (q (w 0x10ac20b8429000d 0x1e00f80fb04a6 0x6ba055c3710f0d 0xec207dc0910a2a) (w 0x94600383e107ba 0x156411f8b870c59 0x1be4239825684a7 0x134c1368a8d0122))) (q (q (w 0x11cc12c4257803e 0x2a3404882570aca 0x94600f825104da 0x24212bc4010f3d) (w 0x15cc0e0c1c10f82 0xcee12880071452 0x1c19d856d0381 0x15c43d341c184a2)) (q (w 0xa34024433b9486 0x20bc0e983a90482 0x28dc09a8523048a 0x1af44b7848705d6) (w 0x944003801f07ba 0x24c43f3404989a6 0x1260e08048826b 0x21440e281c90dcd)))))) (q (q (q (q (q (w 0x944024801f04da 0x12400f826d1792 0x5743368a368383 0x7c3d78251090e) (w 0x1240e081c989ae 0x4f442181308093 0x135c1288a2b0aca 0x72400f826d10a2)) (q (w 0x4c42918bc88263 0x2c12098c01f04da 0x4f660d8c4d00be 0x7c09e8461091d) (w 0x12415f80ef08ca 0x27342dd84e10262 0x5408f413d84a2 0x3ee09e80fa823f))) (q (q (w 0x3ec51b83dd091d 0x4c42328007003e 0xf7439040fb84a2 0x7c19d80fb000e) (w 0x10dc56c40fb800e 0xafc09e809101f6 0x306a024c2510092 0x1854255800509e2)) (q (w 0x77c20286e50c8a 0x32c60e8699043e 0x1c8207dc2510092 0x180c3618091035e) (w 0x3ec4b78a370a2a 0x1c1ee8251003e 0x1c8429a869e81f7 0x214404883dd0f1e)))) (q (q (q (w 0x9440248007151a 0x3ec26b801f04da 0x2c72024ca87000f 0x6345f081f7017a) (w 0x12ac56185e104de 0x1a7c21580070492 0x30c06387c90176 0x316c35e82370092)) (q (w 0x952024c0070492 0x1d4c003824918b6 0x1c1248c5b0d7a 0xf7402480910baa) (w 0x2ec00340499842 0x4c622c8b2881f7 0x197c29b80b106c5 0x1fec51b86071132))) (q (q (w 0x29ac02486d3090e 0x15ec003824904de 0x1bca09ec3dd09a6 0x6be1d383dd0a76) (w 0x6bc1d383dd136d 0x124356813d0383 0x2a542148018827b 0x42c5fa41c98162)) (q (w 0x7241708331067a 0x2892085c3a70a2a 0xd740c941c98a6e 0x2c45c78b9506c6) (w 0x207c0e4810b0036 0xf741d387fb0ffe 0x28dc44c84cf090e 0x1c12484cf0db2))))) (q (q (q (w 0x3e404840b181f6 0x240d787c71326 0xe9c4f289b707f6 0x12415080b107ba) (w 0x1c07d813d08ca 0x3e60b789348163 0x42e57a81c10d41 0x226416f413d93de)) (q (w 0x22440c98a9504de 0x1f1c1fd83dd035e 0x1a84150813d0122 0x12432682490d82) (w 0x4f608584cf000e 0x42c09e83df0af1 0x1c52058c0fb0162 0x134c05885fb111e))) (q (q (w 0x42e150867c81f7 0x1c8400380fb0122 0x187a024c0b10092 0x2c611b88a10d96) (w 0x1240488a9f000d 0x1c62f812e8123 0x1e04880490bb6 0x17742e787850ba1)) (q (w 0x7a024c44d07be 0x113c38b409184da 0xebc06883d281f7 0x1b7c53986ec825f) (w 0x6be1608610827b 0x2f8a0e0c5e10dd5 0xe4c67f109a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,255046176974984318072972820499),(2,1324114371378741267),(3,2040039),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,1474612),(16,43981606076421),(19,7674638256168252850309),(20,17047003262),(22,1121522216464916676),(24,633902377916814773217450754229),(25,120960708255761),(26,15436669071),(27,21104030004188964249659398973441818668),(28,56080931921960),(31,125908847091845),(36,9408961002007292469438),(40,7305658333200229924999),(42,262469584678947758278638190596),(43,16979533911),(45,136904097587398),(46,59929893929037),(54,3911169158620528345128),(56,130302598029444),(62,121509860581509),(67,77077507502626044578029774),(69,8191286718314249896071),(72,136901614182452),(74,477415649455775766),(75,8523726907),(76,13540410107939457957927),(82,626464158473056429477840691340),(83,9335124485567065891024),(85,33551602636447383093428300),(86,3911137632875595808844),(87,1270064574820999191),(88,4612163431877283528745),(89,8523409190731657134287),(98,140204444524760),(100,68725986533393),(102,8296488484324839075325620170833924),(103,139103523110999),(108,698108523804073996),(109,981902380337037398),(110,53332421566486),(115,14429937811),(120,9445881507354093674656),(121,1148555359436914878),(122,76473265994285508910817445),(123,77078245444445487419154622),(124,1148545463832068135),(125,1026944425064693846),(126,69825498677335),(127,631416522096983577911708770449),(130,923342939589288093),(132,7),(133,8523849781),(135,8228184702363708260488),(136,3221561380),(138,1450111),(139,68726725271643),(140,6912925703),(143,981900731069595794),(150,4685950429614880137245),(151,122060287959187),(152,8265145765950108827744),(153,999917328870719511),(154,8523825199),(158,75264192533130754302672936),(161,3910993497343937282064),(163,9335065932723589333078),(164,55528894382125),(165,486444291670253573),(167,4612122919823884271645),(168,4685950405422537129990),(169,88255274414892394825711620),(171,120407261945996),(179,810742502202318980),(180,1819512527802212369),(181,1026915284316102788),(182,58276867973126),(185,262474420308376188456381071364),(188,56627600588807),(191,572015433638223912),(195,1040455772629491847),(196,6510116881),(197,126455515504774),(199,32038674262801896899411984),(200,140754200338657),(201,136903963369668),(202,127558852010071),(205,55528894357545),(206,5839044646),(207,1459221259547115524),(208,9335174028461703037104),(209,14811038588914363713847305),(210,88255311515560969450618884),(212,3910984492343839834118),(215,213862125658156),(216,262474421894859233588567752708),(219,68723637919785),(220,269902968603732939256145231916),(222,483350),(223,1144032512986611838),(224,1157562004707180584),(225,55531914666061),(227,47833453936662),(228,756683908745576488),(230,224855966539780),(232,5839044670),(233,102266259734690),(241,3911115110478942232580),(243,9408979025201693687970),(244,1153052362061512877),(245,6912548900),(248,1135037413527748797),(255,56629546967087),(258,631425288912419899384035377314),(259,105016045478050),(260,8523694102),(262,1040455773099253903),(264,9445881522747390787746),(265,26643423241),(268,117658213859381),(269,4612163453320042102801),(271,53332153065494),(274,9187491980684071469263),(277,69827377463341),(281,139103322169540),(284,91880576138718383796715536),(285,477415098693165062),(291,102266662445202),(295,6493974569610130817159),(297,391841758306336772),(299,2535563671855190644032772631789597),(314,17114833101),(315,68726724976693),(316,4094124070),(317,138554371768461),(318,574474001959604417141375287428),(319,69823015378970),(320,38084963802053049397657676),(321,53332421566534),(322,1153060607929049209),(323,68727664902197),(324,499956189325934614),(325,123709488234653),(326,124258908332187),(327,4026867729),(328,68727664648261),(337,139649251532840),(341,307041168527758110209454997532),(344,1139514621251829917),(346,139103723774005),(348,463926291520200745),(349,139103590686889),(350,1148555906038071348),(357,572015433302220829),(358,8523538502),(359,1134999475543580712),(360,623972559997354663200558514216),(361,6510190600),(362,68727664525357),(364,125358822842500),(367,887298196832829572),(368,896305396087570564),(369,950348591616016516),(370,124804368744580),(372,9335065933273479381197),(373,127008962420909),(379,125358017388676),(381,1416267481563093019560134296756686892281741356),(386,463924093772251215),(387,6778568709),(388,999917328870793351),(391,990910677626822789),(393,6510329873),(394,126457663250566),(395,126458200121478),(396,4612122918174818156604),(399,127008962273404),(403,14026309640),(404,69827176439887),(405,68916889132202542184530077),(406,1837526928123871308),(408,923326993851793540),(409,8449626711987857039533),(410,5838544903),(411,932334193106534532),(414,986377388634980484),(415,262474118076930293647676858374),(416,119860593524899),(418,1031446924644434117),(419,6241755206),(422,1639370194458026028),(426,1153060607324987597),(427,14497235149),(432,311994441502525245712717168658),(433,8707908163813708087502),(435,572025878998401077),(437,69827377635407),(439,572024229395554372),(443,138555177050236),(448,9408807865323961450646),(456,77379554490089513927573649),(461,1819524075560099884),(465,222654661443588),(466,1751949738842415122),(470,1013430327178879111),(480,8191210155471317213326),(481,1013431426019033128),(486,563003285775695901),(490,963856090553565245),(500,37480611536681379444654089),(501,14698610845),(503,16711983329),(506,1040457422635385037),(507,76776087835082513312309434),(514,6510190621),(517,122408425141372623522463797),(518,37480611536681379444654108),(520,1153045214363574432),(524,999917328869752873),(528,120409141018781),(529,9445746397714998100125),(541,69827377602630),(544,69276145549399),(545,15101255830),(548,1126023616599310493),(564,69825498677327),(568,2535563674272304291895293711007748),(569,1548415),(570,1044962115666501694),(572,8523669591),(580,15436906723),(582,76473007712841931343569056),(586,9297915703657442803752),(587,9408956492909435781240),(588,1153045214162165920),(590,892973),(603,139104932896984),(604,6912786479),(605,138548129792009),(607,1153051262549884977),(608,9408884439714115485872),(613,77077802691065268636467366),(625,67627347927078),(626,1135037413527888044),(628,7181492294),(630,8389402701),(631,68725986926609),(632,26642366473),(633,17114554525),(639,1639370194458083372),(640,1639378441399271468),(645,1148544363783618662),(648,4219201764453317869295736454258824),(649,1135037413527748780),(653,1648378493358686254),(654,1648386740299874350),(662,120410953105555),(663,4697686021),(664,140204511453359),(665,628945781760990156851004973196),(671,436901396898955272),(672,6510272591),(680,67625804152854),(706,4686036002956609306684),(711,32038821854768883340197892),(714,121504558719036),(715,10939768893),(717,137997098688541),(718,10939768894),(719,1139537163924217958),(723,77379738971042150021128352),(724,1135030266232430748),(725,102266460979345),(727,140754601959511),(735,1148557008100360354),(739,9445777915214869012642),(740,8117490733720645378193),(757,213856219611140),(758,5839142982),(759,216055242866692),(760,218254266122244),(761,27447959558),(762,1751958533056086060),(763,222652312633348),(764,224851335888900),(766,3350799),(767,3252501),(768,56631627014151),(770,3350805),(771,127008962699471),(772,3350811),(774,1139536064412590180),(777,140204712419449),(778,3252519),(780,1819524075560017961),(781,139104932782249),(782,1751958535203831884),(783,1783483730447679532),(784,1769972933713313868),(785,1819512527466643500),(786,1842030525603495980),(789,3350833),(790,234202574994063364),(791,1144040757645729833),(793,3252549),(794,3318085),(796,125351506649129),(797,103366241058963),(798,1148544913942167758),(799,56631426015279),(800,1806001730732277836),(801,1824016129241759820),(802,1783483732595425356),(803,1787978535861379090),(804,1801492083522560018),(805,1837518131762454546),(806,138555176222816),(807,77379554481079015601078406),(808,80273342496875),(809,756685010740740136),(810,139103053660256),(811,1116971880478941278),(812,1026900988382969956),(813,19797352454),(815,1134987379439861884),(816,8412697201092008231062),(820,1143994578694602878),(823,963850593599782998),(825,12416516149),(826,1035908187637710950),(827,1008886589873487968),(828,15089999660526044921902),(830,1040444),(832,7969961829217642086441),(833,657604719426961424),(838,123709958054086),(842,139104932864169),(843,139103053307932),(845,1026874047126208553),(846,6510207044),(852,69827377619015),(856,140202833838225),(858,6912983127),(859,66497598583874693809545356),(860,9445872514449094074537),(861,139102650925213),(863,16846127300),(866,495452589698629695),(867,16711868509),(868,140754602909886),(870,563005483322351657),(872,136904097587350),(874,60480052568111),(877,1117012568181407864),(887,999917328869752840),(888,38387305887874955239399465),(890,1026939476390822045),(893,68727664844845),(894,4612122919823280144413),(897,9445804950009323200717),(898,16778936483),(899,120960708034568),(901,6912925737),(903,1116972980930379896),(904,9445746397716005191887),(905,1148541614803321039),(910,222108462686237),(917,68726724984891),(923,499956188252192790),(928,8389484597),(933,1153060608666992797),(935,262472608284899501992690466820),(941,56631157776466),(942,828761848849604741),(943,8388976657),(944,69827377741886),(945,8523210793),(946,9408812373322977894598),(947,56631157776406),(950,16980336856),(951,180241),(952,4161151021),(953,139102583545977),(955,51682885484566),(956,16846127320),(957,1153060608667255000),(958,4161183766),(959,1153061706232332450),(961,60480052568134),(964,9408979012003527106710),(965,9445881510652762488994),(966,56629412298759),(968,9408979010358152020125),(969,69825901289513),(971,8523694109),(972,9445795929614452318384),(973,13503584172140067930182),(974,1153060608197492924),(975,32039854985043497118449708),(976,9445877007603427811493),(977,15101296855),(978,1035947775090065607),(979,140754468380829),(980,53881573187643),(981,139102718148765),(982,1237033),(983,1153058409375244457),(984,1013428677844189207),(985,69825498669118),(988,140204712927420),(989,8191075029339883053191),(990,2751774725),(991,436901396898955332),(992,8523620439),(993,990895282853224595),(994,1450044),(995,69827377725500),(996,8523235366),(997,1017933926738911410),(998,9408852909568585605265),(999,33551602663466231273193518),(1000,8523849787),(1002,140200551669881),(1003,9408884439714182652111),(1004,1153061709319880926),(1006,1139514621721690274),(1007,14094467165),(1008,4026966052),(1009,68726255132717),(1011,1040432),(1012,139102919516317),(1013,95668787273862),(1014,180229),(1015,6912614447),(1016,4161183782),(1017,8388976681),(1018,69827377856604),(1019,8523259942),(1020,77380034150470326601253037),(1022,14497276100),(1023,140754200363223),(1024,9408974512256620175567),(1025,1148555905367113890),(1026,8389042224),(1027,56631425908743),(1029,1144002826575265808),(1030,12013527078),(1031,120411020517526),(1032,7181320242),(1033,1237000),(1034,10847144909993683369990),(1035,4698177577),(1036,9408839379524223475862),(1040,3221561382),(1041,4095636594410358423596),(1042,6510313489),(1044,14967087201),(1045,123709958054038),(1046,563009333827764284),(1047,851279847053607069),(1048,47833453740054),(1050,385046),(1051,141303955308668),(1052,139103120875677),(1053,314474552821487180410968842286),(1054,1139538264443338916),(1055,7674638254518985392264),(1056,217711691661358),(1057,101167217918125),(1058,14831853585),(1059,1144031958868131888),(1060,139103322177732),(1061,9408654724793481052317),(1062,11275468809),(1064,139104932528297),(1065,139104932921560),(1066,69825297104947),(1067,56630687858729),(1069,6789217068525882196125),(1070,1148555359906652350),(1071,140203706245310),(1072,140204712845519),(1073,8389115933),(1075,1153061709319880894),(1076,117661570228358),(1077,38085074455495893823635532),(1078,3557081110),(1080,14497235037),(1081,990895282651799692),(1082,140203706269883),(1083,1044961022799282309),(1084,62870636653085369849487502),(1085,55528894308390),(1086,9371909852130196578344),(1087,335894),(1088,8523849822),(1089,69827377766487),(1090,140203236565127),(1092,140754200363233),(1093,8389001245),(1094,8523595835),(1096,136904768676024),(1097,495452589698629654),(1098,139104932864184),(1099,936844940499099784),(1101,1013430327178879174),(1103,38387490413869084560539692),(1105,1044961019980849285),(1106,9445746397715736682656),(1107,9445746394417134690464),(1108,123315045764145496264917068),(1109,140203236565190),(1110,109408319979558),(1111,140203236532443),(1112,1153060609606852796),(1113,56630687973398),(1116,124806919266468),(1118,127008962560166),(1119,53330877685777),(1120,16912310325),(1121,138551150108828),(1122,60480052568102),(1124,8301827554674377588872),(1125,8117414159882596360325),(1126,56631627399206),(1127,1153045214363517085),(1128,8781650092566125265041),(1129,139103322177746),(1130,56631627628551),(1131,69827377872958),(1132,9445881505702812680354),(1133,6912622639),(1135,130300651741244),(1136,1153061709319880919),(1138,68725852823612),(1139,140754200223928),(1140,1148557008704381090),(1141,1024059),(1142,26642407428),(1143,1153060609606852828),(1144,1819512527466668073),(1145,486444291670286381),(1146,118209647976595),(1148,56631426293839),(1149,69825498669085),(1150,1035951066040688681),(1151,507923),(1152,58278277382166),(1154,67103352950414751847989380),(1155,15101255876),(1157,108313439338637),(1158,14430011485),(1159,1035951073959608361),(1160,56631426072617),(1161,9445881522749269713084),(1162,1117015317564457080),(1163,27179327494),(1164,9408852906269715611783),(1165,8523227183),(1166,136904567431383),(1168,8301823051074750234764),(1169,16912310332),(1170,8412706204990915739805),(1171,3910970977696532807689),(1173,8389361723),(1174,1116978477884440637),(1175,1117010915222388856),(1176,69827176046639),(1177,1116996073828974756),(1179,4575283472122610548780),(1180,4575283472122811891761),(1181,1139537164662710374),(1182,68723436593188),(1184,1639378441399271473),(1185,756672915240050728),(1186,140204712566957),(1187,140204712902846),(1188,335879),(1189,1564732),(1190,8389361709),(1191,139104932790456),(1193,1153045214363582624),(1194,56631425687559),(1196,59380540940324),(1197,56631426277455),(1198,14610393321811267543116),(1199,9408965508355496230950),(1201,59380540940356),(1204,307041169708493860410606272516),(1205,9445872497403912167588),(1206,4575283473772683313201),(1208,14765711556),(1210,140203236565158),(1211,1548350),(1212,8486475169637499846790),(1213,490947890089598984),(1215,234202575329607684),(1216,108312969494662),(1217,68726255165481),(1219,110016861820443818581393452),(1221,60480052314153),(1222,572024229395554366),(1223,120960708337765),(1224,1139548710005153988),(1225,9298167939327409668252),(1226,140204712927439),(1227,1148557007630278818),(1228,932341890627543180),(1229,127008023109777),(1232,139103724937380),(1233,8523218991),(1234,5369266217),(1236,1148548762098712766),(1237,122060220711062),(1238,16778977443),(1239,314468809981099630207420448812),(1240,76473265944715673285705885),(1241,32947139726638968994381852),(1242,56631627382820),(1243,125358822801540),(1244,15302590611),(1245,76170591772475986719899784),(1246,1153060608197230779),(1248,140204712845475),(1250,13221019656),(1252,1026941675950948556),(1253,1026940576305135822),(1255,77380661366798129219485894),(1256,62870636653085369849487496),(1257,1153061707238965410),(1258,77380661294716892325626013),(1259,68727664812061),(1260,262474420492884166538395222020),(1261,14942434715138039472204),(1262,8523726870),(1263,4228177928),(1264,16711868612),(1265,6510329935),(1266,16711909591),(1267,140204444549335),(1268,4665486585927598045061330173493350),(1269,56631627399209),(1272,68725987065885),(1273,129757876101316),(1274,138001058799780),(1277,8389042212),(1280,1144052860663341242),(1283,140204444549336),(1285,14765744324),(1287,17114554531),(1288,6913040431),(1289,140754603163823),(1291,68726255534157),(1293,130307430326404),(1294,56631426146372),(1295,56631359037508),(1296,262474420308403212803259908100),(1297,140204712960188),(1298,129757943210147),(1299,1044961022799421613),(1302,129757876101284),(1303,139104932896952),(1304,140204444524728),(1306,118761685827734),(1308,139103590449315),(1309,1153060608667295932),(1310,68725987041367),(1311,14966988897),(1313,139100570427549),(1314,2576140874392818179726982886637644),(1315,1153061707239112879),(1316,981897982156013608),(1317,8302034753247350751377),(1318,5839044627),(1319,9335065933273747423377),(1320,1153061709118496990),(1321,9194487876),(1322,1153061707440578750),(1324,6912925758),(1325,140754602811582),(1326,1139548160517439645),(1327,17114833071),(1328,972895731106570390),(1331,126457864577158),(1332,8389115957),(1334,69827377725469),(1335,8523825262),(1338,9445881507353825247377),(1339,999917878962176135),(1340,999917878962151559),(1341,136904097587335),(1342,8560050449808729710601),(1344,136904768757975),(1346,8523235350),(1348,9445872513349582553256),(1349,1153045214430691535),(1353,77380661308244735987212496),(1355,9445804952206936891567),(1357,140202833797270),(1358,12349366324),(1359,8523538485),(1362,68726725247029),(1364,7563957791726800871560),(1366,69521425955105635693084806),(1368,15101255837),(1369,1139536614907412668),(1370,140204712960220),(1372,140204444549304),(1373,126457663250599),(1376,140204713017569),(1378,1652879341253935148),(1379,1157564758855778429),(1381,9408654726442077364369),(1382,1013422626637562001),(1384,9335174023513095176360),(1385,887308094182588581),(1386,436896998181437463),(1387,6912925715),(1390,563017029805056045),(1391,8302030208960289603637),(1392,130298906689572),(1394,116010826244260),(1395,16644513833),(1397,1139538264174731440),(1398,16980386007),(1399,60480052543575),(1405,60480052568151),(1407,6308945939),(1409,16912310364),(1411,1148555359436914863),(1412,5368774661),(1413,981897982155816976),(1414,1148557009912447198),(1415,68727664771117),(1418,69826370846742),(1419,314468810017979606455237853228),(1421,6510329933),(1422,30829305680793252013326340),(1426,8412679160296561352741),(1427,1134986279256858705),(1428,1008926177124515936),(1429,32039854985043494433767428),(1436,14610298741271156154444),(1438,222108462866476),(1439,5838979125),(1440,1135026966690889852),(1441,124809201172684),(1443,454892702644117512),(1444,1071984270166999175),(1445,1148544911861424294),(1446,1040453574143393927),(1447,29140279697416),(1448,56629010014249),(1449,1121522765952377038),(1451,9445872513895646904477),(1452,6308945958),(1455,8523161617),(1458,1044961022799544357),(1459,69827377856572),(1461,572024229798355023),(1463,140754602934447),(1464,310776963470123014),(1465,972895725535862844),(1467,8389115963),(1469,140200551743650),(1470,7231862353554427674757),(1471,67623992074276),(1472,1819512527668027438),(1474,563000534983155748),(1477,139104932896993),(1479,125908712800453),(1480,9335043388883439165585),(1482,981897982155915292),(1489,69827176136751),(1490,9445872502353862181033),(1491,1121522215793655977),(1492,1148555360644874430),(1494,6936754982421794078853),(1496,136349106503689),(1497,1044962122311000230),(1498,1117016417612955768),(1499,1139534415548506272),(1501,1148554259388268664),(1503,1139548160047980764),(1504,1139536614974103716),(1506,9408979025202364457129),(1510,9408956494009484279928),(1512,1044962114592628775),(1519,9150661540731674001528),(1520,9445872497402972487837),(1528,837764099563708551),(1534,1153051262549614759),(1536,9445795942808659026095),(1539,52894415723250505335914540),(1543,9408979012007419617442),(1545,1076474122878681250),(1546,56629009915926),(1547,140204713124047),(1548,1148557008704413871),(1549,712712),(1550,712745),(1551,633900261816956547207403905144),(1555,127558852305022),(1558,1139532215585407016),(1561,14905446626656480796713),(1564,8117414157133615865989),(1567,139103053660188),(1569,1819512527667970077),(1570,125358352932996),(1571,4161134609),(1574,712711),(1587,68916446482411162749247630),(1589,69825095983126),(1592,56628405936150),(1595,56630687735849),(1597,140754602811567),(1600,9445872497403442348194),(1601,56630687858696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2732746 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35a0efc997003d 0x115c5244245909a 0x11ac4f2887c84a3 0x9b65c783b484ab) (w 0xf7c00385a700b5 0x1d941bd87d884df 0xcd4066433b88ba 0x33606587ed01ae)) (q (w 0xf0a12cc259003d 0xd7623f848108a2 0xf0c524844708f5 0xd7624c835d071e) (w 0x7a05cc0b911d9 0x290c48d80c70352 0x1f9c47f867d0412 0x15ac37282730546))) (q (q (w 0x9c03541a98b76 0x11c53340278146 0xd403988790136 0x30e43e186528137) (w 0xcb43158238875f 0x20bc375801f07fa 0xe1c01380830562 0x1acc372846d070a)) (q (w 0x85c14981250126 0x8ac1cd423983f6 0x21ac20686430457 0x2aa452443b187ce) (w 0x10e437684f307e7 0x119c19280530762 0xb7416b82170472 0x3bc09283af0526)))) (q (q (q (w 0xd1c1fd81c90dca 0xc4418583bf05f2 0xc8c34e83e88473 0xfec372897105ce) (w 0x101c1ff82f9068e 0x48211cc2390d32 0x11c02680a3147e 0xdf4013404d8102)) (q (w 0x85c026886906e6 0x9e5348805057e 0xe7417387bf0789 0x1b741f183b7077a) (w 0x1c23283fb0472 0x9405f404d85f2 0x2ce42ff84f10646 0x55c4e44239949a))) (q (q (w 0xeec1a3c03f05e6 0xe9c329807d00de 0x1b74185831111ea 0xe2423586e50472) (w 0x494077804d08de 0x8e600f82f90392 0x1f4037834712e1 0x16ac2884347824a)) (q (w 0x194c03580e7112e 0xc441a381250d66 0x250a073c3850616 0x8e407386dd004e) (w 0x11bc17c81c9024a 0x9e00386e9009a 0x1bf437589970545 0xc8a073c6b305ae))))) (q (q (q (q (w 0x257417389810426 0x265c61686ed12e2 0x1b9414982cf1266 0xe2423582f90d66) (w 0x11bc01383110616 0x7c0738007009a 0x9c34c846b0176 0x39e026846f070e)) (q (w 0x39c36e814f1285 0xe1c23580270d32 0x1c374804d08de 0x16fc13a8250804f) (w 0x1bb2026c6b310c2 0x71409081a916f6 0x4943d58b91079e 0xd435983a70856))) (q (q (w 0x1bac17c81c9004e 0x39e21789430dba 0x1b944cb87970dd9 0x2ec00f86dd0d66) (w 0x39c37589430d32 0x1b941ff896881cf 0x11b41c3846b1636 0x17e02c805f01ce)) (q (w 0x292415f83790781 0x85c2d5807505b6 0x4943f480a3013a 0x1acc029805f0d32) (w 0xbe40e48027006a 0xe144a186dd0dd6 0xfec38380e708da 0x250c36e80e708d6)))) (q (q (q (w 0x1804177405f85f2 0xcb430e85f90c62 0xd3204ec46b07fa 0x17c408b86670c02) (w 0x2534420879f0c4a 0x2a404e84671256 0x35c1698387004a 0x27625c8323064a)) (q (w 0x45c333800309fd 0x1894278891707da 0xe1c1c486230f3e 0x11bc495894d1082) (w 0xf8a073c0d500b2 0xc8417383bd12e2 0x119407383fb08ce 0x17c04e84b90ad6))) (q (q (w 0x1b9417c80270dc6 0xb6c1528b3c81cf 0x494051821705ba 0xe141c386990c86) (w 0x11b458d89f107fa 0x27402980e708d6 0xbe437281c900be 0x9e01380350dc6)) (q (w 0x17e1508b7f050d 0x32c06b81291099 0x39e1ca82e8813b 0x53e2818b8f13e5) (w 0x7262938a970b99 0xd5a109c46113a5 0x20fa11cc3dd074e 0x1bb406b80531596)))))) (q (q (q (q (q (w 0x7c35980cb0f82 0xc4c33f80750d32 0x27c42368699070a 0xafc5d442518dba) (w 0x21cc16842a385ae 0x275442581d500f2 0xd0c35985db16de 0x10bc21482390dba)) (q (w 0x7c375825110fa 0x75446c40798472 0xb5c15f8b3d0bb6 0x10d43218079059e) (w 0x28f4128842f10fa 0x8e436e86b30dca 0x14fa03cc6eb0686 0x154432285a309e2))) (q (q (w 0xd0c372821f0796 0x732128cad705fe 0xd0c372832d017a 0xc141c38ad485a3) (w 0x1b8c150825105a2 0x1b8c17f8283000e 0x1b743758079000e 0x115c04340798472)) (q (w 0x117c52440878672 0x912128c3f10473 0x194c015802f1376 0x29ec5a980c101a2) (w 0x119400382510da2 0x9464f289e100f2 0x7a168c0fd0dd9 0x1ad437142438486)))) (q (q (q (w 0x11aa174c42f000e 0xba436e430587fa 0x2b5c27842e984a2 0xbfc19280070dc6) (w 0x1d9c23380070dc6 0x1b94065821f0c8a 0x94436e80070dc6 0xd36375840307fa)) (q (w 0x2924279841704a9 0xdf62ed8a5a84ab 0x3f43768b3f057e 0x94436e807904aa) (w 0x4944cc40fd869a 0x97433f81e503da 0xafc5bd85610436 0x176c1be85cb13aa))) (q (q (w 0x79635986e50a4a 0x7c0f2887d08d5 0xba403c825501fa 0xd3437582510dba) (w 0x176c2cd85ca81fb 0x796235887d0a4a 0x292416885910545 0xb3c34c86dd03ca)) (q (w 0x944174834d01fa 0x1d3203cc6eb00f2 0x75c5bf40fd80ae 0xa7424e82dd050e) (w 0x2e541538b4083cb 0x956159801e8437 0x7a0b0c161003d 0x924123415582aa))))) (q (q (q (q (w 0x96e12d801e848f 0x7a151c75d003d 0x97c00f425d84ba 0x56e0ad801e84bf) (w 0x7a120c241003d 0xabc00f42ad855a 0x5760ae801e855f 0x7a0b1c163003d)) (q (w 0x924138416582ca 0x59e124816684e3 0x7a159c2b7003d 0x20bc00f42b78f5e) (w 0xba6421801e85a3 0x7a1a6c7dd003d 0x23d400f43af9172 0xef64a2801e8763))) (q (q (w 0x7a1e0c933003d 0x216c00f43c592d6 0xfc64f4801e87d3 0x7a1ffc24915a1) (w 0x1e9c00f445d9596 0x9261248ad288cf 0x7a236c84b003d 0x290c00f447b978a)) (q (w 0x1206607801e88ff 0x7a195c32b003d 0x228c00f448f9902 0xcce199801e897b) (w 0x7a267ca27003d 0x2b9400f44d393ea 0x138631d801e89af 0x7a175c2eb003d)))) (q (q (q (w 0x3fc00f40f581ea 0xc3e187801e81ff 0x7a018c031003d 0x2ac3b0401f8d6e) (w 0xc92055c5810b82 0x22c2192c36b0d52 0x15a21b5c4d91322 0x97227cc5930482)) (q (w 0x9b2156c241055a 0x19e2136c3db074e 0x104c3e645118532 0xc1c27f4413888e) (w 0x188c08b86630bee 0x8f421d889f0bea 0x9ac13384b102fa 0x1d8447f88d70a32))) (q (q (w 0x1d842008a44822f 0x1f1a0bec7c711ae 0x5f6153817d0812 0x1f1c5b388e51365) (w 0x10060938422860f 0x172a204c1dd11e5 0x10fa211c59108ae 0x170c1f686470cba)) (q (w 0xe2c010443b8ab6 0x17da010c22300fe 0x2f405b861902f2 0xa1c1a784fe80ff) (w 0x189433382a10b46 0x1fc0a087630fa2 0xca43cf407f8b02 0x1c8c06087888283))))))) (q (q (q (q (q (q (w 0x219c103854482f3 0x80410187f0840f 0x11ac21a86fc8407 0x1b7436f82cf0d32) (w 0x10d62a985a08717 0x10b45a1850306c5 0xeac1d4811e885b 0x1b2429b885c823f)) (q (w 0x21d404781d28753 0x10fe29284630706 0x111e28381630951 0xd32038c071013d) (w 0x1baa22bc5ad1802 0x3bc37584070716 0x1ac433f438b88ca 0x14d6266819489ff))) (q (q (w 0x32c163828914dd 0x2d9c24e81b88513 0x166437282cf0b46 0x6e616182c90b02) (w 0xa264a185810511 0xa4c15085350655 0x14d614486e31286 0x3bc093841f060e)) (q (w 0x1b7c21e89430dca 0x6e416b453b886e 0x166421e853b059e 0x8ac16b41b99286) (w 0x2cf43af84fe8457 0x1bb42ef8a550786 0x313415f89170456 0x1b7c37282a705ae)))) (q (q (q (w 0x13fe34c894313e2 0x253406b81fb124d 0xfec49588631116 0x1bac37280b5076e) (w 0x14ee1ed83a711a6 0xe3c29d828b0d31 0xf0c3d1428b8182 0xe14525428b8516)) (q (w 0xb9c1918321109a 0x107c24a43c3876a 0xbe41e183fb083a 0x1bb41ed83a707ae) (w 0xa2e227828b1536 0x1b121e1c5df14a9 0x145428f86e305fe 0x6e437685df0ba2))) (q (q (w 0xb5c15f84ff085e 0xa2c36e8057059e 0x104c09583f2892b 0xf0c60d8053109a) (w 0xd3c24e82fa87e7 0x1f1c5b382c30372 0xfcc37685810512 0x250c372821703f6)) (q (w 0xafc24a828b0dba 0xa262c082fa8373 0x6e616b81b905b9 0x3c431e84410dc5) (w 0xcac23285bb0bbe 0xa4c24a841f024e 0x1b744a181b90542 0x14d437642fb8516))))) (q (q (q (q (w 0x49c20f81b905f6 0x6e614586dd092a 0xa2e0dc85410dbd 0x1fb406b803b0bf1) (w 0xff419680cb0796 0x1b9457f846b1636 0xa2c0dc86df1286 0x9540b0825c8077)) (q (w 0xbee0b1825c82c3 0x79405b8a21067d 0x20d40de823710da 0x1b617f806c837b) (w 0x100c59c80cd0659 0x8fc526806d129a 0x35c02c81bd0c5a 0xe2c4a186e50fda))) (q (q (w 0x10c41458057077e 0xee0dc86df0076 0xea036c4ed0659 0x1bc4cc403b8196) (w 0x23b43b740cd88ba 0x189c30f80bd0446 0xb7437281fb0bea 0xb040f28a690542)) (q (w 0x1f440a041bd94d2 0xb7420183fd03ba 0xa843e382871746 0x10cc18241418b02) (w 0x8e622c8238847f 0x1442143c4290b91 0x7b411581d303ee 0x41c196864301c2)))) (q (q (q (w 0x8fc1fd84030206 0xd2409a879e8517 0xa2c3fa846f161e 0x1b942c087d1047e) (w 0x21433f428b8d66 0x11bc1c2838d0706 0x6e436f8525004e 0x292401d86dd0472)) (q (w 0x2dec069808a804f 0x41c4b881ed1302 0xa2c376802707f6 0x1b7c2b586b30782) (w 0x8e40de83b10372 0x29241b2803b0dba 0x10fc1c982448117 0x4841db80c1079e))) (q (q (w 0x1acc0138b7b07f6 0xec36e8239074e 0x190a013ca49011e 0x1f1c115840307fa) (w 0x95416880270dda 0x29241b2808b0526 0x1b7c0de86b30dca 0x62433f40278372)) (q (w 0x22410b80a10117 0x194c00f829305ba 0xbcc1ad8351124a 0x10a44b882e705e2) (w 0x1b7c1d386b3004e 0x1b740de83b10372 0xcc36f401f8076 0x211401d86dd0372)))))) (q (q (q (q (q (w 0x1b7c00f81250cfe 0x22c36f401f8372 0x34c3dd40278372 0x9c09283470ca6) (w 0x11640718a0b05ce 0xec400f8339082e 0x7e0de803b0dba 0x11bc1e6836913e1)) (q (w 0x9e20385a30b06 0x1b7c00f8699059e 0x13200fc5990372 0x1b7400f86eb0856) (w 0x6a437540338076 0xce01986ed003e 0x226189842f0ddd 0x1b7402688611859))) (q (q (w 0x7e00f86eb0076 0x1bb401987970d31 0x294a00fc6e5003e 0x30b41db403385f2) (w 0xf741d3805b08be 0x8e201dc01f0dd2 0x1ba41ee83a706ae 0x45404f404d803e)) (q (w 0x2784017802b048a 0x34419d86530dda 0x2d4c53380c10382 0xd40268a7707a6) (w 0xf741d380070076 0xee2cc801f0dd2 0x2a6c024810d04dd 0x1bb409e844d0bba)))) (q (q (q (w 0xec12886df07ba 0x1baa024c01f0dd2 0xb3c1fd80490f8e 0x94436f89e5083e) (w 0xee01d801f0dd2 0x11dc1ca811f076d 0x1ba42f383e1044a 0x1362ca8049803e)) (q (w 0x134167841f0091 0x27436e404d8b32 0x1bb42ee835d0076 0x7c37483e1009a) (w 0xddc20e8048809b 0x12600f86e9009a 0x2c3410885251859 0x1b7c03c86b30baa))) (q (q (w 0x13600f86e90092 0x13437687c10db9 0x12602486df0076 0x17842ba84d9019d) (w 0xdd41bf8542809b 0x13642818a89185a 0x7c37485e10092 0xee01d86dd019e)) (q (w 0x12421788810dd9 0x12422a803b0dd6 0x1ba401d80790dbe 0x1784544401f803e) (w 0x1263b882da8077 0xf7c44d83ad0629 0x24c40fc84e280f3 0x1c19c80788117))))) (q (q (q (q (w 0x27628c88d680f3 0x2863f8803d0ef9 0xe4208ac13f1369 0x111436d413d88a6) (w 0x4ec09b825c8353 0x6f604888508373 0x155c249813f0789 0x1ce43ab82c704ce)) (q (w 0x1a7a0e0c0570196 0x70438d87230f2e 0x28ec3dc846709ea 0x7062f281bd083a) (w 0x1d5a112c0911129 0x107411286cf0902 0x15c14982d7058e 0x115452342258382))) (q (q (w 0xafc16387230bb2 0x89435e834d05ae 0x2dba0e0c1c10526 0x8962f28275179a) (w 0x2f841128a9f0ead 0x1b3c05d86ab0bca 0x1c7a112c41d0d2a 0x8960e082250d2a)) (q (w 0x265422a81470421 0x8e635e85e30e46 0x23fc21d85891441 0x5345608723058e) (w 0x258c4da8a1d09ea 0x121438d814908ca 0x163a0a6c23711b6 0x2764122c71b11fe)))) (q (q (q (w 0x1c6c0a4814d05da 0x8dc242880711b6 0x536112860d0382 0x1af43fb817910d9) (w 0x15fc2f285b482f3 0x28419f820314de 0x1ee439182c70fee 0xa7c14a869f084a)) (q (w 0x1c6c11b81490526 0x7e405082448407 0x23a43918847058e 0x80c05e821902f2) (w 0x63435e814d0b3e 0x15c0e082250c1a 0x2a2c06d40a1844a 0x1db4424877b06b2))) (q (q (w 0x33c38f85e307c2 0x1a7a0a6c0a1083a 0x2d1c0ba847f02da 0x5d6032871b1042) (w 0x36c28a85090a91 0x2edc21782c70b8a 0xe6452782850e46 0x1a142f286b10252)) (q (w 0x10740ba82170442 0x15ac139801f0c1a 0x7c60e80a1029a 0x31c2f541758142) (w 0x15742d941798186 0x140c26c85e10946 0x51c1c784568383 0x140c0e084d90076)))))))) (q (q (q (q (q (q (q (w 0x1c645a8814d0d7a 0x80e0c6856b000e 0x8962b584d90299 0x304a122c56b0299) (w 0x115c3d080a7137a 0x51c5a88203071e 0xb1c12285030076 0x8942f086bd0b76)) (q (w 0x8e40038719031a 0x7c15d80a0814f 0x2c943f040a1814e 0x1c5434d818d014f) (w 0x16e20a3c4d90142 0x10ac0a3829315c2 0x121459280bb0d3e 0x1c6426c87170d36))) (q (q (w 0x28438a85e1000e 0x2b843a54147831a 0x1c38c84850bc2 0xa4c14f869f028a) (w 0xdac3d082488407 0x17840038a230382 0x70410187168383 0x7060c681470526)) (q (w 0x29a101c42b0431 0x63410c842b07fe 0xecc2ba40a78382 0x1a6c01d85030952) (w 0x29c0c680a10e2a 0x7aa050c1470bc2 0x1c38c80a1027e 0x23bc35c8ba48143)))) (q (q (q (w 0x178410182b6814f 0x51e050801f09be 0x234294894b0429 0xeac171811f0302) (w 0x142435e82270776 0x16c4050801f1436 0x862046c1470bc2 0x7c0de86bd0562)) (q (w 0x51c2f085b50142 0x80e33e87228383 0x14a40d0837503ce 0x2c1238569023e) (w 0x7040e58227011a 0x122435e85b10a12 0x6f42f084df000e 0x2e050801f028e))) (q (q (w 0x2e005858b0405 0x2f840fb83a31701 0x2c05e829f0d3e 0x51c0de8109014e) (w 0x7c2f086bd0e36 0x297c391400b8142 0x4a41478684811b 0x179420e879d0526)) (q (w 0x107455a81748143 0x5d44bb879c814f 0x10740538723058e 0x123435f40a78bca) (w 0x179420e88ef0b1a 0xaec050801e828f 0x4d428840a1828e 0x8fc321832d0456))))) (q (q (q (q (w 0x7a0a3c58109de 0x159412c41a18376 0x5760ae801e8377 0x225c22e89d108d9) (w 0x7065d3801e837b 0x131417c816f1061 0x3e20e5c0cb0986 0x74413580f985f2)) (q (w 0x32c0e589a9057e 0x117c09841cb8a3e 0x79e1b888228263 0x154c42a820394de) (w 0x8ae0038718844b 0x146428b883b060d 0x8e62c085c10ec2 0xd02122c58b1225))) (q (q (w 0x7a123c4450896 0x92633780cb10fe 0x289427a859716cd 0xf0a128c66905be) (w 0xb7c5078b8f0faa 0x197a137c91d0e1e 0x2604172883d04a2 0xbe4346425184de)) (q (w 0xb9c1788247102e 0xb7c12884db003e 0x9462ef8a92848f 0x19a416f85970cf9) (w 0xf6c17b841b04a2 0x1b4a123c247188a 0x91e16f824715da 0xa22137c0570299)))) (q (q (q (w 0xde446803705fe 0x2e8c01b87d1162d 0x16042cb86fb16ce 0x19d442b801e850b) (w 0xd0c32882848513 0xbc4137865f0cb2 0x9be16f82470cde 0x9245a585af0ce9)) (q (w 0x19bc19788690272 0x9bc36b85df048e 0x215c33a424985be 0x136c266828884df) (w 0x92417b428585ce 0xa1446f8a248513 0xb7c02b865f0b2e 0xa141f786ce850b))) (q (q (w 0xa2416f82470cde 0x6462ef8190848f 0x1f541e18a0f0681 0x91c36b81910e1e) (w 0x64616f82490512 0x17d2123c2b90d35 0x24dc3318433111a 0xd2402e42498a02)) (q (w 0x78450888f90492 0x19d42428963136a 0x19a432c82e70ca2 0x64433b866f1382) (w 0x1f3a02ec2df0da6 0xb6c2e087b31262 0x15fc1b78343058e 0x17425589ad05ee)))))) (q (q (q (q (q (w 0x270433482e70ca2 0x1b4c0c886770cde 0x29f4191405d85be 0xbe43418817003e) (w 0xb9c17284c70312 0x19dc16f81391302 0x1b3434d42498322 0xb9c12484d5003e)) (q (w 0x64433b805d0cb2 0xa264728304850b 0xb7411186290c42 0x28740c48a110b2e) (w 0x78424282df0ca2 0x19dc4b184f7136a 0x196433a82e70322 0x1741428675048e))) (q (q (w 0x19640c8867705ce 0x281c50083b680bb 0x1c141ee81cf09be 0x91e2cc82df074e) (w 0x10dc194823f135d 0x1c137423f8b02 0x2a72137c05d05ce 0x9bc0c686cd04e6)) (q (w 0xb9c0c680cf0cbe 0x9be02e865905be 0x19d42428a1d0501 0x35c02981b509aa) (w 0x13dc11f80cb01ba 0x20b410b81dd03f6 0x197c2cb859d05ba 0x2604173865100ae)))) (q (q (q (w 0x19dc32c82df0272 0x9bc00f805d0322 0x8c40308682847f 0x4e44c08053036a) (w 0x1b3c137801f09be 0x320a137c2df047e 0x1b3c003867505ce 0x17413782df047e)) (q (w 0x1b241be8b8e80bb 0x2cfc36b82bf0bb6 0x91c33785970cfa 0x136441e865f05be) (w 0x8fe172898100ba 0x176c3ff88570cdd 0xb9c328807f0dae 0x197c00386750916))) (q (q (w 0x260417284d9107a 0x8fc00f805d05be 0x1c142ed83f680ff 0x1c0e783a70ffe) (w 0x8fe3e08668839f 0x2440ce8177003d 0x73c33782ff153a 0x13641728981107a)) (q (w 0x17416f80070cea 0x1334124407f80fe 0x1e342fc41cf80ba 0x97405b80bd09e2) (w 0xff4149832d0c8a 0x2dac3fa8b670806 0x165c16f42478b02 0x13c44aa80d68493))))) (q (q (q (q (w 0xff419686450bf2 0x153c2d28a1d0806 0x2dc05e82490b42 0x19dc0e7867509ea) (w 0x92632882e70322 0x12d40da805313bd 0x85c478851d003e 0x19c42ce82dd0c7e)) (q (w 0xff42a78a1d0c86 0x169439585a10806 0x91c124825d0526 0x4e409d84f50936) (w 0x19dc02e81cf0cea 0xb9c4c082df0322 0x1fc13942478ca2 0xb7c09d898104b6))) (q (q (w 0x160c56e89868493 0x17e4333832d07fa 0xe2412480b7017a 0x205c4d282fd0606) (w 0x91c51284db003e 0xb9c32881cf0cea 0x17424581910cee 0x9cc12d419185be)) (q (w 0xc0c43f80a902a2 0x7c4e08669102e 0xc7c5e087730cea 0xb9432881910da6) (w 0xb7c09d898105ce 0x17603f870f00ba 0x1a6c05d869712e1 0x28e41df82330cee)))) (q (q (q (w 0x33c337407f80ba 0x7c03f805d1472 0x1e5c34b407f8cbe 0x1944309866912e2) (w 0x1b3a09dc65f00ba 0x1fc32f813b0c36 0x283c60b834080ff 0x53433b413b84ea)) (q (w 0x1b3c09d86690f82 0x28e403f866f0ee6 0x8fa03fc65f00ba 0x10b209dc4df08f6) (w 0x4ec067803b09b2 0x178423383e10cee 0xcdc19e80570db6 0xee32f807f0662))) (q (q (w 0xed432a813b0099 0x1b6c171805d0076 0xcf4198865f00ae 0xeea01dc07f066e) (w 0xec026c0bb187e 0x1fc19b82e300ba 0xb841ec403b8cbe 0x77c33440cf85c6)) (q (w 0x30406b84f112ba 0xe24235842f019e 0x8cc33b865108de 0x19bc35d801b016a) (w 0x197c1dd83fb0076 0x13402e807f05c6 0x197c03f82e3066e 0x117c53c403b80ba))))))) (q (q (q (q (q (q (w 0x1fe2278130809b 0x3c2067c00716a5 0xcbc1fa40f18bbe 0x4ee094813c8263) (w 0x243209ec5910751 0x146436a414d80ba 0x64627387ce82a3 0x22a07fc01701fd)) (q (w 0x16045d1408b83fa 0x33600680cc839f 0x23520efc5d7040d 0x137c00f4207890a) (w 0x8b6116801e8467 0x7a0aac155003d 0x136c00f424789ba 0x9be268801e8493))) (q (q (w 0x7a139c4d5003d 0x89c00f42318462 0x1a6034801e844f 0x7a033c067003d) (w 0x6ac00f415b82b6 0x69e0d3801e8357 0x7a0c0c181003d 0x61400f41838306)) (q (w 0x5660ac801e830b 0x7a0afc15f003d 0x24400f41ad835a 0x6ce0d9801e8123) (w 0x1faa00fc1b5003d 0x6340b541b5831a 0x59e0c6816682d7 0x19ca035c18d00d5)))) (q (q (q (w 0x139c1b0418d831a 0xb6c04a82d6850b 0xfec3fa8668812b 0x25c4414807e8517) (w 0x17406b80c107b2 0x19419882e305c2 0x11844d5407f8492 0xb945b281ea853f)) (q (w 0x6d215bc07f00ba 0xb9426384c3041e 0x19d2107c07f05c2 0x1292107c20f056e) (w 0x4fc02f42b782ba 0xcf41b184a509ea 0x1fc15b803b066e 0x17e10782e500ba))) (q (q (w 0x128425281ef02cd 0x59e12484a480ff 0x17417183e30771 0xea0f7c137077e) (w 0x49444b420f958e 0x6b43cf88e50436 0x2c2c495894d08d6 0xe1c1c683890a8e)) (q (w 0x7dc1138527070a 0x83c27c81d308de 0x17c34d81550a26 0x19443ef81ef0cde) (w 0xb8c2cc82e500ba 0x4dc19b833d0662 0xea0d6c03b0cee 0x2e120f7c13f13f6))))) (q (q (q (q (w 0x1f7c55241f78fbe 0x7dc09f84a709ea 0x6d610581b483ef 0x1292105c249056d) (w 0xb84261420f826e 0x19a4172851f184e 0xaee15087c68437 0x2d1c49e803d08e1)) (q (w 0x1940a2887b0336 0x65c0b98674807b 0xaa414d824b099a 0xf432c81f700fe) (w 0x1944032887f016e 0x2f41d382e500ba 0x9cc10d407f8076 0x2dc2018b2a828b))) (q (q (w 0x81c47c80bd0632 0xa240a28675090a 0x5040f781670cb2 0x17432882a100fe) (w 0xb6203fc03b05ca 0xb9402e81f707b6 0xa8403f8677074e 0x22f433a407f8076)) (q (w 0xe74171875b0272 0xa84172805d03ee 0x4e603f866f0076 0x2d9c37d834f006d) (w 0x19a42c087c7039e 0x10bc09c865908aa 0xa84328864f08fa 0xde03f866f0076)))) (q (q (q (w 0x15413b897b1279 0x1843af828f0cb2 0xe6408f868303ee 0x19441c2838f072a) (w 0x2dc05e82e500ba 0x1fc337803b0542 0xe6c11c8366823f 0xa843e38b67069e)) (q (w 0x44412484a08273 0x1bec0f081dd0cb2 0x13d41a7840b0272 0x19a42c087c716ce) (w 0x49c08f80370bbe 0x194405d801b0542 0x119401d82e500ba 0x6e56f807f0cde))) (q (q (w 0x169201bcab9047d 0xcb459e840309fa 0x42410f85f90bee 0x28f4088c0bd016e) (w 0xa8432880cb05ae 0x19bc01d801b0cee 0x24401b401b80fe 0x19d4385801b0466)) (q (w 0x2442be4037800e 0xf842f3870b0466 0x19d400d80370cee 0x224201bc70f000e) (w 0x19bc00d82330122 0x83a03fc70f006e 0xb9402e805f09b2 0x47e01b866f0e1e)))))) (q (q (q (q (q (w 0x233417c83df0f61 0xdc337869b0cee 0x5dc08f86590036 0x1fc38780070cea) (w 0xde03f806501ae 0x1fe06b80c10885 0x29d208fc931031d 0x1a0c1cc85df07b6)) (q (w 0x47a09cc07f00c2 0x16043f387d10df6 0xec32881390cd2 0x194105865900c2) (w 0x174172801b00fe 0x8f4100822480ff 0x17a09cc26704d6 0x6c34d8ae7153a))) (q (q (w 0x19dc1df80370ad6 0xc19f414180fe 0x1fb413480ad0c5a 0x8d41ec80c1106a) (w 0x1532001c42f077e 0x9640aa81ab09ca 0x6e4170800304ba 0x253449585990ca2)) (q (w 0x11ac2378369070a 0x2094341823109da 0x82c0848659029a 0x6c03f867705ca) (w 0x59e01d83a700ba 0x11bc1b488e50631 0x5040b3897082e7 0x11ac0b98293054e)))) (q (q (q (w 0x19dc01d814d00ba 0x13b4001416780fe 0xda412e86590212 0x11bc0a082e100be) (w 0xa6415382a50b2e 0x59c0b981ad0526 0x5342b5865108d6 0xdc03f86770076)) (q (w 0x19ba001c3a70036 0x5141398003032a 0xe7c4ad828080bf 0x71c2f683cb0b7a) (w 0x121457782ff0196 0x17c33a8485142e 0x21fc001866f0076 0x17e001866f0196))) (q (q (w 0xb1c53786fb0271 0x17c32c407f8b02 0xeec455828a80bf 0x129409b82e305c2) (w 0x19d44f984cd09ea 0x19bc02f820b0e16 0x174172801b0006 0x4ac46440038076)) (q (w 0x176037803b8462 0x7a02fc8c50e75 0x58209bc22d02b2 0x9545d641398ac2) (w 0x44e0868b7b0226 0xa8c269853108d9 0x51612485468283 0x536116822703a5))))) (q (q (q (q (w 0x12a20b0c44b0351 0x67a0b3c50505e2 0x12bc43641738c6e 0x66e2aa80cb0bda) (w 0x97a0d4c23504b9 0x118436841ab8526 0x31c41198a06835b 0x6b406080070e4e)) (q (w 0x26dc089837c8373 0x2ca40d686c10916 0xe9c0dc83b70852 0xda089c007010e) (w 0x44c39282f501a2 0x1d9418687fd035a 0x21c1db84291652 0x44e1d3872d000e))) (q (q (w 0x257a0d6c2bf01e5 0x262c48885150aae 0x57c43b41b982ee 0x1ff20afc26f090e) (w 0x80419f41cf85ea 0x7860c6823283bb 0x25e20f7c853129e 0x11c51a41f7874e)) (q (w 0x83e00383a712f2 0x2ae2015c02b0ff9 0x2fc401b421b8466 0x47409080df01c2) (w 0x3860d48264806f 0x4761e4836d078d 0x93a0d4c63305dd 0xb2404e422580ce)))) (q (q (q (w 0x8b61b98798813b 0x16c41a683530391 0x7262c58509048a 0x68211cc3151355) (w 0x60402281d302aa 0x2e3c2148970808b 0x9cc0c18bb28343 0x9162258710847f)) (q (w 0x12a2116c22d07a1 0x2ab2125c24902ba 0x92a127c44d1232 0x1e6a133cb8f0a0a) (w 0x26646687830132 0x812137c4cd0e05 0x7a628f84c103d2 0x93a102c70b0e89))) (q (q (w 0xf6c34685d106f6 0x6ca13bc44d074e 0x3c0014045808a 0xe3c007c019002a) (w 0x34009801a802b 0x12640074019802e 0xa061ed88a70822 0xa2e4a98453001d)) (q (w 0x56628781590945 0x174a04dc09b16f5 0x15741098b7b0a6e 0x118415b824b088e) (w 0x102459e42138492 0xa8e16e82d70537 0xaa619686430a22 0xf0c167c6c9001d))))))))) (q (q (q (q (q (q (q (q (w 0x21400742d98bbe 0xb86084891685bf 0x189c11142e3967a 0xbbe2eb88e085cb) (w 0x7a43eb8395001d 0x177c2268a510aba 0x108c00742f1915e 0x72643085d70392)) (q (w 0xbf611f855d160d 0x61403380d300a1 0x142f840518622 0x5343fc40058c2a) (w 0x115443a878b139e 0x177c45782730a3e 0xb6c61982d6860b 0xc4627c81d2860f))) (q (q (w 0xbea18ac8cb04b9 0x9043e5425584aa 0x354305815285f7 0x6d20a9c7bd02f2) (w 0x3a0bcc975110a 0x177c1e185cf0b22 0x149c1a641b5889a 0x2c20e4ca230392)) (q (w 0x3a058c2c50582 0x147c2ef88af04de 0xc7440989aa84df 0x1840d1431985f2) (w 0xc763f78c428347 0x16fc18fc415001d 0x6a195c27510c2 0x19c034810101be)))) (q (q (q (w 0x8c4554842900ea 0x9e15380268037 0x3c00180750449 0x2dc0d14101868e) (w 0x2cf2112c3870dde 0xb5c16e87e103ae 0x2dc198c5f71702 0x42411b80bd11b6)) (q (w 0x4242fb43398e8a 0x79405e8b3d016e 0xcac460833914d2 0x184c19540198032) (w 0x19c09281bc83cb 0xbcc0c480030d22 0x10a44b882e706a2 0x102456241bd8762))) (q (q (w 0x1cec02f84850a3a 0xb740b781a710ee 0x11b4149808f042a 0x26a42b0813904ba) (w 0xafc16282c10ba6 0x1d340a083650b76 0x23fc316405f82b6 0xc24001801d00be)) (q (w 0x3c2928875029a 0x3bc27983b1037a 0x1cea02fc109074e 0x3ac3c181d3026e) (w 0x1b2428a85270a72 0x3ae2c885d30246 0x122209bc23b05ad 0x3b4007828d04ce))))) (q (q (q (q (w 0x4dc15f812301d6 0xd4023804f0972 0x4406983d905f2 0x1ab4084874d074e) (w 0x460f2874500be 0x1cec075c2f50425 0xb744a081d712b2 0x245c11d8665167a)) (q (w 0x34441a80950006 0x1d3400882390182 0x17c35684050212 0xbda008c1e50e8a) (w 0x242c01781f3028a 0xbe41918053013e 0x1a441c980850706 0x25c40a682e70312))) (q (q (w 0xcbc29285a910ea 0x7943a2805f0022 0x12c1ec40118032 0x92400f405f9576) (w 0xc6404c409f82ba 0xff4495846f129a 0x284424288f90552 0x27a04cc4ed0b76)) (q (w 0xc341ec804b0086 0x25fc18c852e8087 0x12e1d380d70dde 0x402076c1250199) (w 0x1a240a0c231024a 0x13cc1d8800f04ce 0xa7c0688002834f 0x3ac04f8abb00be)))) (q (q (q (w 0x69c33d86a30462 0xfec4c7405f874e 0x1a2204cc0991606 0xec400180eb01da) (w 0x214038814481a3 0x19ec351803f0726 0x21d40a680d10b52 0x26402f85250612)) (q (w 0x424025805300c2 0x17e01381e5074e 0x62402983f10d15 0xb9c1a8814d0096) (w 0x12244b884f90212 0xe9c00782670852 0xfc2038c6a509e6 0x14c030868b0726))) (q (q (w 0x21d40a681090096 0x17c35280710a4a 0x4600c8011004e 0x12c03081410d0d) (w 0x17e07784f30762 0xbe400180d3053d 0xfe424184b301d2 0x217c1d984a30a2a)) (q (w 0x2e3c2c88087027a 0x574124821301d6 0x245c3114071874e 0xb0403887250fc6) (w 0x222c43187ef057e 0x1c9c084805f0d42 0x17e0f2872f0e52 0xc03080ed0d0d)))))) (q (q (q (q (q (w 0xc2407783b10096 0xd3c12b4071874e 0x15fc2d085a3093a 0x1fbc15f82c10ba6) (w 0x1a84153888b10c6 0xd94394810900e2 0x1c9c397805f0a4a 0x460f280190022)) (q (w 0x5c00680130005 0xafc0b784ca801b 0xf64060877d10da 0x4e1d3852b0616) (w 0x1bba008c00d0021 0x151c1c283970976 0x1ab4279800f0a1a 0xcac1d380130176))) (q (q (w 0xb92009c00d0a3e 0x894435861d0626 0xb7414484ed03f6 0x16ec1df82a114d2) (w 0x3419588c1074e 0x7540a682730026 0xbf428f887503a6 0x21b2009c00d0022)) (q (w 0x5bc30f801791da 0x29a40d982c50582 0x664fd813f0046 0x75400987290e5e) (w 0x21d4138814d03a6 0x4428f827305fa 0x4e006832b0ad6 0x3cc4d4823f1005)))) (q (q (q (w 0x1f5a02fc00d0a3e 0x6f412e800f0aca 0x3413984f305a2 0xa4c0fc80e080e3) (w 0x2cf416b82db026e 0x42403886ad122e 0x41400740718e9a 0x4e42b280f30fae)) (q (w 0x13cc168800304ba 0x341d38b4d0762 0x15840d68264810b 0x50c16e4099846a) (w 0x26412e829305ae 0x14c030801f02de 0x21435381090096 0x5540ea814d004e))) (q (q (w 0xbf428f887503a6 0x754038800d04e6 0x147c43a81d302aa 0xcac009801105fa) (w 0xb8c431401f801a 0x7c35087290e5e 0x74c0ea8155010a 0x147c13982fd10ea)) (q (w 0x3419580130022 0xbac0c183108023 0x4e0068975090e 0xa0454d810d04ed) (w 0x9cc178401f8bbe 0x4400f8071801a 0x7e05881b68023 0xc1a042c065169d))))) (q (q (q (q (w 0x87406185f7167a 0x2f4042887f1292 0x4404cc74d010b 0x6a2058c00d0656) (w 0xe1c40b8645007a 0xc642768289016e 0xa8443f80bd0832 0x2c43a08011074e)) (q (w 0x44394801e807b 0x34195803d0e5e 0x25240b6804a807b 0xcac3a6801100ca) (w 0xc42058c00d007a 0x2e3c00784870666 0x4841c080350106 0x20e00683a707b2))) (q (q (w 0x30e09280cd068d 0x67c05f86050c6d 0x12c05483190002 0xe9c013841910fe) (w 0xf6404d8082817f 0x30c0018b4d01a6 0xec41d3845d024a 0x2fa041c00d09e6)) (q (w 0xefc34d848b00ca 0x26e01e80b10022 0x4403281090095 0x1c7201ec0ef007a) (w 0xf4350804b85c2 0xf604d80110e52 0x4440b82e7120d 0x118401e868d05f2)))) (q (q (q (w 0xf65c789708023 0x26e3e88147023d 0x49455482df0145 0x13ac2738a6e8147) (w 0x28c1c9800e8163 0x1bc205fc2311552 0xda061c4330712 0x34037807316f6)) (q (w 0x2fe09280be806f 0x34621c85170b89 0x16dc4d8855d02b1 0x3415887390a06) (w 0x16fc13a849681c3 0xb1c3d940e9801a 0x2ec409980d681db 0x5141c987a501e7))) (q (q (w 0x1fa448a86db0a52 0x92428180e1044e 0xd2c1a789630e72 0x344076840d0686) (w 0x1d2407785990e86 0x3a43ab82c7074e 0x10e44f140e187f6 0xc2c0794105881a)) (q (w 0x1fa448a86db1336 0x3b408280f38686 0x1d24077859901c2 0xfec0748757074e) (w 0x3b60fe882281c3 0x3842f082330ffd 0x416281814481c3 0x384090c0bb0d55))))))) (q (q (q (q (q (q (w 0x4ce119885281c3 0x3861fd89e501c1 0x25c432282e7143d 0x42405b80bd0be2) (w 0x1d0c1fe84030e92 0x4de1fd80e10eaa 0x1d543a482710031 0x5340e981d504e6)) (q (w 0x147c230887505fa 0x340708757026e 0x6607087550216 0x62070c2470aed) (w 0x4c436d40198d8e 0x1d2400f41378c0e 0x4e61fd801913ca 0x29209ec45f0689))) (q (q (w 0x195c0928075072e 0x1aac48a80a5801a 0xfec09c8755085e 0x50e00685be8283) (w 0x195c4cd80a5001d 0x3cc20640a58fd2 0x1d5c05284330872 0xfec3a181410286)) (q (w 0x4e43aa83a70e92 0xfec07440a58d56 0x1aa079c1390eaa 0x14a40518383008e) (w 0xfc114808f0726 0x343f48b91007a 0xb9c15c8738807b 0x195c01ec971007a)))) (q (q (q (w 0x504355875507f6 0xfe00c8139014a 0xd2c45f803d0d1d 0xfc2198439081a) (w 0xfec0a080f30eae 0x4e43aa87490032 0x1b1c05d80a50d56 0xf649d87268033)) (q (w 0x1cb41ed83a710e1 0xa00cc6c70032 0x1004007403f80ce 0x11e09380f10bbe) (w 0x39c3b68245001d 0x22bc043406b8bca 0x9443898395001e 0x1114225826c811f))) (q (q (w 0x10a420b800e814b 0xe246038b9081cf 0x11bc234868f0866 0x343a4882508d6) (w 0x10ac33e829d052a 0x3c600c82bb0eaa 0x2662074c42b01d1 0x1a4007892f006e)) (q (w 0x13cc09280a30036 0x1a3c21783850462 0x64412846b08de 0x48439680f10eae) (w 0x11bc23480c28147 0x64074875708d6 0x68400740c38e92 0x16ac4c189990e72))))) (q (q (q (q (w 0x13cc23080371032 0x1a3c09282bb0eae 0xa8443f828f0182 0x3400c80c30eaa) (w 0xde051872d0242 0xb42051c00d03a5 0x341a640c3801a 0x3c6006833681d3)) (q (w 0x11b2079c00d07d1 0x345f04139801a 0x5160068b568283 0x24120aac00d091d) (w 0x342e34159801a 0x6860068b7a82db 0x77a0d3c00d0421 0x343c841a9801a))) (q (q (w 0x6de006877e835b 0x1120a6c00d0299 0x340f44045801a 0x74e0068304837b) (w 0x3aa0e4c00d0391 0x294035400d801a 0xda075c3db083a 0x56201bc1211562)) (q (w 0x56653d812f039e 0x3a026c04d01e1 0x29622580a50836 0x3c63a382bb0e89) (w 0xf74235842f02b1 0x1cc415d864c82b3 0xf74099815903bf 0x6344484159923a)))) (q (q (q (w 0x1fda0acc15909b2 0x19f42fb8b8102f6 0x79608480bd016e 0xaec00380f10e9a) (w 0x3043b7869281e3 0xac03e81f71376 0x26dc357802f0012 0x3c405d89e113ca)) (q (w 0x1c1d383dd0266 0x77a004c15908ca 0x8cc1ee81331502 0xf740f740098012) (w 0x64078402b806e 0x2982015c02b006e 0x2ec35786f50f5a 0x5641d383dd0056))) (q (q (w 0x2600c80370012 0x176c4f381e111cd 0x307a004c0370012 0x2f7a00cc32f071e) (w 0x1db42a2854d06aa 0xbe3e0871e8057 0x1d5c13a8bbb0359 0xbe3aa842b005e)) (q (w 0xa84065811114d1 0x1c7c01bc2ff0506 0x1f63a187490012 0x3c602980bf1761) (w 0x1f4017411181ae 0x2439680bb0d56 0xad44418754805f 0x1c7a03ec0090e3e)))))) (q (q (q (q (q (w 0x3c4099c0091836 0x1aac03e875709e6 0xbe396802f0176 0xbe01780650265) (w 0x1f65da88390db5 0x92428a8afb0e71 0x142457583950a92 0x50400c822700fa)) (q (w 0xbc2f2841d0242 0x1c7c3aa82b50e86 0xad43a1870b0012 0x66004871f0eaa) (w 0x11e20f84f3008d 0x64017810b0eae 0x2204090842f00fb 0x115403e40198032))) (q (q (w 0x48401780190eae 0x29a40b482dc8033 0x2c390402f8542 0x1bc0ab80be8017) (w 0x42c005406f80d2 0x234203ec0090032 0x3c292839308c6 0x494033801b062e)) (q (w 0x17dc0178685017e 0x86405e80b709e6 0x1c6c03e87230212 0x64004800b000e) (w 0x63451887168037 0x1c8c00d800b1306 0x26004801900fa 0x32c10f8a3d00d9)))) (q (q (q (w 0xbe034803e8037 0x22036c06f0005 0x142c4a3406f953e 0x1d1c13a8b3f057e) (w 0x2400c80070e8a 0x3c652f814480fb 0x42e477855d1079 0x2cf408581490e79)) (q (w 0x10ac08485f7167e 0x1d643a880290d5e 0x2ec11b80190466 0x48605b80bd0012) (w 0x2cfc15f8c17059d 0x4ce13a80190012 0x14c03080bf0d21 0x1ab406584f301ae))) (q (q (w 0x1bc05d81210266 0xdc39841218012 0x6a01bc7470ea2 0x2408485f30e82) (w 0x18405f86868037 0x32c27980d700a6 0xdc00d80bb0d42 0x48400c80070012)) (q (w 0x149418f401b80de 0x48613a8b0d034e 0x6c00c82331111 0x1bc01b88368037) (w 0x6c2f385db000e 0x3a00dc0090032 0x12644a9828b114a 0x2e3c016403787c2))))) (q (q (q (q (w 0x260c399402d801e 0x1c3a3807d1462 0x6c0c6806f0032 0x2600d80090e16) (w 0x141c03985330a89 0x5ca00cc1c5045e 0xcfc00b401b839a 0x1d1200bc1090c3e)) (q (w 0x15c34f406f8b3e 0x29bc3a8407d8d5a 0x6a099c4eb09ce 0xe34044401b81aa) (w 0x1f9c48d8b1c8113 0x2dc11b87c90212 0x29c39040d5817a 0x51611881b28283))) (q (q (w 0x55e3a380110e31 0x1fc416d81f91701 0x2dc2fb8b3d05ae 0x1cf408480bd0292) (w 0x4401487591342 0x1f20a4c009046e 0x175c05d858b01e2 0x55c0a487210e46)) (q (w 0x4ca03ec0d50012 0x2403e871b0022 0x2ee098800e80fb 0x3563ac80110e41) (w 0x21401cc03900f9 0xbe445e407d8e7e 0xb9c0cb881702de 0x140c4d089f3027e)))) (q (q (q (w 0x18e404240f180ca 0x1f401c80f10072 0x1f404c803880fb 0x4ec46780ba8073) (w 0x5a03ec399083e 0x1840444017817a 0xb041628016810b 0xb740eb8a690e82)) (q (w 0x1cc200bc2a113f6 0x7a044c7150022 0x5e01c80170e82 0x1dbc0b781450d25) (w 0xf6c20e806a803f 0x561ca80148073 0x67a035c08b1345 0x17dc2788303040e))) (q (q (w 0x792045c61f0c6a 0xc0c0cf40998162 0x68c0d886350bee 0xb7416482c30736) (w 0x2ee05b80bd05ae 0x1ac045c08b0c45 0x5a035c0bb052a 0x1f4404540998132)) (q (w 0x443a8408b813a 0x42419840bb8e36 0x2405d823711b6 0x5c04c80b7017a) (w 0x26602b872e8013 0x25642ac801b1165 0x127416e81d7049a 0x2f456b806b053a)))))))) (q (q (q (q (q (q (w 0xa1200dc2ff09d2 0x224c0ff839f12b6 0x2cfc0cd85ed0ece 0x6c56b82ff0196) (w 0x2200dc0170012 0x2600b801b18ee 0x23ec4ed89e30c85 0x112c1164017880a)) (q (w 0x53a00dc00f03e2 0x109c18f406b8c0e 0x1d1401e86a4816f 0x1cf40088716807b) (w 0x3f607e871a817b 0x4c635780110d3d 0x258a09dc4031151 0x1a920a2c29109ee))) (q (q (w 0x11a0a4c6af03a6 0x6f4528404788aa 0x177c137838f08a2 0x1084143800e829f) (w 0x1cf4516874682b3 0x3a463d80b682d3 0x1c8c2eb8a23156a 0x241598a5c82e7)) (q (w 0x25c25889c4831b 0xaac3e4820b0346 0x23fc11a85651236 0xa4c12e87e70092) (w 0xb1c3a6879705ae 0x65e004815d01aa 0x28c0cdc00905f5 0x181c11f820b171e)))) (q (q (q (w 0x67e004848705d6 0x1c840cf81970e89 0x5640c38744832f 0x7ac00180a3024a) (w 0x58c0b282410d22 0x9640dd8b5f027e 0x1ab414983b104be 0x65c57382cb05ae)) (q (w 0x1c843a6856b058e 0x82209fc00901aa 0x56609f874d0196 0x1b1456b80dd0509) (w 0x87c17f81d1058a 0xeac13e41638196 0x22ac124815f0026 0x72a009c009110a))) (q (q (w 0x18f44558379099a 0x4fc1df816300de 0x1ab209fc1590eb2 0x1c8406a8ab10f2e) (w 0x56609f872f0e9a 0x92423c847500dd 0x61e0ac82c7077e 0x177c0a785af00dd)) (q (w 0xefc09f872f0492 0x21fc0c3875902b2 0xb6a09fc1590196 0xb1c00b867d063a) (w 0x53e004825c802f 0x92441e856508e6 0x4120acc00902ba 0xc8425983850a2a))))) (q (q (q (q (w 0x4f40df83d905f2 0x3a4113815902d2 0x120c17382f5029e 0x92441e824b0aca) (w 0xe9c0ae848b0a06 0x41609f80090022 0x89c0c08067013d 0x5c04641818012)) (q (w 0x1eac0a7869f01d2 0xf8c03785650ac6 0x9244d0883d0e2a 0x41407e815d014e) (w 0x2409f80570ad6 0x1ac07a89a0802f 0x1a92035c0090a06 0xb2c23f815302ee))) (q (q (w 0x15ac0588ae710fe 0x21fa046c48b0012 0x1d1c0bb800902a6 0x4fc078848b011a) (w 0x1a82046c0170022 0x15ac3cb8ae708fe 0x3ac39880f18012 0x4400b808d0266)) (q (w 0x1de40c6408d827e 0xb2c34f80eb8856 0x140c07e801700ae 0x15ac04683e3027e) (w 0x15c046817308ca 0x1c5200bc009027e 0x15c04680170142 0x2440e04017827e)))) (q (q (q (w 0xd7c0c9408d8012 0x298409e810f001e 0x30440786d1041e 0x9ac1c28b27042e) (w 0x5dc1d3868105b6 0x1c3a283dd011a 0xb1c00b87550c9a 0x28406287588143)) (q (w 0x28600b875507ba 0x1d5a046c3dd0119 0x2404681c902b2 0x962062c0170142) (w 0x11cc0048177101a 0x1d0c0e4875715ce 0x31400b80a100d6 0xf7425b406b8012))) (q (q (w 0x42a035c0a100d6 0x240ae85e50492 0x1c7c3e0872d083a 0x28600b875500d6) (w 0x288c01582af0299 0x2428182490bae 0x1d54035846507c6 0xae00b80a10eae)) (q (w 0xac396841d1569 0x5c3aa80a10eae 0x2863a4812c8057 0x3a43858c190e85) (w 0x1aac05087571446 0xf8c004850301d6 0x1d54035871f08ca 0x1522015c02b002e)))))) (q (q (q (q (w 0x2e3c1c785290f8a 0xa4c2af858d0776 0x17945598bbf02aa 0xac396841d0a06) (w 0x5e00480170eaa 0x19343e08a310eb1 0x1ac00580090122 0x814005402b802e)) (q (w 0xac00b800700d6 0x240488a2e8057 0x6a41bf80b68143 0x13645118ab50242) (w 0x5a062c5d50a06 0x23f2075c02b0142 0x3ac5c580070f82 0xac00b806b0016))) (q (q (w 0x284062862e81d7 0x24407040a1800e 0x3ac05040c58012 0x1ac00b800b0056) (w 0xae121852c802f 0x1ae004816510ed 0xb540a38b77023d 0x2862c082c705b6)) (q (w 0xc17a806916f9 0x49400c80a30302 0x9240ae83b1055a 0x28400b40198012) (w 0x90c12d40e18162 0x16045b580e081d7 0xe1458440e1802e 0x1a1c2a580610116)))) (q (q (q (w 0x1a841568019029a 0xb543cb88ff0a2a 0x16642f482c714de 0x5c2c085bb02ba) (w 0x2412487290956 0x2dac050406181c2 0x1604030871b0e2a 0x1cfc0bf4061802e)) (q (w 0x1c9a050c061033e 0x28603080a1033e 0x28438d817f0e29 0x26c16d406180c2) (w 0x160416382d5131a 0x9c00c81308137 0x22400b85990bd2 0x1a4c030819f0022))) (w 0x2241d38011010a 0xa180c2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,9798992004),(2,14647174209518815985668),(3,2040039),(4,53),(5,136903559970902),(6,9408870920112965058600),(7,14631420108),(8,17114521721),(9,9408879935014909427752),(10,15101280465),(11,1876092),(12,633902075390193946130044297256),(13,348491019033854739981178476542722223612080),(15,628943664443651306876809043990),(16,413828221588305785956144592261692193292293),(19,8389402653),(20,17047003262),(21,120410952851508),(22,1121522216465023182),(23,80274080735272),(24,633902377916814773217450754100),(25,13355786308),(26,15436669071),(27,140754200305824),(28,139103322226903),(29,8301741978034784763944),(30,1035896090862026780),(31,657605269384101928),(33,4645221509601186605065140856848424),(34,574460400068223070638363279400),(35,17114603677),(36,507949),(37,7113875485),(38,972895730904744068),(40,1040449721154461736),(42,262469584678947758278638190596),(43,16979533911),(45,136904097587398),(46,8301741978034516303912),(47,9408879931164336685096),(48,9150616508028431286312),(51,79723788034088),(52,79723788017704),(53,127558718603397),(54,5903665249002634395688),(55,1035945570361876582),(56,1148544913673740328),(60,136904298946775),(62,9445773423162395173009),(63,572025878998720534),(65,77077470609135694175674420),(66,118211593642001),(67,1148544363515281623),(68,1008875593884500054),(69,38388006936221091987865604),(70,136904567349288),(71,1148541614803321047),(72,136901613223976),(74,7114047510),(75,8523726907),(76,1008874494372872279),(77,572025879267123240),(78,69827377815599),(79,8449401510561984184360),(80,74961850433817289958277160),(81,12483674284),(82,1031448024693031127),(83,139103322161238),(85,314474552821491685660534865982),(86,3911137632875595808844),(87,1270064574820999191),(88,1040491),(89,8523409190731657134287),(91,16980353230),(92,26642456599),(93,69277353599062),(94,1026889992394014806),(95,981871040161447976),(97,103915527053364),(98,140754200338472),(100,68725986533393),(102,77076658673141387415822388),(103,136904097587406),(104,572013784035090494),(106,1134976383652405334),(108,698108523804073996),(109,981902380337037398),(110,53332421566486),(115,14832746653),(116,139100905914420),(117,101166076813364),(118,4095636594410358448172),(120,76472822803993997423149097),(121,828760199649271860),(123,77078245444445487419154622),(124,1148545463831027751),(125,1026944425064693846),(127,77077212075463598836686900),(128,4422097670079130550668317504446504),(132,7),(136,9150566931598420541462),(137,77077286114673359315730528),(138,90716622331972),(139,38388006936221093196038166),(140,6912925703),(142,47834259382294),(143,314473646126955815360006520848),(151,122060287959187),(152,702630819223224348),(154,8523825199),(155,9150625517982573060216),(156,1148513574035103796),(157,15053106172381042024526),(160,123709420437590),(161,140204712902876),(162,563017030543646797),(164,8301737463987246006300),(165,486444291670253573),(166,12483698728),(167,12617924772),(168,69825901404207),(169,450388552791146519),(171,1035897191648772182),(173,90718635196456),(174,125905154768936),(175,127008962027560),(176,9150598493086072537208),(177,69276145557591),(179,127558718431396),(180,9372008929124921688164),(181,1026915284114505769),(182,1153049061915877565),(186,139103523578070),(188,1148544913941979177),(190,314474552821523214156461228061),(191,572015433638223912),(193,127005338427432),(194,127004801294376),(196,6510116881),(197,126455515504774),(199,32038674262801896899411984),(200,4095636601008770613294),(202,127558852010071),(205,124259512541371),(206,5839044646),(207,127008962699304),(208,17114325164),(209,1807988108998335414281),(210,88255311515560969450618884),(213,101166076108852),(215,213862125658156),(218,1148541614467678398),(219,140754602811564),(220,9408965499551417417769),(225,55531914666061),(227,47833453936662),(229,1148545463832264791),(231,125908578656389),(232,5839044670),(233,140203236532264),(238,274854729018971232707811794950),(241,3911115110478942232580),(243,4095636603756207259692),(257,38387896237737854114316332),(259,6913040391),(262,1040455773099253903),(269,140204444155944),(271,53332153065494),(277,136903559790678),(280,11879456808),(281,16712015912),(285,477415098693165062),(288,12550823988),(291,136904835899432),(292,15638241320),(295,77077507516135194125549774),(297,391841758306336772),(298,1031422182813835316),(301,101167016476724),(302,103366039732276),(313,15638257704),(314,17114833101),(316,4094124070),(317,138554371768461),(319,69823015378970),(320,140752589611168),(327,4026867729),(333,14905446648649733365809),(335,140202162569366),(337,1819512530352750652),(341,307041168527758110209454997532),(342,102815344336948),(345,139100905775156),(347,8560320698773867495464),(350,1148555906038071348),(358,8523538502),(361,6510190600),(362,68727664525357),(364,140202833707198),(368,3317789),(372,101167016550452),(373,127008962355252),(375,140204713033943),(379,125358017388676),(382,1148544913472086056),(391,990910677626429492),(394,66497856856305024539598900),(402,69827377618952),(403,14026309640),(404,69827176439887),(406,1837526928123871308),(410,5838544903),(466,1751949738842415122),(471,124806919127092),(472,118208037281844),(478,140204712501300),(490,963856090553565245),(501,14698610845),(514,6510190621),(516,55531914272813),(538,68726724984883),(544,69276145549399),(547,1044961020786090036),(548,1126023616599310493),(563,140754468184116),(572,8523669591),(580,15436906723),(587,9408956492909435781240),(590,892973),(606,1044961019980455988),(607,1153051262549884977),(615,1044961022799355956),(617,138001058660404),(619,116010826104884),(624,103365100068916),(630,8389402701),(631,68725986926609),(633,17114554525),(636,1148542163887808564),(648,1842040974185308206),(653,1648378493358686254),(672,6510272591),(706,4686036002956609306684),(724,1135030266232430748),(758,5839142982),(759,216055242866692),(763,222652312633348),(764,224851335888900),(766,3350799),(771,127008962699471),(772,3350811),(774,1139536064412590180),(783,1783483730447679532),(785,1819512527466643500),(786,1842030525603495980),(790,234202574994063364),(791,1144040757645729833),(800,1806001730732277836),(802,1783483732595425356),(804,1801492083522560018),(805,1837518131762454546),(811,1116971880478941278),(813,19797352454),(816,8412697201092008231062),(830,1040444),(838,123709958054086),(845,1026874047126208553),(846,6510207044),(856,140202833838225),(861,139102650925213),(868,140754602909886),(877,1117012568181407864),(901,6912925737),(903,1116972980930379896),(923,499956188252192790),(935,262472608284899501992690466820),(943,8388976657),(944,69827377741886),(945,8523210793),(950,16980336856),(951,180241),(955,51682885484566),(969,69825901289513),(971,8523694109),(975,32039854985043497118449708),(977,15101296855),(980,53881573187643),(985,69825498669118),(992,8523620439),(1000,8523849787),(1003,9408884439714182652111),(1009,68726255132717),(1011,1040432),(1014,180229),(1017,8388976681),(1024,9408974512256620175567),(1029,1144002826575265808),(1031,120411020517526),(1032,7181320242),(1034,10847144909993683369990),(1041,4095636594410358423596),(1042,6510313489),(1045,123709958054038),(1050,385046),(1073,8389115933),(1082,140203706269883),(1087,335894),(1088,8523849822),(1089,69827377766487),(1093,8389001245),(1094,8523595835),(1096,136904768676024),(1098,139104932864184),(1099,936844940499099784),(1109,140203236565190),(1110,109408319979558),(1121,138551150108828),(1131,69827377872958),(1138,68725852823612),(1141,1024059),(1142,26642407428),(1148,56631426293839),(1151,507923),(1152,58278277382166),(1159,1035951073959608361),(1163,27179327494),(1164,9408852906269715611783),(1165,8523227183),(1168,8301823051074750234764),(1169,16912310332),(1170,8412706204990915739805),(1173,8389361723),(1174,1116978477884440637),(1175,1117010915222388856),(1180,4575283472122811891761),(1190,8389361709),(1197,56631426277455),(1206,4575283473772683313201),(1208,14765711556),(1210,140203236565158),(1215,234202575329607684),(1222,572024229395554366),(1225,9298167939327409668252),(1229,127008023109777),(1242,56631627382820),(1243,125358822801540),(1244,15302590611),(1253,1026940576305135822),(1259,68727664812061),(1262,8523726870),(1266,16711909591),(1269,56631627399209),(1285,14765744324),(1288,6913040431),(1289,140754603163823),(1291,68726255534157),(1293,130307430326404),(1310,68725987041367),(1324,6912925758),(1328,972895731106570390),(1331,126457864577158),(1334,69827377725469),(1335,8523825262),(1341,136904097587335),(1346,8523235350),(1357,140202833797270),(1364,7563957791726800871560),(1368,15101255837),(1382,1013422626637562001),(1395,16644513833),(1398,16980386007),(1409,16912310364),(1418,69826370846742),(1422,30829305680793252013326340),(1438,222108462866476),(1444,1071984270166999175),(1446,1040453574143393927),(1452,6308945958),(1464,310776963470123014),(1465,972895725535862844),(1467,8389115963),(1496,136349106503689),(1497,1044962122311000230),(1512,1044962114592628775),(1534,1153051262549614759),(1546,56629009915926),(1550,712745),(1569,1819512527667970077),(1570,125358352932996),(1571,4161134609),(1587,68916446482411162749247630),(1589,69825095983126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2732746 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x240c48b710edd 0x33407f803e81c3 0x3843428125017e 0x4c427980db08c6) (w 0x28439180270212 0x9240b38089002e 0xfe004815d00c2 0x92423c81950e4d)) (q (w 0x1912030c0171106 0x18b400283a11022 0x35c3f6805904a6 0x58c01384ed0a82) (w 0x1600480cb01ba 0x16601f801700c2 0x1cc400984410e4d 0xfc1df806100b2))) (q (q (w 0x1662b284ce807f 0x24c083825d00f6 0x22c08f8293003a 0x59c3e887e705ae) (w 0x160416a815d0492 0x2400b82c711fe 0x186058841f024e 0x304030882b0d3d)) (q (w 0x220416a842f022e 0x5c2c082c70162 0x2ac4023872280c3 0x3b43f3407b8262) (w 0x2c403085850532 0x29bc1b882c705aa 0x5c03d88810b02 0x1c8c358868480c3)))) (q (q (q (w 0x1d7c4a683fb0f46 0x88c05c876e8117 0x22c0d7861f0c4e 0xb5c0fd82c70582) (w 0x184153888b1246 0x18601f80170b32 0x139c11e830103b9 0x2a140e382d504d6)) (q (w 0x160423c82c714de 0xcc264408b8196 0xadc0c1889705ce 0x141c29b84870146) (w 0x5a43a3839900fa 0xab409380470d26 0x24124815d0916 0x127421a88148067))) (q (q (w 0x20d408481a30cb6 0xa9c44580b501ae 0x32c3b780330292 0x5c04584650882) (w 0x622019c03f00c2 0x64347897f004a 0x1aac0cf85bb018e 0x2ec201fc0090066)) (q (w 0x67c01f80d70032 0x275c01986ab0b76 0x16042dd85990bd2 0x66019872d002e) (w 0x13cc38780430db5 0xab40a683b1001a 0x59c24b83a70d56 0x24019815d0492))))) (q (q (q (q (w 0x48c0ed80d8807f 0xb5c44582bf167a 0x245c01a82a7080e 0x1d2406080c707b2) (w 0x59c24b819f074e 0xcc01f815d0492 0x138201ac009002e 0x13c387818b1186)) (q (w 0x1664006892f07b2 0x59c24b819f074e 0x3bc019815d0492 0x27a006c009002e) (w 0x240298bb10462 0x10c01a80d68087 0x1d5c019803f001a 0x36019872d0032))) (q (q (w 0x2dca00cc0c11055 0x1aac00b82a707b6 0xcc38f800d1562 0x299c0b684e0806b) (w 0x6d448c868d0e1e 0x58401a87570bbe 0x5741248167033e 0x341ed81cf074e)) (q (w 0x3600480330e3e 0xd63ab892f1535 0xf8c35583eb0221 0x35a01fc0cb077e) (w 0x32c0ce816f0086 0xefc009874305fe 0x3400b88830eae 0x3aa009c0330e5a)))) (q (q (q (w 0x11c3ab40438012 0xb643ab404f859a 0xb5a030c2bf058e 0xbfc027c04f125a) (w 0x59c030800d002e 0xcc009824902ba 0x614263407d8012 0xbe414984e10e1e)) (q (w 0x57c004804f05ae 0x18403e8743090e 0x57400b824902ce 0x240098033001a) (w 0x2ddc1928822801b 0x5c4131815711ae 0x19406b815302ee 0x2202009c0090fe6))) (q (q (w 0x16043b187d10406 0xb5c01481aa8067 0x54c0b7826312ea 0x1fcc019806501ae) (w 0x5c24580130956 0x30740068ae70012 0x54c1354013801a 0xce00482c702ee)) (q (w 0x2ff4387849f0085 0x28c2918bb31692 0x39c25e819b1416 0x181c17584cd026e) (w 0x17a40198743090e 0x5c2cc848b0b76 0x3457380131562 0x8840cc404f8012)))))) (q (q (q (q (q (w 0x1184041868f00c3 0x1d5c006806502ee 0x1f60048013009e 0x5e42c880f707d5) (w 0x1d0c09b88ab0a3e 0x34027875700fa 0x13e00986ab0026 0xa7c17c82bd0371)) (q (w 0x2423080ef0182 0x29b4573875701ae 0x13c00b840700ca 0xa03ec00d0026) (w 0x1ac22c8b4d0056 0x121c1d384cd026e 0x1c7c03e87430012 0xa9c33e402b8026))) (q (q (w 0x13c00b803500d7 0xac39683db039e 0x3460e80130e3e 0x4e0048254801b) (w 0x29453d812f0005 0x134073402b80f2 0x241d383b70762 0x3044078992806b)) (q (w 0xe9c2cc803510fe 0x341ee81cf011a 0xf740e7802b002e 0x14f4022402b801a) (w 0x96c06284a30482 0x91c25e8003075e 0x57400680910086 0x16400940358012)))) (q (q (q (w 0x4e004800d09b2 0x6dc509855d0059 0x176c27980130272 0x1532009c009001a) (w 0x111c11782e7064e 0xb72016c0090a0e 0x36c1cb8505097e 0xb40d081b70d92)) (q (w 0x4c1ea828f0d0a 0x3400b84d90bb6 0xd403280330e46 0x1c245802b0e32) (w 0x21fc01a400d801a 0x1e7a006c00d0196 0x18c03040138ebe 0xae004825a802f))) (q (q (w 0x30a016c0090565 0x2417440338012 0x10e00480e8806b 0xec2022c009075d) (w 0x241de404d8012 0x16600482aa809f 0x25fa030c0090c59 0x2434d40638012)) (q (w 0x1f600480f280f3 0x4e2041c00908cd 0x240d2408b8012 0x27e00484d2811b) (w 0x1382050c00909ad 0x2401840a58012 0x2e6004830e8063 0x242061c00909f1))))) (q (q (q (q (w 0x240ad40918012 0x260048314818b 0x235c14c82a503cd 0x2aa066c5850ec2) (w 0xf9c2e140ab858e 0x4340da40d98b0e 0x176034805c81b7 0x9fc30480af1509)) (q (w 0x1e7c196823d0532 0x2be115871e80d3 0x2fa06ec0890e59 0x204033811b01c6) (w 0x1ea2033c12501a6 0x121447c888d015a 0x68c0bf805905a6 0x76404d873b0f2e))) (q (q (w 0xb5c47f891b0162 0x34163807905b6 0x340c486888103 0x25b449c846e815b) (w 0x5fc25680ad0922 0x162413c8097131a 0x2c43d981d900b2 0x1e43f382d71236)) (q (w 0x49400682e7058e 0x10ac01686bb124a 0x342cc83a701de 0x1ea43208648812f) (w 0x12140e180d1111a 0x5fc3cb86a300b2 0x23fc48d80b10f66 0x1e433e87e70092)))) (q (q (q (w 0x8ea024c00d058e 0x2c40ec8901018e 0xb1c3f382d71236 0x166404b8048815b) (w 0x447640498102 0x68c30f891701ae 0x76447f891b1886 0xb1c16b82970fce)) (q (w 0x17e401086408003 0x192c32486270bfa 0x860068079074a 0x843d4848502fd) (w 0x1642c4888d0652 0x246c3d980c703b2 0x2b404a82d711fe 0x1c6c163809b05b6))) (q (q (w 0x3403c80490e2e 0x12621589248043 0x26d40018b4d0079 0x8c012842f003a) (w 0x164026888d00c6 0x1cbc07880010d42 0xb5c0ec891b074e 0x1ca404a80c705b6)) (q (w 0x60068725058e 0x208c17680231369 0x235c31183710bee 0x31c00087d11102) (w 0xb5c04a891b03b2 0xb1c47f872905b6 0x122000c00d0e4a 0x1b2011c00d005a))))))) (q (q (q (q (q (q (w 0x1c52012c04d00ce 0x6010872d0002 0xb5a010c02f017d 0x285c0a8832d0a22) (w 0x8cc0488890805b 0x2a024c001007b 0x10e401640599102 0x2c38d80590866)) (q (w 0xb1c38b80af090a 0x124000800d0ad6 0x401e87148017 0x16a4067400b8016) (w 0x1e4005402d93ca 0xb1c60a403d801a 0xedc0738a610182 0xf439383a707ba))) (q (q (w 0x1260058001000e 0xe9c1ee876d0cc1 0x1cbc13580c1001a 0x1c9c163817700d6) (w 0x1243508001000e 0x1c52000c00b007a 0x34005800100f2 0x5aa005c7c10003)) (q (w 0x159c4db4035806a 0x1ce4306873a807b 0x5ec11d4049801a 0xbfc0ce82d70232) (w 0x1c3938729058e 0x1cb42f080830d42 0x2c39780010132 0x71c39b807e80b3)))) (q (q (q (w 0x18e06582c713ba 0x34000800b0e4a 0x3ec01c400180b2 0x1cec00687170002) (w 0x1c2c048400b801a 0x12400388950e66 0x439d800b077e 0x218c351400b801a)) (q (w 0x438b82c71562 0x208a01cc00d0016 0x10f410084b1047a 0x29bc16a826b150a) (w 0xb1c065888103a2 0x2e00580390b02 0x1ab201ccaed014d 0x45588039015a))) (q (q (w 0xf5c13088ac8073 0x45c1f680c10ab6 0x5f404e814500d2 0xdc42178465090a) (w 0xb5446b84e70ec2 0xf6c00582c70b02 0x6403f40598002 0x43b0842f00b2)) (q (w 0x6601c82c70016 0xe600c81410001 0x17dc0a782ed0229 0xa4c2ad8623046a) (w 0x23941f680c71256 0x514055811701b2 0x42328485013a 0xb5447f871b0ec2))))) (q (q (q (q (w 0x1660058581058e 0x160416381350199 0x6401c80590e36 0xedc20789ca8033) (w 0x341ed83a70166 0x3c07281028073 0x148c29080330146 0x2aa413d80730a8e)) (q (w 0x8c41cc82730076 0x65201dc00d0256 0x744258806f04e6 0x32c1638b1504d6) (w 0x18c00c4059877e 0x16600c80590016 0x62031c00d02e9 0x235a033c2c714b2))) (q (q (w 0x9cc0e3826b17a2 0xb1c06580670e86 0x641df80630eaa 0x17ba02cc0590002) (w 0x208c33584fb0296 0x155c11e81910a36 0x9ac1b680410402 0x27743bb8a8518d6)) (q (w 0x1e4c16388ff03a2 0x2e00c800b0196 0x16200cc5671249 0x7b40b540418016) (w 0x340838009029e 0xcc00c807c8013 0x159c0044019801a 0xd40154009924a)))) (q (q (q (w 0x2442bb402b801a 0x402085e70466 0x13bc00940018016 0x2fc1d08689023a) (w 0x14c19a806109e6 0x35c47587ed0d46 0x1cf40138a3d106a 0x3405e87350196)) (q (w 0x3405e84410002 0x1cf400880490002 0x2e000800d0e72 0x3bc01180e11015) (w 0x310c15140138002 0x81c0098131122e 0xe9c05d84851422 0x222011c0010022))) (q (q (w 0x8e000802315da 0x2dc007845b0285 0x9d42eb804f036e 0x40118723006b) (w 0x1102011c00101aa 0x2c011804182c6 0xd43aa40238002 0x8e00080230eae)) (q (w 0x9422c845f0201 0x1343498231024a 0x82024c0010022 0xf8c34284f31372) (w 0x4c407080490e46 0x8c2328207004e 0x13e00680010016 0x14e00080ef00f5)))))) (q (q (q (q (q (w 0x222c170829b10c5 0x2ec027808900f6 0x4011800b090a 0x1661628c46809f) (w 0x1d2409d895b0cad 0x1d7c02c8625104a 0x16647587490126 0x16434781250049)) (q (w 0x1d5c011848508c2 0x4027800b0e3e 0xb14204818e804b 0xb5c44588eb00b2) (w 0x2c1538749090a 0x8c02780250d56 0x200400d80308017 0xdec19785df029a))) (q (q (w 0xf6c1d3844d0d1a 0x30c1278087001a 0x12ac24483a707b6 0x2c06e80230b32) (w 0x402787570e3e 0x4020400b801a 0x148c021400b8016 0x311450d80a50a8e)) (q (w 0x205200dc00d0006 0x3c2ab83e503c6 0x6c00e82f3011a 0x2dc4b882e70d3a) (w 0x185c139899b0462 0x4c420282e10c1e 0x424349801300a2 0xe9c01c80dd010a)))) (q (q (q (w 0x2c3a387230052 0x34000873d0ea2 0x21402481308027 0x1d1c01c80dd004e) (w 0x439183a70016 0x4e00080130eb2 0xbda002c0010009 0xeac06f83bb159a)) (q (w 0x1abc20f803b005e 0x1cc402b800b0e8e 0x15200dc001001a 0x23ac3f680b50fc6) (w 0x8e06582a71116 0x8c357805d0035 0x1dbc34980050e62 0x4c02b80cb0eb2))) (q (q (w 0x3400087510e7a 0x38401086848027 0x1c541f189b90212 0x44098805309e6) (w 0x1c5200dc001001a 0xd40e98721004e 0x4400581570036 0x1c9a00dc0010026)) (q (w 0x1bc3528005008e 0x3e41e540058022 0x9cc0e5842f16b2 0x2c00280218196) (w 0x1cca002c01b0026 0x17b418d808d0042 0x183c13485570ab2 0x2d419a8917163a))))) (q (q (q (q (w 0x1406b88350fda 0x4c00d800b0196 0x1f5c0074005801a 0x53c0fa85650a1a) (w 0xcc0a680c500ee 0xbf443a80030116 0x1184279804d169a 0x2c3a1851f04e6)) (q (w 0x1438f83a70eae 0xb140c740038002 0xa9c16b88eb05ba 0x21d405181d50192) (w 0xc355846105fa 0x147c17787550e92 0x1d5c38f807101ba 0x400580050e86))) (q (q (w 0xc002803e8007 0x13b43cf400f88ca 0xb14217805f03aa 0x101c431846b057e) (w 0x23ac51e821f001e 0x1d0c3a480350eaa 0x1406587570016 0x1d0a001c0010006)) (q (w 0x1cb43ab800b03a6 0xe00080050006 0x32c17f801f0339 0x24411988910e46) (w 0xa400180070e8e 0x118401640058002 0x24410d80048017 0x307403c40038006)))) (q (q (q (w 0xc0008731000b 0x34004400f801a 0xf401540098006 0x11aa009c003001a) (w 0x1e41698b030e9e 0xc03280d70152 0x32c044401b801a 0x7405c83fb0036)) (q (w 0x2b9c01a80d70026 0x1942b5801107c6 0xa008c0030002 0x44a002c00d000a) (w 0x1c9c385871507ba 0x44002872d000e 0x243a009c003001e 0x1439680070016))) (q (q (w 0x3c0088013006a 0x106c06d40058006 0x12a005c08f0502 0x3e00080030ea2) (w 0x5463380751241 0xa3c224820d0d26 0x1141dd80190526 0x2431780a1013e)) (q (w 0x1ec558841f024e 0x15ac573800f0d5e 0x260018001001a 0x113c02d82f913d5) (w 0x1c3a3862f0e46 0xc39e80090eae 0x14014800d0002 0x2ec02540078002)))))))) (q (q (w 0x6000800300f6 0x4004cc1d0005 0x2a6c1ed800a8003 0x5c342400b8bbe) (w 0x2bc0bb80370252 0xc00585df0e3e 0x1400380010012 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h10 h12 h16 h27 h28 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h100 h106 h120 h122 h123 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2732746 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1142 21),Z2339,Z3417⟩,⟨(R u79 Z331 79),(R u85 Z1475 85),Z2487,Z3901⟩,⟨(R Z719 u74 74),(R u36 Z1774 36),(R Z2777 u56 56),Z4049⟩,⟨Z968,(R u101 Z2000 101),(R u57 Z3106 57),Z968⟩⟩,⟨⟨(R u10 (R u1 Z40 1) 10),(R u32 Z1199 32),Z2369,Z3522⟩,⟨Z403,(R u32 Z1513 32),(R Z2588 u122 122),Z3952⟩,⟨(R u79 Z775 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u120 Z2838 120),Z4131⟩,⟨Z1020,(R u57 Z2080 57),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1020⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1268 121),(R Z2406 u15 15),Z3661⟩,⟨Z512,(R u32 (R u27 Z1554 27) 32),Z2639,Z4000⟩,⟨Z894,(R u101 (R Z1904 u69 69) 101),(R u120 Z2903 120),Z4149⟩,⟨(R u21 Z1057 21),Z2183,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1057 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u27 Z1355 27),(R u79 Z2427 79),Z3757⟩,⟨(R u79 Z647 79),(R u101 (R u65 Z1698 65) 101),(R Z2697 u100 100),Z4026⟩,⟨Z926,(R u101 Z1941 101),(R u121 Z2941 121),Z926⟩,⟨(R u21 Z1083 21),(R u106 Z2261 106),(R u120 Z3301 120),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1158 85),Z2349,Z3449⟩,⟨(R u79 Z343 79),(R u85 Z1484 85),Z2537,Z3910⟩,⟨(R u79 Z752 79),(R Z1791 u33 33),(R u120 Z2793 120),Z4090⟩,⟨(R Z983 u91 91),(R u36 Z2022 36),(R u57 Z3118 57),(R Z983 u91 91)⟩⟩,⟨⟨(R u65 Z64 65),(R u120 Z1218 120),(R u106 Z2373 106),Z3546⟩,⟨(R u10 (R u1 Z408 1) 10),Z1518,(R Z2593 u122 122),Z3956⟩,⟨(R u79 Z812 79),(R u37 Z1879 37),(R u120 Z2842 120),Z4135⟩,⟨Z1026,(R u121 (R u106 Z2096 106) 121),Z3188,Z1026⟩⟩,⟨⟨(R u65 Z127 65),Z1288,(R u79 Z2412 79),Z3668⟩,⟨(R u12 Z521 12),(R u32 Z1562 32),(R Z2645 u123 123),Z4004⟩,⟨Z901,(R u37 Z1908 37),(R u120 Z2909 120),Z4156⟩,⟨(R u85 Z1065 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3251,(R u85 Z1065 85)⟩⟩,⟨⟨Z179,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3818⟩,⟨(R u79 Z657 79),(R u36 Z1724 36),(R u37 (R u21 Z2719 21) 37),Z4031⟩,⟨Z931,(R u37 Z1960 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z931⟩,⟨(R u85 Z1106 85),(R u37 Z2281 37),(R Z3313 u96 96),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1170 85),Z2358,Z3496⟩,⟨(R Z349 u69 69),Z1496,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3916⟩,⟨(R u79 Z760 79),Z1811,Z2798,Z4100⟩,⟨Z992,Z2046,(R u121 Z3143 121),Z992⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1227 120),Z2383,Z3632⟩,⟨(R u65 Z446 65),Z1536,Z2613,Z3981⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1890 101),Z2852,Z4140⟩,⟨Z1036,(R u106 Z2148 106),(R Z3205 u122 122),Z1036⟩⟩,⟨⟨Z139,Z1316,Z2416,Z3703⟩,⟨(R u79 Z551 79),(R (R Z1601 u91 91) u96 96),Z2677,Z4013⟩,⟨Z906,(R u101 Z1932 101),(R u57 Z2924 57),Z4160⟩,⟨(R u85 Z1073 85),(R Z2217 u123 123),(R Z3262 u123 123),(R u85 Z1073 85)⟩⟩,⟨⟨Z286,(R (R (R Z1443 u76 76) u91 91) u96 96),Z2469,Z3824⟩,⟨(R u10 Z688 10),(R u106 Z1755 106),(R u101 (R u85 Z2745 85) 101),Z4040⟩,⟨(R u27 Z941 27),(R u37 Z1972 37),Z3097,(R u27 Z941 27)⟩,⟨(R u85 Z1111 85),(R u101 Z2304 101),Z3321,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1187 32),Z2365,Z3506⟩,⟨Z391,(R u32 Z1504 32),Z2577,Z3943⟩,⟨(R u79 Z770 79),(R u36 Z1819 36),Z2824,Z4126⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u120 Z2057 120),Z3158,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1242 57),Z2390,Z3642⟩,⟨(R u12 (R u10 Z470 10) 12),Z1546,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3992⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1895 101),(R u120 Z2890 120),Z4145⟩,⟨Z1040,(R (R u106 (R Z2167 u74 74) 106) u122 122),(R Z3210 u122 122),Z1040⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R Z1337 u74 74) u122 122),(R u79 Z2421 79),Z3747⟩,⟨Z618,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R u120 Z2684 120),Z4017⟩,⟨Z922,(R u101 Z1937 101),(R u57 Z2928 57),Z4167⟩,⟨(R u21 Z1078 21),(R Z2222 u123 123),Z3293,(R u21 Z1078 21)⟩⟩,⟨⟨Z293,(R u21 Z1452 21),Z2483,Z3868⟩,⟨Z706,Z1765,Z2771,Z4044⟩,⟨Z946,(R u101 Z1995 101),(R (R Z3101 u122 122) u123 123),Z946⟩,⟨(R u21 Z1130 21),Z2325,Z3327,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1144 21),Z2343,Z3418⟩,⟨(R u79 Z334 79),(R u85 Z1478 85),Z2488,Z3905⟩,⟨(R Z720 u74 74),(R u36 Z1775 36),(R u120 Z2790 120),Z4084⟩,⟨Z969,Z2009,(R u57 Z3111 57),Z969⟩⟩,⟨⟨(R u10 (R u1 Z43 1) 10),(R Z1205 u56 56),Z2370,Z3524⟩,⟨Z404,(R u32 Z1514 32),(R Z2589 u122 122),Z3953⟩,⟨(R u79 Z776 79),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u120 Z2839 120),Z4132⟩,⟨Z1022,(R u57 Z2083 57),(R (R (R Z3181 u58 58) u64 64) u190 190),Z1022⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1271 121),(R Z2408 u15 15),Z3663⟩,⟨(R u27 (R u12 Z515 12) 27),(R u32 Z1557 32),(R Z2641 u123 123),Z4001⟩,⟨Z896,Z1905,(R u120 Z2906 120),Z4151⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2188,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u36 Z160 36),(R u27 Z1358 27),(R u79 Z2428 79),Z3810⟩,⟨(R u79 Z648 79),(R u101 (R u65 Z1703 65) 101),Z2700,Z4027⟩,⟨Z927,Z1957,(R u121 Z2942 121),Z927⟩,⟨(R u21 Z1085 21),(R (R Z2274 u76 76) u100 100),Z3302,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1166 85),(R Z2351 u42 42),Z3488⟩,⟨(R u79 Z344 79),(R u85 Z1487 85),Z2541,Z3911⟩,⟨(R u79 Z753 79),Z1808,(R u120 Z2794 120),Z4093⟩,⟨(R Z988 u91 91),Z2026,(R u121 Z3132 121),(R Z988 u91 91)⟩⟩,⟨⟨(R u65 Z65 65),Z1220,(R u106 Z2374 106),Z3551⟩,⟨(R u10 (R u1 Z414 1) 10),Z1525,Z2594,Z3958⟩,⟨Z818,(R u37 Z1885 37),Z2849,Z4136⟩,⟨Z1030,(R u121 (R u106 Z2100 106) 121),Z3194,Z1030⟩⟩,⟨⟨(R u65 Z128 65),(R u10 Z1305 10),Z2413,Z3670⟩,⟨(R u27 (R u12 Z522 12) 27),(R u27 Z1566 27),(R Z2646 u123 123),Z4007⟩,⟨Z902,(R u37 Z1910 37),(R u120 Z2910 120),Z4157⟩,⟨(R u85 Z1066 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3258 u123 123),(R u85 Z1066 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3820⟩,⟨(R u79 Z660 79),(R u36 Z1725 36),(R u37 (R u21 Z2720 21) 37),Z4032⟩,⟨Z932,(R u37 Z1961 37),Z3052,Z932⟩,⟨(R u85 Z1107 85),(R u37 Z2284 37),Z3317,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1171 85),Z2359,Z3500⟩,⟨Z353,Z1500,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3917⟩,⟨(R u79 Z762 79),(R Z1813 u100 100),Z2804,Z4102⟩,⟨Z1001,(R u120 Z2047 120),(R u121 Z3144 121),Z1001⟩⟩,⟨⟨(R Z87 u74 74),(R Z1229 u96 96),Z2385,Z3635⟩,⟨(R Z455 u74 74),Z1543,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3982⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1891 101),Z2858,Z4141⟩,⟨Z1037,(R u106 Z2154 106),(R Z3206 u122 122),Z1037⟩⟩,⟨⟨Z141,Z1319,(R u79 Z2417 79),Z3706⟩,⟨(R u79 Z556 79),(R u32 Z1608 32),(R u120 Z2678 120),Z4014⟩,⟨Z908,(R u101 Z1933 101),(R u57 Z2925 57),Z4161⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2219 u123 123),(R Z3263 u123 123),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z287,(R (R (R Z1445 u76 76) u91 91) u96 96),Z2478,Z3825⟩,⟨(R u10 Z690 10),(R u106 Z1756 106),(R u101 (R u85 Z2746 85) 101),Z4041⟩,⟨Z943,(R u101 Z1985 101),Z3098,Z943⟩,⟨(R u85 Z1112 85),(R u101 Z2307 101),Z3322,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1190 32),(R u106 Z2366 106),Z3517⟩,⟨Z400,Z1507,Z2579,Z3944⟩,⟨(R u79 Z772 79),(R u36 Z1822 36),(R Z2829 u56 56),Z4127⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z2059 u100 100),Z3167,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1245 57),Z2394,Z3644⟩,⟨(R u12 (R u10 Z471 10) 12),(R Z1547 u96 96),Z2626,Z3997⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1896 101),(R u120 Z2894 120),Z4146⟩,⟨Z1041,(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3211,Z1041⟩⟩,⟨⟨(R u12 Z152 12),(R (R Z1338 u74 74) u122 122),(R u79 Z2424 79),Z3752⟩,⟨(R (R Z640 u5 5) u15 15),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R u120 Z2686 120),Z4021⟩,⟨Z923,(R u101 Z1938 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z923⟩,⟨(R u21 Z1079 21),(R u106 Z2250 106),(R u120 Z3295 120),(R u21 Z1079 21)⟩⟩,⟨⟨(R Z296 u69 69),(R u21 Z1456 21),Z2484,Z3896⟩,⟨Z707,(R u36 Z1770 36),Z2772,Z4045⟩,⟨(R u27 Z954 27),(R u101 Z1996 101),(R (R Z3102 u122 122) u123 123),(R u27 Z954 27)⟩,⟨(R u21 Z1131 21),Z2329,Z3328,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1156 85),Z2344,Z3420⟩,⟨(R u79 Z335 79),(R u85 Z1481 85),(R u57 Z2490 57),Z3908⟩,⟨(R Z722 u74 74),Z1782,(R u120 Z2791 120),Z4086⟩,⟨Z972,Z2011,(R u57 Z3112 57),Z972⟩⟩,⟨⟨(R u10 (R u1 Z44 1) 10),Z1214,Z2371,Z3525⟩,⟨Z405,(R u32 Z1515 32),(R Z2591 u122 122),Z3954⟩,⟨(R u79 Z805 79),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u120 Z2840 120),Z4133⟩,⟨Z1023,(R (R Z2086 u33 33) u42 42),(R (R (R Z3184 u58 58) u64 64) u190 190),Z1023⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1280 121),Z2409,Z3665⟩,⟨(R u12 Z516 12),(R u32 (R u27 Z1558 27) 32),(R Z2642 u123 123),Z4002⟩,⟨Z898,(R u37 Z1906 37),(R u120 Z2907 120),Z4152⟩,⟨(R u85 Z1060 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1060 85)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2435,Z3816⟩,⟨Z654,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37),Z4028⟩,⟨Z929,Z1958,(R u121 Z2943 121),Z929⟩,⟨(R u85 Z1103 85),Z2276,(R u120 Z3304 120),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1167 85),(R Z2354 u42 42),Z3491⟩,⟨Z345,(R u85 Z1490 85),Z2547,Z3913⟩,⟨(R u79 Z756 79),Z1809,(R u120 Z2795 120),Z4094⟩,⟨Z989,(R u36 Z2029 36),(R u121 Z3137 121),Z989⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1221 120),Z2379,Z3602⟩,⟨(R u10 (R u1 Z415 1) 10),Z1532,Z2607,Z3959⟩,⟨Z830,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2850,Z4138⟩,⟨Z1031,(R u121 Z2102 121),Z3200,Z1031⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2414,Z3697⟩,⟨(R u27 Z528 27),(R u79 Z1595 79),(R u120 Z2674 120),Z4008⟩,⟨Z903,(R u37 Z1911 37),(R u120 Z2911 120),Z4158⟩,⟨(R u85 Z1068 85),Z2201,(R Z3259 u123 123),(R u85 Z1068 85)⟩⟩,⟨⟨Z267,Z1435,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3821⟩,⟨(R Z669 u69 69),(R u36 Z1728 36),(R u101 (R u85 Z2736 85) 101),Z4033⟩,⟨Z933,(R u37 Z1969 37),Z3095,Z933⟩,⟨(R u85 Z1108 85),(R u37 Z2287 37),Z3318,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1180,(R u106 Z2361 106),Z3501⟩,⟨(R (R Z375 u16 16) u136 136),(R u32 Z1501 32),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3941⟩,⟨(R u79 Z766 79),(R Z1814 u100 100),Z2806,Z4124⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u120 Z2051 120),(R u121 Z3150 121),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z88,Z1235,Z2387,Z3639⟩,⟨(R u12 (R u10 Z460 10) 12),Z1544,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3983⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1892 101),(R u120 Z2886 120),Z4142⟩,⟨Z1038,(R (R u106 Z2164 106) u122 122),(R Z3207 u122 122),Z1038⟩⟩,⟨⟨(R u12 Z146 12),Z1325,(R u79 Z2418 79),Z3742⟩,⟨(R u12 (R u10 Z567 10) 12),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u120 Z2680 120),Z4015⟩,⟨Z920,(R u101 Z1934 101),(R u57 Z2926 57),Z4165⟩,⟨Z1076,(R Z2220 u123 123),Z3291,Z1076⟩⟩,⟨⟨Z288,Z1447,Z2481,Z3854⟩,⟨(R (R Z695 u16 16) u142 142),(R u106 Z1758 106),Z2753,Z4042⟩,⟨(R u27 Z944 27),(R u101 Z1986 101),(R (R Z3099 u122 122) u123 123),(R u27 Z944 27)⟩,⟨Z1128,(R u101 Z2310 101),Z3323,Z1128⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1193 32),(R u106 Z2367 106),Z3519⟩,⟨Z401,(R u32 Z1511 32),Z2583,Z3948⟩,⟨(R u79 Z773 79),(R u36 Z1825 36),(R Z2830 u56 56),Z4128⟩,⟨Z1017,Z2064,Z3178,Z1017⟩⟩,⟨⟨(R u1 Z102 1),(R u57 (R u27 Z1248 27) 57),Z2399,Z3645⟩,⟨(R u12 (R u10 Z473 10) 12),(R Z1550 u96 96),Z2630,Z3998⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1898 101),(R u120 Z2900 120),Z4147⟩,⟨(R u21 Z1046 21),(R (R u106 (R Z2169 u74 74) 106) u122 122),Z3231,(R u21 Z1046 21)⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1339 u74 74) u122 122),Z2425,Z3753⟩,⟨(R (R Z644 u5 5) u15 15),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2688,Z4024⟩,⟨Z924,(R u101 Z1939 101),(R u121 Z2939 121),Z924⟩,⟨(R u21 Z1080 21),(R u106 Z2252 106),Z3296,(R u21 Z1080 21)⟩⟩,⟨⟨(R Z298 u69 69),(R u21 Z1462 21),Z2485,Z3899⟩,⟨Z713,(R u36 Z1771 36),Z2773,Z4047⟩,⟨(R u27 Z956 27),(R u101 Z1997 101),(R Z3104 u122 122),(R u27 Z956 27)⟩,⟨(R u21 Z1133 21),Z2332,Z3390,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1157 85),Z2345,Z3445⟩,⟨Z336,(R u85 Z1482 85),(R u121 Z2516 121),Z3909⟩,⟨(R Z723 u74 74),Z1785,(R u120 Z2792 120),Z4088⟩,⟨Z981,(R u36 Z2016 36),(R u57 Z3117 57),Z981⟩⟩,⟨⟨(R u65 Z62 65),(R u120 Z1215 120),(R u106 Z2372 106),Z3545⟩,⟨Z406,(R u32 Z1516 32),(R Z2592 u122 122),Z3955⟩,⟨(R u79 Z807 79),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u120 Z2841 120),Z4134⟩,⟨Z1024,(R u121 (R u106 Z2093 106) 121),Z3187,Z1024⟩⟩,⟨⟨(R u65 Z118 65),(R Z1282 u91 91),Z2411,Z3666⟩,⟨(R u27 (R u12 Z520 12) 27),(R u32 (R u27 Z1560 27) 32),(R Z2644 u123 123),Z4003⟩,⟨Z899,(R u37 Z1907 37),(R u120 Z2908 120),Z4153⟩,⟨(R u85 Z1064 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3239,(R u85 Z1064 85)⟩⟩,⟨⟨Z173,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2437,Z3817⟩,⟨(R u79 Z656 79),Z1712,(R u37 (R u21 Z2716 21) 37),Z4029⟩,⟨Z930,(R u37 Z1959 37),(R u121 Z2944 121),Z930⟩,⟨(R u85 Z1104 85),(R u37 Z2278 37),(R u120 Z3307 120),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1168 85),(R u106 Z2356 106),Z3495⟩,⟨(R u79 Z346 79),(R u85 Z1493 85),Z2560,Z3915⟩,⟨(R u79 Z759 79),Z1810,Z2797,Z4098⟩,⟨Z990,(R u120 Z2045 120),(R u121 Z3138 121),Z990⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1224 120),Z2382,Z3613⟩,⟨(R u1 Z417 1),Z1533,Z2610,Z3960⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1889 101),Z2851,Z4139⟩,⟨Z1035,(R u121 Z2106 121),Z3204,Z1035⟩⟩,⟨⟨(R u65 Z130 65),Z1315,(R u79 Z2415 79),Z3701⟩,⟨(R u27 Z532 27),(R u79 Z1599 79),Z2675,Z4012⟩,⟨Z904,(R u37 Z1913 37),(R u57 Z2923 57),Z4159⟩,⟨(R u85 Z1069 85),Z2205,(R Z3260 u123 123),(R u85 Z1069 85)⟩⟩,⟨⟨Z284,(R (R (R Z1441 u76 76) u91 91) u96 96),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3823⟩,⟨Z671,(R (R Z1737 u33 33) u42 42),(R u101 (R u85 Z2742 85) 101),Z4037⟩,⟨Z936,(R u37 Z1970 37),Z3096,Z936⟩,⟨(R u85 Z1109 85),(R u37 Z2290 37),Z3319,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1182,(R u106 Z2362 106),Z3505⟩,⟨(R (R Z379 u16 16) u136 136),(R u32 Z1503 32),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3942⟩,⟨(R u79 Z769 79),(R Z1815 u100 100),Z2823,Z4125⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u120 Z2053 120),Z3155,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z90 1),(R u57 (R u27 Z1239 27) 57),Z2388,Z3641⟩,⟨(R u12 (R u10 Z462 10) 12),Z1545,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3984⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1894 101),(R u120 Z2887 120),Z4143⟩,⟨Z1039,(R (R u106 (R Z2166 u74 74) 106) u122 122),(R Z3209 u122 122),Z1039⟩⟩,⟨⟨(R u12 Z149 12),(R Z1336 u122 122),Z2420,Z3746⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2682,Z4016⟩,⟨Z921,(R u101 Z1936 101),(R u57 Z2927 57),Z4166⟩,⟨(R u21 Z1077 21),(R Z2221 u123 123),(R u120 Z3292 120),(R u21 Z1077 21)⟩⟩,⟨⟨Z290,(R u21 Z1449 21),Z2482,Z3866⟩,⟨Z705,(R Z1761 u100 100),Z2770,Z4043⟩,⟨(R u27 Z945 27),(R u101 Z1987 101),(R (R Z3100 u122 122) u123 123),(R u27 Z945 27)⟩,⟨Z1129,(R u101 Z2316 101),Z3325,Z1129⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u32 Z1196 32),(R u106 Z2368 106),Z3521⟩,⟨Z402,(R u32 Z1512 32),Z2586,Z3951⟩,⟨(R u79 Z774 79),(R u36 Z1831 36),(R u120 Z2837 120),Z4130⟩,⟨Z1018,(R u57 Z2076 57),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1018⟩⟩,⟨⟨(R u1 Z103 1),(R u57 (R u27 Z1251 27) 57),(R Z2404 u15 15),Z3649⟩,⟨(R (R u10 Z484 10) u42 42),Z1553,Z2636,Z3999⟩,⟨Z883,(R u101 Z1901 101),(R u120 Z2902 120),Z4148⟩,⟨(R u21 Z1048 21),Z2170,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1048 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R Z1340 u74 74) u122 122),(R u79 Z2426 79),Z3756⟩,⟨(R u79 Z645 79),(R u101 (R u65 Z1692 65) 101),(R u120 Z2691 120),Z4025⟩,⟨Z925,(R u101 Z1940 101),(R u121 Z2940 121),Z925⟩,⟨(R u21 Z1081 21),Z2255,(R u120 Z3298 120),(R u21 Z1081 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z1470 u157 157),Z2486,Z3900⟩,⟨(R Z718 u74 74),(R u36 Z1773 36),(R Z2776 u56 56),Z4048⟩,⟨Z959,(R u101 Z1998 101),Z3105,Z959⟩,⟨(R u21 Z1140 21),Z2333,Z3415,(R u21 Z1140 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
