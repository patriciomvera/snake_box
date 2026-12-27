import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2694903 : Store4 := (node (node (node (node (node (lf 57349) (lf 101716705222821) (lf 5436448837) (lf 16846119099)) (node (lf 95117487743109) (lf 12819226767) (lf 118761551708308) (lf 3277117)) (node (lf 5838659603) (lf 855785096552530070) (lf 17181688016) (lf 14362574934)) (node (lf 29140078370853) (lf 1614019) (lf 8389500973) (lf 14228676692))) (node (node (lf 2483101701) (lf 876589) (lf 7449747535) (lf 139105000063164)) (node (lf 11745222791) (lf 97318323159184) (lf 122609976533143) (lf 3227987)) (node (lf 1543675913) (lf 12685107379) (lf 486444291670442020) (lf 14227767331)) (node (lf 125906229469349) (lf 125907840311429) (lf 909359) (lf 126458065109076))) (node (node (lf 1105927) (lf 7315267629) (lf 8781650092566125265038) (lf 3260675)) (node (lf 3422740499) (lf 29140480991253) (lf 8255168603) (lf 3342691)) (node (lf 103914386186389) (lf 11658900734477227950124) (lf 56631426072614) (lf 11274838056)) (node (lf 88858040197222780681601030) (lf 127007486173319) (lf 1007715) (lf 15435915366))) (node (node (lf 13356032135) (lf 3288719399) (lf 14698586323) (lf 3260709)) (node (lf 5704425477) (lf 1499191) (lf 6376054863) (lf 14228258900)) (node (lf 104463940632718) (lf 516143) (lf 136355080093864) (lf 126455917625396)) (node (lf 1384489) (lf 876621) (lf 141303956185273) (lf 1384489)))) (node (node (node (lf 1106053) (lf 128105521160357) (lf 7315497029) (lf 68726792364093)) (node (lf 95118293049477) (lf 1450033) (lf 1761367) (lf 3293509)) (node (lf 47832446984211) (lf 101717107974313) (lf 6913040483) (lf 1925276)) (node (lf 55528088969221) (lf 1613893) (lf 139104127590605) (lf 15302418532))) (node (node (lf 4630814725) (lf 1417379) (lf 7449862223) (lf 7449862207)) (node (lf 114908697059469) (lf 3557187603) (lf 999917878962077846) (lf 3293533)) (node (lf 1269787) (lf 16845889723) (lf 128108474179749) (lf 15301640227)) (node (lf 125905692565637) (lf 1026932878448541828) (lf 131407344877774) (lf 138552693194836))) (node (node (lf 2617434119) (lf 11879686309) (lf 14027448465) (lf 3350935)) (node (lf 12013707411) (lf 29140413874196) (lf 14698569883) (lf 3285391)) (node (lf 86321998758028) (lf 103915996946589) (lf 131407277777063) (lf 125355600674856)) (node (lf 88859811120685952352403462) (lf 5436399685) (lf 811059) (lf 16643981419))) (node (node (lf 73735) (lf 3154436111) (lf 14698569875) (lf 3211559)) (node (lf 99516339626131) (lf 30239925518358) (lf 14967038159) (lf 1179755)) (node (lf 122058542596238) (lf 12819292335) (lf 909419) (lf 138550545711156)) (node (lf 26391030841380) (lf 876635) (lf 140754200363192) (lf 26391030841380)))) (node (node (node (lf 1204359) (lf 6789194545579406164104) (lf 14027432077) (lf 68726725247036)) (node (lf 148439304364038) (lf 3288703017) (lf 51682885648406) (lf 3293511)) (node (lf 14429642899) (lf 101717040857256) (lf 1876069) (lf 11275624488)) (node (lf 55528894275589) (lf 5704818693) (lf 1135037413930598572) (lf 1597547))) (node (node (lf 13221568645) (lf 1532079) (lf 14966989007) (lf 7382745150)) (node (lf 936828446616682632) (lf 12282405043) (lf 16711885015) (lf 3244383)) (node (lf 12550643867) (lf 1548349) (lf 1044961022799544484) (lf 1925155)) (node (lf 1368103) (lf 6912860231) (lf 7449976881) (lf 15772336214))) (node (node (lf 9597689991) (lf 12684992677) (lf 5839167571) (lf 3326229)) (node (lf 12013756563) (lf 103916265447573) (lf 68725718556749) (lf 1278096)) (node (lf 10403111055) (lf 851282596235411612) (lf 1044962122311188646) (lf 136350717116456)) (node (lf 127005875314855) (lf 5369282628) (lf 2056403) (lf 138555109113976))) (node (node (lf 2751537157) (lf 4058562945784431820814) (lf 50583239802948) (lf 3162411)) (node (lf 117108525670533) (lf 105015777091751) (lf 14967038159) (lf 1277987)) (node (lf 319523) (lf 516145) (lf 1958123) (lf 117659958689846)) (node (lf 97318121824421) (lf 1794253) (lf 1024123) (lf 97318121824421)))) (node (node (node (lf 1597587) (lf 8560118009301034123400) (lf 1062963875027648652) (lf 141304224653501)) (node (lf 113809185431687) (lf 97318524493969) (lf 122610110881991) (lf 3244363)) (node (lf 14429905047) (lf 4228358203) (lf 59380406698052) (lf 12215148598)) (node (lf 99517413531813) (lf 55531042021381) (lf 909415) (lf 16912449603))) (node (node (lf 11074183301) (lf 1053944579064430754) (lf 16040714439) (lf 3187075)) (node (lf 936845489248239752) (lf 12282388627) (lf 6376104027) (lf 3342687)) (node (lf 14698111123) (lf 4094074925) (lf 56631493189671) (lf 16912449571)) (node (lf 56628540153895) (lf 56630687883271) (lf 7382859824) (lf 15301697636))) (node (node (lf 11208351879) (lf 15906349229) (lf 5839151123) (lf 3277083)) (node (lf 3556941843) (lf 846777897163571348) (lf 12839492372788973043788) (lf 12080775220)) (node (lf 14966546575) (lf 4228341815) (lf 128108608659625) (lf 13087703092)) (node (lf 127005338427527) (lf 5369266184) (lf 1728691) (lf 127005338427527))) (node (node (lf 92368171745412) (lf 16040468655) (lf 119311307530389) (lf 3309867)) (node (lf 954848892909928580) (lf 105015642841239) (lf 17248755921) (lf 12215091254)) (node (lf 1368227) (lf 565315) (lf 8389501029) (lf 15772074038)) (node (lf 97318121824393) (lf 1925327) (lf 1007675) (lf 97318121824393))))) (node (node (node (node (lf 155653) (lf 97318121808009) (lf 6241787981) (lf 1135045110511911098)) (node (lf 95118293082253) (lf 16040583343) (lf 972894631594852500) (lf 3350935)) (node (lf 3691175943) (lf 828762948696850582) (lf 140752388292816) (lf 15302099044)) (node (lf 55528357437477) (lf 1630403) (lf 7315497005) (lf 14362001475))) (node (node (lf 4630585349) (lf 876603) (lf 6375989319) (lf 140754468831420)) (node (lf 13892706439) (lf 1466419) (lf 999917878962176198) (lf 3277139)) (node (lf 188425) (lf 12685107355) (lf 59380406452260) (lf 14228414548)) (node (lf 125905424130181) (lf 125908377182341) (lf 7449927759) (lf 14227955796))) (node (node (lf 1543577607) (lf 4094009381) (lf 1712209) (lf 3293443)) (node (lf 3025491222364862709779) (lf 33538661720085) (lf 4501428942933745877018) (lf 3178861)) (node (lf 103914386186381) (lf 103916399665309) (lf 60480052314150) (lf 13087604776)) (node (lf 88859811120685952419553314) (lf 127008023044231) (lf 1007699) (lf 15772467302))) (node (node (lf 7305658333200028598407) (lf 4228259887) (lf 14295916691) (lf 3309861)) (node (lf 5704687637) (lf 34638307680295) (lf 1576312102422495310) (lf 14362476630)) (node (lf 122056126677134) (lf 4228341815) (lf 136355080077480) (lf 12080472116)) (node (lf 26940786663461) (lf 647235) (lf 141303956054201) (lf 26940786663461)))) (node (node (node (lf 1204357) (lf 101716705222793) (lf 7315628109) (lf 68727664902236)) (node (lf 112711552966797) (lf 3288719401) (lf 52232641470535) (lf 3342661)) (node (lf 47832446984199) (lf 136901614297269) (lf 106993846205060452603936802) (lf 16644276344)) (node (lf 29140078338053) (lf 5704884293) (lf 139104127590573) (lf 15435874371))) (node (node (lf 9463472261) (lf 1532077) (lf 7449731087) (lf 8188182622)) (node (lf 114908697059465) (lf 3959873587) (lf 999917328870719638) (lf 3342685)) (node (lf 155035032051730) (lf 12550824091) (lf 130307497435301) (lf 15302156388)) (node (lf 125906229436549) (lf 1026937276495052932) (lf 131407344877742) (lf 125358687682646))) (node (node (lf 4764917767) (lf 12685025453) (lf 14027432081) (lf 3244303)) (node (lf 14161191059) (lf 32988905898004) (lf 16846119067) (lf 3252619)) (node (lf 103364630364308) (lf 139100905971885) (lf 128108608413863) (lf 126455112319016)) (node (lf 100617059377319) (lf 4765294601) (lf 679987) (lf 16644923512))) (node (node (lf 2751537159) (lf 7449468967) (lf 8043744303020015894674) (lf 3227943)) (node (lf 117108525670547) (lf 34088551759894) (lf 1827031) (lf 1925264)) (node (lf 999903581216882830) (lf 105015844192430) (lf 876643) (lf 12214362166)) (node (lf 22542538801160) (lf 12175328519692063703106) (lf 140754200232120) (lf 22542538801160)))) (node (node (node (lf 1335431) (lf 8560118009301034123428) (lf 15906480325) (lf 141304224768237)) (node (lf 148439304617999) (lf 3288703017) (lf 47834259308566) (lf 3342663)) (node (lf 118209782145171) (lf 136351858475188) (lf 59930162520133) (lf 12080021539)) (node (lf 88253503491431971867082756) (lf 6778560517) (lf 1067481769849749676) (lf 1925315))) (node (node (lf 10000375941) (lf 1925295) (lf 16040730831) (lf 17249050873)) (node (lf 7674638247921714299016) (lf 12550840499) (lf 16711885013) (lf 3277151)) (node (lf 14698127515) (lf 4094124085) (lf 1062975421309026468) (lf 1335403)) (node (lf 30239724216359) (lf 6912925767) (lf 7449747505) (lf 136353804124246))) (node (node (lf 10134560903) (lf 11611185293) (lf 6107603027) (lf 3277079)) (node (lf 14161240211) (lf 101716973625493) (lf 12839492372788973043788) (lf 1179683)) (node (lf 12819062935) (lf 1135011022429913260) (lf 1071984270166769830) (lf 138549740404776)) (node (lf 127004935774343) (lf 43985163288584) (lf 2056371) (lf 127004935774343))) (node (node (lf 335881) (lf 11879702695) (lf 50583239802900) (lf 3195179)) (node (lf 117110136348821) (lf 105015777091735) (lf 14967054545) (lf 1335452)) (node (lf 417827) (lf 499761) (lf 1925347) (lf 125356540198966)) (node (lf 101716168335525) (lf 1925325) (lf 8389615707) (lf 101716168335525)))) (node (node (node (lf 873787397950718084) (lf 8560118009301034107016) (lf 1695823) (lf 140754468946156)) (node (lf 11745239183) (lf 97318390276241) (lf 119311441649815) (lf 3260747)) (node (lf 118209782145159) (lf 4094124083) (lf 59380406698020) (lf 1597475)) (node (lf 95119098552453) (lf 97926681115943859833552900) (lf 7449927759) (lf 16913031292))) (node (node (lf 13221666949) (lf 1417261) (lf 13893165199) (lf 3195139)) (node (lf 1204243) (lf 6863008549520194945170) (lf 6241869907) (lf 3162467)) (node (lf 14698373275) (lf 8389107765) (lf 61029808136231) (lf 16912769148)) (node (lf 56627600613383) (lf 98531217821735768159698950) (lf 60480387940400) (lf 15772450916))) (node (node (lf 13355835527) (lf 15906218125) (lf 6107586579) (lf 3293467)) (node (lf 5704425491) (lf 828761849185206420) (lf 1567320846287667276) (lf 12214992950)) (node (lf 14966841499) (lf 516155) (lf 136904835915945) (lf 116560312827956)) (node (lf 127005875298439) (lf 647245) (lf 137454121795762) (lf 127005875298439))) (node (node (lf 92368641532038) (lf 12819226791) (lf 117112149942421) (lf 3326251)) (node (lf 954862087049461892) (lf 100617327796375) (lf 140752388292816) (lf 1278019)) (node (lf 1466531) (lf 581699) (lf 7315693645) (lf 136351656640566)) (node (lf 128104984289447) (lf 1794243) (lf 8255135803) (lf 128104984289447))))) (node (node (node (node (lf 155655) (lf 128104984289445) (lf 7315529805) (lf 2072701)) (node (lf 112710479126669) (lf 16040452239) (lf 117112082825364) (lf 3178821)) (node (lf 5838659591) (lf 855785096552431766) (lf 17181638864) (lf 15436316774)) (node (lf 29139809902597) (lf 1728707) (lf 68726792429645) (lf 14362894422))) (node (node (lf 2483200005) (lf 10994736881380318609442) (lf 7449731143) (lf 8255299679)) (node (lf 13892968591) (lf 3691421747) (lf 999917878962176150) (lf 3178845)) (node (lf 172041) (lf 16845873339) (lf 130307766132933) (lf 14362001443)) (node (lf 99517413499013) (lf 1026937276964839618) (lf 7449927727) (lf 15772319828))) (node (node (lf 2617319431) (lf 7315234853) (lf 663631) (lf 3318163)) (node (lf 10134659219) (lf 32988906012708) (lf 14967070931) (lf 3309933)) (node (lf 103914386137229) (lf 139100906021045) (lf 128108608643271) (lf 116559507521576)) (node (lf 88859811084653856798556166) (lf 963883583311200390) (lf 1007667) (lf 136354877866086))) (node (node (lf 1122313) (lf 7449485359) (lf 14698602707) (lf 3326245)) (node (lf 46732801122309) (lf 34088551858214) (lf 14967070935) (lf 15302000740)) (node (lf 122058542629014) (lf 4228309039) (lf 1925227) (lf 15772057652)) (node (lf 22542605918217) (lf 745551) (lf 136904835801273) (lf 22542605918217)))) (node (node (node (lf 1335429) (lf 128105521225897) (lf 14027432133) (lf 68727664902204)) (node (lf 918828891648401540) (lf 3288719401) (lf 52232641372183) (lf 3211591)) (node (lf 10256777044238822162438) (lf 136901614297257) (lf 15504023779) (lf 16912711804)) (node (lf 55528894341157) (lf 6778626117) (lf 130307497500845) (lf 15436636262))) (node (node (lf 10000343173) (lf 1925293) (lf 4058707078566841466894) (lf 8188182590)) (node (lf 114908697043081) (lf 3691405331) (lf 14564384981) (lf 3162463)) (node (lf 155037179535378) (lf 16845856923) (lf 1062977070778040516) (lf 15435874339)) (node (lf 6641602578041397330052) (lf 1630279) (lf 131407344681134) (lf 126458199326806))) (node (node (lf 4765048839) (lf 11879686285) (lf 114912791199888) (lf 3326223)) (node (lf 12013723795) (lf 101716973740197) (lf 1126021967331868826) (lf 3187075)) (node (lf 103364630364300) (lf 139100905971869) (lf 1071984270166999238) (lf 11275165736)) (node (lf 127005338443943) (lf 5436399625) (lf 67076786634802) (lf 16912449643))) (node (node (lf 2751537157) (lf 4228243471) (lf 1744981) (lf 3309863)) (node (lf 117110136283283) (lf 105015777091763) (lf 1827023) (lf 16644178040)) (node (lf 1335331) (lf 4228358193) (lf 1007723) (lf 13087719478)) (node (lf 26391030841352) (lf 1695949) (lf 136904768684216) (lf 26391030841352)))) (node (node (node (lf 1597575) (lf 8560081976655523119240) (lf 13758931085) (lf 141304224768189)) (node (lf 9731956871) (lf 401453) (lf 51682885550102) (lf 3162443)) (node (lf 12282159239) (lf 136351858475176) (lf 55531981545509) (lf 12080930868)) (node (lf 88255274378863047984037892) (lf 55531042086981) (lf 1135037413930401964) (lf 16643981379))) (node (node (lf 11074117765) (lf 1532067) (lf 14027448463) (lf 17249042680)) (node (lf 936845489248256140) (lf 12148170899) (lf 136354006221012) (lf 3293535)) (node (lf 102814874558611) (lf 8389107771) (lf 1062977070777794724) (lf 1925283)) (node (lf 56628003282983) (lf 5839052807) (lf 7315529777) (lf 138552827412566))) (node (node (lf 11208302727) (lf 15906218149) (lf 5704933395) (lf 3293463)) (node (lf 7748434236364146507923) (lf 103915996881045) (lf 1567303803656110156) (lf 1335440)) (node (lf 14966546583) (lf 1135011022429847708) (lf 1071983720075411622) (lf 100067638165556)) (node (lf 100617059360903) (lf 4698177544) (lf 1859795) (lf 100617059360903))) (node (node (lf 92918464454791) (lf 12819243183) (lf 46734747664404) (lf 3244331)) (node (lf 117110136283269) (lf 101717107859607) (lf 17248805081) (lf 11275567144)) (node (lf 811043) (lf 4161241136) (lf 2056427) (lf 126456051843126)) (node (lf 128104447402149) (lf 1695939) (lf 8389615675) (lf 128104447402149)))) (node (node (node (lf 1089541) (lf 385069) (lf 5436465223) (lf 1153060609606910140)) (node (lf 13892722831) (lf 97318457409704) (lf 122609976631495) (lf 3293515)) (node (lf 963870385950048390) (lf 4501284810151336230938) (lf 486444291670442020) (lf 1335363)) (node (lf 125905692598437) (lf 125908377247941) (lf 7449927727) (lf 117661971955796))) (node (node (lf 13221798021) (lf 3288703013) (lf 16040845519) (lf 3227907)) (node (lf 1543675923) (lf 1482805) (lf 8255152219) (lf 3228003)) (node (lf 981886983818403986) (lf 8389107757) (lf 60480052543558) (lf 98967321215016)) (node (lf 56628540203047) (lf 127008023109831) (lf 7382630448) (lf 136354743648356))) (node (node (lf 11208417415) (lf 8707709976289488437388) (lf 102157552558725185994768402) (lf 3178789)) (node (lf 46732801122323) (lf 846776247694688404) (lf 1826911) (lf 1179715)) (node (lf 14966513807) (lf 4228309039) (lf 136904835899561) (lf 117659824472116)) (node (lf 6715398561535624495238) (lf 630851) (lf 2039929) (lf 6715398561535624495238))) (node (node (lf 92368641532036) (lf 11745419407) (lf 119311307415701) (lf 3277107)) (node (lf 1237015) (lf 105015642742935) (lf 14899937488) (lf 1597596)) (node (lf 1859747) (lf 680003) (lf 7315693613) (lf 138550679928886)) (node (lf 101716168335497) (lf 1053962173398220994) (lf 16980599003) (lf 101716168335497))))) (node (node (node (node (lf 9518817198302440767492) (lf 101716168319113) (lf 6241755205) (lf 68727732019261)) (node (lf 112711552868493) (lf 8781505959783715618958) (lf 118761551593620) (lf 3227973)) (node (lf 5838921751) (lf 855784546461073558) (lf 1859683) (lf 1278059)) (node (lf 55528894308389) (lf 1859779) (lf 110016824868412175078228012) (lf 15301640259))) (node (node (lf 4630683653) (lf 1433773) (lf 5302181903) (lf 8255168575)) (node (lf 927837190414786694) (lf 3959857203) (lf 972895731106496662) (lf 3277149)) (node (lf 1476558856) (lf 12819325083) (lf 130307766132901) (lf 14362632278)) (node (lf 125906229502117) (lf 954875284410613892) (lf 131407143362735) (lf 136353669906516))) (node (node (lf 4764803079) (lf 7315365933) (lf 663629) (lf 3326211)) (node (lf 10403094675) (lf 32988906012692) (lf 16846151899) (lf 3342701)) (node (lf 846763051944411276) (lf 139100906021021) (lf 131407277777095) (lf 117659019165736)) (node (lf 88859811120682653817520134) (lf 1035941177349128326) (lf 811091) (lf 138553901154406))) (node (node (lf 2751537159) (lf 4228243495) (lf 14430134419) (lf 3162407)) (node (lf 10182981059645083369476) (lf 34088551858198) (lf 1827035) (lf 15436218470)) (node (lf 122058542629006) (lf 12819325111) (lf 893035) (lf 136351522422836)) (node (lf 26940786663433) (lf 745539) (lf 140754200363224) (lf 26940786663433)))) (node (node (node (lf 1597573) (lf 128105521160329) (lf 15906513101) (lf 68727664771132)) (node (lf 918828892453707908) (lf 401455) (lf 51682885648454) (lf 3260743)) (node (lf 12282159251) (lf 136901614280873) (lf 8634112179769926238370) (lf 11274616867)) (node (lf 55528357404677) (lf 6778691653) (lf 139104127393965) (lf 1925187))) (node (node (lf 11074084997) (lf 1433763) (lf 14027448519) (lf 8188051518)) (node (lf 792713258540826760) (lf 92484965266054652776169490) (lf 136903762043093) (lf 3211615)) (node (lf 10537361555) (lf 9224227824150620029082) (lf 1062977070778040484) (lf 15436374118)) (node (lf 8412490009117514285188) (lf 5839118407) (lf 7449976913) (lf 14362173526))) (node (node (lf 2582715319200744800263) (lf 15906250925) (lf 1728595) (lf 3277077)) (node (lf 14161207443) (lf 103916265447589) (lf 68725718605909) (lf 3219847)) (node (lf 103364630315148) (lf 139100905906333) (lf 1071984270166999206) (lf 15771959336)) (node (lf 100616656707719) (lf 5436383241) (lf 2056419) (lf 16913358972))) (node (node (lf 73733) (lf 7449600047) (lf 51132995510293) (lf 3326247)) (node (lf 99516339626117) (lf 101717107957927) (lf 14967070935) (lf 16912613500)) (node (lf 303139) (lf 516157) (lf 1941739) (lf 116560447045686)) (node (lf 26391030824968) (lf 1679555) (lf 2056315) (lf 26391030824968)))) (node (node (node (lf 1335443) (lf 8560118005452542083208) (lf 15906480269) (lf 139105067180221)) (node (lf 96216999387271) (lf 401449) (lf 119311441748167) (lf 3195211)) (node (lf 14429642887) (lf 136351858458792) (lf 59930162274341) (lf 12214255651)) (node (lf 88255274414894044026257412) (lf 46734412128261) (lf 1957999) (lf 16644595832))) (node (node (lf 13221601413) (lf 1925307) (lf 14966972615) (lf 3162371)) (node (lf 936845489248256136) (lf 12550856883) (lf 1794139) (lf 3318163)) (node (lf 120407060603027) (lf 68723570860085) (lf 1892455) (lf 16644333688)) (node (lf 30239321546759) (lf 6912794631) (lf 7382859856) (lf 126459138850916))) (node (node (lf 13355786375) (lf 12684992653) (lf 6107619411) (lf 3244315)) (node (lf 1220629) (lf 846777897163571364) (lf 1567320846287716428) (lf 11275468840)) (node (lf 12819062927) (lf 1564735) (lf 136904835916005) (lf 12080144436)) (node (lf 127005875364007) (lf 5369282568) (lf 1859763) (lf 127005875364007))) (node (node (lf 92918464454789) (lf 11879702671) (lf 50583239688212) (lf 3260715)) (node (lf 810733704834072708) (lf 105015642841255) (lf 17248805073) (lf 12080873524)) (node (lf 1351843) (lf 1597507) (lf 1941613) (lf 12214689846)) (node (lf 101716705222823) (lf 1794255) (lf 1007707) (lf 101716705222823)))) (node (node (node (lf 1409359877) (lf 483373) (lf 6376005711) (lf 140754468946108)) (node (lf 113811198713999) (lf 97318457376912) (lf 118211661586583) (lf 3342667)) (node (lf 188437) (lf 12819341499) (lf 55531914428452) (lf 1597603)) (node (lf 99517145063557) (lf 117111747289221) (lf 909391) (lf 125358553464916))) (node (node (lf 7231862348606289805445) (lf 4094042157) (lf 16040714383) (lf 3252619)) (node (lf 3422724115) (lf 33538661834789) (lf 6376087635) (lf 3309923)) (node (lf 86322065875085) (lf 68723570810925) (lf 60480052543526) (lf 100066832859176)) (node (lf 56628540137479) (lf 118211393151111) (lf 7248412720) (lf 138553766936676))) (node (node (lf 13355901063) (lf 1433647) (lf 14430150867) (lf 3227941)) (node (lf 3556941829) (lf 846777897163456660) (lf 6376087639) (lf 1597584)) (node (lf 14966841487) (lf 516151) (lf 128108541542568) (lf 125356405981236)) (node (lf 8486285992611741450374) (lf 745549) (lf 141303956185305) (lf 8486285992611741450374))) (node (node (lf 86321394720901) (lf 16040452263) (lf 118761551708356) (lf 3309875)) (node (lf 3691175955) (lf 855785096552530086) (lf 17181688024) (lf 14228357204)) (node (lf 1351717) (lf 811075) (lf 8389501005) (lf 14227767363)) (node (lf 128105521160359) (lf 1679437) (lf 16980598971) (lf 128105521160359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb7a3e9c3b3091d 0x69607781a50692 0xb7a3eac2b10601 0x18ba3ebc0ef033e) (w 0x114424847d98be2 0x182c2e184708fb7 0x15e41c785228fbb 0x1f862e1862e8fbf)) (q (w 0x13b40b4805f0881 0xb1a3f1c27504f2 0x1f9e15287e581c6 0x8941b281b305c9) (w 0x18fc32e8675032a 0x1c31b863d0c72 0x1fae2eb854e8fd3 0xb9a3f6c5990c59))) (q (q (w 0x1fc631787ef8b8a 0x1fce27684e707f9 0x12023fac5cb0921 0xb9a3fbc61b0ba2) (w 0x114423947f9854a 0x4bc07481468ff7 0xae415b813c8ffb 0x2006284853c8fff)) (q (w 0x147a401c6cf0d2d 0x13ac25248058b8e 0x20262e1862a900f 0x1eec11c480b891e) (w 0x20360bb81990342 0x18a407c35f0c5d 0x66411c481183a6 0x9b413482e49027)))) (q (q (q (w 0x9b620b862084d3 0x195240ac2a50591 0x1adc34e46458c8a 0x195611283eb0cf2) (w 0xb6240bc1cf0605 0x10ac4054819856a 0x192433d4427884e 0x117c240442b844a)) (q (w 0x206e2e4851e8cf7 0x8e240ec34d0c3d 0x1e5c00d481f8492 0x4bc00d47978e6e) (w 0x208e0e885529043 0x3cc412c34d05b1 0x20a60e58304904f 0x188a415c30f0bd1))) (q (q (w 0x114423a482d8aee 0x20c62ec8302905f 0x11d2419c5fd0999 0x19e411248358b96) (w 0x11a409b84cc8cf3 0x5ec1818718826f 0xac4412483782f2 0x8c42638602904b)) (q (w 0xd7c17248398466 0x20f60c382c49077 0x176a41fc4130b29 0x1b2c31e48418c02) (w 0x211600386751087 0x14b429882550b29 0x93c12a821a908f 0xd2c11c48498b2a))))) (q (q (q (q (w 0x210c34c484b868a 0xb6a421c3eb000e 0xa9416248139026 0x213e2e0851a909b) (w 0x1332428c2b105b5 0x162429748538266 0x215e15282e490ab 0x21661a3834f0471)) (q (w 0x216e2c7803b0831 0x5a40b1832706d5 0x191e324864690bb 0x20fa324c2b501a9) (w 0x14bc10d8531049e 0x146241fc30f0342 0x2186238885f8b8e 0xb641b382510471))) (q (q (w 0x218e15887d505b6 0x1804432c2b70bb5 0x3a440c486788ca 0x21a615b82389033) (w 0x182a435c0ef1049 0xd7c42b486d8be2 0x21c62fe85da90df 0x1dca439c33b0fcd)) (q (w 0x41c17548758af2 0x21e625785e690ef 0x7b243dc4370789 0x1604306487d852e) (w 0x1832440c33b10ff 0x13bc25248838b62 0x221e03983d6910b 0x182a444c38f08e1)))) (q (q (q (w 0x2236297888b8aee 0x18f631f863d000d 0x59231fc33b0c1d 0x1194420488f8262) (w 0x224603983d49083 0x1dca449c38f0ebd 0x10243054895871e 0x226603986f4912f)) (q (w 0x5e40eb88690601 0x227607187549137 0xb5a44fc0d708ed 0x73411c48a18562) (w 0x229607188149147 0xf52422c8450449 0x69c45048a78246 0x22ae18588509153))) (q (q (w 0x38c456c5c5058d 0x1cf431fc63f0676 0x19d633a8224915f 0xfaa458c5c10a31) (w 0xd0c11c46998d32 0xc9440948b38692 0x183a409c5750ba6 0xe3c1e848b58b86)) (q (w 0x22e62e982dc916f 0xb6245dc8350591 0xbc03c48bd8072 0x230612882d8917f) (w 0xb5a461c0e30591 0x1bda462c2a30662 0x34415d48c781c6 0x20ec2e2880e81a3)))))) (q (q (q (q (q (w 0x232e03f814e9193 0xcba466c30b1141 0x1cc36b48cf8262 0x234e18587d491a3) (w 0x11d246ac58b0a5d 0x171431748d78712 0x1a46dc83b11b3 0x7aa31bc6390c6e)) (q (w 0x41c249463980e6 0x237e07e849491bb 0x23860b781731185 0xf12471c13307f9) (w 0xa9417448e58706 0x23a606b848091cf 0x23ae24985cb05d1 0xd52476c3a30a61))) (q (q (w 0x1832477c259064a 0x61c0f548f18676 0x23d6097814a91e7 0x183a47bc0830169) (w 0x208247cc2c70b8a 0x11f40a7814b00fe 0x23ee15183009043 0x23ca47ec3a3090d)) (q (w 0xae42ed48f380e6 0x4bc06a48ff88c6 0x118c15c890181d6 0x2416099814a9207) (w 0x182a483c0c702c5 0x117c25249098af2 0xcb419585da9217 0xe0c250887a865b)))) (q (q (q (w 0xfac40186ae8943 0xc8e19183529007 0xd5243dc27d014d 0x17c4407490d84a2) (w 0x244622888dc921f 0xf1421b842f0a01 0x17a21e2c0610706 0xdc05849138616)) (q (w 0x10ec47149158062 0xe0c3f9816902ca 0x245e27584fc91c7 0xa5c48cc07303d9) (w 0x24762e184749237 0x14c448fc4130a5d 0x248e1c484869243 0x13f2492c1b11231))) (q (q (w 0x1cc0934927885e 0xb242e4851a9253 0x124c2e3853c9257 0x24be25985ea925b) (w 0x18aa498c09b016d 0x14342a849338b32 0x128a49bc557126b 0x22f4466493989d2)) (q (w 0x139425148bd8562 0x119c253493b88ca 0x201423a493d8226 0xe24299493f871e) (w 0x250e284853e9283 0x8ac15981af05ad 0x17c0308302928b 0x25260bf82de928f))))) (q (q (q (q (w 0x53a4a5c4390b59 0x14342a7494d84a6 0x254625885ec929f 0x14fa4a9c5991285) (w 0x170429e49558b32 0x18762bb861c92af 0x1fca4acc5f10c55 0x11d23f9c7590eca)) (q (w 0x140a4adc4511126 0x13a4281495d89d6 0x258627284fe92bf 0x15524b1c5790c19) (w 0x15e42914965875a 0x129c2a5830292cf 0x25ae2ab85ec92d3 0xb6c16c831f1219))) (q (q (w 0x174c30e8522921b 0x187616f82d902fe 0x124a4b6c1d705fd 0x17c4307496f889e) (w 0x25ce1d9849492e3 0xb7a485c4ad1215 0x25224bac02d005e 0x4c40a5494981ae)) (q (w 0xbf402e81dc92ef 0x16643d0497984f6 0x25f61d9849292f7 0x154240fc275103d) (w 0x175c16b497f80ae 0x260e1c483d89303 0x1a4c2c5d705b5 0x93c29946478c8e)))) (q (q (q (w 0x262602a8302930f 0x150a4c5c1db0605 0x26c0b4498d8766 0x26461188354931f) (w 0x140a4c9c1ab05b5 0x9fc17f49958886 0x1f5413d8302932f 0x17fc11c89998562)) (q (w 0x230646082da9337 0x5a24cec5990b71 0x267e1b4830504fa 0x18824d0c035029d) (w 0x92414e49a38bde 0x218e4cc8862934b 0x2ba4d3c5991319 0x3e24d4c05500b2))) (q (q (w 0xbfa4d5c0110012 0x137427f49ad80ba 0x26c6286854c935f 0x18b24d9c5250c35) (w 0x173c29949b58be2 0x1efa4dcc61b136f 0x94c0d749bb871e 0x16443d49bd806a)) (q (w 0x25e60bc897890f7 0xaea4dec1771379 0x15d430142bb82f6 0x16a62b885a88c07) (w 0xf1a2d5c5710b55 0xe1c28743c78706 0xe961c083a48a1f 0xe9a235c38508d5))))))) (q (q (q (q (q (q (w 0xe041d443a78702 0xeae1c083aa8753 0x77a0eec17903b9 0x15c42d641df82f2) (w 0x164e2b785928b5b 0x16422cac56f0b29 0x5dc0d745918ade 0x6b60bb81ac835f)) (q (w 0x23ba068c32b01a1 0x5dc40f432b8c2e 0x23be2b8894a903f 0x71a2c3c5670b0d) (w 0x5c40e041c782e2 0x7260b881c88383 0x7120e1c1710385 0x5cc15741c582e2))) (q (q (w 0x11761be845c855f 0xeea1cdc3790735 0x5bc0c943bb86f6 0x142e2b5850a8327) (w 0x65a0cac16f0329 0xc2c45e419782de 0x24be319892e917b 0x2512424c56f1091)) (q (w 0x13842134945846a 0x1f8e13b87e2884f 0x1fa2410c3811041 0x190c00347e982de) (w 0x18ee31d80068c87 0x892003c641000d 0x19cc11246418ce2 0x89633b82248ce3)))) (q (q (q (w 0xaba339c67d055d 0x1a541f542af8cfe 0x19f634b83ea8cef 0xfaa33fc69b07d5) (w 0x1a7c1f546958d3a 0x1a5e350845c87d7 0x142a22ec6a308b9 0x1b04285469b8d7a)) (q (w 0x1a7e35f850a8d3b 0x199a285c6bb0a15 0x1b3435646678d9a 0x190636686408d43) (w 0x142a33bc6cd0ced 0x1b3c31d450b8d9a 0x19c636786708c77 0x197a33ec6cf0cf9))) (q (q (w 0x1b2c335465f8d96 0x1a1e36586868cd7 0x1a6a34bc6cb0d2d 0x1b24330469b8d96) (w 0x1a3e364868e8cc3 0x892003c6c9000d 0x1b2433f42258d92 0x196e35b865a8cff)) (q (w 0x1a42344c6b70d11 0x1adc35446918d6e 0x1aa635b86b48d47 0x1a52321c6b70c85) (w 0x1a0c32646958d6e 0x199634186648c9b 0x1942337c6830cdd 0x1e4c00d46518d06))))) (q (q (q (q (w 0xfd61fa801a8d07 0x6a1c2c3850035 0x1c6c00d43818702 0x1ad63c8801a8d5b) (w 0x6a1bbc3770035 0xe1c00d43838706 0xfbe1f7801a870f 0x6a1fdc3fb0035)) (q (w 0x1e2400d46b78e86 0x1af63c0801a8d77 0x6a35fc79b0035 0x1db400d46c18f0a) (w 0x1b2e3c6801a8d93 0x6a366c7590035 0x1bf400d46cf8dbe 0x6600c83fc8037))) (q (q (w 0xff236fc71f07f9 0x541fe400f801e 0xff639a86de802b 0x143a341c7350d05) (w 0x5ec068450f82fa 0x1ab60b686ac81a3 0xdda35ac7330d69 0x5f41c343778e3a)) (q (w 0x1a760ba869c870f 0x142a34fc1750d3d 0x5d434d450b82ea 0x1ade38886b68d37) (w 0x1af235dc72b0d75 0x1cec35f46bd8e46 0x1b0639386c08d7f 0x1b2a364c7190d91)))) (q (q (q (w 0x1c5436646cb8e5e 0x1b3e36a86ce8d9b 0xc1200dc6f30035 0x157441f46df9136) (w 0x1c6e0c3892a8dfb 0xb1238fc5770a65 0x21123a1c1871036 0x6143acc2a9054e)) (q (w 0x1e5a3b6c2cb058e 0x1f2c00780150032 0x1e160e885508f03 0x1e262c982590c3d) (w 0x120424384130ba2 0xa94163478d8fee 0x1e4e1d987608f23 0x125422c83b50c79))) (q (q (w 0x16643b0479b8922 0x20fe0cf82da8f97 0xcec37b489b8562 0x20c40e783849257) (w 0x1e263c4861a9297 0x12124dfc1d10a9d 0x171441e49c18712 0x165c316483d92c6)) (q (w 0x173c2f785551387 0x271e12d80b8938b 0xb9a4e4c5f9101d 0x110c05c49cb8546) (w 0x9d414080ae939b 0x274601c82d6939f 0x53a4a2c9450566 0x275616f89d3937a)))))) (q (q (q (q (q (w 0x210e22a84531085 0x211241ac835058d 0x6ba422c1b50376 0xb5c16c803904aa) (w 0x275e311861f0ba6 0xb624ecc1b103d1 0x18f24a2c2b3128a 0x16b42aa49db81fe)) (q (w 0x277e2bd83ea93bb 0x18824f0c0e90d79 0x174425349e38ba6 0x1c329810c93cb) (w 0x159c2b485b88ca7 0x13bc232885293cf 0x44406a49e98bfa 0x3a409782b508ce))) (q (q (w 0x27b64e582dc93d7 0x161a4f7c0d7023e 0x11ca362c6950d8a 0xab417349f188a6) (w 0xb9a4fac0ff13e7 0x165c2de49f78b96 0x27ee0bf82dc93f3 0x1a024fec5ff0c3d)) (q (w 0x5a21a0c341044a 0x1c3274681812a 0x27fe12481ae8c9f 0x2806209803d0751) (w 0x1202501c1190949 0x3d42404a0581e6 0x28262cc853c940f 0x1fc05c4a0b8a12)))) (q (q (q (w 0x283e2e282e4941b 0x2846039838f07b1 0x1a02509c5770b6d 0x20c0574a15822e) (w 0x146c3944a17812a 0x276a50cc16f02ea 0x39c09349db8206 0x28762bc85189437)) (q (w 0x159c2b6860d0f99 0x28862f88962943f 0xea2511c7a90f3e 0x1214512c415006e) (w 0x182a513c0f3029e 0x17d43074a298ada 0x44408b87969457 0x98c132862c945b))) (q (q (w 0xdf41bc8470945f 0xb7415883149463 0x4642534a3385be 0x9845078a2e946b) (w 0x9c291426384c6 0xdec1bc8890941f 0x28e62b5851a946f 0x28a251dc5c90a81)) (q (w 0x5bc0f54a298ace 0xe544304a3d82e2 0xcd45154a3f8b0a 0x28f60398a3c9457) (w 0x161420088b10c15 0x39e32780e69483 0x146a327c04b0a81 0xe544214a438a12))))) (q (q (q (q (w 0x2916518847308ee 0x291e21184290a79 0xb9a327c0490c9d 0x142428c4a498b92) (w 0x283e0c48a0e9497 0x2936203840b0a45 0x18f435380db09b1 0x187a26cc6990cfe)) (q (w 0x18aa527c2dd0ba6 0x18ba528c56d0ad2 0x1462529c35b0bf2 0x117c2424a558816) (w 0x28e62b38a3894af 0xe0252cc8b10c19 0x75c1834a5b807a 0x297e06b82dc94bb))) (q (q (w 0x3c00c80150d75 0x62403681ee94c3 0x29960f282e894c7 0x28ca533c1db060d) (w 0xd5c3174a6993a6 0x296e0bb8a5a94d7 0x12a2536c119060d 0x10144304a6f89ba)) (q (w 0xeb45374a718802 0x159c2b5851894df 0x29d62fc862c94e7 0xa2e14582910cf1) (w 0x29de079834d1465 0x6400780150d81 0x45c2544a798f62 0x29f6229847094f7)))) (q (q (q (w 0x18aa53fc5ff0c41 0x1fc05a4a818b2e 0x2a1619289449507 0x6ba543c0ed0901) (w 0x2a2618588a1117a 0x11c2545c38907a9 0x3c1d44805900a 0x117c2578480951b)) (q (w 0x5ec0bb82d6951f 0x2a4e2e982da9523 0x154254ac68d0775 0x6a54bc4ab0baa) (w 0x51a54cc0f301ea 0xe0a54dc2dd137a 0x3b454c4a9d81da 0x5ec43883fc9533))) (q (q (w 0x1fc254fc3870706 0x9fc0ee4aa186be 0x143a551c5510a9a 0x274416c450f8ae6) (w 0x2a96233838493a3 0x2d2553c085029d 0xda44b64aa98136 0x3cc45982d89557)) (q (w 0x2abe04a80ae955b 0x2ac64de85d905b9 0x64a559c4330b59 0x3cc16e4ab58cca) (w 0xe342c28518956f 0x28c6518877e9573 0xea255dc65f0325 0xde41e84abd8826)))))))) (q (q (q (q (q (q (q (w 0x1a41dd4abf86f6 0xb92560c3d907a2 0xba2561c35d037a 0x190c4ed81bf837e) (w 0x14f2562c6790cea 0x1462563c421083a 0x2d2564c37906fe 0xbfa015c0b70056)) (q (w 0x9140c94acb8396 0x151c21c83c6959b 0x128602f84a0959f 0xc12568c0cf08d5) (w 0xa040534ad381fa 0xfdc273816502c6 0xa062cc8958814f 0x16e256ac6330bd5))) (q (q (w 0xe3c1ea4ad78af2 0x2b6e2bb853495b3 0x14624bfc05512fd 0xec429e4add8aee) (w 0x16643184adf8b36 0xf429481ae95c3 0x2b8e02986b68a53 0x2b9616d88c1035d)) (q (w 0x1212573c58b0c41 0x14342964ae988c2 0xa0c4cb4aeb8aae 0x43c08a86b6932f) (w 0x2bbe22f84a695db 0x24da578c0e90d6d 0x26b44694af383b6 0x1740ef49ad8562)))) (q (q (q (w 0x2bde2ab85e895eb 0x191a57cc59f0c55 0xfac3cd8101020a 0x109c2164afb8d32) (w 0x1a62213c59f075e 0xe3c28f442d8cbe 0x2ba57fc50915fb 0x12b433d4b01806a)) (q (w 0x2c1613981de9607 0x264a454c3491151 0x46c5774b0781de 0x2c2e08a83029613) (w 0x2bc242fc85f08e9 0x5540a44af181de 0x12e425f8472961b 0xdf41bd88dc961f))) (q (q (w 0x165c1ab89b49623 0x2c5607184749627 0x176a58bc37906fa 0xcec41e4b198a1a) (w 0x11fc01d8480907b 0xb6415a8a5a9637 0xf5258ec48505be 0x1dfa58fc37906f6)) (q (w 0x220c3164b2188ea 0x2c8e14281689107 0x12b4592cb110f05 0x2ca60d082dc964f) (w 0x2b2255fc443157d 0x2940b44ac98af2 0x249e27489269657 0xdf4596c37b0925))))) (q (q (q (q (w 0x2cc60f8854e965f 0x6b2599c43502d1 0x4bc37d4b3584aa 0x2ce62958484966f) (w 0xdda595c4ed1655 0x120a59dc0c701e2 0x117c59ec3a3095a 0xdec09283d4967f)) (q (w 0x1dfc5a0c47506f2 0xdf40978377167e 0x1bec588878306f2 0x31c07783769687) (w 0xdda5a1c6fb1686 0x117c59d812f167a 0x2d0c3ab8b170efe 0x2cee58887830df6))) (q (q (w 0x1e6459d8ac90f0d 0x2c9c58d4ac98ed6 0x2cec22f8b249677 0xd7c4f74b2586ee) (w 0x28dc1a68741033e 0x2c5c3ab86fb08ea 0x1dac3bf837906fa 0xddc564876b164a)) (q (w 0x18cc40e4ac9966e 0x140e2248502964b 0x201a59bc4af0949 0x110c27e48078962) (w 0x2cf61af862c9677 0x12925a1c5570bcd 0x28225a2c4a300be 0x2d12504c37f06f6)))) (q (q (q (w 0x243a5a3c45f095e 0x10f42d64b4989ba 0x2d2e2a8854d03b2 0x12a25a6c1170955) (w 0x154402e84b11696 0xe9c2984b4f8786 0x2d4e1af82e696a3 0x137427d4b55854a)) (q (w 0x2d5e08382e889f7 0x1fdc24385250bcd 0x2d6615185da8fef 0x2d6e16c820905b9) (w 0x1fc23f1c7e3016d 0x1a94350811f09c6 0x11b4518847509ae 0xf741bc837d07c6))) (q (q (w 0x2d121eec35f07ce 0x18141ee877f08be 0xa6411c43dd8f06 0x25405880b70106) (w 0x2afc1ea80650dba 0x1c741bd8a370e82 0x4c41f1c3790f1e 0x1b72350cac90df6)) (q (w 0x27ac1f1837700fe 0x1e0c0a581490686 0xf8e3b586a11622 0xf8c06b80f31641) (w 0x2c5c3ab837906fa 0x1bec3b58b270efe 0x1fc6231848087c7 0x14c2518c25b0b29)))))) (q (q (q (q (q (w 0x13b427e4ac98a1a 0x2d762728832964f 0x1a8437d834d0295 0x2d7e5a484fc8d43) (w 0x1a8455fc799157e 0x1bea350c3e30ed6 0x1a8406b8b2101e6 0x1d5a350c37906fa)) (q (w 0x1a86350877f162e 0xdda590c35f06e9 0x120458d83dd01d6 0x23743c1845f09d6) (w 0xf8c350837d06f6 0x1dac1f18abf0ed6 0x174430d43dd8df6 0x103420783e388fe))) (q (q (w 0x1dae042814c8d43 0x2d5243fc33d10fd 0x28dc3a04abf820e 0x2d8e12c859496c3) (w 0x16f25b2c55b0bd9 0xcec3084b67852e 0x2dae19d82c496d3 0x85a5b6c3c70945)) (q (w 0x11944424b6f83a6 0x2dc60d881ec910b 0x17542988b350a59 0x2dce0e88216966b) (w 0x2dd631085770b7d 0x13745bbc4430a01 0x2dee03083c696f3 0xdd25bec1d10605)))) (q (q (q (w 0x7225bfc3570512 0x13742804b818cd6 0xde41bd88a69707 0x1e0c1bd837d0926) (w 0x2e1618482d8914f 0x2142453c4ad114d 0xb725c3c3090342 0xde45a04b89869a)) (q (w 0x229e453877f06fa 0x1af25a0c7f505d1 0x1e9400a800f0032 0x12941e18aa49717) (w 0x2544084aa58952 0x2140a448118786 0x2e3e13c85ac971b 0x2e461b183650ca9))) (q (q (w 0x6b25c9c4b30bcd 0x9ac0e04b95807a 0x1e125cbc53d0a82 0x3cc16d4b998a1a) (w 0x29fa5cdc2b10616 0x192253fc23910b2 0x161a5cec46301da 0x241a5cfc1870676)) (q (w 0x11945ae4907818a 0x212c573823896bb 0x4f25d0c36906ce 0x1fd41734ba3864e) (w 0xc7c11c47f5820e 0x2e9630f861b04b2 0x2e9e01c802d0421 0x183a3acc759058d))))) (q (q (q (q (w 0xa6c10a4ba9867e 0x14ca5d5c0770336 0x15645cc4bad8b1a 0x2ebe1d985409733) (w 0x2dae0b7817316d5 0x1ab25d8c45112f9 0x3a43784bb3822a 0x2ede1258ba6976b)) (q (w 0x1bc25dcca3d0e1d 0x2eee398816d1166 0x2ebe0ba8171175d 0x1c3c2ac89550e59) (w 0x2ef60ba8171147a 0x205a41fc0f5107d 0x15e450c48178236 0x2bf250ccbbd0e52))) (q (q (w 0xc0a5dfc17502de 0x209c3784bc18232 0x1ce41588bbf0e42 0x2ef439483091432) (w 0x2742394ca3d0e1e 0x86c1b382390496 0x2ed4356819f005a 0xc0c4cc87d5039e)) (q (w 0x1ca4158873102da 0xb410b421b8612 0x1ca417e8bb3033e 0x1bc2394c0c50612) (w 0xbfc02e86ad01de 0xac410d80c50e52 0xda4182421b8612 0x43c5d947298396)))) (q (q (q (w 0x2eec0e58369060a 0xac416c82db033e 0x253a10dc21b0612 0x2024248482783ae) (w 0x86e10d8bb89013 0x23524a7c5d905b5 0x78418a4a19834e 0x5cc0b8883a9767)) (q (w 0x2ee61988620976b 0x1d44084bbb8aee 0x2efe20483d09023 0xc45e1c413074d) (w 0x5cc0b88b56978b 0x5d40b8895496af 0x86c5da871682e3 0x255621c88e48437))) (q (q (w 0x2dac3894bb58a9e 0x2ed43c24b6b8436 0x2f26207852c978f 0x17b20b8c1710e59) (w 0x23843894bcb861a 0xcc44164bcd8436 0x105c12d8592979f 0x5bc0b982c897a3)) (q (w 0x2e4a5e9c21b0e26 0x17442424bd58c66 0x24c614c893097af 0x17325ecc4310a09) (w 0x238c4d84bdb8bee 0x2ebc5de81150e5a 0xdc20a83a90d5a 0x18ac24283570b2e))))))) (q (q (q (q (q (q (w 0x1cc42e1844f0fc2 0x2d5c38b8bcd0e42 0x1c3c5cc81708e5b 0x105c12d8593147a) (w 0x123c2f783ad0c42 0x1c5c0ba872d0b9a 0x52c097814f16ae 0xcc406b8b6b0e72)) (q (w 0x1bc40b9816f058a 0x5c610d871317a6 0x45404b836902d1 0x1fc04186ad0472) (w 0x4c40b884dd0da6 0xcc40a7814b025e 0x1bc45ab82c50e2e 0x5b40b98bd301ae))) (q (q (w 0x86c389816f0e62 0x102c20185be812f 0x5c615b88ce82db 0xe9a0bac8e90591) (w 0x180c2ed46ad807a 0x1b4e19680d10266 0x1c4c47084ad0e41 0x1bc604b87250436)) (q (w 0x1bc40b7817302e9 0x1c8422f821b0e26 0x25e04b8725179a 0x1a6a0b7c37f0d3d) (w 0xdfc34e417386fe 0x86e1bf850a82eb 0x26b21bfc4171461 0x117c59b450b8616)))) (q (q (q (w 0x1a76184889a8d37 0x28fa34fc1171021 0x159c36246f189a2 0x1c3e1218b9e8d8b) (w 0x1f2213c4e1084d 0xa8203dc07b0012 0x2a1a03ec29f044e 0x100c538429f88c6)) (q (w 0x1c4e2018a408543 0x2ce2213c445084d 0x187c3118a4f0ba2 0x121238bc0f3069a) (w 0x293c31185d11402 0x1c86079834d103a 0x188c392cbd1029d 0x1cc60c882c88e5b))) (q (q (w 0x207239cc30d0bd1 0x104c31148118bfa 0x238618585ea9137 0x124a474c1071251) (w 0x26b61d984590202 0x84a500c4b509fd 0xecc29e4a318aba 0x2702520c509147b)) (q (w 0x41c09349c1889e 0x29863dd8a6094e3 0xe34543c57b0a31 0x3d454e4b378b8e) (w 0x42415682e8953b 0x134444b847096af 0x2e7e20f83d696d7 0x12125d7c23d032d))))) (q (q (q (q (w 0x213c4b14bbd8752 0x2f6427f484f8af2 0x11dc1c88842979b 0x25c304857f08e6) (w 0x98413585bc97a7 0x2be62e18af897b3 0x11725eec4ad08fd 0xac45c2445d897e)) (q (w 0x14c02b84a8970b 0x13ac0888aa497bf 0x19525f0c0170016 0x147c28d84090afa) (w 0x137c3154be3812e 0x1fbc3164be58bee 0x2fa61cb847497cf 0x25c26f84e10ca9))) (q (q (w 0x1f9615387e497d7 0x2fb62258449001d 0x2fbe3c4858b0c35 0x1db25f8c5d50909) (w 0x25c422476d812e 0x18de04b8636908b 0x18ea003c097000d 0x25c421463b812e)) (q (w 0x191e04b86469087 0x190a31ec0970c79 0x25c33c4643812e 0x10ae04b842a8cf3) (w 0x190233ac0970ce9 0x25c3384641812e 0x89604b82248ce3 0x29123cdc0970f35)))) (q (q (q (w 0x25c3294a45812e 0x195604b86548ca7 0xd02145c0970515 0x25c26c4341812e) (w 0x39e04b80e689b3 0x2b124edc09713b5 0x25c57d4ac5812e 0x2e4604b8b9095f7)) (q (w 0x1ada04bc0970eb1 0x15745e5475981d6 0x156c2ae87b697e7 0x2fde1c6851897eb) (w 0x19b40e24bf98caa 0x19fc3534bfb8c86 0x2ffe321867897fb 0xc0a600c55b1795))) (q (q (w 0x15642a74c038fd6 0x1d1a602c50d03a2 0x198a603c7ab030e 0x702604c1950c86) (w 0x18c2605c6750cd6 0x12c456a4c0d89c2 0x304632383ea981f 0x304e17485c90a7d)) (q (w 0x305623381130949 0x84a60bc1870591 0x186a017c219005e 0x9640a74c198ba6) (w 0x5e44514c1b84b6 0x19dc35284d49147 0x2a941e384a8983b 0xb1c0128c08983f)))))) (q (q (q (q (q (w 0x6a429a4c21858a 0x18ac20f85b69847 0xebc2474c258b3e 0x8c41a84c2789c2) (w 0xc244504c29844e 0x74c1e185509857 0xc040e58868985b 0x3042434c30d060a)) (q (w 0xc2441f4c2f8716 0x30c62f887ec907f 0xb9a619c1b112c9 0x30de1528c35820e) (w 0x14ba61cc1d10aa9 0x15bc1f9852d0d5a 0x6c42aa43f38ae6 0x221c61989188d5b))) (q (q (w 0x239261dc5730ae2 0x61c0f74c3d80ae 0x15c41028b30987f 0x1842a642058ae6) (w 0x15cc2b88b318a9e 0x76c4a385549883 0x2d32621c5730ae2 0x166456b4b4d8786)) (q (w 0x311e0bf8940988b 0x1de2624c0e3024d 0x117c5b64c4b85fe 0x160432a4b6d968e) (w 0x313e2cc8542989b 0x7b2628c5c91479 0x2bd41804c538372 0xecc1e84af585fe)))) (q (q (q (w 0x315e1d6855298ab 0x237a4c1c0731305 0x237e2aa8307075a 0x1cc0f78c4707a9) (w 0x1d3c2b9856f0ac6 0x316631087ce988f 0x186a62dc03b074d 0x14b262ec56f0aea)) (q (w 0x8b45cac52f172a 0x77262fc5730ade 0xcc416e4c6180ba 0x15d422785da98c7) (w 0x16c42e4c658ae6 0x1640b44c6780be 0x31ae063838298d3 0xa72636cc5f0f75))) (q (q (w 0x14ba637c233045a 0x8dc11987bb101a 0x26fa11bc5730ade 0x20ea406c5730ae2) (w 0x7dc0f88b21118a 0x7de63782890362 0x41c462c9f711b9 0x15c40fb854e937f)) (q (w 0xcec62c41f78ae6 0xdd462cc33113ef 0xa242b7857518e3 0x7de1af81f70eca) (w 0xcc42b7857513ed 0xf0c4df87b098e7 0x1cd43eb80e90706 0x1d9416f8709075a))))) (q (q (q (q (w 0x15c4102855518e6 0xcc410681fb0ae6 0xa2463781f706ea 0x27dc3b241f786be) (w 0x1cd625888e4840b 0xe244fbc45f17b9 0x2f7645b83d10f4a 0x129263ac45f1635)) (q (w 0x4643bc4c779062 0x316441a4c7983ee 0x1d943d280e3071e 0x2df463b82b1095a) (w 0x7442b7857518f2 0x15c460287bb041a 0x31bc0fb8779101a 0xd5c638876498b3))) (q (q (w 0x310c638c3050562 0x83462c88e500be 0x1de40e8880d0aaa 0xfe42b8857503ee) (w 0x31bc14485730ade 0x137453583049887 0x41c3bc4c599886 0x123c24a85c318b2)) (q (w 0xeb426e8c6f041a 0x1ec40308c430942 0x15c4030854f0786 0x90c3384c598ae6) (w 0x17dc0e28be30cd2 0x1242cf85a10b82 0x2c845298631101e 0x15941af88db1542)))) (q (q (q (w 0x78429b82890f1e 0x15643dd8c4309ba 0x31c44b44c7998de 0x1de40e8880d041a) (w 0x239424c849d03ee 0xfe42ba84a118b2 0x310c63782890ade 0x15cc2b88c3883ef)) (q (w 0x15c463c85528933 0x127663784990ef2 0x15c424e81fb0a99 0x7de0fb8c6f0ae6) (w 0x91c5638ac30ca9 0x17142e085f7080a 0x1fb44ce85bd14ea 0xa243c785650b32))) (q (q (w 0x12761af81f70f86 0x1fb44b4c5c11479 0x7dc3e18c398b32 0x31661d9892c9887) (w 0x7dc3e18c718b32 0xa8c1528c4a98f3 0x14bc0bf8201058a 0x15cc2b7837506ae)) (q (w 0x11da100cc730512 0x2541e34c4b8586 0x176437584ab18f7 0x464275830702d2) (w 0xdd41ab8b210ef2 0x7dc14483f918e6 0x250c2be8c0a98e7 0x31e42cc899d020a))))))))) (q (q (q (q (q (q (q (q (w 0x15941ad835f06c2 0x7dc3e181e10512 0x1eec63987b11886 0x67c34142018402) (w 0xc2415882fe98e7 0x2dfc590877918fb 0x2dfe10087650512 0x25f263fc48d05d5)) (q (w 0xc0c6328c8181fa 0x7dc3e183090562 0xecc4df4c658f62 0x7dc3e1836f1907) (w 0x1ec45bf8c650ef2 0x146a5bfc2010eca 0x85a632c243048e 0xc24158881718e6))) (q (q (w 0xd7c24e837498e7 0x44c639449d8512 0x1de418482b10606 0x2dfc1008765093a) (w 0x32161588bc098e7 0x3a434180750dd5 0xcc44ba82df0e12 0x32143bc835f06ea)) (q (w 0x2dfc639820b0406 0x80614482010eca 0x2112101c1190609 0x20ea105c2a70552) (w 0xc1a51dc1b91476 0x80414e4b7f81fa 0x121a100c233045a 0x197c33a4c7381e6)))) (q (q (q (w 0x17cc267860a990b 0x32260798708990f 0xd5c1af82030ef1 0x322e22888888407) (w 0x12aa646c63318b9 0x7ba647c1191062 0xac41024c9180e6 0x2f04198856f0aea)) (q (w 0x31bc106820306ea 0x12743bc82010512 0x12760bf8c90840b 0x2b4a5e0c07f0161) (w 0x310c63c8ad386ae 0x8cc116829d041a 0x80610287b10402 0x8143d88c830f85))) (q (q (w 0x8043bc835f03ee 0x28ec63f88da8403 0x77a102c1b906be 0x14ba0fcc05503f2) (w 0x15cc2b781fb03e2 0x122c2e641f18402 0x254c0f887ba9477 0x7dc3e182010362)) (q (w 0xe9c29941f198de 0x8062ce865483ef 0x16762b9856f0a5d 0x61c621c2971921) (w 0x1d3c489876518df 0x244c1868c6d061a 0x153c62081dc98db 0x15d430d87ce98f3))))) (q (q (q (q (w 0x15c463c4c7f8ade 0x1e9263cc5730466 0xcec3bc87e71726 0x31b463f830f0eca) (w 0x324e61887c29907 0x31fc1af8c8318f2 0x1832636cc6d0ef2 0x31b42f44c7f8be2)) (q (w 0x320e1c7882e98db 0xa5c3a74c9581c6 0x31b63198c6c992f 0x325a64cc35f1861) (w 0x325e4b18375046e 0x15c462087350a99 0x29021fcc57307f2 0xfe43e18c418b32))) (q (q (w 0xfe62f684b10f62 0xfe43dd84b307e5 0xa5c62243f38bda 0xc3c63c874f0f86) (w 0xfcc63687cf0616 0x326e64c87c287f3 0xfe43b2833b12c5 0xfe663687cf0be2)) (q (w 0xc3c3bc8c791935 0xfcc63687cf0616 0x1de42a78c9a98f3 0x31e462f830d03e6) (w 0xfcc1fc87bb0b3a 0x15cc2b88c6d0f9e 0xfe6071883487e7 0x1ec40d882031861)))) (q (q (q (w 0x16642ceca411286 0x15743dd8c5d0f9e 0x18cc1f9855b0f86 0x16743e74c6d8e9e) (w 0x1f0c3dd859918da 0xfcc3a7855b0aba 0xcec54487648b3b 0x16740f0822d0662)) (q (w 0x2a262bc85be845b 0x31b62be857b0ca9 0x8b63dd822d12c5 0x17c4116890f0ef1) (w 0x2a2263ccad50f9e 0x1f3c63c84dd1676 0x1eec2ce829715aa 0x110c5c1890e98f3))) (q (q (w 0x17c4544822d0ef2 0x31e42ef8c5d0f9e 0x167414b83f30f76 0xc1407e892c845b) (w 0x16641d98c4f0362 0xfcc11685570f86 0x31e450187b098f3 0x13743bc8af50bb2)) (q (w 0x1fb4499835706be 0x8cc56a87cf0be2 0x155c3e1859d03c2 0x16f2119c3f3045a) (w 0x24cc26e85010886 0x31743e785f11407 0x1f0c2cc82330bbe 0xa5c1f9822d0aae)))))) (q (q (q (q (q (w 0x32643bc422d8b3a 0xfcc2ad830d0f86 0x8ce64687cf045a 0x243c54484dd1329) (w 0x1de414b85e50bc2 0x1eec41e87650616 0x8cc3a783f30aae 0x8ce1168c8d0f9e)) (q (w 0x24ca2cec4eb09fd 0x17842f885e5135e 0x32343e782330f86 0xf1a116c3f3045a) (w 0xe3c23a423380b6 0x177e0bf853287e7 0x14624cac9db0ce9 0xe6a566c51f159a))) (q (q (w 0x20d262ec6470d16 0x13f263cc0e3071e 0x29f2646c4eb095a 0x32761c78c9b899e) (w 0xa460c1829103dd 0x118c15c810f1201 0x6241cc851e9203 0xe661ad8a748313)) (q (w 0x327e20e8af9091d 0x317c650c34d0c41 0x328262fc56f0aea 0x1582650c56f0aea) (w 0x1eec62f8c4712ca 0x7bc6508765030e 0x1c2448c80730362 0xa5c11685730ae2)))) (q (q (q (w 0x16bc61d49658e9e 0x1f64315836f0c1a 0x30ea623c2970be2 0x311c26e8b77052e) (w 0x1f0c2cc8a029877 0x17c43a782971876 0x8b44b287cf0c6a 0x259658786548e9f)) (q (w 0x280e20f859f0b79 0x1d9261dc07307b1 0x7b2623c7091942 0x6dc31e4c5f84ce) (w 0xa5c2df4ca38cea 0x329e14b8374994b 0x182a654c49d1465 0x191a655c5f30972))) (q (q (w 0x1832656c101020a 0xb12657c5f5066e 0x1eec15183d10a2e 0x12642ac88df075a) (w 0x16643e1880d03a2 0x15cc2b885bf0b7a 0xeb424c480d8e9e 0x24cc658c48f0f86)) (q (w 0x32ce3a785f708ae 0x2bec06f818b0595 0x111c3c785650caa 0x32843b2880d193e) (w 0xd841ab836f0e12 0xd7c3bc8cb306b6 0x15ec60287ba8317 0x16642cf86550f86))))) (q (q (q (q (w 0x15c42df85bd048e 0x20363a7878f0aca 0x32c264fc339188d 0x18c43f087790b32) (w 0x1f3c0c5874f0fea 0xeb45ee87ba8317 0x16643e18499180a 0x1fc05c84430b7a)) (q (w 0x4bc04a868300ee 0x5940b487090dd6 0x4643a781f10ae2 0xeb45ee4cb189d6) (w 0xf7c3e185870932 0x16fc2de880d0b32 0x159421586c70e9e 0xd7c6588778901b))) (q (q (w 0x2ee41ba4bdd86ae 0x19d25dcc56f0aea 0x2f745dc4cb18b42 0x62e3e7818b0f62) (w 0x17040828c0b0a7d 0x2ee62cc89331012 0x123c2138b370ca9 0x126460283ad0f76)) (q (w 0xd6c6598bb90f86 0x7843c785650ae2 0x1f525dcc2e10e9e 0x2fdc3dd4cb38612) (w 0x16c43e18655180a 0x17042fb85990b3e 0x15c4317863114a6 0xa543a7878f0aca)))) (q (q (q (w 0x1240e24bf7851e 0x2fdc3bc88db0fde 0x294c2cc86710cd2 0x7842b2862f0c62) (w 0xdc414782950e9e 0x32d611f865497ef 0x2ee20c5cbf70315 0x17c41b0877910fe)) (q (w 0x62c3ec818b121e 0x2fde02f88e49773 0x80c19d83090ec9 0x74460287bb12c6) (w 0x1d3c2b889330f86 0x62c5dc87b10be2 0x62e3ec818a8407 0xd7c3bc42038406))) (q (q (w 0x156464b42038406 0x1f9c4b187650f76 0x35c4654bb98e9e 0x171c34f84750d06) (w 0x1d3c1c78a1d0dd6 0x1eec2ac82369197 0x1d9438489eb1196 0x1d3c5dc83310676)) (q (w 0x232e1c78a1c846f 0x6c42a785590f76 0x8dc2e285c105ca 0x8de3a785730ae2) (w 0x242c07e8b5905cd 0x15ce2b9857508be 0x232a5acc157015d 0xa541ba48cb8a12))))))) (q (q (q (q (q (q (w 0x80c0c54bb9867a 0x80e0718c468317 0x1a9e33f86a709ad 0x37c24983b50c79) (w 0xb2c2e582a9023e 0x1a6432a8245058a 0x16e465084050eca 0x15941b887090b7a)) (q (w 0x15bc31083310f1e 0x18a41b0835b0aea 0x325e0c584df09c2 0x17e4153812d0639) (w 0x19fc32a8659025b 0xf5a18ec78f0aca 0x19d232cc447076a 0x196431e8657025a))) (q (q (w 0x37c09280d9063a 0x137c270878f0aca 0x15bc31083310316 0x1c2465087650aea) (w 0x1eec1c683d0825b 0x16cc24c8c05075a 0x1fb4316831d0f86 0x4b416385c50552)) (q (w 0xa3c3848ca10eca 0xcc464b8375052a 0x15d427084df0c42 0x62c3a7856f0ae2) (w 0x30dc623412d8f9e 0x1f3c096877906be 0xc761b88bdc825b 0x101c2df837307f1)))) (q (q (q (w 0x19e224cc4030816 0x280c53a8295051e 0x1a9435186770b3e 0x1e3c2b2849909ae) (w 0x1d94101818b161e 0x12663e787091942 0x167c40684010ca9 0x327c1b983330b42)) (q (w 0x172c2e182c70c5a 0x1d9424c847308ee 0x1e3c2b287091942 0xc74101818b161e) (w 0xc7609687b10f9e 0xccc2cf8a450fd1 0x18b40248029193e 0xb9417388c3058e))) (q (q (w 0x32842e585c30eca 0x1264384847308ee 0x1e3c2b2835f13ea 0xc743bc87cf0406) (w 0x1a0c03a8aae8407 0x1c24375814501d6 0x31d4240874f03e2 0x1e94256845f0c42)) (q (w 0x15d409687b10406 0x23aa096c7cf0ade 0x7c60838047008a 0x1374101c6351401) (w 0x8b409686050316 0x5fc42742e588da 0x2e1c16d83310f76 0x1d3c18482b1170a))))) (q (q (q (q (w 0x19c4334431d825a 0x15be0e282ab0933 0xbac17385a1009a 0x21fc4df8c31136a) (w 0x7842b285f106be 0x16f22bac12d0e9e 0x322418e465786e2 0x1de40838574863b)) (q (w 0xb943b287a5063a 0x15fc60e431d8f62 0x137c2bac9710c1a 0x159417285f109c2) (w 0xcec3d8818b0f1e 0x16da172c31d025a 0xc762bf860b0806 0x1f0c32cc3571861))) (q (q (w 0xac408c8b7d1966 0x19fe096874f0612 0x13742b982370f49 0x324c1af812d0316) (w 0x4b433f877906be 0x291c216423785ca 0x30142e481950f86 0xe443bc82c70596)) (q (w 0x1e943f380e307f2 0x1eec2bf84ff095a 0x25c44b1860d0972 0x15c419d887f0c6a) (w 0x1d3c0f0878f0aca 0xb94302818b09ba 0x4b42f882370eca 0x12640e2412d845a)))) (q (q (q (w 0x8b608c890a8317 0x8de1b0835b0cf1 0x2daa172c9570fd9 0x6043b6442d88a2) (w 0x10941f544998596 0x15c607888fc8acb 0x14fa2b9c1b105d5 0x1664499867f8b82)) (q (w 0xdd40f188568d07 0x1c2612385be8dd7 0x60e34a81830cf1 0x1d3e0338105024d) (w 0x1aea3b2c04d03d9 0x29f23bcc0ef01d2 0x47c597478f8972 0x88c33985cc8f4b))) (q (q (w 0x12f42e642238ada 0x1ec621289588ce7 0x1d921f2c3e509ad 0x32b4323849300ce) (w 0x88e2b582228ecb 0x133c3ddc5f30c1d 0x1f3e08f87da8f87 0xa8453984b909b1)) (q (w 0x28441c78889076a 0x136621180e108a2 0x2036228811f0926 0xfaa427cc830f9e) (w 0x1d941c78c9d14e6 0x1bc406d80e108a2 0x47c2498423052e 0x320c3e78451109e)))))) (q (q (q (q (q (w 0x29a23e7cc830f4a 0x32741f5484f869a 0x114424783af11d7 0x23aa47ec74d0e82) (w 0x12345cf874d0e82 0x213c3a986f111fa 0x14442ee8121195a 0x38437a874101ae)) (q (w 0x213a47ec7cf1906 0x191c4754a458bba 0x1d4c37883b511d7 0x1f6c2498423148a) (w 0x35c288845111fa 0x1d343a080db01c2 0x1f3e3e78c830dea 0x13641508a7311d5))) (q (q (w 0x3842118a11071e 0xdc40f644d981b6 0x13640db806705d6 0x114446e8b111906) (w 0x72226cc1070fb6 0x23ae0f581ef04c2 0x32b43238067024d 0x124c02681ea91fb)) (q (w 0xaba033c10500ce 0x23ac2e68197043e 0x2bec3348663097a 0x190c0ba8073075e) (w 0x4040838cad0c76 0x101c247837b020a 0x18842f7862a948b 0x1c1118a4494d3)))) (q (q (q (w 0xdec0828101020e 0xecc1c88a45891e 0x2e7e2fa860c955f 0xaf42398aaf08e9) (w 0x2abe3ed8451091e 0x65c0f6821d0391 0xecc5eec8eb175e 0x18ec32186690cc6)) (q (w 0xaf455780e10242 0x41408081070f9e 0x1144247837b0fb6 0x123c1d98a44955f) (w 0x221c20f83ea948b 0xde465680070446 0x311e2468101020e 0x3226014829703dd))) (q (q (w 0x101c6238c938046 0xaf423a8b0f0e9e 0x24a4557845108e6 0x19a64bc11f188f) (w 0x19943b28647175e 0x1c0cb8066975f 0x1e11082230cc2 0x30ea110c31b0b99)) (q (w 0x1c1f582238806 0x38406d8b2f175e 0x124c21182bd0f9e 0x2abc25c8451192e) (w 0x88a003cc4708de 0x2cf2330cc4708de 0x19841f5856d0ad2 0x2cbc5d784930846))))) (q (q (q (q (w 0x311c07080db192e 0x12e422882bd0f9e 0x2f72003c007155e 0x18ec32186690cc6) (w 0x198603983b3076a 0x124a5eec38b07d5 0x38406d8b2f0cc2 0x15a45ee466188a2)) (q (w 0x2cbc26f835f17ce 0x2f7622884930846 0x2cbc5d78aaf0cc2 0x311c07080db192e) (w 0x1c23882bd0f9e 0x5d4339400788a2 0x1aac15783b309ae 0x41c2038cad0c86))) (q (q (w 0x11441c881050202 0x1952557c741057a 0x10941378c4790fe 0x17c426789590fb2) (w 0x1d043e78a53155e 0x11cc23a84070e9a 0x1c3ed8451091e 0x32b427083ea955f)) (q (w 0x11d4203874d0e82 0x2abc587845108e6 0x114423a8391000e 0x124c1e58126955f) (w 0x114423a8aaf192f 0x114464b8474955f 0x327e08f8aae992f 0xed432384df07d5)))) (q (q (q (w 0xe2c211874d0e82 0x38422884930fb6 0x1c64f8aaf01b6 0xfac1da86469943) (w 0x108c3a68741196f 0x110265cc4b90926 0x165c05080150892 0x2342db86b70472)) (q (w 0x53c099812f0262 0x28cc0d581a70296 0x100c2058753069a 0x11c465c83ff09a2) (w 0x1d2438885dd1942 0x36c07080d70f9e 0x1f6c26e8aaf0dea 0x114464f8493075a))) (q (q (w 0xdd2003c12d000e 0x19e4145891904ce 0x12f42e682a7057e 0x23f435584d707d2) (w 0x23ac0c0864302de 0xf2c31d86690766 0x123c1bd81050202 0x11cc5228107080e)) (q (w 0xf2e22887db08ea 0x1f3e2b3856d11e1 0xebc1e584cf15f6 0xdec3ed8c83148a) (w 0x11cc23a8407091e 0x114423a8c9308a2 0x2cea1e5c7db023e 0x12242468887096a)))))))) (q (q (q (q (q (q (q (w 0x17742368c9709ba 0x1d5c40648fd8796 0x190c157480d81c6 0x145c2e68067055f) (w 0x32ac2388a2b0a26 0x19e22884b90982 0x19c1f582970ec9 0x1bc408f84930846)) (q (w 0x36c22884d9101a 0x19e07187630eae 0x1982111c22308e1 0x144e071811f00ce) (w 0x137c5ee822307d5 0x114446e8423020e 0x19862368a008447 0x2ebc3b182230a25))) (q (q (w 0x36c071875700ce 0x10b41f5406788a2 0x88e26f84e10be2 0x23f400380670795) (w 0x384644847480cf 0x19e033806d08a2 0xdec65683af07d5 0xce40c682ca8797)) (q (w 0x18c425e85648a27 0x190c2b2c2370c5e 0x1d2c1ab86de8de3 0x15941d9862f0476) (w 0x32b41e58643097a 0x3f4203874d0e82 0x41c39f81050202 0xdbc46c43cb825a)))) (q (q (q (w 0xa446182cb0acb 0x11cc23a83170796 0x1144247873d01c6 0x19c2ee80070fb6) (w 0xb2c19d84d68797 0x19dc65686a50052 0x1d0464b84e107d6 0x11cc23a84070e9a)) (q (w 0x38c1e58b0f08a2 0x1e00380670e7a 0x250a1e5c0e307e5 0xcd45cf41e383c6) (w 0xe441d78c108ecb 0x23f614b89e6901b 0x19d2378c6470de1 0x4b44cd4a459702))) (q (q (w 0x2abe0ed85509337 0x2e062f78a6b0601 0x2ebe00f802503dd 0x2f762b6856b0b99) (w 0xb2a608c66911d5 0x7ba644c1810672 0x10943534c938482 0x327e31786310bee)) (q (w 0x1fa2650c5a10c61 0x1fa60c382a50302 0x18ba65cc09500c5 0x5ba65dc5f90632) (w 0x32f61d783b30d2a 0x32fe50f833b0f99 0xa4e149828d0ce9 0x1a62660c40b0b0d))))) (q (q (q (q (w 0xf92661c4d1099e 0x171430543e587b6 0x331e02c81de998b 0x20361c583b51019) (w 0x280c25c816d0d4d 0x5ec0bc82fe82db 0x332e2c589e29993 0x293652684b909ad)) (q (w 0x33361da806b07a9 0x27ca667c6890cc5 0x7c1ec49f38212 0x334e2c581ac99a3) (w 0xf422efc5770bbd 0x4b411c4cd5883e 0x1b7e09686de8473 0x1bf2431c12d10c5))) (q (q (w 0x4b442c46fd825a 0x22ce09688b290b3 0x238a423c12d108d 0x4b440f48e3825a) (w 0x212e096884a903f 0x52007c12d001d 0x4b400c4015825a 0x2a360968a8c8033)) (q (w 0x2e82556c12d1559 0x4b45d24ba1825a 0x29fe0968a7e974b 0x21a25f6c12d17d9) (w 0x4b44514869825a 0xb8e17185cc825b 0x1b32451c245032d 0x4541824cd7801e)))) (q (q (q (w 0xd761ae867899b3 0xf62033c1e100cd 0x306c2c94cdb8b66 0x53c310841719bb) (w 0x3c00c86c899bf 0x338e00c86be99c3 0x3c00c80150d95 0x339e071847299cb)) (q (w 0x335a66ac42319a9 0xb6a66bc019002a 0x1ada674c17b02ee 0x2e5a675c00f0032) (w 0x1fc01f4b978c9e 0x33be28b819499db 0x2b22678c309000d 0x546714cf38ab2))) (q (q (w 0x8f41ba4ce3801e 0x19e267ac2c51842 0x1da267bc3330672 0x25f43b04cf981c6) (w 0x42c1da849299f7 0x33fe284851e99fb 0x1402680c97d0f6d 0x340e30d8789081e)) (q (w 0x164a682c0e30ebd 0x53c3108083010a 0x5c00686c89a0f 0x8e404486c89a13) (w 0x53c0a58131025e 0x543644d099a12 0x342e36d807f010a 0x2ba679c1a119e5)))))) (q (q (q (q (q (w 0x53c0a888590532 0x2ba686c07f0292 0x2e643c94d0f8136 0x41c64b4d11875a) (w 0x1c6442c8d089a27 0x20c09882389a13 0x345642c814f0296 0x8e268bc1a11855)) (q (w 0x341a68cc36906ce 0xb6416f85d30342 0x41c3ed4d1b869a 0x347e0cc8c2a9a3b) (w 0x6a690cc1b0c41 0x348e0078019002a 0xb12692c2510c45 0x338a693c339031a))) (q (q (w 0x546754d298896 0x338600a8ce099d7 0x302601483391811 0x8e2695c2b116f9) (w 0x34b642c897792ee 0x27cc697c2670389 0x174c1364b5796ae 0xb6468d8199011a)) (q (w 0x9b63eb82df029e 0x336268dc5d705fd 0x1941084cd9839e 0x11c414a816c9a63) (w 0x18ec3388223072e 0x714334866f0cfa 0x14ec13582ab009a 0x124c5f382e705d6)))) (q (q (q (w 0xe446174d3388a2 0x11d42238cd0985f 0x19a433e863b072e 0x14ec1358397838a) (w 0x18c446d85f7084a 0x19c1af880f0212 0x1f6c228848f0096 0x36c070864691b7)) (q (w 0x34d61a6826c99a3 0x1c1269bc28302d1 0x34e669587c7104a 0x100c69dc12507b1) (w 0x334423883eb1a7b 0x114406d83b5101a 0x325c1bd84e109be 0x30ba69fc4510926))) (q (q (w 0x47c23a8d4186f2 0x114469f8101020a 0x34ca69fc4e109be 0x2c4427084df00ce) (w 0x2c46083835f13e6 0x1402699c40307a1 0x16843164d438c6a 0x124c02183d49a8b)) (q (w 0x9d41084043876a 0x156410b4d479096 0x3846564d4983a6 0x17c421684cf07d6) (w 0x11d4238848f06f6 0x1df26a5c7db08a2 0x35c69c86f91a6a 0x13b46854d3588ea))))) (q (q (q (q (w 0x110c099812f09fa 0xd341ec814b029e 0x33c437c877d0242 0x122425a80fd1a6a) (w 0x11d406b846d0bba 0x1f6c1d98d4b08a2 0x309e2288c27091e 0xabc5edc17517b5)) (q (w 0xe441c7880d195a 0x1c1d98c270202 0x123c025837b14a6 0x1e69f87db08a2) (w 0x123c4ac84251a95 0x6845644c2788a2 0xdec46d80069593 0x1e2288d3f091e))) (q (q (w 0xa543af81931499 0xeb43c9816d1732 0x88c221865d07a2 0x334427e86370d56) (w 0x10c25a80db01c2 0x1d5c2ee848908da 0x13743aa80670e7a 0x11442388475000e)) (q (w 0x2e644778c048447 0x34446568492949b 0xe441c5889307d6 0x1384111875708a2) (w 0x19c39e875509be 0x141c2aa4223800e 0x17dc5f285cd0b2e 0x1e4c20181d115f6)))) (q (q (q (w 0x123c1d6875707b2 0x334415786ab07ca 0x309c05e80e10242 0x1cf43ab847508e2) (w 0x294c003875500ce 0x1f6c228848f0096 0x344444942af8446 0x1d54111848f055e)) (q (w 0x19c003873d08a2 0x88c58888da8447 0x2c52003c0070eae 0x3422111c00708a2) (w 0xb12157c1cd03a6 0x16c41ba46ab848a 0x220411b88db8c5a 0x2c462f8833b0c1a))) (q (q (w 0x223e68c888f0471 0x1a9a58aca2f06e9 0xa46774c27880e 0xcec30682cb048a) (w 0x33c62d085b899df 0xda468c88591a41 0x34262e785d7060e 0x153c47783691645)) (q (w 0x18f46614b238f0a 0x11d423880dd01ca 0x330c32f8cee9a17 0x109468585f108de) (w 0x2c5c247804b12b2 0x3945ff465f88a2 0x11cc5d48cbb01ba 0x12c137865f12e2))))))) (q (q (q (q (q (q (w 0x2c5c3ed848f12b2 0x19c22885f10fb2 0x1cba32fcd3f000e 0x16fa5d4c17b16fa) (w 0xdbc1b882cb048a 0xf2464f81010de2 0x101c23783790722 0x1f6c228848f0096)) (q (w 0x88c32f80071a7e 0x88c2288ce68447 0x90c0ca4007800e 0x197e16482c70447) (w 0xe3c617864717b5 0x14fc3e046f18722 0x15ac2b481b103a2 0x1ee41c7851897b7))) (q (q (w 0x159c51e87c11732 0x1c3a6856b0ad2 0x33cc3dc4bff80ce 0x15a451e87c1071e) (w 0x19c003874d0ad6 0x2ca43dc4c9f8712 0x2ca606b846f14e6 0x2ca464fcc9f08e9)) (q (w 0x159c306860b0662 0xa8c033874d0ec6 0x15ac228856d0b9a 0x28e43dc4b29800e) (w 0x1c1a673c17f0342 0x327c06b82dd069a 0x17341518b290f9a 0x339c2b584510ada)))) (q (q (q (w 0x1c033874d0ec6 0xeb45bf84929653 0x1ddc5ed82a317fe 0x11442b685cd054a) (w 0x19c3a68b290ad6 0x15a43168357000e 0x1cda003c0070ada 0x19e0bb87151156)) (q (w 0x23044598d191595 0x1e5a565c2b105b2 0x522594c115021e 0xbfc68c81530112) (w 0x2dfe08a810f0d9a 0x33ea5ffc7cb0a85 0x114407e8b7f03a2 0x154264fc00700ce))) (q (q (w 0x339e2ad8bb5976a 0x1544677c8ef0a9d 0x6a685c55b19f7 0x1e4c4004d21821e) (w 0x15742f64d358ec2 0x1c0338aca9a73 0x176c06783849597 0x22cc68f4d3f8a1e)) (q (w 0xc1468fc3691a32 0x3bc3cb81cf1652 0x1c39b8acb01d2 0x3536003870a9a97) (w 0x353216ac2d51a8d 0x347c17f4d479a96 0x352e15888b30396 0x5e46858bb10e5d))))) (q (q (q (q (w 0x3f46a5822f02fa 0x74457f86ca9a97 0x45468c86bb05fe 0x2a440cc82b102fe) (w 0x3bc6a588cd1a2e 0x2b2e6a38acb01d2 0x234c18181791a3d 0x2b2e6a382b11596)) (q (w 0x347e15888c11a31 0x72c0e888131a7d 0x67c68f850b05fe 0xac45c388ab05b2) (w 0x2edc68c48139a8e 0x32043824bb785fa 0x2edc17f81d108a2 0x204c06280f9117a))) (q (q (w 0x2b2c6a382b108da 0x3407c8ce89027 0x2b2c2368813002e 0x347e61887049027) (w 0x266c2ed4d3f8e1a 0x3e40cc850f0196 0x212c45e88cd1a2e 0xd5c0bc88631a7e)) (q (w 0x34ac46989990606 0x351c158846d1026 0x212c48648139596 0x1c545bf499b85b2) (w 0xbe640982f905fa 0x1f2c3b087931259 0x1fac13c802e85fb 0x45436682fd0ab6)))) (q (q (q (w 0x204c3b387150472 0xadc15c80fd000e 0x1d7c3e58d349597 0x92c1098a310ab6) (w 0x1d9c17f8acb04a2 0x28c617c8813000e 0x28c45bfc2fb193d 0x2edc07d4a319026)) (q (w 0x2ede38a846d018a 0x2b2c1258ba701f5 0x3142368bb705fe 0x1d82518c8131462) (w 0x2e9e0e88acb9762 0x28c640980fd1462 0x122408a8ce705f9 0x175c07e80070ece))) (q (q (w 0x204c17c82ff05fb 0x2ede319873885f3 0xbe64098b7f05f1 0x54c07d80890299) (w 0x1c5417e82ff1a32 0x28c417c846d018a 0x204c07e8ba71026 0xbf6319861e85f3)) (q (w 0x862518c36910b2 0xa0c4774b7f987a 0xc142ad87eb0f0a 0xc125d3c3030bae) (w 0xbe45d387610cb2 0x327e00388130ece 0x1da2518c7151461 0xc0c2e98a31193e)))))) (q (q (q (q (q (w 0xc1400388130ece 0x1e4c5ff42f985f2 0x204c0e887610362 0xbe640986f705f2) (w 0x2352409c55b0bd1 0xc243b34a31833a 0xbe600382f9061a 0x13fa5ffccfd19a1)) (q (w 0x11d264fc6050c6a 0x137464f4d3581ae 0x122423684b5121e 0x327e17c80070ef6) (w 0x34fe224844b0f01 0x9b26a3c1350471 0xd34228838f1a6a 0x1e02136c0070fa2))) (q (q (w 0x9b43854d3589da 0x2802136cc9f000e 0x18d44878d4b89ba 0x353e1518b529a9b) (w 0x1d450b4d5185ae 0x35461a68d50942f 0x1c2a4abc59912ad 0x1ef40d0877b1aa2)) (q (w 0x8e26a8c0070fa2 0x9d40b44d538b16 0x327c0838d509aab 0xbe4003877b04da) (w 0x327e1a6870a84db 0x14ba6a8c4130b29 0x35662988d579786 0x2dbe5fa8b6f0f6d)))) (q (q (q (w 0x18b46adc5970a9d 0x357e42a83a69abb 0xcc46208a210f8d 0x35c6414d6185be) (w 0x23726b0cd611ac7 0x1dcc3db8d658766 0x358617c84511ac2 0x359e0e682990425)) (q (w 0x3a468581d30d91 0x22cc16f89810fae 0x1c6436d86f91ace 0xd7c61a47d78ab6) (w 0x358c16d82a3186b 0x9b46b082f90fae 0x41c4e582da8faf 0x22cc13c85529397))) (q (q (w 0x2dbc16b821300ae 0xbac3bc82a30362 0xd7c4e5870305ce 0x1f5c3b9872b020e) (w 0xbe46b085370ab6 0xecc488421384da 0x1f5e3ef877c8ef3 0x1f5c1c7881b1869)) (q (w 0x1f5e109817f05f2 0x22cc12f8cfd17f5 0xbac17382a305b2 0x2372488c10708a2) (w 0x25f448849cb901a 0x36c070870306be 0x41c0f0845101ae 0x1bc2d08bfa9223))))) (q (q (q (q (w 0x272c23a4b6f8c5a 0x243c26f89f5186b 0x1efc488845106be 0xbe41ee87d70ee6) (w 0x1872109c21302ee 0x11d406b86f9069a 0x1f5e1c784510c66 0x35c30e834d0e09)) (q (w 0xe3c22884750c3b 0x11446b286331026 0x9b417c87d704da 0x204c68047d78426) (w 0x1dcc22881070c66 0x9b417c82130fae 0x1bf45e2852e8427 0x6842ae850d1592))) (q (q (w 0x1f5e12c8d508dfb 0x261416f85310a5e 0x2f0a488c1a10aba 0x2b26298852f0076) (w 0x137c61780410d95 0x11d458380e909c2 0xd7c382890f13ea 0xf7422887750f8e)) (q (w 0x166451e4bc381ae 0x175c2838bc3178b 0x6842ae89111592 0x20ac319846d0dfa) (w 0x9b417c82130aba 0x9b614a8bea8427 0xb7c15981990471 0x244645986fd85b2)))) (q (q (q (w 0x313250bc29b142d 0xd7c1754bc38afe 0x172428c4c4d820e 0x41c2bc835f05ce) (w 0x1d7c44982f90eaa 0x2b2a680c2130ed2 0x16c69b4acb820e 0x342c673854f00be)) (q (w 0x6c4565850d126e 0x13742ae8489189a 0x1d9c17c8755121e 0x1532565c213000e) (w 0x339c47281cd0b5a 0x34045658768989b 0x15742f44acb8426 0x204c3c988dc9a03))) (q (q (w 0xbe43aa84510c66 0x1c10987671596 0x11b430282028427 0x337431042038912) (w 0x232565c2dd0ba6 0xd40cc87810892 0x52c0a78acb0266 0xffc27e882f01ae)) (q (w 0x12d41c7870b0d4e 0x137c27083dd08da 0x137410187d1193e 0x41c3de84890fb6) (w 0x84c18782f90ef6 0xc3c3de8c8b000e 0x16e2046c0070426 0x80a565c5bf0842)))))))))) (q (q (q (q (q (w 0x1dec68e830f09ba 0x2da101c007061e 0x27b264fc20f041a 0x41c06b870b069a) (w 0x20ba4f6c1a1000e 0x20be27086a7080e 0x41c4f687db0972 0x1fea66ec0070fa2)) (q (w 0x1c3e88cdd13da 0x1dec046820306be 0x84c17c83dd061e 0xebc1ea408d800e) (w 0x114467e8cd107d6 0x133c26881250407 0x1d541ee821388de 0x2344ad808d05f2))) (q (q (w 0x27b6046875f1916 0x173c2fe80151899 0x140436c84490f12 0x1d842ad87690c66) (w 0x1a9c1ff840318aa 0xf7426e84b919aa 0x2343b382f90912 0x1d5468e846f000e)) (q (w 0x256c04689ed05f2 0x2343af8c8b011a 0x27d42288c3493db 0x211a109c4cf0426) (w 0xd7c1094c35874e 0x335469e86a68427 0xf743aa82130972 0x1f6c237808d05f2)))) (q (q (q (w 0x23417c8755020e 0x31361c586a688df 0x1f6c25c8213105d 0xf743aa810708de) (w 0x11c2109c08d05f2 0x222c575446f88a2 0x11bc1c487790ec2 0x84c3b389ed0be2)) (q (w 0x1c04682f90eaa 0x110c4e58d3a88df 0xf7422880db0a02 0x41c3ed84dd09be) (w 0x1da431982f90eaa 0x1c046876708de 0x23410987fa811b 0x84e2ae882a811b))) (q (q (w 0x2c5217cc4e1121d 0xe3c52c446f86c2 0x20be19d87fb8af2 0x22b447849cb811a) (w 0x272c3de49ed8676 0x33c258ac0070fa2 0x35c1f94cdd851e 0x34de03481269a17)) (q (w 0x38c0464d3b820a 0x35461d6848e9a7b 0x2e9a6b0c5970aa5 0x26ec23a4ba783a2) (w 0x272c07184511ac7 0x32b41f549cb811a 0x35a655f877c9acb 0x54c044824b0299))))) (q (w 0xbc2eb82ff1a32 0x43c08a86bb19ce 0x2fd439581d1174e 0x2fd6244897d0f6e) (w 0x6b5c4510e06 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,8120885333),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,85771705958532),(21,936845489248256133),(23,8560118009301034123397),(33,47834259292167),(51,824248351939559476),(61,11275468937),(62,11879645328),(70,761166616981053492),(75,2150098844208105591415719610859524),(83,986372990856986758),(104,100067639189659),(115,25389877416323669033009156),(150,1040433780048076967),(155,1126021967331434643),(182,4575269964073514057776),(183,222108194734179),(184,9224227824150620070045),(185,218259904036963),(186,224307217989731),(193,17614319690372888063741565640026431525),(196,454917444138770437),(197,262474118076930293647676858374),(201,10773132750418941878276),(202,10773348923201055662084),(203,10773348927599370608644),(210,828761848849604741),(214,810742502202318980),(215,1026915284316102788),(223,463901001544548359),(224,10846928735012546469894),(225,10847144912193109426215),(226,10847144907794660253702),(227,10847144912192706764806),(228,10847144912193109417990),(238,819750800968704134),(239,1035923583082487942),(241,4058747622506346389541),(248,47832446869511),(251,71335072983978957992132740),(252,1035925232752582793),(256,2251609940426824538008949281472556),(257,17614096576441723279847957769828343816),(258,56630687752233),(261,2150190453584401461496005454520324),(265,1153058409173917865),(269,213861857525859),(272,549493036112388155),(273,10773348932546904498180),(274,1806001728584532012),(278,122060220833975),(281,126457663250575),(283,222108462866476),(284,102266259734690),(305,3691388975),(308,30239925592079),(310,262472003526792244406432178222),(320,8389451870),(325,1819512527466668073),(328,55528357437448),(329,1783483730447704105),(335,118761551470739),(336,55531042119757),(343,626467482059861206920856764470),(349,837769598330101906),(362,42040709774929214065692443350488227976),(369,4501446951832817950759),(370,60480052314174),(380,68725315854391),(382,139105000169660),(398,68727664918605),(401,1135011022027194523),(405,138004615635100),(406,124258908332187),(416,37480611392548597437677612),(430,14905446627756328017964),(443,80273342496835),(447,16913375373),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(459,1182078345683365929836843018906315923493371910),(460,901179),(461,11953940565911115702276),(466,125358554316997),(467,116561924366468),(468,125358017388676),(469,125358554259588),(477,12027736550504854511622),(482,140751851282599),(483,126457663250566),(485,55531042127925),(494,1491011),(497,9445872506201884500164),(498,191323345494095),(501,15053020595190753755202),(503,923326993851793540),(505,55531042127892),(506,932334193106534532),(508,46733808074805),(509,986377388634980484),(510,119860593524899),(531,712783),(533,1842030525603495980),(534,563017029469773901),(558,14757823148216879308818),(565,981902380739747986),(567,8187772975),(588,262463237818372264576912883718),(590,11073355817),(592,14966907031),(620,454911396824932393),(637,140751985573983),(641,1153043564894740625),(645,1121500773102297223),(647,15436906723),(649,55528894341140),(660,1049447026616762533),(690,6308732979),(695,2150187974379703077300932383662086),(696,1031443076219117701),(697,91813382119446),(698,309521885969958428692221280316),(707,13429788191944442740780),(712,138554371768492),(713,130307430383788),(714,138554371571884),(718,17181638871),(724,16040902862),(725,16040902830),(726,16040706222),(751,1031448572636012581),(769,138555311210682),(782,5192923325714729875817512372305941),(795,1751936540138848260),(796,2751774756),(797,1769950938648330244),(798,1787965337157812228),(799,68725651447861),(800,1751958533056086060),(801,1823994134176776196),(802,3318039),(803,1842008532686258180),(804,7748447747163028619411),(806,3350799),(807,56631425687559),(808,3350805),(809,25994340335139282386731012),(810,262470492037476332793191841836),(811,7382630463),(812,12818817127),(813,3318043),(815,88255274419400942389723140),(816,1153057858948612181),(818,3350821),(819,3186983),(821,3252519),(823,3350823),(824,1769972931565568044),(825,441403896880578610),(826,1783483730447679532),(827,14352044320389790793794),(828,1819512527466643500),(829,118761685950612),(830,14499618272979467206722),(831,67627347927078),(832,999903580948406407),(833,6912983078),(835,3252549),(836,3318085),(839,3285319),(840,3318087),(842,14942340130748496445506),(843,14647120165776485146642),(844,14610298737421724516418),(845,1121518367436087446),(846,824258248953725061),(847,1040449722765156487),(848,9445872495206566863053),(849,3318109),(851,37480611536681379444654146),(852,3318111),(853,490925348289396781),(854,1071983720075411495),(858,80273342496875),(859,756685010740740136),(861,1026900988382969956),(862,954843394345042004),(863,1134987379439861884),(864,963850593599782998),(866,307042076661112988414421516332),(868,819735405523927094),(869,1035908187637710950),(870,810728206269186100),(871,80274013601924),(873,76170665509898944110633115),(879,8523251547150365327510),(885,2287666511357753499685),(888,17614339960404300322178292959496257542),(894,56826302738953897734586516),(900,43984559145005),(903,110016271317446433922424869),(905,68726255394893),(907,9445872502353392214173),(909,486444288650321940),(911,1031448572636463213),(912,9445872501803636400285),(914,1067478468630126740),(916,828762948495548566),(918,9445872501801958482068),(920,454892702778163205),(922,1121515618052923526),(924,1153058409375260841),(929,454900949786730537),(935,47831507435527),(940,64381498707634834069553192),(946,8389492795),(949,923341288241315985),(950,2150098844208105591415721020260358),(956,56630687998007),(960,1117012568181407864),(962,8560329705973257527465),(964,1153060609606844620),(966,9445872501803837989012),(967,52232909922372),(968,32989040254996),(969,1035926876180766772),(971,1116972980930379896),(973,14647138180723541983236),(978,5839020053),(984,68725785616455),(989,68725651497020),(993,68725584339004),(997,126455917699124),(999,8389484597),(1001,56631157776466),(1002,855785096552554646),(1003,138554371514557),(1004,8389378110),(1005,51682885672982),(1006,563009333223923780),(1007,68726255427620),(1008,6308913214),(1009,62871780360216891752513671),(1010,46733271195701),(1011,46733271162933),(1012,17613609726801645568886776846857846788),(1013,1071984270166614182),(1014,8188125246),(1015,67624126308374),(1016,118761551200403),(1017,122609238179892),(1018,51682885484599),(1019,77380587629359780008206484),(1020,34088551882774),(1021,68726255427644),(1022,846776246285262988),(1023,981885336094474395),(1024,60480052568134),(1025,12950091770787864870978),(1026,454914145604108324),(1027,136903627784342),(1028,60479448473622),(1029,60479448473670),(1030,262470492369558261266127536146),(1031,8188051511),(1032,1153060607526084765),(1033,1153058409308160169),(1034,30240126828564),(1035,7932928714643804070023),(1036,846777897163399315),(1037,55529901023268),(1038,1153060609606459549),(1039,105015844151461),(1040,537330359618613449152261136518),(1041,8781695141206178586793),(1042,9334881264245931221140),(1043,8781695141208258961583),(1044,7010591510958125162646),(1045,1153058409375244457),(1046,140754468438125),(1047,68726255427637),(1048,950360688727212182),(1049,1139532766213980314),(1050,382843355748802580),(1051,101166009729078),(1052,138555311251631),(1053,3691397158),(1054,68726255165481),(1055,7859137233649826865285),(1056,1017933926738911410),(1057,262468981064678267941168398340),(1058,2150190453584585897409895756611588),(1059,9298203974172413624516),(1060,76171071437359852419358856),(1061,1139514621721690274),(1062,32989040255012),(1063,76473708702606087356129428),(1064,828762948898160788),(1065,1126021967331868829),(1066,9335097462319832735908),(1067,34088551882790),(1068,1139514621251829917),(1069,76472232859492999840759941),(1070,999899184512549006),(1071,486444290798026772),(1072,486444291267928132),(1073,6789226077373598974100),(1074,1126024165750956215),(1075,1017933926738911415),(1076,75262642858011976906588310),(1077,9334881264245931221125),(1078,8389492828),(1079,3691421734),(1080,1139534965237235890),(1081,68725181440053),(1082,1026920778988101686),(1083,47832917008422),(1084,1153058409375523029),(1085,113260906021007),(1086,2751774728),(1087,8389607469),(1088,68727664451629),(1089,563017027791847473),(1090,120411020517526),(1091,5369282601),(1092,55531511914578),(1093,130300517498972),(1094,70126147164337935236415580),(1095,67102135280663800927461526),(1096,4698177577),(1097,1026919676791791668),(1098,1026920776303419446),(1099,563017029805252677),(1100,11275567113),(1101,1153060606586691772),(1102,819754093932625941),(1103,81919790981188),(1104,846777897297813668),(1105,10773389486384832880644),(1106,46732935602212),(1107,1777731),(1108,8449437548707872874653),(1109,1121496924677243028),(1110,67623992074260),(1111,6641584539998488272936),(1112,67627213692996),(1113,851279847053607069),(1114,68725651431484),(1115,55531042111558),(1116,1130506872711053460),(1117,382843355278901268),(1118,1121499673590669445),(1119,92370050818182),(1120,828761849185280148),(1121,46732801359908),(1122,391851654649405462),(1123,98966516178965),(1124,6308683814),(1125,68726389776469),(1126,1121499673590669476),(1127,9224227824150620029085),(1128,11275468809),(1129,1121500773102297238),(1130,9335097462319832473764),(1131,108307600261140),(1132,6308741171),(1133,67077524668476),(1134,47834259308599),(1135,4827785482278566801817606686490711),(1136,1153058408301519029),(1137,918843738142515350),(1138,117661570228358),(1139,30240126844950),(1140,47832447131668),(1141,88859811120683203371794438),(1142,8560320698775009263749),(1143,16040648878),(1144,68727664902197),(1145,55528894308390),(1146,103364630315155),(1147,7674638263315883761806),(1148,563000534983155732),(1149,855785096552300595),(1150,876585),(1151,1126024165952250003),(1152,117110270566547),(1153,959367336481177747),(1154,120409140994196),(1155,122055791108238),(1156,68727664844892),(1157,122060220833942),(1158,76169374120719644240347284),(1159,8389378103),(1160,55617266207346879662104724),(1161,1153058409375260853),(1162,936857034120347781),(1163,14497276112),(1164,3221561382),(1165,335910),(1166,67625669918740),(1167,8560320698774472663204),(1168,1044961022799618212),(1169,118761551200325),(1170,11207573545),(1171,118761685901511),(1172,2751643668),(1173,98966516506685),(1174,495452589698629654),(1175,139104932765880),(1176,936844941103079560),(1177,8188125278),(1178,1044962122512515238),(1179,1121523316177813670),(1180,972895731106570438),(1181,120411020517574),(1182,972895730301067411),(1183,55531041751060),(1184,1062975421308764229),(1185,60480052568102),(1186,8412562077158187901096),(1187,896317493198864519),(1188,846777897162416149),(1189,522466313918402277334697787524),(1190,846771848775704724),(1191,950360688592978068),(1192,136904768676024),(1193,6913040422),(1194,131406002446470),(1195,8255234118),(1196,8389509214),(1197,8412525993378942713876),(1198,140751985631440),(1199,1153040266292756687),(1200,140752186966231),(1201,68727664844860),(1202,17614197983535865760865219207527497748),(1203,68726255288356),(1204,67627347927127),(1205,1121523316177961144),(1206,8523251547150365376687),(1207,116004315774998),(1208,8389361724),(1209,56631157776406),(1210,846777897163235461),(1211,6936759492618826784916),(1212,105014636109975),(1213,126458065182804),(1214,56630687973398),(1215,1044962122310688903),(1216,1022420481855627428),(1217,13221101609),(1218,1022418282630906004),(1219,8449626707038779580580),(1220,6789226075723526119559),(1221,8523224525002509566087),(1222,60480052453414),(1223,999903582626168977),(1224,1135011021691650204),(1225,8449437547608159715461),(1226,262463237744594295481530769412),(1227,1076461478293684399),(1228,828762948898250902),(1229,472948712273240629038416101524),(1230,7248601136),(1231,999900284628361366),(1232,846767450192248965),(1233,139104060145787),(1234,97318457376933),(1235,6912925734),(1236,792725353370058887),(1237,116558702747783),(1238,6912925715),(1239,17181638751),(1240,1071984270167023814),(1241,9445872513899606876357),(1242,8389509182),(1243,1130533264211607716),(1244,9445872506202756776100),(1245,1135032458745126981),(1246,125355601207437),(1247,47833453936695),(1248,117107921150021),(1249,16040017982),(1250,1130530513351917630),(1251,8744693536429454794888),(1252,6308716599),(1253,76170739112185867482619989),(1254,792713258406576209),(1255,860283745827127432),(1256,846777897163571333),(1257,8412562066711552172180),(1258,68915708522567426263720084),(1259,77380587534761645697310888),(1260,91812442480676),(1261,1787965339640979460),(1262,8523413688832585220262),(1263,123314455468337336381194306),(1264,64079746868077093224218708),(1265,139104060145843),(1266,1130522268155822230),(1267,876592),(1268,139102919516317),(1269,118209647976595),(1270,68726724927508),(1271,6936791013411460145173),(1272,50583642480660),(1273,47832917008403),(1274,4161200147),(1275,14430150852),(1276,16039673904),(1277,846776247694557221),(1278,140754468438203),(1279,1026918033095172228),(1280,1153057858948612308),(1281,6375989296),(1282,972894631594729629),(1283,972894631594729605),(1284,843843),(1285,6913040454),(1286,7674638254518985359493),(1287,486444287844851717),(1288,55531042111529),(1289,15905701968),(1290,999917327528108167),(1291,779215654804922503),(1292,9335097462319832539309),(1293,83418980840613072718594052),(1294,68726255534148),(1295,16912310332),(1296,8389435452),(1297,1135032464650698812),(1298,15302434957),(1299,8412674679793524318365),(1300,8389484636),(1301,8389361723),(1302,1117010915222388856),(1303,8187682863),(1304,9335097462319832473769),(1305,9150431836806961201300),(1306,972895731106496695),(1307,548905),(1308,7181475876),(1309,4501446958981254275122),(1310,60480052543575),(1311,563005484933226573),(1312,60480052568151),(1313,59380540940324),(1314,262474118076966323544475885574),(1315,56631426277455),(1316,54429986775062),(1317,59380540940356),(1318,1040457420286312617),(1319,9445872479811256221844),(1320,876638),(1321,770107),(1322,454917444675936324),(1323,118211795779732),(1324,563009333827764284),(1325,108312969494662),(1326,8523251546600273993878),(1327,846776247694688277),(1328,1026940575633997924),(1329,55528558764037),(1330,2029367050631890780169),(1331,8523251546600273789063),(1332,1139540460714180702),(1333,12818792542),(1334,968378385771675814),(1335,972895727079120967),(1336,47832446959624),(1337,7181475908),(1338,7382483003),(1339,76473708635052092945629341),(1340,981902380337037398),(1341,999917878962077831),(1342,50583642480708),(1343,9335115446478148223133),(1344,16040018014),(1345,7674638254518985408645),(1346,9261292448533922095272),(1347,55531914502212),(1348,68726255386672),(1349,13221019656),(1350,1026940575633998021),(1351,136903627808916),(1352,103366442524835),(1353,1130504673687797908),(1354,14462706768234515324934),(1355,70126220933327874010955926),(1356,117110136283270),(1357,564557484106178380711255556244),(1358,7859209291242790887558),(1359,626461136084909589234153734276),(1360,6308683798),(1361,70126220951332925597876358),(1362,69823657410009289765077124),(1363,923341288241266833),(1364,936845491261546636),(1365,1040432681274720431),(1366,64382089111547529435299997),(1367,8560329705973257527431),(1368,68916557090809215412502669),(1369,16040730798),(1370,15089670863666976956420),(1371,7859159751647963676829),(1372,68726255534157),(1373,14646949005897947717636),(1374,130307430326404),(1375,5838921781),(1376,12027736550504988786756),(1377,56628540227631),(1378,17614360195764928077450771906454241284),(1379,56631426162767),(1380,8560320698774942154901),(1381,7248404528),(1382,88255311515560969450618884),(1383,131407277514886),(1384,981902380739747991),(1385,828762947890700311),(1386,139104932790456),(1387,68726859538480),(1388,55531042029576),(1389,1044961020786016365),(1390,130298906689604),(1391,6913015887),(1392,6912983102),(1393,6198786132583686111272),(1394,68915560935102388437680260),(1395,1139548160047677613),(1396,120410819035284),(1397,1121526065091354820),(1398,824251100920053800),(1399,972895731307823254),(1400,6678478045741919027240),(1401,9187519006128649724039),(1402,69520245219352135872135336),(1403,1153058409308528824),(1404,6308913231),(1405,262471701406067351385574752260),(1406,55531914567716),(1407,56631627522084),(1408,6493997087608401887365),(1409,14430150804),(1410,1035925232349929606),(1411,8449437547608159789189),(1412,7969961830873688367239),(1413,828762948696850567),(1414,1004389038701052044),(1415,52232909922324),(1416,222109738287157),(1417,16040583293),(1418,76171477247695828831363157),(1419,5704802357),(1420,1126026915805282482),(1421,118761551708293),(1422,64383048373767858728108166),(1423,548872),(1424,4026982448),(1425,574474002033427413438683201686),(1426,1139548161389797533),(1427,14497218767),(1428,1116993323036344440),(1429,113812205592726),(1430,47834259283990),(1431,5839020054),(1432,1071984270166999175),(1433,999914030134444182),(1434,70126147096801536703266948),(1435,6778675277),(1436,8744788132365077880980),(1437,14899937361),(1438,8188182583),(1439,1031442526463230085),(1440,423386197419933718),(1441,1153058409308528856),(1442,999917878962176135),(1443,1121518367436087431),(1444,14966300727),(1445,8560329705974935371911),(1446,1040453574143393927),(1447,9187523510829668032647),(1448,70126147164364328817426564),(1449,3691397142),(1450,3691421718),(1451,88859811269309687924940806),(1452,7047448954913349009544),(1453,8597029514596345782420),(1454,139102919516314),(1455,118761215467575),(1456,1376323),(1457,138554371571901),(1458,1121523315305283753),(1459,7382630441),(1460,68726725247029),(1461,563017029335531597),(1462,75264118773202451481403598),(1463,2474706531363081609369592224882694),(1464,91812442480648),(1465,70126220762173494038659208),(1466,1139548157295329328),(1467,17181687889),(1468,17180647505),(1469,126457663250599),(1470,8523224525002509721750),(1471,574468863360720706075104714918),(1472,9261094287950891630686),(1473,17181573215),(1474,846777347407683732),(1475,1031424932129874068),(1476,9334867750697129189524),(1477,981901280825409620),(1478,923324245609709713),(1479,16040706225),(1480,262470492037476332793527459884),(1481,140754200363221),(1482,71335183677961894102401192),(1483,88859848212345678522023959),(1484,1040457421293019305),(1485,9187437916045448609949),(1486,959366236768223379),(1487,68726724984891),(1488,76473782494091480386674850),(1489,981889732597473426),(1490,9445872513896787853474),(1491,9187518981388631351446),(1492,6789226070776596316262),(1493,8560068465856640852101),(1494,8449626711987856973988),(1495,26391030702085),(1496,56630687997974),(1497,136351858475049),(1498,8560329705974331129990),(1499,1139547610493149353),(1500,8389115949),(1501,139104999022653),(1502,8412674679794597789828),(1503,59928753053766),(1504,7674552679528794226821),(1505,309517956961044677848063229998),(1506,6913015895),(1507,574474002033391384641664237702),(1508,8560320698774741164228),(1509,1121523865061089449),(1510,17181638863),(1511,140754467790909),(1512,15906668685),(1513,2535571103424693533490597085741062),(1514,139104932921557),(1515,138003005079700),(1516,5369094183),(1517,100616656707691),(1518,7181320242),(1519,999917878961578119),(1520,127008090284179),(1521,2150185511497016057562679470309412),(1522,7382720599),(1523,60477300727830),(1524,382851053470777349),(1525,262472003526792244406432153644),(1526,119860794368133),(1527,1153060609606647981),(1528,124808865546388),(1529,1121522215793647785),(1530,41376846213812388173961582208885604374),(1531,117661570228375),(1532,17946728128607861300258957993254961196),(1533,252559716987521837668862312452),(1534,12876304794493026664514),(1535,123615875171915711308554261),(1536,1121523315305275561),(1537,71939646596753318401589398),(1538,1071983720276615337),(1539,8412679160296561352741),(1540,2028411816040115190003808122060806),(1541,262460819745340580137078677510),(1542,60478978646078),(1543,139104932782264),(1544,118478493701241618152095750),(1545,495452587550883862),(1546,999917878961954963),(1547,454892702778335252),(1548,140754468831411),(1549,130303739011220),(1550,32039965719555534293139522),(1551,549710667369995814319500083332),(1552,2028404386586195586886435954900998),(1553,8707908163811694452869),(1554,8188166223),(1555,37480611536681379444596802),(1556,103915929854108),(1557,846777347407683748),(1558,8560329705974398263431),(1559,262470492295739758674184388614),(1560,8389451838),(1561,1071983720074371111),(1562,76170886956420412948971652),(1563,47832917008437),(1564,6912925758),(1565,5369266217),(1566,117661570228361),(1567,454892702644117512),(1568,6913040471),(1569,335908),(1570,68726389776432),(1571,2535603289865899420823979452481582),(1572,46732801130504),(1573,3394583752918373408805),(1574,307041169708493864259031703618),(1575,6912786470),(1576,60480052453427),(1577,463901001410486280),(1578,56630687957060),(1579,1071984270166507591),(1580,60480052453398),(1581,116561924366485),(1582,247613398103503846055725809668),(1583,283753167957860360),(1584,819750800968704151),(1585,815249400095998013),(1586,55531914371117),(1587,999908530898452615),(1588,999903582089298055),(1589,7342533809698187034756),(1590,269902968825080357342314709038),(1591,6778429481),(1592,6912925718),(1593,972894630655205533),(1594,118761685950597),(1595,67103352950426848959185046),(1596,55531041947701),(1597,1035941177348726927),(1598,855784546662424742),(1599,8389492796),(1600,83020040822866),(1601,55531176370196),(1602,1319612968828518444),(1603,68726725238869),(1604,29140078370836),(1605,55531511930965),(1606,14430150864),(1607,8191322751510926254246),(1608,3221561380),(1609,490917101146767368),(1610,55531176370229),(1611,47834460241940),(1612,8389451831),(1613,68725584339012),(1614,68726255476821),(1615,8597119588787312271502),(1616,6308741167),(1617,17613609726801645310645872814238875652),(1618,7248412713),(1619,4161241129),(1620,74960337607122625086488617),(1621,68726725271643),(1622,1842020080779714564),(1623,68726724976693),(1624,1783486482448072748),(1625,855784546662424726),(1626,2150158270771006118243477641109550),(1627,2150158273491163044394182490865668),(1628,7305658333200229924999),(1629,6308732987),(1630,262473515126851682402793218114),(1631,16912310325),(1632,13429788191944442880044),(1633,119688268305299409180672066),(1634,68726725247027),(1635,1035923583082487951),(1636,104465954168995),(1637,1139536612424048813),(1638,47833319546887),(1639,2662693),(1640,1842018981268070406),(1641,76473302878739515617616004),(1642,6375989316),(1643,981897982156111924),(1644,855785096552456327),(1645,61027459145736),(1646,884783),(1647,9335178526560819060884),(1648,981897982156128310),(1649,1135026966690889852),(1650,1035947774888738918),(1651,75264155684703894810968198),(1652,101167217795220),(1653,981897982156013608),(1654,59243416400319521383055493),(1655,8560329705973324562598),(1656,7248150575),(1657,1040457421158785193),(1658,2028404387190916764624879892971526),(1659,1819512527668027438),(1660,1135006070466060309),(1661,1044962122310992038),(1662,47834259185671),(1663,56631627382820),(1664,1153058409173942441),(1665,1153060609606844638),(1666,1026919677798555669),(1667,76473782489586229746761873),(1668,626466273170921566891439997076),(1669,81920394960978),(1670,5131868102424439727948114179457157),(1671,792729751416569992),(1672,69217755492009345446109236),(1673,47834460512276),(1674,9334836216703174738065),(1675,1031427681043259561),(1676,105015642783906),(1677,1022421581367271590),(1678,51682885673015),(1679,126454307201086),(1680,824244503850303620),(1681,119860593524892),(1682,1153060608666869925),(1683,55528894382125),(1684,9298140912781171499132),(1685,8523224525002711048342),(1686,9334836222201068494996),(1687,10847144917140509089798),(1688,6789194545579406163977),(1689,51132458647620),(1690,1117015317765783672),(1691,1476558855),(1692,1121522215793655977),(1693,5838635015),(1694,761166616981053461),(1695,1117012568382251128),(1696,32039855016569794759639046),(1697,138555109916880),(1698,8187789359),(1699,6420241645857810899091),(1700,69823915520285844989608071),(1701,1153057858411724895),(1702,9298276023519174172727),(1703,12012937238),(1704,109407715909714),(1705,9335119980315284979874),(1706,999896435800588430),(1707,70126147164364328347664516),(1708,8560320698774942154884),(1709,1044962122310926447),(1710,8560329705971109543998),(1711,626467786025566783427304521860),(1712,1044962120431878255),(1713,9298185902040080334868),(1714,262470492369526738817313333252),(1715,70126220762169095992148113),(1716,1135007169977704501),(1717,5050884547584520040735457749409814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2694903,get4 s2694903 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2694903 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae431e801d0d75 0x13841808cd91986 0x17c43c389330cb2 0x2e9c3db808d0c7e) (w 0x35ac07e8101020a 0xa9468282c69ad7 0xcec15e8d6b0ee6 0x2afc3b94d6b811a)) (q (w 0x272c3df8d6b061a 0x2b6a4e5cb15011a 0xfe44788adb8712 0x42467a4b158676) (w 0xcec1af8b550216 0x7446734d6b854a 0x17326b7c50d1adb 0x1b2c00e86470552))) (q (q (w 0x43c08a8b9907d6 0xeb41d783b5197a 0x17c4288897d0926 0x133c268845101fa) (w 0x1144596808d0c7e 0x306c2ca4b2d81fa 0x2b24298852f0826 0xb2c3ba817f0a1a)) (q (w 0x11b437c889d12fa 0xcec2ae82bd08a2 0x2345968b5501fa 0x235c2984b2d81fa) (w 0x2c562f88b1491af 0x5dc0ce8d1910d1 0x21a6046855d162a 0x1dd40bf850d11ad)))) (q (q (q (w 0x11444be88d78596 0x30bc1fc4b158676 0x17c419d893309c2 0x235c65ec63f099e) (w 0x227458a8101020a 0xaf40f084511ad6 0xf74046833b0a22 0x2cb443488d78aba)) (q (w 0x1f1a434c6351396 0x122408a8d6f18e2 0x2d543be4b1581fa 0x2c5604680fd162a) (w 0x137c596cc2f08e9 0x25a4228893309c2 0x16645d88101020a 0x1e641868ba70f8e))) (q (q (w 0x35a40468b1501c6 0x272c046863510d2 0x25a64a3838290d3 0x272e08781150d7d) (w 0x195258ac37f029d 0x11d2617c4d1099e 0x112c37645158a2a 0x2f3427387811ad3)) (q (w 0x35ae25a850509fe 0x29346b7c369060d 0x11b46b54d7183a2 0x1c43484891ad7) (w 0x35b608a8d6c9ae7 0x1eda6bac55d0e71 0x4040828ba7197a 0x1e1c3818bf501fa))))) (q (q (q (q (w 0xc3407184511906 0x21a46b98d75011a 0x32f664a808c97eb 0x35cc3f388d70ee5) (w 0x2fd465e808d0676 0x2fd6186881291af 0x35de2288d751ac5 0x1df43f3836f186d)) (q (w 0x23407188d71aee 0x1e12434cd7310d2 0xeb46b048d791de 0x137c2fb89329ac3) (w 0x18842c487809ae7 0x11d462684729aef 0x35e614c8238989b 0x190c11b4d7b8536))) (q (q (w 0xb1c60488c29afb 0x11445964c0981c6 0x137c6264d7f8202 0x11446c1c4e11b03) (w 0x38c3ca8d858c0a 0x361e046800710d2 0x7842288c0908e9 0x1e5465e808d01c6)) (q (w 0x302600381050202 0x17146b889330f89 0x41c3bd8c090546 0x32f43de87db01fa) (w 0x1cb2604c0071b0e 0x23942aa4d8790b2 0xd661ac835c9b13 0x14121aec331029d)))) (q (q (q (w 0x18cc6044d8b896a 0xc345d34d8d90d2 0x363e22386a6974f 0x1eda6c8c3730b7d) (w 0x30246ba8bf5192a 0x313264ac08d1b1a 0x18142288c9507ba 0x21a469e84df09c2)) (q (w 0x41458b8b2c9b27 0x137c6c98bb10202 0x34f4046845109c2 0x17f41a8861e965b) (w 0x17c00a823111c6 0x339c1e088ef0506 0x16240f989370a9e 0xe2457585310b16))) (q (q (w 0x156c228848908ea 0x32f43b9850d1026 0x2cb43e98c950eea 0x21a404682bd08a2) (w 0x21a669e8d8d1812 0x21a64348abf0119 0x1c0a3f4c1850fd1 0x2392596c70515ee)) (q (w 0x10fc42e4c9580b6 0x2a8a65ec5a7087a 0x9fc49b4d3d92aa 0xa4a6c6c5ad11ca) (w 0x364e47581ef0cd6 0xba445281e5024d 0x7960718107054a 0x33824adc51112b5)))))) (q (q (q (q (q (w 0x2f3c38d4d9589ce 0x26f445c471b8596 0x26f61f987b89173 0x6b2467c8cf0471) (w 0x42c2484bcf84a2 0x365e2d086548217 0x334e2968cd30a61 0x209a6ccc05d0aa1)) (q (w 0x2740584d9b84f2 0x58427387fe9b3b 0x75c46747ff82d2 0x88c3f348cf860e) (w 0x29343974223914a 0x233e68c88ce9b3f 0x8e26d0c11511c9 0x924297417182e2))) (q (q (w 0x17f43104da3972a 0x35860d88d609b4b 0xa726d3c0831a31 0x9de05c80b104ee) (w 0x8e42d680831b39 0x346436f4d9d9566 0x36ae3218cf69b53 0x5c26d6c5ff1aa5)) (q (w 0x5c6310858b1a32 0x2e526d7c5890c35 0x1f6a6d8c61b0b9e 0x10143624db3820a) (w 0x36de1d68aa29b6b 0x1e226dcc0091a79 0x15dc2dd4dbb881e 0x89c4138b950b2e)))) (q (q (q (w 0x2cd22ddc50d0aae 0x5ec0068b19074e 0x36b43114b358aae 0x186a6d6c8590c3e) (w 0x1f4c3db4dbb9b76 0x363402f88e29b7b 0x15426dfc5a7126e 0x26c05885d7187a)) (q (w 0x141437283070bca 0x103c6d48d1903ae 0x96442c83ed082e 0x1cac30d861f0f12) (w 0x140422486e48bcb 0x163c3114dc189da 0x35ba6e1c8590472 0x371e6e18dc583ae))) (q (q (w 0x17f42ff8dc114c2 0x179639585e50ba6 0x1dcc2f280fd024d 0xfcc244807303ca) (w 0x36fc41341e588a2 0x2fbc42c8d1903ae 0x155c6d7861f166a 0x169c08a8d8c8bcb)) (q (w 0x75c1b48827060e 0x357c6694b358aae 0x334a6afc00d02ee 0x16244728009074e) (w 0x209c6d889370b4e 0x357c6d6822703ae 0x155c28685e90622 0x796244846d03ca))))) (q (q (q (q (w 0x7ba669c3891999 0xe242988d8d82fe 0x155c228807308ea 0x23926d8c2970a1a) (w 0x16b42a7854d03b6 0x162c69288d49b7f 0x7946d887029a4b 0x36f20f2c45107e6)) (q (w 0x18143dc87871b06 0x35fa6c1c45107e6 0x13846bfc4df020a 0x1cbc6d8c7d312fa) (w 0x36f6228871d0e66 0x1e2c17e83310931 0x2fb401544998f82 0x58409786e70d96))) (q (q (w 0xc1c13e827303aa 0x346424c85d30bfa 0x1f4c6d987db01fa 0x97c1138dbd08a2) (w 0x11443e98d1d0eea 0x36ce2288c4c8933 0x126427084df163e 0x18140398dbd1b5a)) (q (w 0x12666c1829713ce 0xf5408281011a81 0xecc0398bb1163f 0x1c143e984e109be) (w 0x1264228829713ce 0x17920f2c0e303ca 0x17a41888b350ba6 0x320c3a485571b5a)))) (q (q (q (w 0x794388848908da 0x1d2a24cc1e50dea 0x1d3422884991b62 0x18cc07181e50e82) (w 0x36b42e98b3483cb 0xc4437b84998bca 0x256c3af85570bd2 0x18cc38a848908da)) (q (w 0x34743aa45e583ca 0x2e3c13985551a12 0x2c3405880b5187a 0x1fcc276809b010a) (w 0x110c28086d909ba 0x122439688591422 0x231c28880d70e2a 0x30f405b495b8c66))) (q (q (w 0x24dc2d382850db2 0x75c4138d9b0886 0xc444638dad0b76 0x256c3af85570bd2) (w 0xa5c38a84890bca 0x16ee0f2873d0c66 0x14042f2c44316cd 0x1f2c3b087d309ba)) (q (w 0x79439e86330b76 0x166c10041e588a2 0x346452e8a7e8403 0x256e59385ac8b77) (w 0x5c452ec5d31701 0x3f46d4822714ff 0x1ef439b83170fb6 0x1c2c22883f30662))))))) (q (q (q (q (q (q (w 0x2240fb4b2783ca 0x11aa0fbc08b04a6 0x11d2069c0d30992 0x42c3ed81090de2) (w 0x14dc593877b054a 0x1d9c6c28451084e 0x4260f287c90f2a 0x361408487d30f89)) (q (w 0x7943ca87c908a2 0x89c1a78a7e8213 0xc5c3ed80fd1b52 0x11441f987bd0e6e) (w 0x36040f2870b03ca 0x11443ca87c90c0a 0xcba085c1e5084e 0x132615b886501a6))) (q (q (w 0x8da035c06b03d9 0xe2c34a8ca71912 0x1f143e984df08ea 0x4243c8877b0216) (w 0x1e543e48451084e 0x4260f287510ece 0x42e0f2876701c6 0x36b411c861303ed)) (q (w 0x7de28685d31b8a 0x3622378c1810cf1 0x29605280a1050a 0x20fa0fcc27303f1) (w 0x12b463a483f8562 0x2c9e1848d2a94ff 0x2db2421c37d1085 0x33a44884b35895e)))) (q (q (q (w 0x1bf654886fc9223 0x20325b6cce910c5 0xde4613437b86f6 0x20362b38bc286f3) (w 0x8025c0c56718d9 0x9f405242018ad2 0xb5616882d4814b 0x2d5a4cdcce91335)) (q (w 0xd8c53a4b57800a 0xabe0e882ae9787 0x34320b6c9e702d9 0x28e45f14c27801a) (w 0x2f8e1a688189473 0x14ac58e80091579 0x174c31085d9090a 0xd3407982df05b2))) (q (q (w 0x1c5e38b8720963b 0x34220b8c85902e1 0x159c5e9472182fa 0x2c2e0ed8b0a97a7) (w 0x3e468c80c50601 0x228445e82d9034e 0x346207cc2b10616 0xd344eb4c6d834e)) (q (w 0x2284293862293af 0x320c3814c75869a 0x244c185855713ae 0xc2c5964d098c66) (w 0x137c58f4d0d8a22 0x34341d987d312fa 0x31d414b842713ce 0xc2c4898d090abe))))) (q (q (q (q (w 0x2c7e319807308a2 0x169c280842f0a99 0x16246708d0989da 0xd344088dad0c46) (w 0x155c37c850d0e32 0x35fc4be4d0d8c66 0x1dcc68687750fa6 0xf743bb84271906)) (q (w 0x2c7e4748451163e 0x346417f81b1134d 0xf3c0f749a78696 0x14c42bb817f194a) (w 0x343614b83890a5a 0x1bd2695cdb50b79 0x18cc2f4855713ae 0x35fe58f873f0616))) (q (q (w 0x3e26c0cc830e91 0x17a46c08c75134e 0xac46bf874b0c66 0x1c44236873f0616) (w 0x112467540f9963e 0x204431185010b12 0x1b5c37a89a7869a 0xfcc3ed874909ba)) (q (w 0x3e43198451020e 0x23207cc1e5163e 0x26f44344b1f8ec6 0x31d63dc8868937b) (w 0x2ede4348bb70eed 0x26f6228855d1379 0x26f45db8abf163d 0x2ede26f8d40937b)))) (q (q (q (w 0x84a4dec9bd01f1 0x320c63a4d7f8c66 0x3e607c89bd1afe 0xc1a4dec1d11645) (w 0x139c69a4b238ba6 0x1f24604810898eb 0x10e45fb410981f2 0x35fe12385b89a6b)) (q (w 0x263e68c898f111d 0x1034183815b09f9 0x14cc3cb83a703b6 0x53c0a681a701de) (w 0x184c0fb82390ffa 0x37140b88dad0bfe 0x1f6c3e280fd0a1a 0xac439b84510fa6))) (q (q (w 0xd342368489096a 0x320c3de877b0e16 0x59a0fbc0f90212 0x4cc5d081710136) (w 0x112422587810bfa 0x1bb40fb84dd09fa 0x320c3de84b50e16 0x42439b846d0912)) (q (w 0x42668e80f90ef6 0x181408484df1b65 0x3e421387950f92 0x80c2238c3a81f3) (w 0xd144a241099a1a 0x1edc1c7861c83ef 0x3f411c8aab12fa 0x19c43181f71182)))))) (q (q (q (q (q (w 0x35c228830b0562 0x79415e863301f2 0xd344e98a4e80cf 0x19c37c41f78c66) (w 0x3e406b81e503ee 0xfac2238a1080cf 0x1f6c66884df0407 0x1c1c381842719fa)) (q (w 0xb841ee8451020e 0x7dc37a80d703ee 0x79407c806701ae 0xc2c621873e80cf) (w 0x293c2e982d902fe 0x7de3198b25069a 0x218c07e8c711659 0x7dc37986f90616))) (q (q (w 0x7de288863301ae 0x5400c8a9f1545 0x187617086331a12 0x1374431c4490a01) (w 0x6e467287db0dce 0x41c30e835f05d6 0x2c942e885cf1022 0x13744d3461d8c66)) (q (w 0x41c30e87db0dae 0x6ac2c485271b5a 0xd34527862302ee 0x137c084461d8c66) (w 0x1c1428685570fb6 0x41c383807312fa 0x1bd417083dd08a2 0x3e406b81f70c3a)))) (q (q (q (w 0x1882033c06703ca 0xd34392814f1172 0x7966aa885c8213 0x35c385834d1951) (w 0x19c3a8829701f2 0x19fc3f640678216 0x38c58f80668217 0x29043dc40f981f2)) (q (w 0x204c43485690f82 0x3e418786330426 0xa3c21540f980ce 0x212c37e41f7852a) (w 0x18762d388e48427 0x3e43e48c0900cd 0x3e61b788ac80cf 0x13fa37ec40d074d))) (q (q (w 0x1c033481389ce 0x212c4fe823880cf 0x22e62e7861e915b 0x30824a2c2831499) (w 0x1c6a4d3c21f0666 0x64404b471b830e 0x12424e9c5130596 0x2f543cf49fd820a)) (q (w 0x293e0338c6f0f7a 0x2c7e3a88bd50e89 0x293c3b38bd50eb5 0x2982527c067163e) (w 0x14145e686a11026 0x31bc3cf84b30c66 0x33aa592c56300ce 0x14145e686a11026))))) (q (q (q (q (w 0x1d443a284b30c66 0x1b32592c067164a 0x1a843f94b2d821e 0x12cc319850509fe) (w 0x2c943b3875b1813 0x1e22527c067149e 0xeb45454b258bfa 0x18cc24c86fe9517)) (q (w 0x155c286876f1abe 0x19c2448bd50933 0x1542654ca4f0aae 0x209c2d38da91b42) (w 0x14346d68d2503ae 0x34262ec8aaa99fb 0xe8c07884851a5a 0x343639b8da91652))) (q (q (w 0x1e0468ec44909f9 0x53c1ce847d18ea 0xd3c0418da50a66 0x310c0bf8d0d0b16) (w 0x1e9c28686ed0e16 0x32a418b877b00ce 0x155c58f447d949e 0x293c033847d0ea2)) (q (w 0x1fc607587f088fb 0x23b4527c039090d 0x5e41814ca98746 0x34242424d0d82f6) (w 0x364c15382c89a13 0x357e0eb82389aab 0x15dc3c38cdd1b55 0x174c1ba862102e2)))) (q (q (q (w 0x6c4182830306ae 0x7bc0f68185030e 0x36a4113829711fa 0x332c1814d819a1a) (w 0x7b40c381b10e06 0x36a46c0829703de 0xd846a24d819a1a 0x17140c280971b07)) (q (w 0xb1c16587070df6 0x36a46c08331069e 0x177418b8d0d1912 0x3f409181010e9e) (w 0x25fc0574d8188fa 0x18840b8824f0ac6 0x25418185d30bae 0x3c43668d8583b6))) (q (q (w 0x240c1a78083029e 0x36a436c86f7044e 0x3f46868d810eb6 0x11f42ee831700ce) (w 0x368655588589b03 0x53a6d8cd0d1b51 0x24a26d9c07f01e2 0x361435b4d819b02)) (q (w 0xd3c041814f01e2 0x17746d48903044e 0x2fb40584d858e22 0x5246dac13302a2) (w 0x49c03f80f100ca 0x1bd46c280fd15da 0x19c6c087450dae 0x11f623e85dd062e)))))))) (q (q (q (q (q (q (q (w 0x1c3a6c0c0730e7d 0x33745ec870f880a 0x19a411b81c906ea 0x32b431d86430d8e) (w 0xa5c6aa81ed030a 0x32246c081270202 0x1cfc3aa87770e9e 0x11f629b847d07ba)) (q (w 0x3556276809d02d1 0x36062c4839d0a65 0x3616122823d0b7d 0x8e26decb8f0429) (w 0xa3c4e94dc184ea 0x2fd63198bf49b93 0x153c3c28dc511dd 0x74430f88b90ba6))) (q (q (w 0x143422587889b97 0x37364de85010b9e 0x216404282991551 0x373463a844b0e16) (w 0x15526e6cdcb0dda 0x1e042808ab3085e 0x2c8c6e28d190b1e 0x22e431185d30bfa)) (q (w 0x31d245cc7370c3e 0x22e42e985ff1b8e 0x31d245cc7370c3e 0x371e4c78c9f0896) (w 0x37365fa87371b99 0x1c2a5e3c1d1178d 0x1e241cf848501e2 0x2f1c2e785d50a1a)))) (q (q (q (w 0x12246e681151652 0x37360338bf50f4e 0x22e459480f10e59 0x22e603387a70e16) (w 0x20a26e7c4470b6d 0x26c1b487371b8e 0x1fc03b80ae9b8f 0xa6404d8dc71652)) (q (w 0x1bb43858859069e 0x7446e685591172 0x2f1a45ccbf50e6e 0x74400480f10e42) (w 0x175c4988dbe8e43 0x263c1838d5509ee 0x1e5c50b80751a32 0x1cdc0e889030e42))) (q (q (w 0x1bb43d384890e16 0x154a390c06717ea 0xfb449885ad11ca 0x188458d859309f2) (w 0x1dc2e785d50a1a 0x4545948bc71756 0x74424486ed0e42 0x36fe0338bf50f4e)) (q (w 0x1c2a6e6cab30a9d 0x2c6c27c893110b2 0x2ca45e380770baa 0x36fc3768721022a) (w 0x2fd43d387370912 0x13dc64f472180ce 0x285c04a8da9131e 0x2c8a6dfc7970dda))))) (q (q (q (q (w 0x53c31080891a32 0x240c6df80f10e4a 0x1e9c39b81d10e16 0x36fe0338bf50ab2) (w 0x53c310803717ad 0x1c2c6e8c0f10e4a 0x15643d38dbf1652 0x371a6dfc06717ea)) (q (w 0x1c2c39b8859069e 0x36fe5fa8dbf0dda 0x1c2c6e3c0f1184d 0x1bb46df8b2900ee) (w 0x19c5fa87a70e42 0x156c5ea47219172 0x1c843bd876f1173 0x309a390c47d00ce))) (q (q (w 0x68c4764dbf80ee 0x173c4de4dd38a1a 0x37560a6862102b6 0x1e140bf84391b79) (w 0xa8c2eb87eb0592 0x10245f54dbd83a2 0x23646a2851f0a36 0x147e2e285c9057e)) (q (w 0x33746068be513bd 0x32b431e86750b42 0x144c199851f0e62 0xdd24efc1050202) (w 0x277e08289df1b92 0x154c0a78c6b0299 0x36740418bab142e 0x277c09380651a32)))) (q (q (q (w 0x35c41ab83670f3e 0x1e8c3bf83071b8a 0x31ae39181d10dfe 0x1e144bf80770705) (w 0x31ac2eb82b91b7a 0x1b92635c6e10e46 0x188450b85770a36 0x13744de85cf070e)) (q (w 0x37262e482bf11b2 0x1b9437486dd13bd 0x2e42e78dcc9baf 0x85412a82530c42) (w 0x1c0a6e6c29b03a2 0x376638386fb13be 0x1d45e383871206 0x7442448bab1b9a))) (q (q (w 0x1ccc4ef872a9bb7 0x376c68c8ddd8e3a 0x35c41ab8dc51bae 0x7440338c6b060e) (w 0x93c1268dd49bb7 0xb2c6e482c89bab 0x37446ea821502fe 0xd5c6e686d11206)) (q (w 0x235c2a74dc983a2 0x372468c817d11af 0x35c46ed812700ca 0x74463583071b8a) (w 0x25fc5e34c6b80ce 0x21626dec5d71b7a 0x1940938dd91bba 0xdd40bf8289042a)))))) (q (q (q (q (q (w 0x31ac1ab83310596 0x7441838dc51ae2 0x35e2635c4891b7a 0xe40a682150262) (w 0x1af45d58c2700fe 0x35e637f86e10e46 0x37261c383830f09 0x164c5f684170161)) (q (w 0xcbc310813b02a2 0x2c0410a413b8bfe 0x4ec11c82990136 0x374c6e886d11756) (w 0x43c08a81d11b92 0x5f411788d68277 0x66c5b9415183a2 0x43c6e482f31a32))) (q (q (w 0x4ec6bc419b822a 0x66c087811503a2 0xa244fc85528277 0x124c10a83ad079a) (w 0xb1c16585cb02fe 0x49c032813b0662 0x7440338c6b01fa 0x4ee0a884891b7a)) (q (w 0x12120a8c9451809 0x238c0b084130282 0x1fac60c8785050a 0x34646e285d70bb2) (w 0x1bdc0e8834f10b2 0x1b62197c7151b96 0x1b3403286f71b8e 0x3f408a810f024e)))) (q (q (q (w 0x1b3450b86d88b27 0xc1c6b88d191ba2 0x235e481871503a2 0x13d43f9841308fd) (w 0x175c2ec8621137a 0x120246bc8d70ba6 0xa1427a81610282 0x175c2ec87eb137a)) (q (w 0xd3c42c8d190b76 0x1c540e888d70c32 0x1d6c2c9832f0dee 0x271209dc0670276) (w 0xa9c28f432f99de 0xcba28fc2cb0592 0x4ec23e432f8b9e 0x20c5ac814c8277))) (q (q (w 0x3464106820f10b2 0x74418383031b8a 0x13f40ac80b08b27 0x1fc0a6813317da) (w 0xcc468380fb00ee 0xa8c2e982b9058e 0x251603f8db491af 0xcc442c825f012d)) (q (w 0x1a403f8945029a 0x49c35e806500de 0x164c07e8115021e 0x1bfc28986e111ae) (w 0x1e8c391879f096a 0x5246bc5590efe 0x370c2fe89c50782 0x18a580c8590c3e))))) (q (q (q (q (w 0x5342ed81570a8a 0x1884392825b08f2 0xf04045801488f3 0x17f430989c504ba) (w 0x190c22780c28a8b 0x33dc23f8129057e 0x33741d4814d13a6 0x11e42bb858f04b6)) (q (w 0x8458085450c42 0x375c020851f024e 0x1b9436786e90dba 0x240c42c85931ba2) (w 0x8241b38dc50ab2 0x8ec181820f041a 0x74418383571a32 0x4a667b89d28187))) (q (q (w 0x4a414785a104e1 0x19b432581c70122 0x16fa048c6430c7a 0xf341b989c51776) (w 0xaa424982c7075a 0x1a40e3c09108b2 0x277c28f81270042 0x1bec38184270413)) (q (w 0x346411d80c30e0e 0x78429b830706ae 0x49a061c1d10ab2 0x34644ef829b1a62) (w 0x362215fc35705da 0x1ffc04d80950b5a 0x1c0c36882bf1aaa 0x74424487070df6)))) (q (q (q (w 0x2d46eb42bf8bae 0x11fc0ab812709f2 0x8441d4814d00ca 0x3464127858f04b6) (w 0x8462ec835705da 0x13d427c89c7131d 0x16c05289dc88f3 0x11e40b486cf0146)) (q (w 0x844182820d041e 0xae42eb81d10912 0x156455e847f09ea 0x187c15f8dd10bb2) (w 0xb24198817f0c42 0x30c15185d3058e 0x27e42aa40c38ab2 0xb1c1d683cd06e6))) (q (q (w 0x24422c82a90926 0x147c093819100d2 0x109c289835713be 0x1c74399872b060e) (w 0x14dc061817b02fa 0x30e2ac81d103c2 0xf341b989c516e9 0xaa424982c7075a)) (q (w 0x109c29b809108b2 0xd841b789d28423 0x1bc03481c7057f 0x1c1c38181c7884e) (w 0x271223cc1270a6e 0xe0c2ed8069057e 0xe1c1c286b50d76 0x97c03489d28a3f))))))) (q (q (q (q (q (q (w 0xcc442c86e50dd2 0x147c0788dd1184e 0x194087811503a2 0x1ccc0e3872a8a3f) (w 0x8420e3c1270a6e 0x374435a86bb00d2 0xb24198836f0042 0x71c28f82a3058e)) (q (w 0x43c0938b2f08f2 0x235c06180fd022a 0x15642ee81e10912 0x19c390847d03a2) (w 0x144c29b82088187 0xdbc16341c7884e 0x11fc27a898e8413 0x187c3668abd142e))) (q (q (w 0x240c38a8dd10c42 0x83c0a180ae8423 0x20a414c809b02c2 0x1764108885906d2) (w 0x1c542ac85930ba6 0x1b340328dc68423 0x3f408a810f024e 0x1d6c36c86f70422)) (q (w 0x4ec23e80670186 0x115c2fb84c28187 0xfac2bd8dce8277 0xe4c40d421197ca) (w 0x84223cc1910e62 0x63432380970b42 0x25e16382cb0552 0x1e6c22b8b370d31)))) (q (q (q (w 0x10341d444c38922 0x2ec07886c88a3f 0x71c04881d3055e 0x49c37c8069057e) (w 0x1ddc1ee81e10a6e 0x1dbc213877308f2 0x71e2ac809180ce 0x41415fcd7d13bd)) (q (w 0x1ddc1ee81c70202 0x15643b9851308f2 0xaa46a28daa838f 0xb2c164836f0b8a) (w 0xe040758d2c8a8b 0x5fc2988d671a92 0x14345188dd30a8a 0x1b6c03780690122))) (q (q (w 0xf7409386f900ca 0x1dbc0e387770e32 0x11e415f409180ce 0x414080877707ba) (w 0x2dfa15fc7730a26 0x153c2a88cbd171e 0x136c095813a8a8b 0x196c351869517d6)) (q (w 0x33742df8cf7088e 0xccc1b986210aee 0x19c30283310672 0x4ee07586c88257) (w 0xaba26dc4890a89 0x1be426d81d30276 0x143407e80670ede 0x1dbc04882bf1ba6))))) (q (q (q (q (w 0xc4c3aa81c700ce 0x11f439080c30bba 0x30e08a8dc48123 0x2dd209dc0751971) (w 0xb1a0e3c33106e6 0x346c2aa42bf854e 0x1f841d6859706ae 0x11f624884951012)) (q (w 0xbac4f98b6f14e1 0xb841ee89bf076a 0x26fa26dc1070fde 0x41c5f3859718ae) (w 0x136a2a2c1070ae6 0x164e0f0853706be 0x11645fd464b8122 0x11645ee86708cb7))) (q (q (w 0xc640e28bfb0cd2 0x99c01081f10486 0x30dc1748a710f22 0xb841ee82a5102a) (w 0x358440446dd820e 0x1cc607586cc8e43 0xa9440a8a650db9 0x23a439e481b820e)) (q (w 0x14dc3258a711036 0x3ac47a40918122 0x206e2248b8a8c97 0x2d0424883650cb5) (w 0x41c17083dd0fea 0x20a619c87908cb7 0xc4246bc04d0929 0x32f42d648f58ab6)))) (q (q (q (w 0xdd40928cda938f 0x188c2bb85230586 0xeb41ea49f98712 0x1be40e889c5024a) (w 0x11345f683a894cb 0x2714580c40d085e 0x29941a7812d0a02 0x1214316838913f2)) (q (w 0x17442f785ff0bfa 0x1444681851101ae 0x2996215821093f3 0x29925acc7070df6) (w 0x12141c488a714e6 0x1384288878d0ba2 0xd84314835b1a06 0x144426e80d713f2))) (q (q (w 0x17bc6ae4a659a4e 0x1bec51c4b6f8b9e 0x2a3421985549473 0xd3c2068b01025a) (w 0x28e4580c72d0a02 0x138426f84dd06c2 0x17f424289f90a22 0x13742e785d10bfe)) (q (w 0x144426e8d0301ae 0x29942e482a70582 0x17f4580848493f3 0x36ec1a385cf0ba2) (w 0x1c0c51cc5010e5a 0x2c0600a88e494cb 0x4b41ce8551085e 0x17442ff85fd090a)))))) (q (q (q (q (q (w 0x29325b9c5590a1a 0x26f25bac6f91852 0x14345cc8bc700be 0x356c2db49bd8ab2) (w 0x15dc5ba8347025a 0x110c5b9861f0c36 0x15642868d250a02 0x153c21c8b0096e7)) (q (w 0x1214096839d0aa2 0x14342e885ff0bfa 0x2dcc5324b018ab2 0x24406b848914cb) (w 0x27e604889f909ba 0x174c2f78a8111bd 0xadc46f4a818b9e 0x104c1a885ad17e2))) (q (q (w 0x1e2412c8c2907da 0xd46540861f0c36 0xda431785ef1749 0x1bcc0e8835106ae) (w 0x29ac54043518df2 0x35442aa48df8bde 0x18ac57d859708ae 0x13b4670842707fe)) (q (w 0x17f446f83dd0eee 0x1242540c5cf0bde 0x2dce242844f023e 0x2a0430d87890826) (w 0x1cb41a78347025a 0xd1e06b80df1472 0xd4606b851106a2 0x202a1a3c3470e05)))) (q (q (q (w 0x2e6460283ad0b2e 0x202c2768d949017 0x34945328b011b5e 0xd441a385590a1a) (w 0x27e4244809101ae 0x1a5422385bc868f 0x6041ba82370c52 0xa5c03981ef0586)) (q (w 0x137c37a87070df6 0x1c446d0435189c2 0x1cb419887430e7e 0x1cac5558d868e87) (w 0x12141c487430ee6 0x27e668185d10ba6 0x1c4439f8aab1b59 0x110c540cc3b14cb))) (q (q (w 0x174c24283890a02 0x18942db4b758ba2 0x5bc47582c10b9a 0xed431d86430cd2) (w 0x113c532888700e6 0x36406f85370bb2 0x33f439f42c18a22 0x14945408c3b02f6)) (q (w 0x122416084850712 0x35c5ba861b0aee 0x229c26e85010886 0xd444fc84dd09fe) (w 0x1212160c4dd01ae 0x18962e885fd151a 0xb0618b82c10121 0x24640d8811f08f9))))) (q (q (q (q (w 0x1be4475c6f5052e 0x75c07e847c94cb 0x1c4439f88591b62 0x1cac2dd4a81869e) (w 0x10543a18b0d0ee6 0x189430b84850712 0x1cb41a785d10ba6 0x61c6c9462589da)) (q (w 0x1dcc082812114a6 0x2c342278db10922 0x1e242098417090a 0x14dc54086250c36) (w 0x35c396834f14a2 0x189606b8a6513f2 0x2dca3a1c297187d 0x110c06b8c3b0712))) (q (q (w 0x2dd430f8a810a02 0x641c0478981ae 0xe8c1ce83fd002a 0x338407e8da893f3) (w 0x36bc5f7849107fa 0x27e424285d1089e 0x35c3c484ed09ce 0xc5c1608a650c4a)) (q (w 0x3712160c3470122 0x103c2088c19161a 0x36bc39688591b16 0x13b427388df1716) (w 0x1c8c2448a0109ba 0x11f21a3c1d100ce 0x7b40d8811f1a96 0x1d142448297024a)))) (q (q (q (w 0x1dbc37f8347062e 0x24406b80670582 0x3f41a78db08583 0xd1e46f847d0c3e) (w 0x16b42aa8a2517e1 0x2e404e809511ca 0x83410781d1193e 0x13e449183d88c4b)) (q (w 0x2fc43c2472d8886 0xf641eb8389075a 0xf541c48bf08f13 0x191c02083b5178e) (w 0x12243c4844707d6 0x202c26187028f13 0x32da491c6fb0e0e 0xe361ec83d7071a))) (q (q (w 0xed424989c107a9 0xe3422383eb0c8e 0x122409289bd0e06 0x1c1c06c80df01ae) (w 0x248c26e84df0df6 0x248e06f8427023e 0x18844e0c3a917ad 0x3744392814f0116)) (q (w 0x13a392c8591a5a 0x191c04981c3076a 0x111c1f5864d0cde 0x97c49886e5071a) (w 0x1b54392404f83c2 0x1e24107804f0c4a 0x18b2049c5370912 0x15b42b489e706e2))))))))) (q (q (q (q (q (q (q (q (w 0x24e39680928387 0x26f427084df0386 0x3722312c4dd0912 0x2cbc312464d821e) (w 0x37c06b811f024a 0x24a312c92301b2 0x115c1d684251732 0x124424a880906fa)) (q (w 0x36406f811f024a 0x248c3128a5101ae 0x121401883808127 0x13c66c85d90572) (w 0x14dc39283691556 0x176c1da896e884b 0x52c1f586150c8e 0x33241c68153088e))) (q (q (w 0x5ec0be8ba90e56 0x70c597872d084a 0x37c29b811f024a 0x26f427084df01b2) (w 0x248c06b848909ba 0x54439241c38126 0x36c41828ba9044e 0x24c0e1847d01fa)) (q (w 0x248c0e880d70a6e 0x2142318bbc8127 0x1d403b80b50d92 0x1b6c027809b0532) (w 0x35c39281250e5a 0x47c38c80d901be 0x137c37c877707ba 0xeb4220404f89c2)))) (q (q (q (w 0x59c00c84930506 0xb1409781370b96 0x2d40bf86c9010a 0x24c414c8d6700ea) (w 0x4ac39686db0136 0xf7406c80d7024a 0x138426e86f90eee 0x374c5188b011a5a)) (q (w 0x1224027850d0ab2 0x47c38c80d70a6e 0x15642a9404f8df2 0x130c1d685970ee6) (w 0x13c21384951012 0x1be4189811f055e 0x35c04983dd0eee 0x13e04882c101be))) (q (q (w 0x454049c61d0aa1 0x2aac4cf85d70fd6 0x45403141c383ae 0x1ec1e080a303b6) (w 0x22404189f90702 0x17f40a7864b090a 0x5c442c8d2d0ba2 0x12141d183808113)) (q (w 0x267c2ec82b9022a 0xdd2044c0891556 0x4941ab81ef0586 0xabe3888cc9052e) (w 0x2242b181c30e49 0x12241a882af0113 0x1c920e1c4dd01ae 0x121c2ec89f91556))))) (q (q (q (q (w 0x13d427684e70902 0xabc47583138112 0x2440e180d70912 0x10242dc41c3862e) (w 0x1e6c666862917d6 0xd6c11b86750c86 0xb0c0c0837506c2 0x47c14b812503de)) (q (w 0x70c1ee87770e7e 0xb0404880d901be 0x4941c6404f809e 0x13f44de84430f3e) (w 0x37c24484dd09be 0x109c3d1877f01b2 0x202c261879e8387 0x122425a84270386))) (q (q (w 0x1e8c3bf811f01be 0x16e20e1c09100ce 0x18a45f58b67080a 0xdd423e836106b6) (w 0x7b416181810362 0x1d1414b812503de 0x1e8c08f81c3062e 0x19c027876f0efe)) (q (w 0x111c4c1404f8122 0x113c22b8699090a 0x30420e1c4910f36 0x1a141cd42af8c76) (w 0x1fc09786bc8583 0x1bda1a8c14b029e 0x26f451c4425809e 0x2c342ec8dc488fb)))) (q (q (q (w 0x186c2098417090a 0x1fcc40588df0e4a 0x12240e8847d09ba 0x105e033875b0e2a) (w 0xa5c26e8925068d 0x105c18b873d0112 0x1c5404880d70912 0x19c027875b0eaa)) (q (w 0x1d45964089884a 0x26c498898f0056 0x49439686d90532 0x1c94113871501ae) (w 0xd1e06b8715137a 0x17641138b0d0b75 0x120439284150826 0x13d43f9880b090e))) (q (q (w 0x35c244834709ba 0x1bdc033875b0e2a 0xd1c18b8312868f 0x24406b84890dee) (w 0x1d5438a80670eb6 0x214a027c089009e 0xc4e2fe808988c2 0x2e0401380250a39)) (q (w 0x17241558bfb0ebe 0x27cc6a284df0ab2 0x109c1da82e705d6 0x14dc4df8aa10a8a) (w 0xd7c3f782e107ba 0x39a1a3c1e1020e 0xbac4f98baf036e 0x19c1a3873d052e)))))) (q (q (q (q (q (w 0xd7c17083dd020e 0x13e0278091157e 0x41c5a088d70cb5 0x105e45c804e868f) (w 0x19c20b8bf50edd 0x2d0c3c64417809e 0x35c212c6330966 0x1e7a23ec04f0122)) (q (w 0x1d142448499187e 0x1d1414b807300ce 0x105c027847d00ce 0x10943ad4417957e) (w 0x24406b804f00ce 0x2144e0404f882e 0x2460a78db31a0e 0x2c220bc1370031))) (q (q (w 0x2e042dc447d8062 0xd841ad83710c52 0x137c22b84908933 0x16f42c18cb08a3b) (w 0x1a6414984470b7e 0xd940d988568b77 0x187621f80628c37 0x27142b183c113f1)) (q (w 0x1552312c5fd16de 0x16ea30ec3c10c3a 0x196e24884570f36 0x8e236ac0950161) (w 0xea423f47899b8a 0x18840528d528f37 0xc1c59182b70ffe 0x15dc4a047ff8a1a)))) (q (q (q (w 0x174c2ff87889013 0x1e26311861f0b16 0x11fa405c4610901 0x6e417448b988c2) (w 0x121246fc2a511af 0x3c00a838501ee 0x16244fc83fd0032 0x248e2e8847e91d7)) (q (w 0x15523cdcb1b0f35 0x25062d381d90782 0x248a4b7c5d10f35 0x3d4311861f157a) (w 0x2cc36b498385a2 0x36ec350896e937b 0x1fde25987f68d43 0x26ce2fe89b31171))) (q (q (w 0x188c30f85251245 0x27e447583e28a4b 0x27061fe838487c7 0x15c42e88daf002a) (w 0x27e41f1847f0fe2 0x12cc2928bd487c7 0x78e0f18a428a4b 0x78a4e2c3b31121)) (q (w 0xa720f1c99d0b32 0x170c3e94a258496 0x248c30f4a399266 0x294654887149247) (w 0x53a532c4dd1471 0x213a540ca271562 0x18dc3424a8d81e6 0x2ac600a83849523))))) (q (q (q (q (w 0xf5c1e880230735 0x2cb62e78554957b 0x2cbe06f80d90c8d 0x122e2e3848b0a79) (w 0x2c725b7ca130a59 0x346466c4b738612 0x103c206852c96eb 0x2e9608a838496ff)) (q (w 0x2ea61d9835f137d 0x32425d5ca0b0e91 0x2f9420286c5048a 0x3104213899d16ce) (w 0x2eac51b82970b32 0x19f25d5c6050766 0x19a44ce85bd080a 0xd7c60581c1052a))) (q (q (w 0x1243f6835b06c2 0x24b42a18be50b82 0x1d342138599147a 0x31725ddc3b30e82) (w 0x7bc22381bb0052 0x1cc4e288871232 0x28dc14b83b3135a 0x2eac28880671776)) (q (w 0x1d8454687049757 0x1edc03981ef030e 0x2eac3a582970bba 0x15dc1c489b89777) (w 0x30ea4dccca51876 0x196a56dcca515b6 0xd841828beb01fa 0x2ef6213835706b6)))) (q (q (q (w 0x4ac1f584df14b9 0x49c07e8101195a 0x1dd45de83750586 0x1d840c28181157e) (w 0x109c3e0878b062e 0x4ae3a58073052e 0x27e467285890a69 0x1c12161c4ed09ce)) (q (w 0x2b6c223812b14ee 0x24640f781b102fe 0x1d2c14b8bbb00e6 0x4ae2ee85611756) (w 0xb8a52ec115060d 0x4a2171cbe70c4e 0x1252094c643023e 0x24b2313c1050772))) (q (q (w 0x26721dcc1050772 0x19a414a867d0b06 0x150c02481c11816 0x2f941d98427125a) (w 0x15ac1b0835b0b32 0x70661c8599147a 0x26fc49686290929 0xa9c4d34583820e)) (q (w 0xce4355899c934f 0x34ac66e46ab852a 0x70210ec21d051e 0x4ac0f08ba91412) (w 0xa5453a8bea947b 0xe341ba85b3088e 0x49412f84df0932 0x36406f87250986))))))) (q (q (q (q (q (q (w 0x1c14213872f01ae 0x28f43db878b0f82 0x49c03480968933 0x1f04213849908f2) (w 0x25e51e87b70f16 0x1c1406b80910dcd 0x13744c74091947a 0x11e437384c3142e)) (q (w 0x192c36581150122 0x1cbc04b83311ba2 0x1e2c3e08705084e 0x1edc0958abf0eea) (w 0x11e46be4091947a 0x40408f89df0a26 0x1e2c3e08091020a 0x289a048ca3d0f6e))) (q (q (w 0x3cc04bccdf0ba2 0x1b2a24cc705069a 0x30ac076819916ea 0xc24394884b0426) (w 0x3f40838775107e 0x12643b041998e5e 0x1402048ca3d0122 0xa1c2d4843309da)) (q (w 0x72c1b4809b0532 0x43c6aa42139b5a 0xa1c03a85a90d96 0x24c401581cb06d2) (w 0x1cb468a809b0532 0x35c09286e70426 0x11242d442138e5e 0x26c14c8931050e)))) (q (q (q (w 0x1b2a24cc1cb06d2 0x130e6d98239142e 0x5c442c85ff0c96 0x49c37380650932) (w 0xb0a109c72f0426 0x1ca44c7820f040e 0x81e39782270932 0x5c442c85ff0985)) (q (w 0x3f448186e7040e 0x1c143ba872f0426 0x28f4048812b157e 0x1dd46a782dc840f) (w 0x1c145b9834d01e6 0x81c3b081a10332 0x24651e812b0122 0xd7c2a2412b809e))) (q (q (w 0x81e44c8a708333 0x2aaa109caed1b89 0x70a161c2b105a2 0x14445f41c396f2) (w 0x242028c0b9016a 0x12662ee85630332 0x130e2ee884f0de9 0x3f45ac86290cb5)) (q (w 0xdd412f8dc506b6 0xa5c213884b14c6 0x1cc38186f30522 0xac41a6833111fa) (w 0x310a289c34d0df2 0x130c2898a3302fe 0x4ac04885dd0932 0x130e07986f48933))))) (q (q (q (q (w 0x19b4108826b0391 0x298c48c86430c8e 0x4043818297084e 0x1d3c47e8073024e) (w 0x126406b80f30986 0x4ac04885370332 0x12665b085dd0ac6 0x191a289c1db14b9)) (q (w 0x18a4108866f16ae 0x49c0f8806f068e 0x7c6083842709b6 0x4c0be8bc70e31) (w 0xd1e08a8b268423 0x19a459082950ce1 0x9ac5ad81c50662 0x13415182ab0ad2))) (q (q (w 0x26fc17582e717ce 0x14dc083819906be 0x12640f0812b0122 0x31f46748d18838b) (w 0xd3409686f90612 0x1be226dc34b068a 0x71426d8b85012e 0x25e24c812b0122)) (q (w 0xf74381870703e1 0x1be20e2c53705c2 0x3cc0e28a99068e 0x4ac048809701ae) (w 0x188204bc49903c2 0x7162e985d91672 0x7c6310852b05b9 0x71651981c505b1)))) (q (q (q (w 0x14ca1a3c3a30a65 0xd5c5d086250c26 0x2c7437a449985a6 0x4ac2ee82e1062a) (w 0x14ae14b8b2089b7 0xc540e2833109b6 0x25c09585dd05c2 0x4ac1a686f8838b)) (q (w 0x49c01281c289b7 0xb3c07e81ef1372 0x2aac6e28297084e 0x23f403984db0562) (w 0x24404b86f5146e 0x4ac425834d038a 0xd1e0d583468387 0x84e39f82b10425))) (q (q (w 0xac447f80c30035 0x186430a834709b6 0x14341a6884b0386 0x71404880970256) (w 0x23fc53383848187 0x17fc1b3886515da 0x1cfc10982b10472 0x310c04880970a1a)) (q (w 0x28cc0bf81a70356 0x4ac2ee81c50186 0x35c10340c3812e 0x70e09580c301e6) (w 0x24442582c30df1 0x1ffa0e2c12b01e6 0x76c15883030932 0x3f454c86f90f12)))))) (q (q (q (q (q (w 0x7142618073024e 0x30c06b80f30386 0x4ac28685dd0912 0x1bca061c091012e) (w 0x1774061817714ee 0x9e410a40c38256 0x4b411c897f0fd6 0x1be42ac8198825b)) (q (w 0x4b41c041c3869a 0x7c2096c2b50566 0x12245c38b010386 0x4ac0d08cf3025a) (w 0x30c2ac8dd31462 0x70e04880970a1a 0x4b429786170bb5 0x156451881a119e6))) (q (q (w 0x35c2c9412d8a1a 0x11ec0968d170df2 0x33cc6e981c301e6 0x25c061812b0ab2) (w 0x664108412b8122 0x30c2ac84890256 0x1ef2048c091012e 0x2e4c03980910e86)) (q (w 0x25e0488067163e 0x25c3198c410f79 0x2f5204bc0910abe 0x25c3e280c38abe) (w 0x30243b340978122 0x1c2a04bc091012e 0x25c38b812b8122 0x70e4c1878c825b)))) (q (q (q (w 0x25c09684b3125e 0x1ef462087c4812f 0x25e04880970c66 0x1cfa096c2bd009d) (w 0x260c02741c586be 0x18cc259892f084a 0x2c7438541f1812e 0x13c546870a840f)) (q (w 0x25e04881f1012e 0x264a108c18715f9 0x12b4251421381ea 0x2c0c3d142c388be) (w 0x3552212c0d701c6 0x18b41ab86e90232 0x1ddc3d785690ada 0x1266492830688f7))) (q (q (w 0x7b2261c2970b71 0x1d340d8807306da 0xd5c1588cb3060e 0x18343e787630232) (w 0x15a42b68567136a 0x136e3e687770f5e 0x119c59383c70955 0xc2415888170226)) (q (w 0x72c16a82fe8b27 0x274434e884b005a 0xc2440b85930d6a 0x1d3216ac2b10e66) (w 0x82216ac2d511fa 0x15a42b6862d0546 0x136c16a8763084a 0x8263bb87af08f6))))) (q (q (q (q (w 0x1d341048bdb060d 0x464316835711fa 0x1ddc3d785690ada 0xb5631984fe8413) (w 0x8263d784eb0411 0x10961ab81190601 0x183223dc44f0955 0x6cc65144db901a)) (q (w 0x16a62bb88f08b27 0x13f230ac4ed1a39 0x772312c4ed1666 0x196e2a7854d00c2) (w 0xc4c2ee89e91401 0x13fc04884b48cdb 0x1a7633687010bba 0x19b434e84ad0dfd))) (q (q (w 0x217c3af466d89fe 0x72c18b469d9126 0x1c961b483070602 0x176a394c28306d5) (w 0x1d72396c17b02fa 0x1af23a1c75b00ce 0x12023a7c09100ce 0x117c2568a7f01ee)) (q (w 0x1e261c78a4a81ef 0x1ffe29782531729 0x357a427c4eb0a01 0x217e286855502f2) (w 0x1c9c432c0670e45 0x29e40338b8a9133 0x128c2ea85549207 0x10bc00a83c6924b)))) (q (q (q (w 0xff41c089f69373 0x2fb45c580150032 0x13a428149df8896 0x63e0c7851a8a07) (w 0x28f61588b29060d 0x297619e833517d5 0x68c29880310429 0x14342ab854c842b)) (q (w 0x29de4fc847e94cf 0x29fe644846f0ed9 0x352546c0f31605 0x2b6e23382b90226) (w 0x2bf61c183850945 0x2c063b880670edd 0x161a336c4e70cd9 0x14c258fc42b0d8e))) (q (q (w 0xa0c6014b338aae 0x1b7e11381d70dbe 0x17d62fa85f31019 0x1ea259cc33b06e9) (w 0x1af25abc04f107a 0x75c45989d11032 0xac4185850b05fe 0x2d5c3ad450b8e46)) (q (w 0x206458586bc96af 0x2aac68c88b3034a 0x2d5c158830b0a16 0x142e3cf87230dfe) (w 0x142c5abcc410f41 0x2d5c3cf450b8f3e 0x66c03b86bc96b3 0x175c17f86e1022a)))))))) (q (q (q (q (q (q (w 0x2d642ad81d11ada 0x1d1418684890e46 0x2e9c5ab4b5b8a16 0x142c3a2879f16b6) (w 0x2d640878ba696af 0x142e285874516ae 0x1cf2424c0311091 0x2d5e3ad88931876)) (q (w 0x84610885c707e5 0x2d660bc817d0aa1 0x2d6e3ae80910e85 0x22664978c0f1131) (w 0x2ed25b0c44b09f9 0x2dce0be81790026 0x30725bac4071a65 0x200c2714b798816))) (q (q (w 0x2e161af8be69007 0x2b1e56383b107a1 0xff25d5c5890a65 0x11542394bb588ca) (w 0x2ef655386ce9777 0x24b25e3c42f078d 0x2b4e2cc8c3115a6 0x2f5e198833b14a1)) (q (w 0x24860be81771241 0x2a7a5edc52f0b2a 0x5c2aa83bd176a 0x5f40bc8013001a) (w 0x5ec54c82da953f 0x1b225dac1770026 0x5ec00b835f14da 0xd5c0bc8013001a)))) (q (q (q (w 0x7c60f8886497bb 0x5f40bb822917b5 0x1cb41fb860290cb 0x2f6e22f8235166a) (w 0x1f72108c0e30421 0x1c523eec38b0afe 0x35c07186f31712 0x180a5c4c17702f6)) (q (w 0x1cb411a8bdb09ca 0x33bc49b4bdb88be 0x23bc2a84bef8aae 0x5f40bc8cfa97eb) (w 0xe3c4484c09845e 0xcc416e8a990e46 0x258c009817702f6 0x304641e87150be2))) (q (q (w 0x1b3c613c44b0a09 0x30a6009800d002e 0x2a7a350c6a10a09 0x304439d86331852) (w 0x156c35b83ad159e 0x12c45f786bb1812 0x5c0bc817d045e 0x257a567c013001a)) (q (w 0x18cc11785ad1566 0x5e40be85550962 0x257c56b873a92bf 0xa5c56785550b2e) (w 0x1aec604855b0d6e 0x8bc0be817917de 0x257e009800d002e 0x1adc567c29715ad))))) (q (q (q (q (w 0x8bc5f786bb0b2e 0x3400b817902fa 0x5f44af8ce70026 0x7c2604c01302f2) (w 0x2fbc604873b19ce 0x8bc0be81790026 0x1b3a0f8c95f0e4e 0x2394217843b016e)) (q (w 0x8bc14e80790aaa 0x153c2ad895f0452 0x340bc817d03e2 0x254a0f8c0170026) (w 0xc2c35b86c90372 0x5c0f886cb061e 0x28824afc013001a 0x257e39d895f17ae))) (q (q (w 0x1b345ebc33b1441 0x3400b873b12be 0x103405c495f8026 0x2e2604c3a7082a) (w 0x14cc2ca837f081e 0x5dc3678c119812 0x8a4117829d02fa 0x1cac432855d00f2)) (q (w 0x4c006801712be 0x3400b801a9853 0x178427f4c578026 0x1b2426e8cc918bb) (w 0x30c464c8a3906ae 0x30a42598bdb0e4e 0x1cec4af872b10ca 0x3400b81f10d96)))) (q (q (q (w 0x2f341f1495f8026 0xc2c5ea855f1366 0x14925edc4b30c66 0x18cc0e187f705a2) (w 0x299427f41c38966 0x157443c87271853 0x3400b81f10d96 0x257c25986330026)) (q (w 0x21e45ed831090f3 0x22640f881c30d42 0x70e259895f0c66 0x1b040f8c4b10b39) (w 0x18cc0e1872300ce 0x5c006801312be 0x83c1068c108387 0x13ac6a14879862a))) (q (q (w 0x15dc29983a7081a 0x18140be817718fe 0x1fec395800d0386 0x21e436748998e46) (w 0x10ac35c84e290f3 0x1f646a28b0f1406 0x1224399836f0be2 0x1adc14b833d066a)) (q (w 0xb7406b88791856 0x5ec114886514a2 0x1c8c15e817d02ee 0x5c00681c30c0a) (w 0x8a644c83310026 0xe3c1f985c71439 0x5dc0bd8a5f10cb 0x3400b86bb0662)))))) (q (q (q (w 0x1c8c44c82290026 0x11942fe872c8453 0x1fb425e837890f3 0x15641fe86cb0836) (w 0xfcc3958ac90b12 0x1cb4227847508e6 0x1ccc0be81770c42 0x4c006873b0e46)) (q (w 0x112c05c4379802e 0x2a7c107820d010a 0x18b43978597065e 0x8bc0bc85ef0fda) (w 0x1b3c39d887906f2 0x2e24364831506be 0x5c0e187230e76 0x1552106c013001a))) (q (q (w 0x13f42cb872f092e 0x15dc22185b9133a 0x5e4310872d038e 0x111c33e420f82fa) (w 0x2c3c27188870d5e 0x18b431783ad0b3e 0x83c2e885ef0956 0xa5c1ba84eb0232)) (q (w 0x83461586b717ba 0xd345c48a5105ba 0x5dc0bd82290e76 0x315c15e87330e3a) (w 0x5c00687230912 0x83662b8a8d0026 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8120885333),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,85771705958532),(21,936845489248256133),(23,8560118009301034123397),(33,47834259292167),(39,139103724535895),(40,7674638260567641563276),(51,16979255381),(53,26391030841351),(61,11275468937),(62,11879645328),(68,1126021967331893405),(70,761166616981053492),(72,139102516093015),(73,591805464999363113123002499206),(75,1139536064345866327),(82,1040455773099253903),(83,986372990856986758),(97,9335174024063388131496),(104,100067639189659),(105,117661972979867),(115,25389877416323669033009156),(123,968391029953888402),(124,67624193400852),(132,9335079421529151479956),(133,60480052248614),(148,2150185501824244297445361305305092),(149,1139547059462045783),(150,139103723774005),(155,1126021967331434643),(157,7305671852795540676743),(168,1040457420823257257),(182,558498586837925936),(183,222108194734179),(184,76473782494087081736028317),(185,218259904036963),(186,224307217989731),(193,17614319690372888063741565640026431525),(196,454917444138770437),(197,262474118076930293647676858374),(199,486444291670253573),(201,10773132750418941878276),(202,10773348923201055662084),(203,10773348927599370608644),(204,127558851682359),(205,574474000741979680196495859848),(210,828761848849604741),(214,810742502202318980),(215,1026915284316102788),(223,463901001544548359),(224,463918594804596776),(225,2039971),(226,100066832932904),(227,139104998785085),(228,10847144912193109417990),(238,819750800968704134),(239,1035923583082487942),(241,59380540940329),(242,999899184713875598),(248,17181909207),(251,224857241894961),(252,126455716831369),(256,33551491928950896100589612),(257,1010191112317737765581087064105),(258,56630687752233),(259,9335169511114958872696),(260,7181353014),(261,2150190453584401461496005454520324),(262,14429888675),(264,55531041890345),(265,8449568153646822473861),(266,70126147164344535259332741),(269,213861857525859),(270,37480759142159166512578607),(272,549493036112388155),(273,88255274563518880117227524),(274,1806001728584532012),(278,122060220833975),(281,126457663250575),(283,222108462866476),(284,102266259734690),(305,3691388975),(308,30239925592079),(310,262472003526792244406432178222),(315,7674620246167789863048),(320,8389451870),(325,1819512527466668073),(328,55528357437448),(329,1783483730447704105),(335,118761551470739),(336,55531042119757),(343,2068969203979667413389927084244996),(349,837769598330101906),(351,32989308690452),(352,14315123807345938309124),(353,122060220833990),(362,139104932839640),(369,33249076029127797644779542),(370,60480052314174),(380,68725315854391),(382,139105000169660),(393,1139532766214004893),(398,68727664918605),(401,1135011022027194523),(405,138004615635100),(406,124258908332187),(416,37480611392548597437677612),(419,8707894651364685815941),(424,64080005122493576140341332),(428,1819512527802261548),(430,86321596039229),(443,80273342496835),(445,32039855025580842439712786),(447,16913375373),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(454,17614319690375608294463698737041571844),(459,1182078345683365929836843018906315923493371910),(460,901179),(461,11953940565911115702276),(466,125358554316997),(467,116561924366468),(468,125358017388676),(469,125358554259588),(476,60480052453383),(477,12027736550504854511622),(482,140751851282599),(483,126457663250566),(485,55531042127925),(494,1491011),(497,633901773121796015282944852148),(498,191323345494095),(501,15053020595190753755202),(503,923326993851793540),(505,55531042127892),(506,932334193106534532),(508,46733808074805),(509,986377388634980484),(510,119860593524899),(523,9224371949235441213587),(530,968375087236792383),(531,712783),(533,1842030525603495980),(534,563017029469773901),(558,14757823148216879308818),(565,981902380739747986),(567,8187772975),(572,55528894136325),(573,999917328065019987),(574,7674732823513889079429),(581,495452590235639891),(588,7010587004608040009769),(590,11073355817),(592,14966907031),(609,7382859817),(612,619038331847659695132846284983),(620,454911396824932393),(621,309521885379608565241174507566),(637,140751985573983),(641,1153040266292748433),(645,9187505485982911357012),(647,15436906723),(649,1040435979809603719),(650,3726688205987186515988),(654,6107619350),(655,125358352932996),(658,9445872513349582495932),(660,1049447026616762533),(661,4026982441),(674,1044962112981942327),(690,6308732979),(695,2150187974379703077300932383662086),(696,1031443076219117701),(697,91813382119446),(698,309521885969958428692221280316),(705,56630687875127),(707,13429788191944442740780),(712,138554371768492),(713,2150098843603716459575852614696964),(714,138554371571884),(718,17181638871),(724,130300517498933),(725,16040902830),(726,16040706222),(733,119687567256958766567342121),(751,1031448572636012581),(754,14026653737),(762,4612240021110173220910),(769,138555311210682),(778,14497210513),(781,30240126918697),(782,69823804943402543954854023),(786,118761148891286),(787,56631157776391),(795,1751936540138848260),(796,2751774756),(797,1769950938648330244),(798,1787965337157812228),(799,68725651447861),(800,1751958533056086060),(801,1823994134176776196),(802,3318039),(803,1842008532686258180),(804,7748447747163028619411),(805,117110606110867),(806,574474000446768720773330813060),(807,56631425687559),(808,3350805),(809,25994340335139282386731012),(810,262470492037476332793191841836),(811,7382630463),(812,12818817127),(813,71939646596776408078729384),(815,88255274419400942389723140),(816,1153057858948612181),(818,3350821),(819,3186983),(821,3252519),(822,1153060607525593172),(823,3350823),(824,1769972931565568044),(825,441403896880578610),(826,1783483730447679532),(827,14352044320389790793794),(828,1819512527466643500),(829,118761685950612),(830,14499618272979467206722),(831,67627347927078),(832,999903580948406407),(833,6912983078),(835,3252549),(836,3318085),(839,3285319),(840,3318087),(842,14942340130748496445506),(843,14647120165776485146642),(844,14610298737421724516418),(845,1121518367436087446),(846,8412526004923814805524),(847,1040449722765156487),(848,1153060608130351317),(849,3318109),(851,37480611536681379444654146),(852,3318111),(853,56628406009901),(854,1071983720075411495),(858,80273342496875),(859,756685010740740136),(861,1026900988382969956),(862,954843394345042004),(863,1134987379439861884),(864,963850593599782998),(866,307042076661112988414421516332),(868,819735405523927094),(869,1035908187637710950),(870,810728206269186100),(871,80274013601924),(873,76170665509898944110633115),(874,936828446482432135),(878,3763527634444456624148),(879,8560329682882506645654),(885,2287666511357753499685),(888,122105418752059091603234853),(894,116562259910788),(900,43984559145005),(903,110016271339964432059277349),(905,68726255394893),(907,1153060607123431581),(909,9445872431973909471252),(911,1031448572636463213),(912,70126220356796744439488534),(914,9150409318259739713686),(916,131404458836150),(920,64381941429492603098791988),(922,1121515618052923526),(924,1153058409375260841),(929,1139528367697461300),(935,9334710100518767632471),(940,64381498707634834069553192),(946,8389492795),(949,923341288241315985),(950,2150098844208105591415721020260358),(956,56630687998007),(960,1117012568181407864),(962,8560329705973257527465),(964,59380540940373),(966,9445872501803837989012),(967,52232909922372),(968,32989040254996),(969,1035926876180766772),(971,1116972980930379896),(973,1026939476592181452),(978,5839020053),(984,68725785616455),(989,68725651497020),(993,68725584339004),(997,126455917699124),(999,8389484597),(1001,56631157776466),(1002,855785096552554646),(1003,138554371514557),(1004,8389378110),(1005,51682885672982),(1006,68725651447885),(1007,68726255427620),(1008,6308913214),(1009,62871780360216891752513671),(1010,46733271195701),(1011,46733271162933),(1012,2150098843603716500108249126813702),(1013,1071984270166614182),(1014,8188125246),(1015,67624126308374),(1016,118761551274131),(1017,122609238179892),(1018,51682885484599),(1019,9445872513349582495892),(1020,34088551882774),(1021,68726255427644),(1022,846776246285262988),(1023,71335183677961894102368397),(1024,60480052568134),(1025,32040039506532928642973762),(1026,454914145604108324),(1027,136903627784342),(1028,1031448570488528965),(1029,120411020501140),(1030,37782953658532082238308398),(1031,8188051511),(1032,1153060607526084765),(1033,17181663448),(1034,30240126828564),(1035,7932928714643804070023),(1036,846777897163399315),(1037,8043735294171023548500),(1038,1153060609606459549),(1039,105015844151461),(1040,537330359618613449152261136518),(1041,8781695141206178586793),(1042,9334881264245931221140),(1043,8781695141208258961583),(1044,30240126902292),(1045,1153058409375244457),(1046,140754468438125),(1047,68726255427637),(1048,950360688727212182),(1049,1139532766213980314),(1050,382843355748802580),(1051,101166009729078),(1052,138555311251631),(1053,3691397158),(1054,68726255165481),(1055,959367338091946117),(1056,1017933926738911410),(1057,32039670540121858879045636),(1058,2150190453584585897409895756611588),(1059,9298203974172413624516),(1060,623993417214851918167220232325),(1061,1139514621721690274),(1062,32989040255012),(1063,17181630672),(1064,828762948898160788),(1065,1126021967331868829),(1066,9335097462319832735908),(1067,34088551882790),(1068,1139514621251829917),(1069,76472232859492999840759941),(1070,999899184512549006),(1071,71939609694265668510605484),(1072,486444291267928132),(1073,140752388219025),(1074,68726255427604),(1075,1017933926738911415),(1076,92915846799445),(1077,9334881264245931221125),(1078,8389492828),(1079,3691421734),(1080,1139534965237235890),(1081,68725181440053),(1082,1026920778988101686),(1083,47832917008422),(1085,113260906021007),(1086,2751774728),(1087,8389607469),(1088,68727664451629),(1089,563017027791847473),(1090,120411020517526),(1091,5369282601),(1092,55531511914578),(1093,130300517498972),(1094,70126147164337935236415580),(1095,67102135280663800927461526),(1096,4698177577),(1097,1026919676791791668),(1098,1026920776303419446),(1099,563017029805252677),(1101,1153060606586691772),(1102,819754093932625941),(1103,81919790981188),(1104,846777897297813668),(1105,10773389486384832880644),(1106,46732935602212),(1107,1777731),(1108,8449437548707872874653),(1109,1121496924677243028),(1110,9445872475962495828130),(1111,6641584539998488272936),(1112,67627213692996),(1113,851279847053607069),(1114,68725651431484),(1115,55531042111558),(1116,120411020501188),(1117,382843355278901268),(1118,1121499673590669445),(1119,92370050818182),(1120,828761849185280148),(1121,46732801359908),(1122,391851654649405462),(1123,98966516178965),(1124,6308683814),(1125,68726389776469),(1126,1121499673590669476),(1127,5071174386037333283627667668836502),(1128,11275468809),(1129,1121500773102297238),(1130,9335097462319832473764),(1131,463901001544704022),(1132,6308741171),(1133,67077524668476),(1134,47834259308599),(1135,463901001746030614),(1136,1153058408301519029),(1137,918843738142515350),(1138,117661570228358),(1139,30240126844950),(1140,47832447131668),(1141,626469297182805273467113865372),(1142,8560320698775009263749),(1143,16040648878),(1144,68727664902197),(1145,55528894308390),(1146,9187528014426543669428),(1147,7674638263315883761806),(1148,563000534983155732),(1149,855785096552300595),(1150,876585),(1151,1126024165952250003),(1152,117110270566547),(1153,9335034403677772824780),(1154,120409140994196),(1155,122055791108238),(1156,68727664844892),(1157,122060220833942),(1158,76169374120719644240347284),(1159,8389378103),(1160,6789217066326523355284),(1161,1153058409375260853),(1162,936857034120347781),(1163,14497276112),(1164,3221561382),(1165,335910),(1166,67625669918740),(1167,8560320698774472663204),(1168,127558718431395),(1169,9445872495206566756540),(1170,71939609662750368669941926),(1171,118761685901511),(1172,2751643668),(1173,98966516506685),(1174,495452589698629654),(1175,139104932765880),(1176,936844941103079560),(1177,8188125278),(1178,1044962122512515238),(1179,1121523316177813670),(1180,972895731106570438),(1181,120411020517574),(1182,972895730301067411),(1183,55531041751060),(1184,1040455772629491847),(1185,60480052568102),(1186,5792975780109901430917),(1187,896317493198864519),(1188,846777897162416149),(1189,522466313918402277334697787524),(1190,846771848775704724),(1191,950360688592978068),(1192,136904768676024),(1193,6913040422),(1194,131406002446470),(1195,8255234118),(1196,8389509214),(1197,131406136737966),(1198,140751985631440),(1200,140752186966231),(1201,68727664844860),(1202,17614197983535865760865219207527497748),(1203,68726255288356),(1204,60150848751903525773131908),(1205,1121523316177961144),(1206,8523251547150365376687),(1207,1130528865292820684),(1208,8389361724),(1209,56631157776406),(1210,846777897163235461),(1211,6936759492618826784916),(1212,105014636109975),(1213,126458065182804),(1214,56630687973398),(1215,1044962122310688903),(1216,1022420481855627428),(1217,633901773084893518285124313237),(1218,1022418282630906004),(1219,8449626707038779580580),(1220,6789226075723526119559),(1221,8523224525002509566087),(1222,60480052453414),(1223,67102135271651103778979985),(1224,1135011021691650204),(1225,8449437547608159715461),(1226,262463237744594295481530769412),(1227,1076461478293684399),(1228,828762948898250902),(1229,57732997103667068974366868),(1230,7248601136),(1231,999900284628361366),(1232,846767450192248965),(1233,139104060145787),(1234,97318457376933),(1235,30225580726324976785965062),(1236,792725353370058887),(1237,116558702747783),(1238,6912925715),(1239,17181638751),(1240,1071984270167023814),(1241,77380587557302186171629781),(1242,8389509182),(1243,1130533264211607716),(1244,1035947775090065607),(1245,1135032458745126981),(1246,62870636630557474967060520),(1247,47833453936695),(1248,65894242622850078675615876),(1249,16040017982),(1250,56630687858729),(1251,1076487316749795478),(1252,6308716599),(1253,1135007721545826428),(1254,792713258406576209),(1255,860283745827127432),(1256,846777897163571333),(1257,262473816140686350512724017158),(1258,68915708522567426263720084),(1259,77380587534759446472622237),(1260,91812442480676),(1261,1787965339640979460),(1262,8523413688832585220262),(1263,8043748804970039877716),(1264,64079746868077093224218708),(1265,139104060145843),(1266,1130522268155822230),(1267,876592),(1268,139102919516317),(1269,118209647976595),(1270,68726724927508),(1271,6936791013411460145173),(1272,50583642480660),(1273,47832917008403),(1274,4161200147),(1275,14430150852),(1276,1031444175731146949),(1277,846776247694557221),(1278,51682885648391),(1279,1026918033095172228),(1280,1153057858948612308),(1281,6375989296),(1282,972894631594729629),(1283,972894631594729605),(1284,843843),(1285,6913040454),(1286,7674638254518985359493),(1287,486444287844851717),(1288,55531042111529),(1289,15905701968),(1290,999917327528108167),(1291,779215654804922503),(1292,9335097462319832539309),(1293,83418980840613072718594052),(1295,16912310332),(1296,8389435452),(1297,1135032464650698812),(1298,103915728519336),(1299,8412674679793524318365),(1300,8389484636),(1301,8389361723),(1302,1117010915222388856),(1303,8187682863),(1304,9335097462319832473769),(1305,9150431836806961201300),(1306,972895731106496695),(1307,548905),(1308,6912983127),(1309,4501446958981254275122),(1310,74960411403113267213664376),(1311,563005484933226573),(1312,60480052568151),(1313,59380540940324),(1314,262474118076966323544475885574),(1315,56631426277455),(1316,54429986775062),(1317,59380540940356),(1318,1040457420286312617),(1319,972894630655074437),(1321,770107),(1322,454917444675936324),(1323,118211795779732),(1324,563009333827764284),(1325,108312969494662),(1326,309517049860838085356178350126),(1328,1026940575633997924),(1329,55528558764037),(1330,14966120535),(1331,1121527164602982598),(1332,1139540460714180702),(1333,12818792542),(1334,968378385771675814),(1335,972895727079120967),(1336,47832446959624),(1337,7181475908),(1338,7382483003),(1339,8449590689239293116622),(1340,981902380337037398),(1341,999917878962077831),(1342,50583642480708),(1343,302089408555093037595628830726),(1344,68916630877785510250782868),(1345,7674638254518985408645),(1346,9261292448533922095272),(1347,55531914502212),(1348,68726255386672),(1349,13356277768),(1350,118211795656861),(1351,136903627808916),(1352,1463706163987136516),(1353,1130504673687797908),(1354,14462706768234515324934),(1355,70126220933327874010955926),(1356,117110136283270),(1357,564557484106178380711255556244),(1358,7859209291242790887558),(1360,6308683798),(1361,70126220951332925597876358),(1362,69823657410009289765077124),(1363,923341288241266833),(1364,936845491261546636),(1365,1040432681274720431),(1366,64382089111547529435299997),(1367,8560329705973257527431),(1368,65894242622850079749456004),(1369,16040730798),(1370,15089670863666976956420),(1371,7859159751647963676829),(1372,68726255534157),(1373,14646949005897947717636),(1374,11953940565911384195142),(1375,5838921781),(1376,12027736550504988786756),(1377,56628540227631),(1378,17614360195764928077450771906454241284),(1379,56631426146372),(1380,8560320698774942154901),(1381,7248404528),(1382,88255311515560969450618884),(1383,68726859538473),(1384,981902380739747991),(1385,55617339958270184265539654),(1386,139104932790456),(1387,68726859538480),(1388,55531042029576),(1389,968374535534575763),(1390,130298906689604),(1391,6913015887),(1392,6912983102),(1393,6198786132583686111272),(1394,68915560935102388437680260),(1395,1139548160047677613),(1396,120410819035284),(1397,1121526065091354820),(1398,824251100920053800),(1399,972895731307823254),(1400,6678478045741919027240),(1401,9187519006128649724039),(1402,69520245219352135872135336),(1403,1153058409308528824),(1404,6308913231),(1405,262471701406067351385574752260),(1406,67103352950414751847989380),(1407,56631627522084),(1408,1139528367697477686),(1409,14430150804),(1410,1035925232349929606),(1411,8449437547608159789189),(1412,7969961830873688367239),(1413,1040432681274720391),(1414,1004389038701052044),(1415,52232909922324),(1416,222109738287157),(1417,16040583293),(1418,1135037410843009172),(1419,5704802357),(1420,1126026915805282482),(1421,118761551708293),(1422,1139527816062607517),(1423,307042076882518952194490089516),(1424,4026982448),(1425,1130507972356915350),(1426,1153060608130375884),(1427,1040432131384615062),(1428,1116993323036344440),(1429,113812205592726),(1430,1130534363857469606),(1431,1842008535035191302),(1432,1071984270166999175),(1433,9187519006130528878756),(1434,9187514498681872752846),(1435,6778675277),(1436,68723637919792),(1437,14899937361),(1438,8188182583),(1439,1031442526463230085),(1440,423386197419933718),(1441,1153058409308528856),(1442,999917878962176135),(1443,1121518367436087431),(1444,14966300727),(1445,8560329705974935371911),(1446,1040453574143393927),(1447,9187523510829668032647),(1448,70126147164364328817426564),(1449,3691397142),(1450,3691421718),(1451,8412670159699879526452),(1452,127558852591779),(1453,1139528365549494324),(1454,139102919516314),(1455,118761215467575),(1456,122060287877265),(1457,138554371571901),(1458,1121523315305283753),(1459,7382630441),(1460,68726725247029),(1461,563017029335531597),(1462,828762948898046100),(1463,8560320698773867970640),(1464,91812442480648),(1465,127558852722851),(1466,6241755206),(1467,17181687889),(1468,32947139713126520442175554),(1469,126457663250599),(1470,8523224525002509721750),(1471,1044961022799651021),(1472,32946955232168386186657838),(1473,17181573215),(1474,7382425622),(1475,1031424932129874068),(1477,981901280825409620),(1478,923324245609709713),(1479,16040706225),(1480,262470492037476332793527459884),(1481,140754200363221),(1482,71335183677961894102401192),(1483,88859848212345678522023959),(1484,1040457421293019305),(1485,9187437916045448609949),(1486,959366236768223379),(1487,68726724984891),(1488,76473782494091480386674850),(1489,981889732597473426),(1490,7785350246907816067204),(1491,1121523313090568342),(1492,6912925751),(1493,9335083949870273822884),(1494,8449626711987856973988),(1495,26391030702085),(1496,56630687997974),(1497,136351858475049),(1498,117110337872035),(1499,262472003526832783400886222854),(1500,8389115949),(1501,50583239294995),(1502,61964384938167975151714436),(1503,59928753053766),(1504,7674552679528794226821),(1505,7382458423),(1506,6913015895),(1507,126457864577158),(1508,8560320698774741164228),(1509,1121523865061089449),(1510,17181638863),(1511,851279296895164548),(1512,15906668685),(1513,309517956186227376959327993862),(1514,139104932921557),(1515,8389435445),(1516,5369094183),(1518,14429741119),(1519,999917878961578119),(1520,127008090284179),(1521,1139511872942481555),(1522,7382720599),(1523,60477300727830),(1524,382851053470777349),(1525,262472003526792244406432153644),(1526,119860794368133),(1527,9187519006130528698534),(1528,124808865546388),(1529,1121522215793647785),(1530,8818588629355476664486),(1531,117661570228375),(1532,17946728128607861300258957993254961196),(1533,252559716987521837668862312452),(1534,12876304794493026664514),(1535,123615875171915711308554261),(1536,1121523315305275561),(1537,71939646596753318401589398),(1538,1071983720276615337),(1539,8412679160296561352741),(1540,7822306793146197016708),(1541,262460819745340580137078677510),(1542,60478978646078),(1543,139104932782264),(1545,495452587550883862),(1546,999917878961954963),(1547,454892702778335252),(1548,140754468831411),(1549,130303739011220),(1550,32039965719555534293139522),(1551,549710667369995814319500083332),(1552,2028404386586195586886435954900998),(1553,8707908163811694452869),(1554,8188166223),(1555,140751985549457),(1556,140751984713815),(1558,8560329705974398263431),(1559,2535563671855448907461402672087084),(1560,8389451838),(1561,1071983720074371111),(1562,76170886956420412948971652),(1563,47832917008437),(1564,6912925758),(1565,5369266217),(1566,117661570228361),(1567,454892702644117512),(1568,6913040471),(1569,335908),(1570,68726389776432),(1571,2535603289865899420823979452481582),(1572,46732801130504),(1573,3394583752918373408805),(1574,307041169597790880169370075156),(1575,6912786470),(1576,60480052453427),(1577,463901001410486280),(1578,56630687957060),(1579,1335452),(1580,60480052453398),(1581,116561924366485),(1582,1121524415219826873),(1583,283753167957860360),(1584,819750800968704151),(1585,815249400095998013),(1586,55531914371117),(1587,999908530898452615),(1588,999903582089298055),(1590,8449469073905264402594),(1591,6778429481),(1592,6912925718),(1593,972894630655205533),(1594,136354408792184),(1595,67103352950426848959185046),(1596,55531041947701),(1597,1035941177348726927),(1599,8389492796),(1600,83020040822866),(1601,55531176370196),(1602,1319612968828518444),(1603,68726725238869),(1604,29140078370836),(1605,55531511930965),(1606,14430150864),(1607,8191322751510926254246),(1608,3221561380),(1609,490917101146767368),(1610,117661570228367),(1611,47834460241940),(1612,8389451831),(1613,68725584339012),(1614,68726255476821),(1616,6308741167),(1618,7248412713),(1619,4161241129),(1620,8560320698775210991749),(1621,68726725271643),(1622,1842020080779714564),(1623,68726724976693),(1626,2150158270771006118243477641109550),(1628,7305658333200229924999),(1629,6308732987),(1630,1076487318427582614),(1631,16912310325),(1632,13429788191944442880044),(1633,119688268305299409180672066),(1634,68726725247027),(1635,1035923583082487951),(1636,104465954168995),(1637,1139536612424048813),(1638,47833319546887),(1639,2662693),(1640,1842018981268070406),(1641,108307734142983),(1642,6375989316),(1643,981897982156111924),(1646,884783),(1647,9335178526560819060884),(1648,981897982156128310),(1649,1135026966690889852),(1650,1035947774888738918),(1651,75264155684703894810968198),(1653,981897982156013608),(1654,59243416400319521383055493),(1656,7248150575),(1657,1040457421158785193),(1658,2028404387190916764624879892971526),(1660,1135006070466060309),(1661,1044962122310992038),(1663,56631627382820),(1664,1153058409173942441),(1666,1026919677798555669),(1667,76473782489586229746761873),(1668,69823325278526929424998548),(1669,81920394960978),(1670,101167352012950),(1671,792729751416569992),(1672,69217755492009345446109236),(1673,47834460512276),(1674,9334836216703174738065),(1675,1031427681043259561),(1676,105015642783906),(1678,122060287893649),(1679,126454307201086),(1680,824244503850303620),(1681,119860593524892),(1682,9445872504003733766317),(1683,55528894382125),(1684,9298140912781171499132),(1685,2515291170608368254910175734267948),(1686,9334836222201068494996),(1687,10847144917140509089798),(1690,131406002446487),(1691,1476558855),(1692,1121522215793655977),(1693,5838635015),(1694,591805464999363113123472277638),(1695,1117012568382251128),(1696,32039855016569794759639046),(1697,138555109916880),(1698,8187789359),(1699,6420241645857810899091),(1702,9298276023519174172727),(1704,109407715909714),(1706,113812205387921),(1707,70126147164364328347664516),(1708,8560320698774942154884),(1713,9298185902040080334868),(1714,262470492369526738817313333252),(1716,136353469276280),(1717,1153057858410971221),(1718,75264155684703895750516887),(1719,824256600089084054),(1720,8523427186985741394070),(1721,6912958551),(1722,1153058409173934249),(1723,626473226892744838157574832248),(1725,837766848812695697),(1727,60477233561645),(1728,9335083949870810767524),(1729,999471),(1730,5369077797),(1734,90712930852872),(1735,37480611536681379645997122),(1736,7248412733),(1739,274854728576339464525260996652),(1740,8560329705973257265287),(1741,8560329707621518287023),(1742,72240180694484919283490952),(1743,8449433040159637790822),(1745,71335183677961894102442152),(1746,139104060399804),(1747,7047480483959836647565),(1749,262463237855265752722788368388),(1750,9445872502350774812829),(1752,1040432681274671254),(1753,959370085260206213),(1755,70126220951324128565051463),(1756,591805464999363113123472277637),(1759,76470793797270373686976645),(1760,860289795288826018),(1761,77380587431177754084917405),(1762,1040432131183337622),(1769,8560329707623531487365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2694903 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb439789c70aa9 0x5f40bc88dd12fa 0x1b24083811d045e 0x5c009800d0e4e) (w 0x15fc35184d4823b 0x21fc3068359041f 0x170c22b88b505ce 0x1b24083811d0b96)) (q (w 0x3cc16e83310e66 0x5dc0bd80070d7a 0x834393874f0e76 0x3400b81c30f2e) (w 0x39a08ecc570026 0x113c22c848519a6 0x15545598d428453 0x124c26e872f075a))) (q (q (w 0x2ebc114849112fa 0xc1c07e8073024e 0x1adc14b837506ae 0x5f40bc811d0612) (w 0x2ed415e871d045e 0x1af407982dd0662 0x1d3c0bb817b000e 0x70c3cb820d0e4e)) (q (w 0x315c009800d002e 0xd7c4418b20823b 0x2afc364420d8be2 0x8a600680170026) (w 0x190c22b84df13f9 0x37c07180d909aa 0x7046cf432f8d46 0xe240218a7f0e22)))) (q (q (q (w 0x8bc0be81770a66 0x258c395822905c2 0xcbc16385cb0aee 0x2c442f8860d0afe) (w 0xcec38e89710e66 0x474366874f0e76 0x5c00681c30f2e 0xeb416140438026)) (q (w 0x13ac23f838907a2 0x3234221845f095a 0x3402186c10383 0x1a82114c013002e) (w 0x20b428c42c3895a 0xd741fc43598b8e 0xd761c483a7082a 0x1b341fc83311779))) (q (q (w 0x4c00b800d023a 0x54461886ca86f3 0x20dc1838bdd062e 0x83439586c90232) (w 0x5ec2f8833b12c6 0x1b3402186c102f2 0x5c00681c3023a 0x291c62644598026)) (q (w 0x2b842e085c30982 0x54407186cb0fda 0x242c18383170e46 0xb8408c8bdd106e) (w 0x1ccc38e817902f6 0x70c22c811d0d9a 0x3402186c109d6 0xff20a8c013002e))))) (q (q (q (q (w 0x3ec6aa835d1756 0x1b3c4f482290e46 0xdac5aa80fd0de6 0x5f40bb81510d92) (w 0x10c3608235045e 0x116439d811d0d9a 0x5460098017001a 0x1c8c07d838f06f1)) (q (w 0x35541fe844b191a 0x3f437986cf13d2 0x8bc364836b16aa 0x1b3402186c1046a) (w 0x3422c873b023a 0x1a9a0bdc013002e 0x114c59b87e119aa 0x38c1c783f308ee))) (q (q (w 0x4645ee890b0e46 0x13ac0a886bb02f6 0x10c36087330e3a 0x3422c811d0d9a) (w 0x263a021c013002e 0x12c4251411d8232 0x6c42aa86ca82a3 0x2f9c17585970b32)) (q (w 0x12ac07e81190d92 0x10c1c28383070e 0x13ac255417b89d6 0xd7c364817d8232) (w 0x5ec02183850706 0x1954267860e82f7 0x35fa0e1c5810bea 0x13443ee4229852a)))) (q (q (q (w 0x111c2228802845f 0x36c0708642846b 0x153413f85ac86bb 0x1cc624427f8aa2) (w 0xff638f8a6086f3 0x11662598a990905 0xe0435a808d0d7a 0xfd40bd8a79070a)) (q (w 0xaf402183fb07de 0xe041c284588907 0xca457a44598086 0x240c24186030462) (w 0xfbc1fd817b08b2 0xac42ed830b07ea 0x125e1c38043070a 0x15dc2bc8aeb14c1))) (q (q (w 0x180c2ab8a848beb 0xac42ed849704fe 0xe141c183870616 0x5ec22c89030906) (w 0x10c1fa83ef07f6 0xebc22288b6892f 0x11441bb8bfe8e3b 0x133c23a871d07d6)) (q (w 0xddc35a860b09a2 0x1aec1c786c908a2 0xe0c1c38aa30aae 0x1afc2fa8483092e) (w 0x116435e83811206 0xfbc1fa817b14f2 0xe3c458804307f6 0x17d455185570d76)))))) (q (q (q (q (q (w 0x120c1c18381070e 0xfec0bd89030d7e 0x1af402183f507de 0x1b2a1bbc49708b2) (w 0x125c3648377040a 0x5ec53c84830d6e 0x10c1fd83ef07ea 0x29e435a886886ef)) (q (w 0xfec1f783f502f6 0x165429944598086 0x9444a64483835a 0x3ec128cc1b0a66) (w 0x348c2368381070e 0x10c1fa83fb07de 0x1adc41e8a610906 0x1b341c0838708b2))) (q (q (w 0x29e403386bf06ee 0xfec1f783f502f6 0x9244c343778086 0x120e259847e88b3) (w 0xe041c283770d7a 0xff447843778086 0xb2c2e2817f12c6 0x2a64366833b058e)) (q (w 0xe041c3848501ae 0x1afc00386bd070a 0xfd40bd8a790e9e 0x1e5c02183fb07de) (w 0x7442b1437786ee 0x123a1fec5550a9a 0x364224bc4571956 0x13945a245f58c0e)))) (q (q (q (w 0x176c26580188c0f 0x28ca35ac50d077a 0x2e1c0d5834716c6 0xcac299471d8a1a) (w 0x35da38fc2cf0657 0xb3c24285d108c2 0x19c02787a705a6 0x2e74231832c8e5b)) (q (w 0x169c4fc872c8e67 0x17fc2fe823910be 0x149c310472d8e6e 0x23fc3cb81db0aa2) (w 0x69c0d5850d0e5a 0x1cb60d08315059e 0x1d3e39b8d191479 0x6ac3eec79703b6))) (q (q (w 0x20de5e48846905b 0x21e6501859f12b1 0x220e11b8ca10cf1 0x22662cf844516cd) (w 0xf744f98c3701cd 0x1fdc3c640e785c2 0xf4527478d8966 0x2e421a80ae916b)) (q (w 0x242e14b8b38886b 0x12a24a6c5791485 0x2a8a4afc439087a 0xef449c49879b32) (w 0x524191814e9273 0x1006200839a8647 0xfe423a833106b1 0x271e2228d8e86b3))))) (q (q (q (q (w 0x25424fec50d1665 0x13bc4fc49518616 0x8fc11e82ca943b 0x28f62758c1e847b) (w 0x335a527c39d090d 0x2422528c44b0892 0x2343ad49098be2 0xcd419e8c2e94bf)) (q (w 0xa5c56b8a210b3e 0x1b7c4778c0294ff 0x44457e46df8936 0x1d52542caa5022e) (w 0x4641884a9f86be 0xb0e31982c29667 0x258436c8a5112b9 0x294436c4b878962))) (q (q (w 0x1d0c2598c289713 0x2e1c3b486330eba 0x1d723a1c7690c66 0x1d0c3b0804f170e) (w 0x29423a1c7690c66 0x2e1e27f850509ca 0x176421d8b7b060d 0x46425284a902d2)) (q (w 0xd5c1af8755177b 0x1d8425887431862 0x12cc52f875c9793 0x212252fc7630962) (w 0x68c29785310826 0x2f6e03783d89093 0x1402584c3c31611 0xaac2c94bdd881a)))) (q (q (q (w 0x3046099816697ff 0x143453383c50a9d 0x34c36943c58aae 0x30a609881468da7) (w 0x32425284c70bb5 0x143422f8481018a 0x315e08886cc9857 0x18f2635c1190955)) (q (w 0x1cf263ec06f00d2 0x117c2514c9f90d2 0x15e465244a3895e 0x19d43438abc9947) (w 0x28ac10085bd051e 0x12dc22187630eae 0x28ae2bc857f0b02 0x2cd61fb84e51669))) (q (q (w 0x1a542cc82371369 0x16042bf8a2b0762 0x28ae25b87630eae 0x110c30885f50c15) (w 0x1e4c1e845f59456 0x14dc2218b350eba 0x28ae25988b90712 0xa41f582951569)) (q (w 0x2ae456f8ca30b7e 0x14242bc8a431496 0x110c3b187570ebe 0x18d45c34a4b896e) (w 0xe2462a875d095a 0xfdc22686050886 0x28ae3ad8a2b07e2 0x2af401180691521))))))) (q (q (q (q (q (q (w 0x26b462a8b7507ae 0x11fc256875d0f26 0x1d5c52585111456 0x17d429b84610886) (w 0x166417245f58eb6 0x2d7406380f685cb 0x284c31040f796b6 0x2d7424080f70282)) (q (w 0x11842218599095a 0x1d0c3b38b5b0bfa 0x3de3ad85f50ed2 0x17d61988db31255) (w 0x1d520dfc64f037d 0x170c2278b3d18d6 0x26b603b8a0c8c9f 0x283628685591859))) (q (q (w 0x129a509c11702d1 0x44c1814a2b8786 0x3c43984a4b8572 0x1a6c06283828e63) (w 0x28aa251c4a3168e 0x45c62b469b822e 0x2ad612185229523 0xfc436c8a511919)) (q (w 0x13942748cd6966b 0xf441d68a7a968f 0x11fc1c48c8d0886 0x2cd45a386f70e62) (w 0x2d233dc45f0cf6 0x12b433d4a7b812a 0x2c6c2518a8e8cf7 0x370259ac45f095e)))) (q (q (q (w 0xa0c2d64327864e 0xdc20a83a6968f 0xc7c1258dc0806f 0x15542868562970f) (w 0xeb40f681b10aa6 0x78461d83d50b66 0x165c3564c5580e6 0x1ab614b8b6703da)) (q (w 0x3072468c8d1024d 0x2e5a62bc86d092e 0x32c624a848f0b8e 0x32ce3cc80910efd) (w 0xac416c82f50c91 0x334e1418306996f 0x154266cc1d7104e 0x119c008850d12aa))) (q (q (w 0xc7c17882d892ab 0xb3c6ac4cdb8562 0x2c28684c90faa 0x33c23384630ba2) (w 0x336c4aa854e8993 0x132628680cb0992 0xc1c21c811311c9 0xca400885510a9e)) (q (w 0x143415884c90bb6 0x336e1698ac892ab 0x32dc07680c50faa 0xcb4192832912aa) (w 0xac428684c90bb6 0xb740768ac88993 0x8e40d3852f04b2 0x5c158850d03ae))))) (q (q (q (q (w 0x2d1c18349558992 0x10e415880c5196f 0x14344aa854f0aa2 0x14bc12c82dc92ab) (w 0x43c66c4ce9834e 0x13244aa8ce90472 0x5e158850d002e 0x17c1e08cd90b59)) (q (w 0x76c2a8854f0993 0x1b024aac50d0562 0x5c4aa86bd00ce 0x75c049882692ab) (w 0x6ac56482dd1096 0xac428689550012 0x16541a282388127 0x2b241d08ce905ba))) (q (q (w 0xe0c0d585310a5e 0x1534413817903b6 0x5c158850d0a9e 0x69c5648ce882f3) (w 0x2fd24aac2b10a1a 0x2fd60bc850d03b6 0x2fd41c183f504fd 0x16525fac0170a1a)) (q (w 0x6ac298852f0742 0x2554049850d17ea 0x33645fb85508127 0x143404981d70b4e) (w 0x24e02181790562 0x5e629888ed0701 0x15340ed83830356 0x2dcc00b850d0a9e)))) (q (q (q (w 0x6ac1bb4bf58126 0x15420bcc17917ef 0x14340bc81db0992 0x24c5b980170562) (w 0x5c0bc409397ea 0x2aba264c0430a1a 0xd142ca4aaf8786 0x296c1d082dd0a5e)) (q (w 0x2fd628683810076 0x2fd429881ab02f5 0x2d640eb89550472 0x132400b82b10aa2) (w 0x2d662868093155e 0x11942ed86170b29 0x2b241d082dd001e 0xe0c0d585310a5e))) (q (q (w 0x132400b82b112aa 0x2d641de850d155e 0x24845a840178126 0x132400b800d02ee) (w 0x5e2868093155e 0xfc419485890c05 0x5de63685328127 0x21c2264c2d315b5)) (q (w 0xe845d5461788ca 0x1a62438c1ab001e 0x1d0463e862f0f1e 0xf541e884451122) (w 0x2da490c0bb0712 0x24840bb49558896 0xffc2c483570bde 0x119c00c83070bb6)))))) (q (q (q (q (q (w 0x185c438817b0226 0x10c2ac82b10a1a 0xf0c00b854b075a 0xb842448209077a) (w 0xfe077803e82ef 0x19242ed81350c05 0x1434089846701d2 0x346453641358562)) (q (w 0x6ac07782dd0692 0x10c15881350706 0xfc41e180170a96 0xb413b88d0826b) (w 0x163420782dd01ae 0xe84299871f06fe 0x127c1c185db0356 0xbfc18380fd0226))) (q (q (w 0x10c2ac82b10a1a 0x4d41e180170a96 0x163468c413582ee 0x14ca324c1350086) (w 0x180a468c1ab0742 0x5ec23385db0652 0xac4286864911a2 0x4d40bb83f10786)) (q (w 0x19265b18532826b 0x6ac4c989d10076 0xac42868a4b12d2 0x234600b854b0086) (w 0x18d4280844307a1 0x11941c485db098e 0x14340d5800f0a66 0x5c1d685570562)))) (q (q (q (w 0x24860bb8135077a 0x119c35a84c90a65 0x1434490817b074e 0x4d446883c30562) (w 0x2ddc44344c982ee 0x248631a86f511a3 0x2d4600c80e909de 0x11942ed84c71241)) (q (w 0x2d441c1800f01de 0x13242938b6305ba 0x155c158850d026a 0x5c1d680430ab2) (w 0x4d60bb83bd0786 0x90c0cb8ccf0801 0xdd464888870052 0xc1c1ab82971122))) (q (q (w 0x5de15882bd0226 0x21c41218c7f0f51 0x19dc33284b7032e 0x111c22286850d16) (w 0x15dc64888870802 0xa5c44883890a66 0x1dfc15e850d0a22 0x5dc1c181ab003a)) (q (w 0xef410481350e8a 0x144417084890786 0x152c1d680430ab2 0x115c2494135802e) (w 0x1a143458677195a 0xa42008447088a 0xa5c4488c91110e 0x1dfc3d183ad02ef))))) (q (q (q (q (w 0x156428887450f3a 0x1c02263c135002e 0x180c41284c980ce 0xec19548258652) (w 0xe0c0d580ef13a2 0x2b442ed8825018a 0x251c18188e507ee 0x152c158850d05fe)) (q (w 0xcae09a80170086 0x209638580070e01 0xdc23e492181de 0x2d8c143853300fa) (w 0xb74412834d1166 0x10c1c181ab1242 0x2394217843b07da 0xd34324407d80be))) (q (q (w 0x32443a34287859e 0x1f2324c00708fb 0xac428682f3021e 0x152c2a385590aae) (w 0x131c1958135002e 0x3a414382dc80fb 0x23941f683a7104a 0x1bb22a3c00b0022)) (q (w 0x1d3c127825b015e 0x248600b854b0aae 0x251e09984e702c5 0x110c127825b0165) (w 0x1d1c37188871a32 0xc1c1d68921000e 0xe0c02d805700fa 0xcac2a3882501de)))) (q (q (q (w 0x15642a58135098e 0x10c28682b10aae 0x22443a340b3802e 0x96c033860284b7) (w 0xfc423585db0652 0x2cc2998389074e 0x1f418383ad01de 0x131c1958547104a)) (q (w 0x155c2ac854b026a 0x2ce28682b1002e 0x2cc16e83491a31 0x4d40218557104a) (w 0x152c03e8307098e 0xc1c63682b1002e 0x10c2a582b100fa 0x43c1c1407d802e))) (q (q (w 0x3464183805f0167 0x4d615881ab034e 0xe8c143813d02cd 0xfdc21d810f0706) (w 0x128402f88e507da 0x8c41b482ff060e 0x152c03e82b10a1a 0x2ca143c0170086)) (q (w 0x17c47283ed0e3a 0xac417f830705a2 0x212c2a5807d0aae 0xcae00b8043050e) (w 0xd5c1ba82970de9 0xcc414388b30656 0xa1e00b80430ab2 0xac437a8135156d)))))))) (q (q (q (q (q (q (q (w 0x152c2ac82970657 0xa1c03e80170086 0xcac51b81768943 0xeb42ac851113ce) (w 0x11b400b80430a96 0xa1e250828700fa 0xcae16e80f30e15 0x72400280491435)) (q (w 0x199c32885b904d6 0x14cc342868b0aee 0x221c0bf80290802 0x1cc1c489191922) (w 0xa1c3a3825b052e 0x143429b851105c2 0x11b41d68559057a 0x14ca002c01700fa))) (q (q (w 0x1ad41ce8093026a 0xe0c0898b9d060e 0x117c54e85db167e 0x152c03e80050786) (w 0x5c02182b10a1a 0x117c1ce8484800b 0x1f4278801880fb 0x44c5ce84ab0996)) (q (w 0xac422f85db000a 0x10f45a3407d8a1a 0x76c2558555060e 0x3d459f40938236) (w 0x5ec076807c826b 0x143422f8093026a 0xb7203ec0050562 0x334a049c1a70696)))) (q (q (q (w 0xac411c885f03ae 0x180a09ac0050086 0x1ccc26581350126 0x23fc07682b1173a) (w 0x265c42f425b8a1a 0x96a143c3250472 0xfdc2d6425b821e 0x76c2aa83838c06)) (q (w 0x96438f83470702 0x8ac0d382dd0692 0x10c158850d044e 0xe02250c25b000a) (w 0xfc4242871d022a 0x96c02181350c06 0x155c28682b10bb6 0x4541fa4381802e))) (q (q (w 0x16b416e83070356 0xe0411883250652 0x96c00280430aaa 0xe0628682b10bb6) (w 0x217c1928bf705b9 0x12841c0854903b6 0x176c12d8005002e 0x12121c0c50d0562)) (q (w 0x217c11c85a713f2 0xe042fe85ff0126 0xac42ed80050086 0xa1c16c43818a1a) (w 0x14342ed83811182 0xa1e00280430562 0xdfc2078b0d0a01 0xd561aa863516c6))))) (q (q (q (q (w 0xd544388d811561 0x27e402182cf0a66 0x6ac5d2435588c2 0x265c2d3835505ba) (w 0x143442f81350472 0x5c02185570562 0xd56143825b000a 0x20b416e83430e15)) (q (w 0x96c00b85570562 0x1114652438186aa 0x183425e86f5183a 0x229c3868611143e) (w 0xcc41a18577090e 0x11b428682dd0a66 0xfd6048839d07fe 0x2eb2250c87d0e8d))) (q (q (w 0x76c4ee44bd834e 0xd5411883ed000a 0x131e286839d097a 0xe041a183f50e01) (w 0x131c1c281ab05ba 0x1564158828706aa 0x96c03e80170086 0xa1e286839d097a)) (q (w 0x4d21c0c2310b59 0x76c2aa8381022a 0x10c14380f507de 0x12f41f6825b000a) (w 0x1282143c50d073a 0x1cc10e866b0392 0x2443a387830b76 0x18b42b685f71a86)))) (q (q (q (w 0xcaa0e4c9b50732 0xac4103872d1096 0x1f43d98043000a 0x7246a180170aae) (w 0x2d1c20d843d0866 0x144417083570506 0x165c02085590a6e 0x1428681db0aaa)) (q (w 0x144c00b855700fa 0xd141aa407d8562 0xd1c38e82dd0b16 0x1f41bb80f50356) (w 0x155c158850d050e 0x262a03ec25b002e 0x2c4c18341c98236 0x132c30142078aaa))) (q (q (w 0x119c56d85db065a 0xc1c14188b2843b 0x6c438082dd0aaa 0x874324891902fe) (w 0x43c14b80070562 0x5c02185590a1a 0x46c324425b800a 0xb6c4c9817f06ee)) (q (w 0xd2413b42878562 0xc408c86e3104a 0x6ac16e8533006e 0x110c2bb851306ee) (w 0x15542cb8b670b72 0x143414382f505e6 0x1c03e80050562 0x5c2ac8557052e)))))) (q (q (q (q (q (w 0xd5c24c428784b6 0xac416e833106ea 0x32dc2aa432b852e 0x1940d8861d065b) (w 0x6ac0f781e906ee 0x14158850d02fe 0xd0c1a4813483d3 0xa1c0f4832a868b)) (q (w 0xb720f4c29704b6 0x143410e425b868a 0xd1437a421d8562 0x81a143c0170ab2) (w 0x6ac1bb832b83b6 0xac4286828705ba 0x1d1c10e8753000a 0x46400b80070ab2))) (q (q (w 0x156400381e90e8e 0xa1454141e9802e 0x454459837704f2 0x5fc221855505ba) (w 0x1ab437f86e10362 0x143403989191922 0xa5c00280430562 0x5c2ac807d0e8a)) (q (w 0x5fc12d4287821e 0xa5c1438c910dfe 0x1f415881e90e8a 0x81a0f4c0170ab2) (w 0xa5c3d489190362 0x1b145878630840f 0x16e41ba824517a6 0x1554183859706ae)))) (q (q (q (w 0x1240d88445088e 0x49c48c8c910d5a 0x28dc14b82b100e6 0x81e158820701ae) (w 0x1d4c37a832b15e1 0xac42868511040e 0x5c2ac807d000a 0x4643a3420783d2)) (q (w 0x24a212dc745000e 0x24a412d428781fa 0x7a406b820701fa 0x7a603e80170ab2) (w 0x81e07480ef06ed 0x3540d385d1119d 0xac41a2812f05ba 0x20943d3425b8086))) (q (q (w 0x7a403e821d04b6 0x1f7210ec0170aae 0x5c2ab81ab034e 0xb741a2870a84b7) (w 0x7a4158821d04b6 0x280210ec0170aae 0x2ca4376807f161a 0x1f438586350232)) (q (w 0x87400b855703d2 0x35c1438750843b 0x2d41d3845884b7 0x16b4559808307da) (w 0x76c04a85550e9e 0x1c2c6e280ef040e 0x7a410e825b0dda 0x15642ab82b10a1a))))) (q (q (q (q (w 0x7a603e8005002e 0xa5c648834d13f5 0x87606b80670e02 0x1bfc08a834d06a1) (w 0xa1c06b821d0dc2 0x19c3a3421d8562 0x46410e825b8e8a 0x7a403e80170ab2)) (q (w 0x37144ad8554843b 0x1ab448c84430362 0xac425a8073052e 0x226c25e428784b6) (w 0x13a409a80190696 0x176c25585ff09ea 0xa1c30b8467127a 0x1564002807d043a))) (q (q (w 0xac40f480170aae 0x76c19641358a1a 0xa1c30b887106ee 0x1564002807d043a) (w 0xac40f480170aae 0x3462195c1350a1a 0xc1c42586210b16 0x10c15885490b4e)) (q (w 0xcac27484ab0ba2 0x1f40f4821d050e 0x1564002850d0aae 0x246c36b432d802e) (w 0xa74019802d086a 0x18840d5858b05ba 0x75c0ed884b06ee 0x174419685550362)))) (q (q (q (w 0xa1c02184e90956 0x1564002807d043a 0xac40f480170aae 0x1619581350a1a) (w 0x1d7200bc9f90a59 0x1f63ad8767000e 0x4d63d380670f65 0x180a0f4c5d908fd)) (q (w 0x195210ec8ef0462 0xa1e4878cdd1956 0x23c2195c38f10c1 0xcb619d85f111b6) (w 0x258c2d0871314b9 0x20ea1a2c5f11946 0x79c2b743478b8a 0x123402382eb05ce))) (q (q (w 0x100c20383d916ea 0xb6415a837683cf 0xba21a5c2df0356 0xfca174c2e71a5e) (w 0x198c31b835d08aa 0xd56034806f0cba 0x33441d68b7507d5 0x11d41fe8cd50972)) (q (w 0x171c283862b08e2 0x1d7c1aa8acd0b82 0x1a439e8c051126 0x1d5c3b1807300de) (w 0x1d8428686ac8703 0x2d9c5ab83ad0a76 0x246403981e107ae 0x14ec3b043ef852e))))))) (q (q (q (q (q (q (w 0x1d521fac59718aa 0x1d7a1fecc53191e 0x8841ba44598bbe 0x1904229835b0bf6) (w 0x65c32e821b0cee 0x1d520cbc7570ec6 0x13ac37b811d1642 0x9ac0cb823b0486)) (q (w 0x1d8428684590b72 0x1774236807d0e2a 0x1d7c14b8c911232 0xe441c5838915b2) (w 0xf5c36c844507aa 0x15dc4ce419780e6 0x65c29b85610a6a 0x2b641ea875f0712))) (q (q (w 0x5fc03981e10bba 0xfd20cbc2971922 0x8862dc85bf0792 0x11d21f7c5af07dd) (w 0x1a4c33e8cd108a6 0x13ac1fe43f58d1a 0x11141e483f50776 0x8841f785bd088e)) (q (w 0x6c40cb83ad009a 0x1d8c14b83171232 0x11b403e80070eae 0x65e03985dd03c2) (w 0x330c06d80e10c79 0xfbe0cb873c8443 0x111c43681e70b7d 0x83419a8a5d101a)))) (q (q (q (w 0x137c1af85a110fe 0x1d8c2f8880f0852 0x1da43ae87550eae 0x90430641e796b6) (w 0x1a521fac33d06ea 0x2efa1fec569084e 0x11665ba886d080a 0x2564247845707f9)) (q (w 0x59a1fec67917d6 0x15646e944998262 0x8b6275822c897b 0x1fda263c0f30e61) (w 0x18cc29244cb8c66 0x151e23286068a4b 0x277a2a4c6330f19 0x159c58f456f8892))) (q (q (w 0x17ee2868bee8bbf 0x3672303c38f1009 0x3cc540461d8086 0xd6607183588c93) (w 0xc8a328cb210ee1 0x1402335c37f1836 0x3c1bb468589ce 0x1b16099812f0d6b)) (q (w 0x143467981a11aad 0x203426a886c8e3b 0x264238fc6770d4a 0x12e4307472d844e) (w 0x19c3cf47318be6 0x112c53047338f56 0x53a3a7c505179a 0x4403c478d869a))))) (q (q (q (q (w 0xc6417347dd8016 0xc3c5b247f78636 0x209653f8908900b 0x1414416c44b19c9) (w 0x217e25889610a06 0x2e4c35089b307c5 0x19c3d084b3179a 0x217e319885f0f5a)) (q (w 0x21f603380910f41 0x233e28289610add 0x1eb43d0856f1919 0x21f43d689e910fa) (w 0x20b6224882c91b7 0xe24490c5890831 0x1a9c44484710f6e 0x18c43f085f70b3e))) (q (q (w 0x18143e0878b0c5e 0x13ac3d6492987fe 0xec365495b80ce 0x345420c80c7012a) (w 0x89c2c7816502d2 0xd7c3ba811d0232 0x1eb4397892906ae 0x16da494c08500ce)) (q (w 0xa3c14a83990bbe 0x1114501859f071e 0x1e343b0499199aa 0x200a4cbc0d701c6) (w 0x24a44c889dd961e 0x18143e0878b12b6 0x19c042899707fe 0x110414185aa9253)))) (q (q (q (w 0x16ae08b83bf02d2 0xddc103807f0f19 0x2e1c0b4495b93d6 0xb4624814f01fa) (w 0x1fc01580b100ca 0x265e09781629323 0x1d844c886cb0222 0x13a404e85ab12b6)) (q (w 0x1cbc416892919ca 0x1eb44f480670f5a 0x13a427e46cb80ce 0x236c3e2472f8892) (w 0x1e8425688cf0c66 0x1c5c42f482d8d96 0x1eb404887c50c66 0x1b2e36587a1105a))) (q (q (w 0x12c4416c6330b39 0x1b2e36586e690bf 0x25623d8c4230f61 0xa7246dc421083e) (w 0x1d1214ec22b0462 0xf52494c7530122 0x1f42200c3d70802 0xeac20c4991800e)) (q (w 0x2d9457087c693bf 0x279e26e84b306be 0x1ea43a987cd10d1 0x286e07e880693f7) (w 0x2f2c25988690f51 0x1d4c3e681070efa 0x31043df4a7f8f6a 0x29fc2ad855d0f8e)))))) (q (q (q (q (q (w 0x1ed253fc7b50ea6 0x31643da49fb93f6 0x12cc5b287c70b32 0x27ee53f875313f6) (w 0x279c0a883ad1001 0x1df20a8c45f0b32 0x1f1c0a889e7845a 0x17b42ae87bf16ca)) (q (w 0x5463a989fb0962 0x28d625883ad1469 0x35c67c819f1155 0x113c40b817b07e6) (w 0x1df451a893d0bb2 0x5443d48801075a 0x17b42ae87bf0b32 0x27ec2588b650f8e))) (q (q (w 0x170c59e417b8ea6 0xa542be899c902f 0x1c34488825f0cf2 0xfcc06b8cf906ba) (w 0xedc0bd88171786 0x1f340a887a91002 0x15743df85990f32 0x12c45b287c70bda)) (q (w 0x2cd20a8c75313f6 0xb920bdc4eb0e76 0x2d5407e84a9075a 0x13f2400c76906be) (w 0x2446442881797da 0xb9a49ec73b150a 0x20043e3893d01fa 0x1da427584b1054a)))) (q (q (q (w 0xc343be835f061e 0x2006377875302a2 0x1ed41878abf0ed1 0x544186877d1002) (w 0xd7c3fa41518ea6 0x14ac0a847f589ba 0x24f606b88e89003 0x1bbc3868085029e)) (q (w 0x2006400833102a2 0x36c1da86470405 0x23a426f83d501c2 0x1e643e687db1376) (w 0x1efc2138073020e 0x275619889d48407 0x1c324fdc7f51675 0x30ec1c48a3598e6))) (q (q (w 0x25ac10187a913f6 0x29fe0a882050f8e 0x5440f08a350621 0x27ec61d838905c2) (w 0x36da4fdc1510f52 0xe241d383d50012 0x80c2868557108e 0x11b417081e11002)) (q (w 0x54410287c700e6 0x29fc61b87688407 0x80e1af820313f6 0x24dc04a81d910b9) (w 0xeb43778aa3130e 0x155c28682e111ba 0xaac14885929003 0x38406d82e705d6))))) (q (q (q (q (w 0x1f1c40087bf11d2 0x41c102807308a2 0xd7c10184b30f52 0x5440f087990f9a) (w 0x175451542038fea 0x137459a47f5969e 0x1ed422f8a1b1542 0x245a400c73b0406)) (q (w 0x1efc50884430962 0x1ea410187b502a2 0x6ac18848019002 0x27ee4b58a8513fa) (w 0x1f1c4fd8a8b126d 0x13ac48c81b10372 0x78439d82971002 0x1ed4258807305c2))) (q (q (w 0x1f1a101c1510406 0x2db407e8bb11556 0x35c16c870d1166 0xac418587b50e76) (w 0x1ed43df8c830e86 0x1df425987a90962 0x22a44d548018406 0xc0c0ef8b6d1a32)) (q (w 0x1cec07e87d51332 0x1f1c4be80050562 0x1d0c1858801000a 0x544101877d03c2) (w 0x1ea425887b508a2 0x35cc6a048018966 0x1f341d98887088a 0x4040828151138a)))) (q (q (q (w 0x12c43da87c71762 0x338a4d5c4b30f52 0x153c4a38b8f12aa 0x30f40ed805b00be) (w 0x80c3be827f0e6a 0x12c44d5850d0aae 0x211c48a83a693f7 0x27ec1f68449013a)) (q (w 0x155c25986ef0e1a 0x38c6b189ab0a1a 0x1ed43d484511002 0x273a400c4b10966) (w 0x81c4cc896d00a6 0x1bbc38681451166 0x32440bf88a11156 0x1d0c158830b0e76))) (q (q (w 0xa5c101877d0422 0xc2c2f6855f02a2 0x1df40f082110e86 0x1efc40081510406) (w 0x273e45a8ae49357 0x78418582b11156 0x54440082030efa 0x5424fdc9ab0f52)) (q (w 0x2c2c35f4a1b98de 0x27ec2f680f50abe 0x1d0c18582b1053e 0x1efc0a881e11436) (w 0x1df440089ab0f52 0xd5c61c49ab8406 0x1ed44e587d513f7 0x1410987c702f6))))))))) (q (q (q (q (q (q (q (q (w 0x1df44d5830b0562 0x27ec180417b8406 0x2544fd81689437 0x137450d82b90d7e) (w 0x25ac3e38a390dde 0x1df44e588011356 0x1a043774a1b8406 0x14c2340ca3909ba)) (q (w 0x2e540d68595073a 0x1f1c2ab85fb044e 0xbb417786bf0d02 0x5440f085d70572) (w 0x26ac50d89cb02f6 0x17ea0bdc2030efa 0x286e2ab8cd903b6 0x286c3e389fb0d01))) (q (q (w 0x5ec38689010d7e 0x80c3be89cb1356 0x5ec2b8870c82f7 0x1ed20bdc8011356) (w 0x80c3be817b045a 0xefc69486d482f7 0x1afa340c4eb17be 0x4740418681102e)) (q (w 0x13ac44284a9182a 0x200439d86ef0232 0x1a0638682030efa 0x2eda35fc30b16d9) (w 0x28e44e28101020a 0x238a082c4271762 0x366c0528c3d12aa 0xbb42fd89371aaa)))) (q (q (q (w 0x1f1c2ab896b05de 0x5443e685d7020a 0x5ec3d486810f6a 0x1df440089ab0dde) (w 0x239413f40a58406 0x17ec1788d5505db 0x14344b58cd91436 0x4143e3473b8aae)) (q (w 0x1ed40a887cd0e76 0x1bbc0bd87a90d02 0x80c3be88011356 0x1c32052c70d014a) (w 0x41618582b1160e 0x272c08283790ed1 0x5ec3d480a501fa 0x80c3be89ab02a2))) (q (q (w 0x30d2082c991014b 0x9fc55183ed0012 0x67419141518a1a 0x19ac575852f006e) (w 0x11546a0417b8a1a 0x80e23b847308a6 0x1a9a340c2b10605 0x2b5a39dc40308a6)) (q (w 0xa2c33a891904d6 0xd7431e87fb066a 0x1cc14887af0f06 0x1282145c0e101b6) (w 0xe3c0f08891009a 0xa2e432828b00e6 0x28441aec453138d 0x1ebc3c183f308ee))))) (q (q (q (q (w 0x1c02400c28b071e 0x1ed440080d70212 0x8443ae81e10516 0xf1c49d428b8a22) (w 0x17c443f480199ae 0x25560cb8766902f 0x19ec3ad49918e86 0x1d0c3b38b5b1322)) (q (w 0x60c28d49918ed2 0xdd42e085f304de 0x2b5c2108b9f12c6 0x15e46528713052e) (w 0xf345b885528307 0x1d7424b8563075a 0x1954617875b0cf6 0x329467885970e26))) (q (q (w 0x1d94612890915ae 0x1d8c2ee85f1102e 0x15e40f085110eae 0xf3614b89910ec2) (w 0x76c18285e10fd5 0x1b340ad81550a26 0x288419885f5029a 0x1fcc48780850eaa)) (q (w 0x1b6428284fd17d6 0x1d5c65284430806 0x1d9c25987f10ec2 0x1d6c33d875d079a) (w 0x205c3b185a10b2e 0x2b5c4c885790eca 0x55637b8991052e 0x5560aa89091321)))) (q (q (q (w 0x1b321e6ca891321 0x1fc041825f1a8e 0x52c0a7842b0082 0xcc419a833d0c7a) (w 0x283c06d8cc307d6 0x218464e8a5901ae 0x1d5c3b1871510ca 0x219446389910af2)) (q (w 0xf3422384450db2 0xa5c4c885111126 0x2fc093415582aa 0x4044b940bf8182) (w 0x32ac3ad867b0eba 0x1d8c48c8845190e 0x298c55c87570402 0x15e40aa82970a12))) (q (q (w 0x1d8c0c140c19322 0x2b5a080c9910eae 0xa4408083350182 0x3064c8829700e6) (w 0x4062c284d10c15 0x23bc142828302cd 0x12cc49b854f0da6 0x14344b585570362)) (q (w 0xa5c3af89190dee 0xc4430284890182 0x1374102876103c2 0x60e3aa8743121e) (w 0x1743b089370751 0x251c07b88b900be 0x12cc27e844b14a2 0x80604a800908da)))))) (q (q (q (q (q (w 0x13f4263880b14a1 0x121a100c4b30402 0x1f643a1439f873e 0x80436c43cd89ba) (w 0x11c2100c6f7079a 0x351452e8c2f0716 0x1f646538335067a 0x1d5c3b185f1084e)) (q (w 0x8043ad84510e86 0x1d8c100875b193e 0x15745e58a9e8403 0x1d7c3c98a0a879b) (w 0x1d841008a5f079a 0x8046008a9e879b 0x1421e6ca5f079a 0x110c2978da30ffe))) (q (q (w 0x16e42de85770db2 0x1cf4060875f052e 0x299c3148d5080a3 0x14342ab80510b2e) (w 0x1cf4060875f0402 0x12cc3ad8451079a 0x130c2c08bea8807 0xd841ad87cb1472)) (q (w 0x1d843a187570ec6 0x10842bf84c28843 0x1cf43a182010f96 0x100e2018421879a) (w 0x28e426f880d0b71 0x125e1b0835b084e 0xbd447283ed11c5 0x165c533854f03b6)))) (q (q (q (w 0x155c28686f700a2 0x122439e80c10ebe 0x10844b5818306ae 0xf3439e80c10ebe) (w 0x2f22060c2010806 0x60e060875d09d6 0x335c0d483a113f9 0x209c44283bd111e)) (q (w 0x13ac5998a8514ce 0x143418880510b2e 0x1bdc0c1855712d6 0x3043ae84b10e2a) (w 0x68c564817a80a3 0x12c42ae8605150a 0x151c400417b8a1a 0x13f4528844b0892))) (q (q (w 0x1d0c38a84eb02f6 0x1d7425880510cf6 0x14637b86d90182 0x294449d83ad116d) (w 0x1d7c27584fd0886 0x1d6c25880510db2 0x146060875d0cf6 0x30622f84a30901)) (q (w 0x5ee2e085071119 0x34606980d10bb5 0x315a0c1c6691961 0x45409d83ad08b2) (w 0x1b644808db30d9a 0x258c2bc83311256 0x1c3ad87570ec6 0x17c40288767084e))))) (q (q (q (q (w 0x2f941cc86548277 0x34442cb825f08b2 0x4ec3af8c05149a 0x1d5c3b181d110fe) (w 0x13c3b484270be2 0x110c5c189588277 0x6c42aa86ad0b2e 0x5dc31a8919075a)) (q (w 0x1c3ab8763052e 0x1443b3804f0ed2 0x5543af850d00e6 0x4ee09d873d0a6e) (w 0x309466182431575 0x24244b1896701c2 0x1d8c2f888650af2 0x1b320aac38f0eae))) (q (q (w 0x35c413c82b9042a 0x30145268559141a 0x5de08c81d10a1a 0xa142218065016d) (w 0x23bc45b8ad9171e 0x19ec3ad83ad077a 0x35c68a88c68403 0x17641f98dc5042b)) (q (w 0x8042758c6b0c9e 0x1b6408c87150b2e 0x4ec3ae867b0eb6 0x15542ea8c6a8403) (w 0x16bc10a869c84f3 0x110c03283811262 0x9e41d688b715b2 0x1da40e8871509d6)))) (q (q (q (w 0x1b640f0875f02aa 0x804028867b0eb6 0x5dc3af81550ed2 0x4ec3ae867b0eb6) (w 0x19ec3ad83ef03c2 0x1443b3813b0eba 0x1a4c20e83ba8277 0x48466883d507b2)) (q (w 0x5a46aa8c7a82ef 0x8061d682e506ae 0x345414d89ad01f5 0x1c9452886f7131e) (w 0x31ac2ec846708ca 0x1cf427586d90402 0x1d8438a8769032e 0x1d9c09d807d0232))) (q (q (w 0x5ea10ac05108da 0x14fc3d8875f185e 0x7fc0f985431286 0xc1c18081b1062e) (w 0xe6443f835706c2 0x1d8c3e585f11862 0x1f408c87610eae 0x854028846d0276)) (q (w 0x80436c417b8bb2 0x5ec14084dd0956 0x11b403e8119042a 0x1f6028813b0ec2) (w 0x3de28080f71711 0x1d8407b84dd1265 0x2d6c31a87690be2 0x1443b3875b0cf6))))))) (q (q (q (q (q (q (w 0x7ba03ec13b00fa 0x11ea011c0230052 0x3de45b83f3075a 0x18b408181771239) (w 0x34da09dc35f170a 0x3644306417b8206 0x25520ffc4470afe 0x2e143aa420180a2)) (q (w 0x35c6df421580fa 0x12ac3af8a9107e6 0x6c42aa85d50a1a 0x1cf417382eb0b96) (w 0x65c275835f0db2 0x1d6c10a85970f96 0x1f43aa8b5b0cf6 0x1da437b80510ece))) (q (q (w 0x1b340fd89ac842b 0x1754233854d0aaa 0x165c3e5869f0956 0x27a452881970e7a) (w 0x3f427586d90dee 0x2d6c33d875b042a 0x7ee02887670ed2 0x2a5c09d85591125)) (q (w 0x1cf424487570a6e 0x85407e84eb032e 0x7ec59e83470362 0x1d545ad867b0eb6) (w 0x1443b3876900fa 0x313466886b884f3 0x9e43b08a4709c6 0x2cf431885c10bee)))) (q (q (q (w 0xd7c08181fb0c9e 0x12243ab876309d6 0x1d545ad867b0eb6 0x1443b3876900fa) (w 0x5543af41fb842a 0x1d6a10ac1e10ab2 0x1d7a100c67b0402 0x1cf40aa82151362)) (q (w 0x1d6c2cb81fb0402 0x1f2c4da41558cf6 0x1f43aa835f03f6 0x26d40aa81e68403) (w 0x7ec1af82010a6e 0x1443b3807d0eaa 0x1d9c03e81e682ab 0x19d20f3c53700a2))) (q (q (w 0x27d463e81210fee 0x1cc42c085af07ae 0x1d8c4018c87161e 0x1d542cf85a10eae) (w 0x116424487d900fa 0x5541d6867b0eb6 0x1f43aa835f03ce 0x79c1af89b483cf)) (q (w 0x2a7a0f3c07d0eaa 0x248444941fb80fa 0x200c25c8a7d0712 0x335c52883ff010a) (w 0x2a8437b859f13d2 0x5541de848917ce 0x19ec3ad86d903f6 0x1d540f3876916b6))))) (q (q (q (q (w 0x1d5c028876700fa 0x4e45ae41fb8ec6 0x68c2c486cd19ae 0x14342ac85310a5a) (w 0xf0c1de83891126 0x1d6c0cb873d02aa 0x79c3b48b5b0cf6 0x11d209cc0510ece)) (q (w 0x167c223806f1086 0x4ec1e883d502ee 0x1d8c0fd81030272 0x14dc0aa83ad0eae) (w 0x2d6c33d875b0912 0x79c3b4807d0eaa 0x2cf2028c0510ece 0x1d843e5853d0b82))) (q (q (w 0x1d540aa83ad00a2 0x10ec119405180fa 0x1f6203889680df 0x146209cc28b0f39) (w 0x18f42dd413b8726 0x244003879e82ab 0x118419080d482ef 0x25453082390d76)) (q (w 0x1cac0b0809d0136 0x224192823881ab 0x2740ae809b14c2 0x22604280830e56) (w 0x57648081150d75 0x65e27384ed14c1 0x35404481e782ce 0x51403f80850106)))) (q (q (q (w 0xea457440898286 0x121206ac44914c2 0x14c1d486bb019e 0x1fc04280d5016e) (w 0x26c0cb8163028a 0x34645c3831f06d6 0x20c39581430112 0x2b42204089810a)) (q (w 0x33e22487e2815b 0x35635d801500a6 0x1fc044809b0c96 0x2b20a1c133010a) (w 0x10bc05b40ad80ae 0xa0c13a80ad00c6 0x540a1816904f6 0x192c0a586bb0266))) (q (q (w 0x26c044807f010a 0x1cac4bb8085032e 0x79a031c0890106 0x1aec04a813f010a) (w 0x22603f806301d6 0x50e0b180fd0ff1 0x14409f8085032e 0x3ac35d809501e6)) (q (w 0x1dcc1ab807f00c6 0x20c39580891a32 0x226042819680c7 0x8e435d8601026d) (w 0x27404d809514c2 0x1fc04280830e56 0x35411c41378112 0x12640b48133025e)))))) (q (q (q (q (q (w 0x20c395813702ce 0x356044807f010a 0x9d40568449016d 0x1cac68c82390e52) (w 0x11244e18440815b 0x1eac03387bf0be2 0x8c4633885d022e 0x1cac68c8357015a)) (q (w 0x18f46618470815b 0x36c0708d41026f 0x1efc48784e1192e 0x45c3d5806708a2) (w 0x12dc099816301fa 0x1ee402080ad14c2 0x18c3cf80850f0e 0x35468c87730112))) (q (q (w 0x1d22056c72b0106 0x79e3dc8205011a 0x11244728b2d082d 0xd0c5c38729016e) (w 0x2144bc80791536 0x1edc43480cd00fe 0x1aec39587b903ce 0x1dcc68280e300fe)) (q (w 0x4443d58c970f56 0x241c097816301fa 0x18c3cf80ad0d76 0x35468c808900fe) (w 0x1332031c72b0106 0x8e435d84690652 0x26c04a815714c2 0x22406a8063013a)))) (q (q (q (w 0x1cac041808500fe 0x8e4194885280c7 0x2260af809b0e56 0x18b42148d450ca9) (w 0x1e1c3dc87e50fb2 0x17bc198863f09a2 0x20cc20b814d0f7e 0x298425b80890476)) (q (w 0x2741ab812f00c6 0x3ac3cf80cb02be 0x277a044c0e900a2 0x53418f823904b2) (w 0x1cac07580890896 0x22604d812f00c6 0x522056c6eb1099 0x22609780630112))) (q (q (w 0x2e1c05a844b032d 0x1cac0448163029a 0x522044c12f00c6 0x18c04480cb818a) (w 0x18c0654089825e 0xdec23a40cb825e 0x18fc2678451091e 0x3ac3cf84eb0f56)) (q (w 0x1443df814901ae 0x137404d88b310b2 0x1ee4065816502c2 0x4bc05d80630e56) (w 0x2be45c840898112 0x2240a640bb8fc2 0x1642044c063025e 0x112c20c80fb1836))))) (q (q (q (q (w 0x11b404480630756 0x32e0cb8605057a 0x19c066c4eb0f55 0x1e6a065c0cb0f7e) (w 0x24ca06ac45f095a 0xab45ff41e792ae 0x1ed408287a883f7 0x3c407583768403)) (q (w 0x41c46b87a0842b 0x1d143ce82a5009e 0x7aa119c2bd1602 0x40c3f488150242) (w 0x215c46f836301fe 0x139c42941eb8372 0x98e131827084b3 0x9c60ef8b051a1d))) (q (q (w 0x44e08d811306ed 0x9e638080070dfd 0xc7e02a80530609 0xc963d680070f41) (w 0xb2a194ccaf0ca9 0xcfe19f8c7f048a 0x1eaa1a1c87d0f59 0x4439a417782ee)) (q (w 0x3ec0088ce6868f 0x1434564803903e6 0x196a1b1c4b30aae 0x3ec11380111a7a) (w 0x155c2868039035a 0x155c28683631592 0x14342448cdb0966 0x1dc21b1c4b30aae)))) (q (q (q (w 0x1be21b1c3630962 0x239459a8ac90cd6 0x10d405c827f09ee 0x17ec0e981fd0db6) (w 0xdfc1138b430e32 0x28c40ce852f049e 0x25ac18785570a1a 0x14bc1ce859483fb)) (q (w 0xe062ab850d13fa 0x118424080d70595 0xc3c028833b02fe 0x5a1e6c77d12d6) (w 0x1df42f883cd0b52 0x24dc21c830f00a2 0x155c4b581f30a9e 0x23ac00b43cd8a1a))) (q (q (w 0x30b41bb8c2b0fe2 0x10e41e6804f0ee2 0x14340f989370a9e 0x12f44b5830f0aae) (w 0xddc06485da83e7 0x1dc4616845f151e 0x14bc1c08613009e 0x155c28684bd03e6)) (q (w 0x7f44b5830f1686 0x104c31985948193 0x155c28689fd0a5e 0x2d0a0f9c1fd1686) (w 0xcec16541fd8c66 0x7cc0bf81fd0efa 0x144064876f113a 0x25aa064c96b061e)))))))) (q (q (q (q (q (w 0x53a0f9c0c90622 0x104c4fe82d3059e 0x53a0fec37f0b2a 0xb4c1e6c2cf006e) (w 0x155c286852d0a5e 0x318465e43ef92d6 0x89c32d85fb0b5a 0x155c28683ef03fa)) (q (w 0x7cc37c896b0192 0x13b44c3885c83fb 0x33841e089410146 0x1fc424086c908c2) (w 0x1be40798a4f0ae2 0x7f406485570a1a 0x3265a1863303e6 0x32425984b11601))) (q (q (w 0x14bc0d58b9483e7 0xfb44238595074e 0x153411381d911ca 0x766286865b0a9e) (w 0x15dc29683cd0a5d 0x143414b85b90df2 0x12c40ec85970e7e 0x2bdc1b185570966)) (q (w 0x2bdc18881f30192 0xa1402f816883fb 0x10e44778b470e6a 0x7f427a815106c7) (w 0x12c40f9855703b2 0x1dc443480c90966 0x1ddc25984b10ede 0x155c38e40c98192)))) (q (q (q (w 0x7f619987e483e7 0xf362ab850d1951 0xfbe16380d91841 0x143447f83cd06ed) (w 0x100e6b68ba6879b 0x100a20ec5951729 0x7445f98b990dbe 0x10862ab850d061a)) (q (w 0x2c6221ac2f512bd 0x2abc52d82b908ce 0xbb221cc5570a1a 0x9540d683ed0012) (w 0x143457589fd108e 0x17c447842ed8aae 0x2bac2bb80a500a2 0x12c44b04469800a))) (q (q (w 0x1624007847b8c66 0x145758255035a 0x11a623483bd13fa 0x9fc258843512d5) (w 0x143423485510a9a 0xe8400744358aae 0x8ac31986028743 0x119c20985db172a)) (q (w 0x27e41d08377074e 0x2d0c4b582ef110a 0x46421a8005155e 0x155c2a683bd0a9e) (w 0x2792234c4b10a1a 0x2e5421c822711de 0x142ab850d0a5e 0x9fc11388ee8873))))) (q (q (w 0x10e42098633083a 0x11a42588b4312be 0x155c28684350232 0x5aa21ac0c9000a) (w 0x10fc1e685db01a6 0x2bcc17782f1087a 0x23bc2fd85ad0706 0x1074069c2270456)) (w 0x155c4b5850d0c66 0x10e62098b43000a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,127008962437301),(3,8120885333),(7,119860593524869),(10,119860593524871),(11,71335183677961896652873934),(12,119860593524883),(13,85771705958532),(17,37936372719621),(21,936845489248256133),(23,8560118009301034123397),(27,14228693133),(31,59244043621148172366184581),(33,163),(39,139103724535895),(40,1474612),(49,1026907036435193956),(51,16979255381),(53,26391030841351),(55,15436669071),(61,11275468937),(62,68727664648261),(68,8412422443576889213028),(70,761166616981053492),(72,139102516093015),(73,9335083925129450070164),(75,1139536064345866327),(82,16913473660),(83,986372990856986758),(86,279256165937225769),(89,7342628389138786730116),(93,262471701406049335886882463788),(95,3422707720),(96,75263823598275124473905284),(97,9335174024063388131496),(100,1121523316177682486),(101,564568061321507654595737460789),(102,125359291662422),(103,7637740256174667792519),(104,75566202618122520841584795),(105,2810232855967683948280765533801567663875793046),(106,125358755717324),(115,26297235908875982630600708),(123,67103315764159089451073556),(124,67624193400852),(128,563017030409297997),(130,138546787311701),(132,9335079421529151479956),(133,60480052248614),(137,118209782145156),(142,67103315912816914985099409),(148,2150185501824244297445361305305092),(149,1139547059462045783),(150,139103723774005),(154,1139547059529613432),(155,20771337580031890127002026914892267524),(156,963886875268530217),(157,59380406697989),(161,8191048001139142746165),(168,623991906020796509971293847720),(170,2150158270770637147322208630128644),(174,68916630855254316833341540),(182,558498586837925936),(183,222108194734179),(184,76473782494087081736028317),(185,218259904036963),(186,224307217989731),(187,1139536064412590180),(188,574473397570477072627467960454),(189,3691151367),(190,118211594469559),(193,118478530774899041715535912),(196,454917444138770437),(197,262474118076930293647676858374),(199,486444291670253573),(201,10773132750418941878276),(202,10773348923201055662084),(203,125359292514404),(204,127558851682359),(205,574474000741979680196495859848),(210,828761848849604741),(214,810742502202318980),(215,1026915284316102788),(223,463924641380319239),(224,1761493),(225,20771398479255089426400010074128334894),(226,100066832932904),(227,139104998785085),(228,8523364137141049639047),(236,5111756549705141752698081893597352),(238,819750800968704134),(239,1035923583082487942),(241,59380540940329),(242,999899184713875598),(243,6912983110),(244,118761551593651),(245,3911173650675619242025),(248,17181909207),(249,75264155698213594986782852),(251,224857241894961),(252,126455716831369),(253,262463237633895815541051154436),(254,5704736821),(255,8389607501),(256,138552828133500),(257,3911124121526621863942),(258,56630687752233),(259,99516339626118),(260,7181353014),(261,2150190453584401461496005454520324),(262,8389099575),(263,14942425709587783696468),(264,55531041890345),(265,8449568153646822473861),(266,117108525670534),(269,213861857525859),(270,1135045110847455431),(272,309517049787042102961596702726),(273,88255274563518880117227524),(274,1806001728584532012),(276,7382474797),(278,14430150839),(279,8389304397),(281,76472454251952030823907381),(282,3911137635074820415554),(283,222108462866476),(284,102266259734690),(286,29140346839060),(296,8449626707038511014036),(300,137453652033693),(301,1139528367697362984),(305,4058562949632722518030),(308,30239925592079),(310,262472003526792244406432178222),(312,69519433486030805715189894),(315,7674620246167789863048),(316,117661972529273),(319,1044962122311254214),(320,8389451870),(323,2535568627544356699305815897989164),(325,963825851366547497),(328,55528357437448),(329,1783483730447704105),(334,12550807720),(335,118761551470739),(336,55531042119757),(343,2068969203979667413389927084244996),(349,837769598330101906),(351,32989308690452),(352,14315123807345938309124),(353,1139547610224976085),(362,139104932839640),(369,33249076029127797644779542),(370,6912786494),(372,88859811125191751070040070),(374,623997043955529873244663742632),(380,68725315854391),(382,139105000169660),(393,1139532766214004893),(398,68727664918605),(399,855785096552194183),(401,9297969755651077996684),(402,1035945576267456614),(403,860284847150874779),(404,20771378196846996932004104412875571244),(405,59380406648917),(406,8389115957),(407,122407170722233867368308757),(415,68723033874452),(416,37480611392548597437677612),(417,1139537163924217958),(418,309518561424004034105809846313),(419,1121515618052923539),(421,8449455563656137965702),(424,64080005122493576140341332),(426,1319610221861552137),(428,9445872431976057176117),(430,37480611536678631001169986),(433,1121527713754718407),(443,9798992004),(444,46732801286166),(445,32039855025580842439712786),(447,16913375373),(448,76171514154727767662756004),(449,1135045110847193262),(450,950348591616016516),(451,124804368744580),(454,17614319690375608294463698737041571844),(459,1182078345683365929836843018906315923493371910),(460,901179),(461,11953940565911115702276),(463,972894631258914949),(464,1031444175261311109),(466,125358554316997),(467,116561924366468),(468,125358017388676),(469,125358554259588),(476,60480052453383),(477,12027736550504854511622),(482,9445854492903893410006),(483,126457663250566),(485,55531042127925),(486,619045283798388353245719748742),(494,1491011),(497,633901773121796015282944852148),(498,191323345494095),(501,15053020595190753755202),(503,247607957346947703477348139014),(505,55531042127892),(506,68727664525357),(508,46733808074805),(509,986377388634980484),(510,2535563670041728100617335119134764),(512,11953940565910712549380),(513,9187519004480456024233),(523,9224371949235441213587),(526,623991905946996018478318977192),(528,1121523316177690793),(530,968375087236792383),(531,712783),(533,1842030525603495980),(534,563017029469773901),(538,9187519006129790451766),(540,338960952947131857553792976656466177228950),(556,8389238854),(558,14757823148216879308818),(565,981902380739747986),(567,8187772975),(572,55528894136325),(573,139104932815063),(574,963862685005774884),(577,136903493566660),(581,495452590235639891),(587,37782990610571972615594032),(590,11073355817),(592,963862685005692936),(612,139102583488597),(613,1139547610292068500),(620,454911396824932393),(621,309521885379608565241174507566),(637,140751985573983),(641,1153040266292748433),(645,9187505485982911357012),(647,15436906723),(649,1040435979809603719),(650,3726688205987186515988),(654,6107619350),(655,125358352932996),(658,1139547610292068540),(660,1049447026616762533),(661,4026982441),(674,1044962112981942327),(675,120411020517511),(676,139104932765844),(690,6308732979),(695,981902930293694548),(696,1031443076219117701),(697,91813382119446),(698,309521885969958428692221280316),(705,56630687875127),(707,13429788191944442740780),(713,2150098843603716459575852614696964),(714,138554371571884),(718,17181638871),(725,69521425950598187573166215),(726,16040706222),(751,37480722248663321169739820),(754,14026653737),(765,1121523316177617062),(769,138555311210682),(771,55531511914532),(778,14497210513),(779,1139534965237276850),(781,30240126918697),(782,8818381432431905480840),(786,118761148891286),(787,56631157776391),(795,1751936540138848260),(796,2751774756),(797,1769950938648330244),(799,68725651447861),(800,1751958533056086060),(801,1823994134176776196),(802,3318039),(803,1842008532686258180),(804,8412674667698426544285),(805,117110606110867),(806,574474000446768720773330813060),(808,963870381587267632),(809,25994340335139282386731012),(810,262470492037476332793191841836),(811,7382630463),(812,12818817127),(813,71939646596776408078729384),(815,88255274419400942389723140),(816,1153057858948612181),(818,3350821),(819,3186983),(821,1135037410306138260),(822,1153060607525593172),(823,3350823),(824,1769972931565568044),(825,441403896880578610),(826,1783483730447679532),(827,14352044320389790793794),(828,1819512527466643500),(830,14499618272979467206722),(831,67627347927078),(832,828762948898177174),(833,6912983078),(834,17181663440),(835,3252549),(836,3318085),(839,3285319),(840,3318087),(842,14942340130748496445506),(843,14647120165776485146642),(844,14610298737421724516418),(845,1040450275608510599),(847,1040449722765156487),(848,1153060608130351317),(849,3318109),(851,37480611536681379444654146),(852,3318111),(853,56628406009901),(858,981897982155833478),(859,756685010740740136),(861,1026900988382969956),(862,954843394345042004),(863,1121496924677128340),(864,963850593599782998),(866,927853683961716870),(869,139103657238630),(871,80274013601924),(874,936828446482432135),(878,3763527634444456624148),(888,122105418752059091603234853),(894,116562259910788),(900,43984559145005),(903,110016271339964432059277349),(905,68726255394893),(907,1153060607123431581),(909,9445872431973909471252),(911,2535563670948717649267781467062318),(912,70126220356796744439488534),(916,131404458836150),(918,138551150108828),(919,118761685901457),(920,68725852823612),(921,1139536064413335652),(922,1121515618052923526),(924,1153058409375260841),(925,307041169708471345161584623682),(935,9445759906315595030628),(940,64381498707634834069553192),(946,8389492795),(949,923341288241315985),(950,2150098844208105591415721020260358),(956,56630687998007),(960,1117012568181407864),(962,8560329705973257527465),(964,59380540940373),(966,1139510222064353420),(967,52232909922372),(968,32989040254996),(971,1116972980930379896),(978,5839020053),(984,8389255239),(989,68725651497020),(993,68725584339004),(999,8389484597),(1001,56631157776466),(1002,855785096552554646),(1003,138554371514557),(1004,8389378110),(1005,51682885672982),(1006,11275493513),(1007,68726255427620),(1008,6308913214),(1010,46733271195701),(1011,46733271162933),(1014,8188125246),(1015,67624126308374),(1016,118761551274131),(1018,75264192600711142965428359),(1019,33539064520726),(1020,34088551882774),(1021,68726255427644),(1022,846776246285262988),(1025,32040039506532928642973762),(1026,1121523315305259177),(1027,136903627784342),(1028,1031448570488528965),(1029,120411020501140),(1030,37782953658532082238308398),(1031,8188051511),(1032,1153060607526084765),(1033,17181663448),(1034,30240126828564),(1036,846777897163399315),(1037,8043735294171023548500),(1038,1153060609606459549),(1039,105015844151461),(1040,537330359618613449152261136518),(1041,8781695141206178586793),(1042,37782843027611084172673065),(1043,8781695141208258961583),(1044,30240126902292),(1045,1153058409375244457),(1046,139104932790487),(1047,68726255427637),(1048,950360688727212182),(1049,1139532766213980314),(1050,382843355748802580),(1051,9298203974172413665476),(1052,138555311251631),(1053,3691397158),(1054,68726255165481),(1055,959367338091946117),(1056,1017933926738911410),(1057,32039670540121858879045636),(1058,2150190453584585897409895756611588),(1060,76170886956420411069636741),(1061,1139514621721690274),(1063,17181630672),(1064,828762948898160788),(1066,9335097462319832735908),(1067,34088551882790),(1068,1139514621251829917),(1069,76472232859492999840759941),(1070,999899184512549006),(1071,16980582615),(1072,486444291267928132),(1073,140752388219025),(1074,68726255427604),(1075,1017933926738911415),(1076,92915846799445),(1077,9334881264245931221125),(1078,8389492828),(1079,3691421734),(1080,76473007717344430653874309),(1081,68725181440053),(1082,1026920778988101686),(1083,47832917008422),(1084,8389255216),(1085,113260906021007),(1087,8389607469),(1088,68727664451629),(1089,1819512529882660908),(1090,120411020517526),(1091,5369282601),(1092,55531511914578),(1093,130300517498972),(1095,67102135280663800927461526),(1096,4698177577),(1098,1026920776303419446),(1100,647209),(1101,1153060606586691772),(1103,81919790981188),(1104,846777897297813668),(1105,10773389486384832880644),(1106,46732935602212),(1107,1777731),(1108,8449437548707872874653),(1109,1121496924677243028),(1110,9445872475962495828130),(1111,6641584539998488272936),(1112,67627213692996),(1113,851279847053607069),(1114,118761551339653),(1117,382843355278901268),(1118,1121499673590669445),(1119,92370050818182),(1120,828761849185280148),(1121,46732801359908),(1122,391851654649405462),(1124,6308683814),(1125,68726389776469),(1126,1121499673590669476),(1127,1153040266292240468),(1128,140752387096617),(1129,1121500773102297238),(1130,9335097462319832473764),(1132,6308741171),(1133,8389271631),(1134,47834259308599),(1136,1153058408301519029),(1138,117661570228358),(1139,30240126844950),(1140,47832447131668),(1142,8560320698775009263749),(1143,16040648878),(1144,68727664902197),(1145,55528894308390),(1146,9187528014426543669428),(1147,7674638263315883761806),(1148,563000534983155732),(1149,855785096552300595),(1150,876585),(1152,117110270566547),(1153,9335034403677772824780),(1154,120409140994196),(1155,122055791108238),(1156,8389435484),(1157,68723637919785),(1158,76169374120719644240347284),(1159,8389378103),(1160,8191327264454120448133),(1161,1153058409375260853),(1162,936857034120347781),(1163,14497276112),(1164,3221561382),(1165,335910),(1167,8560320698774472663204),(1169,9445872495206566756540),(1170,71939609662750368669941926),(1171,118761685901511),(1172,6198664521646495924264),(1174,495452589698629654),(1175,139104932765880),(1177,8188125278),(1178,1044962122512515238),(1179,1121523316177813670),(1180,1040450275608510671),(1181,120411020517574),(1182,81919455191081),(1183,55531041751060),(1186,5792975780109901430917),(1187,120407060562062),(1188,846777897162416149),(1189,522466313918402277334697787524),(1190,68726389776420),(1191,950360688592978068),(1192,1121523864993980597),(1193,6913040422),(1196,8389509214),(1197,9335020874733257367686),(1198,140751985631440),(1200,140752186966231),(1201,68727664844860),(1202,17614197983535865760865219207527497748),(1203,68726255288356),(1204,60150848751903525773131908),(1205,1121523316177961144),(1206,8523251547150365376687),(1207,1130528865292820684),(1208,8389361724),(1210,846777897163235461),(1213,126458065182804),(1214,56630687973398),(1215,1044962122310688903),(1216,1022420481855627428),(1217,633901773084893518285124313237),(1218,1022418282630906004),(1219,70126220951332925597876375),(1220,6789226075723526119559),(1221,8523224525002509566087),(1222,60480052453414),(1223,67102135271651103778979985),(1225,8449437547608159715461),(1226,262463237744594295481530769412),(1227,999885439006564494),(1228,828762948898250902),(1229,57732997103667068974366868),(1230,7248601136),(1231,999900284628361366),(1232,846767450192248965),(1233,139104060145787),(1234,97318457376933),(1235,30225580726324976785965062),(1236,792725353370058887),(1239,17181638751),(1241,77380587557302186171629781),(1242,8389509182),(1243,1130533264211607716),(1244,1035947775090065607),(1245,1135032458745126981),(1246,62870636630557474967060520),(1247,47833453936695),(1248,65894242622850078675615876),(1251,4575269962973801226306),(1252,6308716599),(1253,1135007721545826428),(1254,792713258406576209),(1255,4624924244111641252486258747547796),(1256,846777897163571333),(1257,262473816140686350512724017158),(1258,68915560935096890141343805),(1259,77380587534759446472622237),(1260,91812442480676),(1261,1787965339640979460),(1262,262472003489939295253937274900),(1264,64079746868077093224218708),(1265,139104060145843),(1267,1135025317892554806),(1268,139102919516317),(1269,118209647976595),(1270,68726724927508),(1271,6936791013411460145173),(1272,50583642480660),(1273,47832917008403),(1274,4161200147),(1275,14430150852),(1276,1031444175731146949),(1278,1121523316177797284),(1279,1026918033095172228),(1280,1153057858948612308),(1281,6375989296),(1282,972894631594729629),(1283,972894631594729605),(1284,843843),(1285,6913040454),(1287,486444287844851717),(1289,999917327528083591),(1290,999917327528108167),(1291,779215654804922503),(1292,9335097462319832539309),(1294,8449613206687674122437),(1295,16912310332),(1296,8389435452),(1297,1135032464650698812),(1298,103915728519336),(1299,8412674679793524318365),(1300,8389484636),(1302,1117010915222388856),(1303,8187682863),(1305,9150431836806961201300),(1307,548905),(1308,6912983127),(1309,4501446958981254275122),(1310,65289927286972264288927876),(1311,563005484933226573),(1312,60480052568151),(1313,59380540940324),(1314,262474118076966323544475885574),(1315,56631426277455),(1316,54429986775062),(1317,968375087236694163),(1321,770107),(1322,454917444675936324),(1323,118211795779732),(1324,563009333827764284),(1326,309517049860838085356178350126),(1329,55528558764037),(1330,14966120535),(1331,1121527164602982598),(1332,1139540460714180702),(1333,12818792542),(1334,968378385771675814),(1335,972895727079120967),(1336,47832446959624),(1337,7181475908),(1338,7382483003),(1339,8449590689239293116622),(1340,981902380337037398),(1341,936845489248239751),(1342,50583642480708),(1346,8523395679932774629508),(1347,55531914502212),(1350,118211795656861),(1353,1130504673687797908),(1354,14462706768234515324934),(1355,70126220933327874010955926),(1356,117110136283270),(1360,6308683798),(1362,69823657410009289765077124),(1363,923341288241266833),(1364,936845491261546636),(1366,64382089111547529435299997),(1370,486444289657118765),(1372,68726255534157),(1374,11953940565911384195142),(1375,5838921781),(1376,12027736550504988786756),(1377,56628540227631),(1378,17614360195764928077450771906454241284),(1379,56631426146372),(1380,8560320698774942154901),(1381,7248404528),(1383,68726859538473),(1384,981902380739747991),(1385,55617339958270184265539654),(1386,139104932790456),(1387,68726859538480),(1388,55531042029576),(1390,130298906689604),(1391,6913015887),(1392,6912983102),(1393,6198786132583686111272),(1394,68915560935102388437680260),(1395,1139548160047677613),(1396,120410819035284),(1397,1121526065091354820),(1398,824251100920053800),(1399,972895731307823254),(1400,6678478045741919027240),(1402,69520245219352135872135336),(1403,1153058409308528824),(1404,6308913231),(1405,262471701406067351385574752260),(1406,67103352950414751847989380),(1407,56631627522084),(1408,1139528367697477686),(1409,14430150804),(1412,8523368657785120546951),(1413,1040432681274720391),(1414,1004389038701052044),(1415,52232909922324),(1416,222109738287157),(1418,1135037410843009172),(1419,5704802357),(1420,1126026915805282482),(1421,118761551708293),(1422,1139527816062607517),(1424,4026982448),(1425,1130507972356915350),(1426,1153060608130375884),(1427,1040432131384615062),(1428,1116993323036344440),(1429,113812205592726),(1431,1842008535035191302),(1432,1071984270166999175),(1434,1121518367436087458),(1435,6778675277),(1436,68723637919792),(1437,14899937361),(1438,8188182583),(1440,423386197419933718),(1441,1153058409308528856),(1442,999917878962176135),(1443,16040706239),(1444,14966300727),(1445,8560329705974935371911),(1446,1040453574143393927),(1447,9187523510829668032647),(1449,3691397142),(1450,3691421718),(1455,118761215467575),(1456,122060287877265),(1457,138554371571901),(1458,1121523315305283753),(1459,7382630441),(1460,68726725247029),(1461,563017029335531597),(1462,828762948898046100),(1463,8560320698773867970640),(1465,127558852722851),(1466,6241755206),(1467,17181687889),(1468,32947139713126520442175554),(1469,126457663250599),(1470,8523224525002509721750),(1471,1044961022799651021),(1472,32946955232168386186657838),(1474,7382425622),(1475,105016045478050),(1477,981901280825409620),(1478,923324245609709713),(1479,16040706225),(1482,71335183677961894102401192),(1483,88859848212345678522023959),(1485,9187437916045448609949),(1488,76473782494091480386674850),(1489,981889732597473426),(1492,6912925751),(1495,26391030702085),(1497,136351858475049),(1498,117110337872035),(1500,8389115949),(1501,50583239294995),(1502,8486502191785355755703),(1504,7674552679528794226821),(1505,7382458423),(1506,6913015895),(1507,126457864577158),(1509,1121523865061089449),(1510,17181638863),(1511,851279296895164548),(1512,15906668685),(1514,139104932921557),(1515,8389435445),(1516,5369094183),(1517,5369266181),(1518,140752388202693),(1520,127008090284179),(1521,1139511872942481555),(1522,7382720599),(1523,60477300727830),(1524,382851053470777349),(1525,262472003526792244406432153644),(1526,119860794368133),(1528,124808865546388),(1529,1121522215793647785),(1532,17946728128607861300258957993254961196),(1533,252559716987521837668862312452),(1534,12876304794493026664514),(1537,71939646596753318401589398),(1538,1071983720276615337),(1539,8412679160296561352741),(1540,7822306793146197016708),(1541,262460819745340580137078677510),(1542,60478978646078),(1543,139104932782264),(1544,999919526551462030),(1545,495452587550883862),(1547,454892702778335252),(1548,140754468831411),(1549,130303739011220),(1550,32039965719555534293139522),(1551,549710667369995814319500083332),(1553,8707908163811694452869),(1554,8188166223),(1555,140751985549457),(1556,846779544820154508),(1559,2535563671855448907461402672087084),(1560,8389451838),(1561,1071983720074371111),(1562,76170886956420412948971652),(1564,6912925758),(1565,5369266217),(1566,117661570228361),(1567,454892702644117512),(1568,6913040471),(1569,335908),(1570,68726389776432),(1571,2535603289865899420823979452481582),(1572,46732801130504),(1573,3394583752918373408805),(1575,6912786470),(1576,60480052453427),(1577,463901001410486280),(1581,116561924366485),(1582,1121524415219826873),(1583,283753167957860360),(1585,815249400095998013),(1586,55531914371117),(1588,999903582089298055),(1589,999917328870719671),(1592,6912925718),(1594,136354408792184),(1595,67103352950426848959185046),(1596,55531041947701),(1598,218257487446025),(1599,8389492796),(1600,83020040822866),(1601,55531176370196),(1602,1319612968828518444),(1603,68726725238869),(1604,29140078370836),(1605,55531511930965),(1606,14430150864),(1607,8191322751510926254246),(1608,3221561380),(1609,490917101146767368),(1610,117661570228367),(1611,47834460241940),(1612,8389451831),(1613,68725584339012),(1616,6308741167),(1618,7248412713),(1619,4161241129),(1621,68726725271643),(1625,558512880086581315),(1626,2150158270771006118243477641109550),(1628,7305658333200229924999),(1629,6308732987),(1630,1076487318427582614),(1631,16912310325),(1632,13429788191944442880044),(1633,119688268305299409180672066),(1634,68726725247027),(1635,1035923583082487951),(1636,104465954168995),(1637,1139536612424048813),(1638,47833319546887),(1640,1842018981268070406),(1642,6375989316),(1644,70126220964835477874401430),(1645,70126147164364327542497429),(1646,884783),(1647,9335178526560819060884),(1648,981897982156128310),(1653,981897982156013608),(1654,59243416400319521383055493),(1658,2028404387190916764624879892971526),(1661,1044962122310992038),(1663,56631627382820),(1664,1153058409173942441),(1667,76473782489586229746761873),(1668,69823325278526929424998548),(1669,81920394960978),(1670,101167352012950),(1671,792729751416569992),(1673,47834460512276),(1674,9334836216703174738065),(1675,1031427681043259561),(1676,105015642783906),(1678,122060287893649),(1679,126454307201086),(1680,824244503850303620),(1681,119860593524892),(1682,9445872504003733766317),(1683,55528894382125),(1685,2515291170608368254910175734267948),(1686,9334836222201068494996),(1690,131406002446487),(1692,1121522215793655977),(1693,5838635015),(1694,591805464999363113123472277638),(1695,1117012568382251128),(1698,8187789359),(1702,9298276023519174172727),(1706,113812205387921),(1714,262470492369526738817313333252),(1716,136353469276280),(1717,1153057858410971221),(1719,824256600089084054),(1721,6912958551),(1722,1153058409173934249),(1725,837766848812695697),(1729,999471),(1730,5369077797),(1734,90712930852872),(1735,37480611536681379645997122),(1736,7248412733),(1739,274854728576339464525260996652),(1746,139104060399804),(1747,7047480483959836647565),(1749,262463237855265752722788368388),(1750,9445872502350774812829),(1752,1040432681274671254),(1753,959370085260206213),(1756,591805464999363113123472277637),(1761,77380587431177754084917405),(1762,1040432131183337622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2694903 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18cc21c80d31729 0x155c4b58b430a1a 0x34d449b40d3800a 0x34e4b580d305ea) (w 0x30d217ac00505d9 0x176c1e6846b0016 0xfdc20e822b0c06 0x76c17788e507da)) (q (w 0xbd4069854f0a9a 0x14345a1896b0c66 0x5a2069c0050aae 0x176c177c2fb05ee) (w 0x2c115846b0c06 0x10ec21b83a7083a 0x1cd417683ed07ee 0x76c2a680050966))) (q (q (w 0x34c28685570a9e 0x11ac1778b1885eb 0x30d4115800b0706 0xfdc21e843f083a) (w 0x154413f81d707da 0x12cc00285570a1a 0x2e54209841c8457 0xbb411588ef044e)) (q (w 0xbd400285570a1a 0x8ae064843501a6 0x226c3808c5b029d 0xe2401b83f90662) (w 0x36344fe42ed8f3a 0xa5c259807305da 0x8ac02786330e8e 0x14028843501a6)))) (q (q (q (w 0x32606484210192 0x175c3c2849b0805 0x74418682ff060a 0x1b42069c55b1796) (w 0xe1c01680770296 0x45408781530336 0x2e1c18685d716fa 0x54e2ad80d30086)) (q (w 0x34c14188ef0f0a 0x14c326419b8ab6 0x10c0cd802f0432 0x1e142eb8b7d03a2) (w 0x156c069828311de 0xbc05940d3861a 0x744186804302a6 0x153c601805f0ab6))) (q (q (w 0xc340e880d31046 0x192c1bb402f8ab6 0x21a43b840b39b66 0x1ddc25984b10ede) (w 0x34ec4e940d3805e 0x1445eb877c82a7 0x2d942f3830f0c66 0x34c06487730ab6)) (q (w 0xcc4510402f805e 0x1dcc37c864901a7 0x32401783110337 0x27dc168889a8433) (w 0x1dc4319854901aa 0x32401780970622 0x338206ac2190efa 0x12c42818961184e))))) (q (q (q (q (w 0x245a10cc6db0ee2 0x17544c3422b8896 0xef427489390952 0x8ae1158ce085db) (w 0x8ac49d83ad1121 0x1b6c10c85e105da 0xbc39f88950962 0x1dc406a876f0192)) (q (w 0x167c2d08c468433 0xa5c2f88ad70eca 0x41426784d10af2 0x322c3b9422b80ce) (w 0x1dbc10c822b0192 0x1dcc3bb83dd01aa 0x356017873f0192 0x296410cc0d713a9))) (q (q (w 0xe3c2bc86f910ca 0x1cfc3b9821100a2 0x1df46078b008457 0xbc23680c90456) (w 0x66c028422b81aa 0x1df4017873f107a 0x354115876f125e 0x10aa06ac0c90ee6)) (q (w 0x17844bf419b867a 0x144c18286d50bae 0x14141ba83570dca 0x1fc41bb81db02ba) (w 0xea420684150966 0x12cc14b84831636 0x18742a7415d8676 0x37141b385e112fe)))) (q (q (q (w 0x76c08a85131062 0x13f2115c5d50bb2 0x3c41cf8bed032e 0x1fc43a7822b0d76) (w 0x57423086e50966 0x1a5411b8b3882bb 0x65e2f8842710fe 0x134414b87b90f0e)) (q (w 0x2a92115c63f099e 0x32e02181130196 0x44e27581191221 0x1e7c11587ab0196) (w 0x65a065c6e502ba 0x1eac26784d1052e 0x1e7c06584b10c7e 0x1e1c3dc874902ba))) (q (q (w 0x35401780c917ae 0x2e6c07989ce8197 0x576158830b0966 0x65e455817f0fbd) (w 0x65c115cb0b040d 0x1d1418587490562 0xd5c653415d82ba 0xb6419888b312da)) (q (w 0x8ac18580430562 0x14418582b102ba 0xbc06a80c90196 0xac41858b0a8197) (w 0x3d445a88aa82bb 0x12cc14f815d06ee 0x5fc4ec82fe82bb 0xc2c30288ab121a)))))) (q (q (q (q (q (w 0x142a0cbc2970562 0x8ae38187011906 0x464254854b0d01 0x8ac258895109d6) (w 0xc2c0ae819701ae 0x1bd406a80c90196 0x1c0a0aec0cb005e 0xbc06486f5107a)) (q (w 0x32e0ae80510196 0x1b820aec6330e35 0x1e742588197919e 0x144319815d01c6) (w 0x7c43d5415d809e 0x576027863302ba 0x14140f8c44b19d5 0x12c423d86d70a06))) (q (q (w 0x324319815d04b6 0x57606580a5005e 0x275c115c4c90dfd 0x3240ae830b181e) (w 0x29431980d5005e 0x1c6c3d5415d8196 0x35c02882c30e8e 0x12cc2a4809711c2)) (q (w 0x32c052863302ba 0xbe01780d50192 0x1e72064c09500f1 0x22cc0a740cb8a16) (w 0x1bfc07789e081ab 0xbbe0718c9682bb 0x11fa17ac6330bcd 0x7ca17bc45f095e)))) (q (q (q (w 0x7ce2ad850d1092 0xc4217dc8810651 0x15244978b431306 0x12cc01782e10c66) (w 0xe0e22186d48653 0xf7456b85a11049 0xbaa1c3c29705c2 0xb841ee82e703f6)) (q (w 0x89c2d6865a83f7 0xeee1dd83d2879b 0xdda1e9cc6517f1 0x247c4fe44038112) (w 0x10761c78744882b 0x2e3c2d682850169 0x3e00789c0850b 0x108624085d915c9))) (q (q (w 0x10d624382d313f9 0x89c24082d30701 0x1844fc85fb08c2 0xa7c28681790782) (w 0xbd44b584350086 0x10cc27e42d38aae 0xb4c13f8a671696 0xa7c286855702f2)) (q (w 0x165c59e41798086 0x9fc030854f05a7 0x1034282802f0bc2 0x121c2ea83a907da) (w 0x17c40bc80f30902 0x244028329014a 0xca45a480a480c3 0x14440284fd005e))))) (q (q (q (q (w 0x1bd447487008703 0x29448784dd0182 0x10c004802f0652 0xe0428f848701ae) (w 0x20140bc800900c2 0x31742a6406180a2 0x30621784310866 0x3040528b5f005d)) (q (w 0x1754230839f001e 0x1841bb8a0701ea 0x1444028329053e 0x3d445a894e801f) (w 0x15cc2aa4061940e 0x17c41af862d0b2e 0x1bd2060c1070782 0xffc52e40f58a56))) (q (q (w 0x18b400a87070b42 0xf741af890f0182 0x30638085f105c2 0x1754230845f01ea) (w 0x13843838d9681eb 0x243c19a862d09be 0x14a411d870106be 0xf7419880c11302)) (q (w 0x1a6c29585f105c2 0x17b421080f301ea 0xbc4028ad5014a 0x1bd41d483f107fe) (w 0x108407980f508fe 0x2b54052806106ee 0xbc14f8179001e 0x23a007c051100a)))) (q (q (q (w 0x18605b80b1049a 0x1a9a00ac0150d69 0x36c09b408f966e 0xebc1da847501c2) (w 0x1cc17083dd07aa 0x344c01740c188a2 0x237426f837a81eb 0x114401781070fb6)) (q (w 0x30407a80db0f72 0xbc08284d90f72 0x39a06dc55700ce 0x3334073c02f06be) (w 0xbc4748579141e 0x39e1c980e681eb 0x23a407381b71231 0xa5c3cf802f01ea))) (q (q (w 0x3d6084822a81cf 0x294474848901ae 0x3c06d813781ce 0x155c0178051100a) (w 0x4e609c87aa81b7 0xe1a00ac0190029 0x6614b8ad70ad2 0xbc00c882d0149)) (q (w 0x2584281801482f3 0x3474372429f984e 0x1b140a4432989d2 0x18c00480ef06f7) (w 0x1c0c2758a8516c2 0x5e419486e50086 0x1fc1bd41798272 0x2a145b0800901de))))))) (q (q (q (q (q (q (w 0xca602186ff09d6 0x2b5c05286330a05 0x24640d889250b2e 0x1e7c19483bd09d2) (w 0x5e60bc86e1052e 0x2192194c5570272 0xca210cc7fb0432 0x36e028800f01b6)) (q (w 0xca64b08bed12b9 0xca410cc5e10431 0x2a14004895b014a 0x10c37a86d709d6) (w 0x36c3a4800f0e8a 0xca602888050aae 0x243c26e821909fd 0xbc2ab87490dea))) (q (q (w 0x1d1c12d8105100a 0x3c06d87450652 0x1fea06dc051100a 0x110c2db85a114ba) (w 0xf742bc810109fa 0x243c26e85f105c2 0x7646dc8c348433 0x8643a443298a1a)) (q (w 0x137436b8b610652 0x4143a682e1121e 0x96c01787450e8e 0x13745b086e08433) (w 0x1e74073890f0652 0x201410c802f05c2 0x14400782f50402 0xb4c0ec40e781b6)))) (q (q (q (w 0x8042f8802f05c2 0x3041c58bea86f7 0xcd40d9837b0f72 0x14ac00c8919067a) (w 0x86417083dd052e 0xbd4100890f100a 0x14401780e7001e 0xdec09c401981b6)) (q (w 0x201400782190032 0x6606d805105ea 0x3060d583a113f9 0x2c6441c821d0cb5) (w 0xddc60f82b508ce 0xbb402188850182 0x2d3c402802f05c2 0x8c432d40e78a1a))) (q (q (w 0xfc458c821d0c06 0x14341bb8c35056a 0x86601782e102a2 0x14bc1f883cd0b29) (w 0x127c10c81ab0182 0x5441768b4f01ce 0x201401782e10a1a 0x1bd424481788183)) (q (w 0x1fc22640e7900a 0x5e600486c50292 0x1ec0a782cf007d 0x5e45b0840d0822) (w 0x13ac073820709fa 0x201401782e105da 0x1ee00480c10bda 0x45c03d84eb15f9))))) (q (q (q (q (w 0x36c00c804317c2 0x28f2060c051001e 0x10c17687f500f6 0x304402802f05c2) (w 0x6402880db001e 0x662fb8802801f 0x36c2f38633001d 0x1ee2148802801f)) (q (w 0x3062ab850d0829 0xb3458c821d02a1 0xca41f8846b0182 0x14341878d3d0022) (w 0x30601782e10aae 0x21542c482cf0c45 0x169c2fe890281b7 0x27f416788ad0c3e))) (q (q (w 0x30450c80db074e 0xbc1708d3d0012 0xc3c2ab8b730a1a 0x14400785e3078a) (w 0x5441b181d88183 0x2bdc31984f503e6 0x14401782e10182 0x3c2588557001e)) (q (w 0x36e2ad882a8183 0x2222073c4b1001d 0xebc2288c830442 0xbc17083dd076a) (w 0xbc22881070926 0x35c0bf8c6282a3 0x320c2908a1f0546 0x159c1c784510b9a)))) (q (q (q (w 0x1440a8856b0ada 0xcc44a441518c0a 0xe3c3fd886512ce 0x5441458747061e) (w 0x36c3a3415180a2 0x29431980670516 0x10aa06dc05102a2 0x5bc2e682ab1a8a)) (q (w 0x2dac43f869507d6 0xd7c48782f909be 0xb841ee85370be2 0x19c082802f0f72) (w 0x30406d87ab08a2 0x78409b40db81ce 0x4de017879d00a2 0xfac332887f0325))) (q (q (w 0xf742e48ab90a36 0x4ec2bc85f105c2 0x137c17385c90af2 0x2941af890f09c2) (w 0x1d142ad882b0c66 0x1e743cf8107026e 0x30407380db0f46 0x3c2598051005e)) (q (w 0x7ec2c08cc4801f 0x167c40640c185ce 0x39e1c7835881b7 0xaf402787ab0f3a) (w 0x4de00786330966 0x9fc19083470575 0x17f4262861f1632 0xb841e2843d1206)))))) (q (q (q (q (q (w 0x18cc2ab850d005e 0x4ee00782bd026e 0x2cc402d8b4702d5 0x34413f873500be) (w 0xbc17089030bfa 0xaf409b85570a1a 0x1f9a068c13b001e 0x1e74017861f0662)) (q (w 0x4ee00782bd009e 0x169c2a781cd0621 0x34409d85ff0472 0x2bdc393802f05c2) (w 0x155c28686331a4a 0x3c15e804f026e 0xe24198883481a3 0x3442c48aeb0c46))) (q (q (w 0xaf4027879d01c6 0x12cc09b8633001e 0x2cdc42140d18962 0x179c47a85ea826f) (w 0x3c15e802f05c2 0x33ea068c63301a2 0x14dc0d8818b04be 0x5460218b348277)) (q (w 0x21cc511416b89d6 0x344052802f0676 0xdda0e6c16b001e 0x12c42868b4f17c2) (w 0x15dc30641d98aae 0xcec0ec81a30a5e 0x155c2f8850d001e 0x734258896b0622)))) (q (q (q (w 0xaf401782e1014a 0x1ed20e6c0d1001e 0x3c01780d110e6 0x3a0ecc1cd0f3a) (w 0x73406887b517ae 0x2cc42f882d283e7 0x14342ab85710d82 0x12cc3f881f30f56)) (q (w 0x1ed4380802f03b2 0xb02068c0d1039a 0x2afc00741cd8cee 0x1354514400f805e) (w 0x3e00780d0805f 0x1292068c30f00a1 0xbfa088c4670222 0x346445f807f04e2))) (q (q (w 0x2db4460811515da 0x76600787111156 0x157c0f9c61513f1 0x12cc40585ed090e) (w 0xac40ec41fb801e 0x13ac51c874683b3 0x2a40a4421989ba 0x33ac5768133128e)) (q (w 0x185427e8b6102f2 0xd841368496843b 0x1d1c51c862d0732 0x22bc268821d0962) (w 0x2942f8874d0e82 0x1d2c10c85990c66 0x7ec3a281d9001e 0xc0c1b481de83b3))))) (q (q (q (q (w 0x2bb435b82b90602 0x86632c830083f7 0x3ec2af81f30905 0x8642ec82b10bda) (w 0x7ec0088095128e 0x18cc052874b15da 0xecc56941f3801e 0xb413881130e8e)) (q (w 0x2940f980090066 0xce007874b0c66 0x1d1c14484971861 0xb425884f90172) (w 0x166403f87410066 0xce0ec800f0e96 0xce01986330ea5 0x2e404d8a25029d))) (q (q (w 0x1fc01d8031122a 0x8661278c2283e7 0x9dc1a9802d029d 0xa7462287490432) (w 0x87210cc07f0512 0x2e4016814902b2 0x1fc0f982190056 0x282c29a87488433)) (q (w 0xe40a683b316c6 0x5e436287470076 0x864224844b0226 0xcc2f1830b0bc2) (w 0x3c3a58633014a 0x962019c07f0012 0x1d2429985cf0baa 0x96c082882f16c6)))) (q (q (q (w 0xec01c80510e8a 0x5e40a680ef01e2 0x11242258bed0d8a 0xe63a3807f0012) (w 0x142089c3f11649 0x3074484421993a2 0x304c29c82e28443 0x166449985830916)) (q (w 0xd9438f4231820e 0x26d45e1831d09c2 0x93e2f88be512b2 0x17242e385151185) (w 0xac03c425b81c6 0x15c5e3426d816e 0x1bc04188f7015e 0x1d14003874684e3))) (q (q (w 0xa2e078875884ff 0x14214ec0071251 0x3cc02842b9951a 0xb0637a833b0577) (w 0x3f408386bf0e7d 0xb3e4698050859b 0x2ba15ac2b500a1 0x142169c167170e)) (q (w 0x25436242e3917a 0x35540b2816916c2 0x35607980d485db 0x3ce0a08b8702c1) (w 0x18d463585d10c41 0x5320a0c4b506d6 0x1adc06280c701e6 0x1c4405a80b1005a)))))))) (q (q (q (q (q (q (q (w 0x2e41258276818b 0x14c07940c7828a 0x51438880b5018a 0x2b8a062c0c70192) (w 0x139c0558947120e 0x2ae224844b19d6 0x1d144db882f0e91 0x3ac20b875316c6)) (q (w 0x1adc42c8051179e 0xb4c04a809b15e2 0x112467584e70156 0x1c440a280c50896) (w 0x16f2062c6f50157 0x1e8a063c5a1145e 0x2672064c7cd0122 0xdbc1f740eb848a))) (q (q (w 0x2c44107897081e7 0x5862f8833b11e2 0x31ac002806f02c5 0x288c106876f0232) (w 0x251a107c7a909d6 0x5340ae80a9022e 0x14410783310296 0x12dc099846502c2)) (q (w 0x140422584491716 0x17743d487a30c6a 0x2d2054c6ff09d6 0x54042814d170e) (w 0x13f4273815f02b6 0x30e43d0415b8c2a 0x2e2c4f4879d009e 0x1c8c30a815b0896)))) (q (q (q (w 0x18cc25a415b86ae 0x5864f4868502bf 0x9d4193858f0281 0x4c436a80b500ae) (w 0x1e340a6820702ae 0x2143918051069a 0x3ea0a0c4f50c66 0x2c413a8d15005a)) (q (w 0x83e0978157016a 0x2e2c1df82830881 0x4fc04283771a2a 0x55c097820f00fe) (w 0x50c3b741578e46 0x20c5c5811d013a 0x2aa20a1c723010a 0x50c0a68859170e))) (q (q (w 0xd5c39184b502ae 0x18cc15e84f509f2 0x142b18a968287 0x110434f8cbd03b6) (w 0x256c1df81170b56 0x5045c5809d096a 0x13e427a814300a2 0x45c0b481418c66)) (q (w 0x15bc4ad8501012a 0x206a0a1c4eb13d2 0x3c25a41578896 0x1e7426e8a390f42) (w 0x83c0af8500841f 0x1440a1815702bf 0x9d627c81608287 0x50e02881431022))))) (q (q (q (q (w 0x284a13bc20706a1 0x57e04a815f09d6 0x50428084eb041d 0x1e820afc15f02c2) (w 0x3f4227804f12fa 0x27a44a388330f3a 0x57c27981570266 0x57e0a182bd012a)) (q (w 0x2164016809b05a5 0xddc17e807f02f2 0x17f433684170f4e 0x112427981570d8a) (w 0x57c391844b09f2 0x58413a850082c3 0x21643b58014841f 0x9d60b3809b013a))) (q (q (w 0x345411c885b0029 0xb4e03f809b013a 0x12d45aa81190edd 0xddc169816901fa) (w 0x50413a8131025e 0x18cc0af8723041e 0x5060a181610a02 0x1e740278a390f41)) (q (w 0xaf40a084dd09d6 0x29c43b741418286 0x1542a98563000a 0x1b540328075187a) (w 0xd343c6827701ae 0xa1451c87a1009e 0x1e7428280850c66 0x139c2758157002a)))) (q (q (q (w 0x50e0a0861509ba 0x1dbc2aa8ba90f41 0x2e8402f805d168e 0x2545e8894702ce) (w 0xd3413b814d1b4a 0x17f430a872300a2 0x20cc2ea89e90f3a 0x50427e81570266)) (q (w 0x3204176405d8286 0xaf4027815b0f42 0x20cc3ce844f00ba 0x13f40ab813313d2) (w 0x2af2027c1410286 0x1a1c18d85af1476 0x1a640b7860f0c16 0x2fac1108695183a))) (q (q (w 0x16842cc842709be 0x168438f405d8be2 0x141af876e80bf 0xf4c3cf833b00a2) (w 0x1dfc2e38457101a 0x16844bd84270f46 0xf620a0ccbb0fb2 0x17203ec07d088e)) (q (w 0x109c2d0871f043e 0xd24028405d89be 0x56e16b80508287 0x1420afc2db00a1) (w 0x1f540284161834a 0x69616c805082df 0x142107c30b00a1 0xb7c028421f85ba)))))) (q (q (q (q (q (w 0x9d63fe80508443 0x14207dc2bd01f5 0x3a402840ef81de 0x3b6076805081d3) (w 0x14213bc2d100a1 0xc24028419f833e 0xac61588050850b 0x142159c2b300a1)) (q (w 0x69c02841a18342 0x6ae0d58050834f 0x6b2168c2bd062d 0xd3402841ad857a) (w 0xb5e40e805085a7 0x14216cc8a100a1 0x2db402842db919a 0xb7e435805085bb))) (q (q (w 0x14217cc8b300a1 0x25d402843099226 0xc3e48680508617 0x142188c84b00a1) (w 0x264c02843179332 0xc864c080508637 0x142193c98500a1 0x27ac0284329940a)) (q (w 0xd264f78050868f 0x1421a6ca3300a1 0x2ab40284351944e 0xd6654c805086a7) (w 0x1421b1c8a900a1 0x2144028436b9742 0xe0638b805086f7 0x1421c3c83f00a1)))) (q (q (q (w 0x266c028439f964e 0xf1640c8050875f 0x1421e6cd1700a1 0x42402843ef963a) (w 0x103650c80508213 0xf8a208cbe300a1 0x192402843e3857a 0x105e5da8050882b)) (q (w 0x142191c2bd0645 0x21c4028403f807e 0x24e04980508843 0x142103c20700a1) (w 0x84c028434b8696 0x1600280508427 0x14215ec2bd0cd5 0x1a04028442f8f1a))) (q (q (w 0x10ce54980508863 0x14221ac94f00a1 0x574028443792b6 0x3d607a805082bb) (w 0x14221cccdb00a1 0x35402842cd859a 0x1e9c00787a080a3 0x18b403d87d881ab)) (q (w 0x1ec41eb443b8be2 0x30cc1eb443d91b6 0x309417d443f83da 0x1b0217dc5f1190e) (w 0x11f2226c115021e 0x5c299855902fe 0x16c43d6839d0a1a 0x256414085770f56))))) (q (q (q (q (w 0x118653c8c7f1442 0x1a82233c7311019 0x1444073879d0966 0x19e2073cc990f6a) (w 0x130427186a9037a 0x2cf45e18ae10d56 0xa943d7885715be 0xf62234c35f0b32)) (q (w 0x8423b847506ba 0x215c29c82e48043 0x32d2234c35f08d2 0x16e46558319145e) (w 0x25644da8c7f184a 0x1eb2235c5f1063a 0x195223dc0d500ce 0x15e46438c2f147e))) (q (q (w 0x12b422f8a7688fb 0xc9e193853088ff 0x190a0cdc3350335 0x228a035c59300d6) (w 0x120e2bc8581190a 0x2e120c6c18d1299 0x24243db448b8b32 0x1cc45bc44938f8e)) (q (w 0x125224bc97118fe 0xdda24acb410e42 0x18a424a4499825e 0xf4a24ac1070a8a) (w 0x1fdc26f86291492 0xf4c0a0849087a7 0x15643cf8a230af2 0x1e8c2d0859f092a)))) (q (q (q (w 0x50608386050efe 0x12444e4845700bd 0x17c4039807d00ba 0x1d14127859f020e) (w 0x1e8c3bf824f0282 0x1e742f882310f42 0x181405486e080bb 0x1ac4271405f80ba)) (q (w 0x173431784bf0d2e 0x1ea44f387b48153 0x41603381048283 0x93e25384f50955) (w 0xd421e9c1811925 0xb4c15d8cdf0ba2 0x33d419c818a8923 0xc4416c4495934e))) (q (q (w 0x9ac1378856893f 0xf2e42183ca84df 0x1d2a251c053060d 0x113c191897d000a) (w 0x2fc4242807f04a2 0x2bb41d180f10dae 0x1296116874701fa 0x1d043a680071839)) (q (w 0x17c43078c7f0816 0x60a253c9590b46 0x8e412f8a5d0ce2 0xecc22c814b0262) (w 0x1d04388874d1752 0x69c19e83350dea 0xcc42ee82c1069a 0x125c3a4829d0676))))))) (q (q (q (q (q (q (w 0x13843a0874d1482 0xa74003874512b2 0xcf460585408307 0x123c2e38457094e) (w 0x60c31483b30c4e 0x8c43a6836106b6 0x29720c1c29d0be2 0x1694003849708b2)) (q (w 0x1f644da83b309c2 0xa743a0874d0306 0x2d1414586f48307 0x120427584ad08be) (w 0x21da118c4ad08be 0x1cfc0e2825f0316 0x1adc00282390082 0x105401a82530262))) (q (q (w 0x53c0a5864b069a 0xcc419a82c10676 0xa2e3a587110e9a 0xb441da88fb01e5) (w 0x129400283fd06ae 0x1cfc2058a530fb2 0x25c463f84970e92 0xa2c2378a21041a)) (q (w 0x109c0c1887f0e96 0x11b43a0874d0be2 0xa7437a80910bba 0x191a079c2310e8e) (w 0xe2466a4183808e 0x17c459e873e8517 0x13841b084da853b 0x24cc1cc862d1ae6)))) (q (q (q (w 0x17c411887470e82 0x1d44007874b0b32 0xb344be43fd81e6 0x1bd419d8329089e) (w 0x3c3a583fd0582 0x1d4425982310e8e 0xb5405242c181e6 0x3cc3a884b30582)) (q (w 0x3c532874a8583 0x8c43a380f30ea2 0x1aac15840f38582 0xd7c0268a6d1816) (w 0x99c2e28357038a 0x24cc31881e70362 0x16643a6868314a6 0x9142dc41e78e8e))) (q (q (w 0x8c619c8295058a 0xdd2160c04d1815 0xb1614a85b9048e 0x3cc3a2810503cd) (w 0x2d8436b42cd8502 0x195461787ba87fb 0x36a240c7e5082b 0x120465d860913e2)) (q (w 0xcfc2d0859f05f6 0xcfe0718959045e 0x12062fb836f0c5d 0x195426b8af908e5) (w 0x220c35180e30902 0x3282239ca530672 0x111c560448186c2 0x1a4423983db0716))))) (q (q (q (q (w 0x294c00383391106 0x109446c43db8902 0xb441ed82c70546 0x1d3400280e3067e) (w 0x3cc3a2827f0e82 0xcfe3a5800f0ea2 0x17dc024859f072d 0x2a8431887e113ea)) (q (w 0x12040e2880f1192 0x3cc3a287410e9a 0x70c63f43978e7e 0xb3419f83968387) (w 0x1fc077814e859b 0x185c151883a867f 0xf6e286858919d6 0x11642358c8700f5))) (q (q (w 0x1d043a683db0ea6 0x1d142bb8489059a 0x1ee0d8873f01e6 0x116423585a105f5) (w 0x8e44338cea85f7 0x1434388858b0b12 0x109622285b687b7 0x209c1ed82fb0ea5)) (q (w 0x1d043a6807b000a 0xeb42a780f30e8a 0x15dc286854d077a 0xf5403289bc80f7) (w 0x2cc40ee827304fa 0x7762a683ad0a9e 0x77400280e31175 0xdc0bf803d0dfa)))) (q (q (q (w 0x1ec296852f0712 0xf628680f30e8a 0x14bc1c4817f1175 0x16da03dc0e30a5a) (w 0x2c3c03d8577046a 0x1d143a0874d01c6 0x143424482cd01e6 0x4ea0eec03d0b2e)) (q (w 0x1714081883b058a 0x1d340e28b3d170a 0x165c39f8bc30a1a 0xf60ee8005007a) (w 0x1884320825f07b5 0xcc419c83330cba 0xcb4163865f0ea6 0xd5c15185d3003a))) (q (q (w 0x292c18283030d6e 0x1d341e183bd0a96 0x1bd209dc0050a22 0xd5c196875302e2) (w 0x1764418830103ae 0x38c09d84ab0ba2 0xb34002871109ba 0x4640798745007a)) (q (w 0xf6002800f05a2 0xa1c02285af07ad 0x4ee117887f0316 0x1d4c30b84211509) (w 0xeb41de849b0276 0xa8c15581b10aaa 0xbac6a285970852 0x2e145aa87ef05ce)))))) (q (q (q (q (q (w 0x1c443a680fd038a 0x14dc16684dd0e82 0x1cfc07987450a1a 0x104437a413b807a) (w 0xef421086b7062a 0x6c430b85550786 0xb9c17585970546 0x3c2868b8516aa)) (q (w 0x75e01e81c50e7e 0x2174141827b0aa9 0x10dc1e1809502d2 0xb3426e86d70dea) (w 0x4ee01e813b0a1a 0x33746a285771345 0x144467a84950662 0x1b1c2c38cdc83bb))) (q (q (w 0x1994199818b0716 0x197c3c8882908ea 0x77400180bd08aa 0x4ec43782a50092) (w 0x1d043a6875303ae 0x3cc3a285370a22 0xe01e81c50e7e 0x35c15183150349)) (q (w 0x5d42298b0f0b9a 0xcc419a819b0caa 0x83443f8d450852 0xcb411785f1053a) (w 0x1d043a681c50006 0x1d1429b82cd0a22 0xf439f800f01e6 0xf63468ac08007)))) (q (q (q (w 0x16f42db82410ce1 0x200c27184470d5e 0x166424487410e9a 0x94408e81c4817b) (w 0x1b5c29e85070dea 0x35c26e87110792 0x12e453e8389161e 0x1d1416684c10c5a)) (q (w 0xc3a5859901e6 0x177c1b684148277 0x4ec2de85b70482 0x2f41ef84c10c5a) (w 0xb342cc87410e9a 0x1d14001874b0a22 0x141c5b740bd81e6 0x335452384450712))) (q (q (w 0x16641668561017a 0xf1a05ec0030e96 0x716258893b0a8e 0x106c0e283fd19d5) (w 0x7c20ebc4b109ba 0x138c25b84fd0e5e 0x19c4357848909ba 0x16f42db86d70482)) (q (w 0x75c59d84b10e9a 0xb3426e80bd0962 0x2f6001874b0b32 0xd6c3a5859914e9) (w 0x31c5ec867e83af 0x4ec40140c78b32 0x1d34063841f088e 0x2f43a584890e82))))) (q (q (q (q (w 0xe166800303ae 0x2f651782610cfd 0x4ee079800304fd 0x1d2c07987790e89) (w 0x1d1c09d8751001e 0x3140a641d78006 0x33ac4c781330106 0x8745b083a715da)) (q (w 0x1c4427f80330c2a 0x3ec1b140c581e6 0x2bb40ec8011131e 0x1c442f1803303f6) (w 0x3cc00786d7018a 0xb3426e813b0ea2 0x53405581488067 0x33ac4c781330106))) (q (q (w 0x112c2248aed074e 0x1b5c01985010072 0x137407980030e22 0x1bd40eb873f059a) (w 0x3c1fb81c48007 0xe603781688067 0x1fe2037c5a51369 0x87a055c8570092)) (q (w 0xf9439d40c5913e 0x1a8c23b847501ee 0x8ec68a888301ae 0x13ac08c811d044e) (w 0x1c443a68a53072e 0x1d1420e86d70e82 0x1814001874901e6 0x2c3c047847481ef)))) (q (q (q (w 0x309423e408f88ee 0x17c443f876519ba 0x941f9413b8af2 0x148c2e3825b0326) (w 0x79c07b40258a32 0x10742448a7d0972 0xc3a4813b0ea6 0x1d343a080f30e8a)) (q (w 0x2e04401848081ef 0x321401241938af6 0x2b620c9c19319ba 0xd542a681c5875a) (w 0x9628c80250a0e 0x15ec2d7867d0079 0x1fb42cb874b004a 0x64c2fc839906b6))) (q (q (w 0x1d1424487410e9a 0x96001874901e6 0xa5419589c70b7d 0x195c318403d8afa) (w 0x942cf844519aa 0x158c20e80f7007a 0xc3a4813b0bba 0x1d343a080f30e8a)) (q (w 0xbd44658752804b 0x1d2407987450962 0xc007855f0e96 0x1882012c0250ea2) (w 0xf62f785c115ba 0x181a07bc2471569 0x19bc5cb41939896 0x137c270810107d6))))))))) (q (q (q (q (q (q (q (q (w 0x2374247897d0be2 0x4143a0874d0766 0x3c3a5850908a2 0x3cc3a280070ea2) (w 0xc3a480250e8e 0x13b443140038dea 0x29cc52a83ca804b 0xe3c12d81910326)) (q (w 0x14c09e816281e7 0x14e05b826d0fba 0xb841ee806b0cf1 0x1b8402786fe80d7) (w 0x64e2f787ec827b 0x24bc23d835f05fa 0x75e00785dd01a2 0xe0438083810255))) (q (q (w 0x26bc407412b83ae 0x7663ce838f007a 0x17f4407815709f5 0x19c370861f0bde) (w 0x4ac39984b503b2 0x13c13c412b83ae 0x75e09a80670dc2 0x17f468341d98c66)) (q (w 0x23c5b080d71206 0x18b4407859f09ba 0x1b8c13c8615007a 0xd7c30283dd096a) (w 0xe3c3d7813505c2 0x18cc0ec87330f3a 0x1244380408f8256 0x244248870a83b3)))) (q (q (q (w 0x4ac319808f03b2 0x4ae048822a811f 0x34449741d985a6 0xb4c0ec870b0456) (w 0x23c1698701011e 0x18cc07387ac811f 0x2afc3d587b3001e 0x2b1c07940e7811e)) (q (w 0x6fc1c78c79114a 0x2b12079c2a50a12 0xd7c4fa80a90bf2 0xf7467f8ac70322) (w 0x14243d78d2705c2 0x2a607982a51586 0xf743fc89f50251 0xd7c079c7af05c2))) (q (q (w 0x6fc56180a90726 0x5dc04782a50a12 0x13456c40a981ce 0x15dc66e4129808a) (w 0x9bc59e85ef0c42 0xd7c43780ab0316 0xa9469383310666 0x2ac07941918f5e)) (q (w 0x21bc328835f04c2 0x2a40c882c701be 0x5dc15281e105c2 0x2902054c08f01ce) (w 0x244096834312f6 0x39c0bb80a900ce 0x226c4b740a9811e 0x30a073c9230c3e))))) (q (q (q (q (w 0x30e04b87b3001e 0x4e4007820508f5 0x2a400180c3026a 0x3ce1f787008187) (w 0x4e414b8073187e 0x177418a800302ee 0x30e17080a90186 0x8cc09380d701e9)) (q (w 0x19c04b810700e6 0xb8405480030186 0x1b84027822a812f 0x2faa054c0670122) (w 0xa0418e839906c2 0x17c443f85991862 0x46c0ea8d6e8187 0x42e2cc810a81eb))) (q (q (w 0x60a0c8c3cd0005 0x7e1ec83d1003e 0x18da0c1c2d30455 0xba20dfc0ff0206) (w 0x6fc4738c49008a 0x116111865d0cce 0x6fe3b780070ee1 0x69c2268d190601)) (q (w 0x1c9c15882d905c6 0x1eb20c1c183041e 0x7661af800f0216 0x83c49781830abd) (w 0x60e319800f0612 0x263c6088bed0899 0x26c11387270a02 0x128c03c41dd86d2)))) (q (q (q (w 0x2c405a81f303f2 0x2142258c190832 0x77427380150b12 0x1c9c6d6809b06d2) (w 0x1b8c3808025001e 0x7cc1d541dd8c66 0x112c2bb84190966 0x545218085184e)) (q (w 0x7743d58c070226 0x60c3718701004a 0x44e00787ad0c66 0x1eb40c1c1b903b1) (w 0x44c3b88003001e 0x64c16b87008227 0x76600787ad06ae 0xbfc0e581f5093d))) (q (q (w 0x77606887390562 0x1dc40688d01011d 0x1c9c08981d903ba 0x31e43ce408f8c66) (w 0xc346ba892f0f56 0x44c31984690ee2 0xcc4047800f0f5a 0x370c2078aa883b3)) (q (w 0x94311801517a2 0x17fc37187011af6 0x1dc46ba82fd0bfa 0x23c0ec84690c66) (w 0x1c9c00787ad0226 0x204c6138014811f 0x23c25a86e3179a 0x342c683411388da)))))) (q (q (q (q (q (w 0xe3c28c87010b8e 0x2b2c6c741d98f56 0x11d41b981c708a6 0x1814071883508ee) (w 0x184c2bb87830f5e 0x2c3c31741dd8226 0xce456586550bee 0x33741b9836f0666)) (q (w 0xc1c25b8ad083cf 0x128464481b10caa 0x143460285db0006 0x165c1e783570686) (w 0x16e42df8375133a 0xa8c66e87830f5e 0x1e443b882c7054e 0x23620f8c08f0f66))) (q (q (w 0x7c41b8829512ca 0xb1c2e282a7184a 0x1e0c3d78cdd03ce 0x1b8c0ec838b08da) (w 0x15dc08986190c26 0xa089c0e303ba 0x34e400141a18342 0x77610b800283b3)) (q (w 0x620f3c31914e9 0x33745ec862d080a 0x108c0268c0b04ce 0x7ce00787ac83e3) (w 0x332417f81cb05f1 0x2bd20fac2850562 0x7e615882190e5a 0x1b820fdc09b198d)))) (q (q (q (w 0x85e37186ed000e 0x1af408a89890da9 0x5840a1808304ea 0x25140a341438562) (w 0x258a0a3c07f0616 0x1e7c10ec1470662 0x43c0ae86bd0636 0x50c68c816f022a)) (q (w 0x1c8c02782010be2 0x8740b741438562 0x1eac1008d190be2 0x3bc18d82df02c2) (w 0x1b5210ec7270562 0x20c1e286c100aa 0xc0c18b8d1905f2 0x1c9c10e844d02de))) (q (q (w 0x50e1588143000e 0x1b042268095128d 0x104416f804f00ce 0x12d427384ff0c6a) (w 0x50c224844b002a 0x18e2033c5dd042e 0x7d417f80030362 0x57c0d2836902fe)) (q (w 0x19c15d841706a6 0x5fc31c40678562 0x31ac4a582d90006 0x346417c816112d2) (w 0x10c40b783170362 0x46427583471a1a 0x5e2033c2b100ce 0x3bc01584490896))))) (q (q (q (q (w 0x45413983770136 0xac41b482ff021e 0xddc07781468057 0x10c087811505f2) (w 0x6c44a9402b8056 0x5843728d1905fe 0x1b9c00680ef0636 0x454087800f0d9e)) (q (w 0x19c158802b0dda 0x1b940bf8afe801b 0xbe41b186e105b6 0x343418b8d190576) (w 0x3c16782dd0dce 0xae00680670dda 0x73c4d28da7015d 0x3bc1bb805500b2))) (q (q (w 0xc5c17c82db01d2 0xb3c16e8d0d0606 0x156015800d0562 0x1e5a02cc0850da9) (w 0x346417c8161078a 0x2be0b7873706d2 0x285c47b89ff02b5 0xda468c82f906c6)) (q (w 0x2544a38d3f02de 0x15439b80af0012 0xac4033800d0056 0x2d440f82d8801b) (w 0x58c2768d23010e 0x346408a80111746 0x4604a83670026 0x441f8898900c1)))) (q (q (q (w 0x25408a80090562 0xe645b381f08013 0x30e4172810b0c62 0x1c1c37d84430b32) (w 0x92c12b80b48023 0x1c1404a80110012 0x8ec1ab82e10da2 0xac44c580131a32)) (q (w 0x4540b7800d022a 0x9e41c3801a8013 0x4e0b78119021e 0x5bc08781f90035) (w 0x862009c6050026 0x1c0c087801b01a6 0xac4009800502de 0x1c02009c00d0012))) (q (q (w 0x4640b7401b8256 0x34009870d0036 0x69c49f87028027 0xebc16c80d702fe) (w 0xae37982b10622 0x77c002813b0e05 0x347a02ac7070df6 0xac3868055073e)) (q (w 0xd5c11684310dfe 0xae3798d1906d2 0x9e400d8359061d 0x15408c802a80ab) (w 0x2400682b10026 0x1c1432c81f88027 0xc0c18b81de8057 0xac05240558562))))))) (q (q (q (q (q (q (w 0x24bc115402b801e 0x1540158d2080c3 0x12cc37f402b801e 0x282c381808d1a72) (w 0x1c04030802b0766 0xae00787050e0e 0x2fcc0d889530e05 0x464258843100aa)) (q (w 0x1c2c00787050056 0x2600680090026 0xe641b0836f08cd 0x16646188933133a) (w 0x4ec38180050e0a 0xa14001829710f2 0x1bfc2f887070df6 0x1f62006c22d0012))) (q (q (w 0x258c567834506de 0xc38280050e06 0x17c438386fb050a 0x30c004800d0e02) (w 0x1c1c37d800d0e02 0xc1c0fd8168801b 0x158421c40138232 0x83c142836b0b9e)) (q (w 0xac468c8093045a 0xac414284eb0026 0x1f74058402b8de6 0x14c0b1824d1746) (w 0x1882029c4eb013a 0x14c691858f0326 0x44015850f0c2e 0x34641b383110476)))) (q (q (q (w 0x14dc009835706d2 0x1b4414282b105c2 0x6c27581190de6 0x83c385800d0e1a) (w 0x71454b40118012 0x13ac001856300e6 0x46417887030036 0x4e00d822d0dfe)) (q (w 0x4c18381b11235 0x4640088705000a 0xac4006870d0036 0x83c38582850006) (w 0xefc220400d8012 0x81c22185970146 0x306c65285b9002a 0x27a414b85770b1e))) (q (q (w 0x153c00285628023 0x83c14287ed0d96 0x17bc2e782f106ae 0x89c2e88c6b11de) (w 0x4e004800d09d6 0xc00980110c41 0x13ac00482d3050a 0xaec68a4011801a)) (q (w 0x1242009c6ed026a 0x1eb2015c2bb0126 0x5c400285ef0fda 0x85c02780070272) (w 0xc10780110026 0xac1138009050a 0x461ab82b1001a 0x4542758c69060d))))) (q (q (q (q (w 0x13c003813880a7 0x14c009821700ab 0xc1588109040e 0x158446a4013844e) (w 0x5c400281a70b9e 0x89c01580110026 0x2410782850562 0x16245344011801a)) (q (w 0x1374273800714f2 0x35544c7804f0b32 0x4e68c8217026a 0x5459185890c41) (w 0x24146968b2b03aa 0x45416980130576 0xac468c85130d96 0x85c02a81348027))) (q (q (w 0x4e00180130922 0xd340a580350931 0xae1698207085e 0x4c27580f5111d) (w 0x44158802b022a 0x34004820f050a 0x20c0a440118086 0xfec05380ef023a)) (q (w 0x13ac1a381190266 0x59c17981628027 0x346404580508057 0x9cc183404f86d2) (w 0x1445868159016a 0x540428b8d009e 0x10c15885010d0a 0x18d400680250576)))) (q (q (q (w 0x13e004820f0022 0x4cc27380950055 0x112c0bc801506ee 0xaec4808025009e) (w 0x241078635001a 0x254009404f8022 0x4cc2738a010056 0x213c25a4013841e)) (q (w 0x4c00a8c270896 0x340128043041e 0x2410780110c6a 0x14372400d809e) (w 0x329429d85170dce 0x4e4438c3b16ce 0x25641b785af18fd 0x110c28084dd0fb2))) (q (q (w 0x18d448d8c430026 0xa1400180110dde 0x26004820f001a 0x363b880911601) (w 0x32ca008c9b70c41 0x4140644013820a 0x13e1ac815c8057 0x11ea028c1190899)) (q (w 0x2c04440538686 0x15660780608017 0x33a030c42d0209 0x99405e4067813e) (w 0x2262d080da810f 0x11ba046c5670905 0x28c2d540938be2 0x28e1be80ba813f)))))) (q (q (q (q (q (w 0xa053c29b0005 0x156400140af8aba 0x2f618680028177 0xa064c2990005) (w 0x1d4001407780ee 0x33e0cf800280eb 0xa069c2850005 0x74c00140db8396)) (q (w 0x3d60e8800281d3 0xa084c19d0005 0x73c001410f8346 0xe06880028257) (w 0x6ba068c1e103bd 0x7840d6413983c2 0x50e0f085608277 0x1e20a3c1e10abd))) (q (q (w 0x784168407983c2 0x5660d085308297 0x14b429882550275 0x58607a855082bb) (w 0x1b920b3c33b11f1 0x1ea2005c7030016 0x1224054405d80ba 0x29c03b80b88153)) (q (w 0x3c3e040818102 0x13ac3ce416f8f92 0x64e042870a82e3 0x1bb20cec68b0801) (w 0x21437641938326 0x64e2598192833f 0x10620d1cd3f0dd9 0x12cc1ce81a30326)))) (q (q (q (w 0x166c212419387e2 0x137407e898e834f 0xaec0a741ad8ef6 0x30743088b690662) (w 0x1e543e4846d034e 0x1f4c0d6897c834f 0x6b61d9873711ba 0x6b20d7c0c91551)) (q (w 0x1c2c37681a708ae 0x16241bf858d0fa2 0x1f141ff81930aee 0xe744fb84b30f66) (w 0xeb41cd83d48327 0x3a432385510d16 0x121423183850082 0x35c09280df01b2))) (q (q (w 0x1cdc15282c908da 0x2c437641a78f2a 0x584472805700b6 0x5fc08781a70ef6) (w 0x564298858906fe 0xfb405d801716fe 0xfc41ce851107fe 0x3c4594405b8a1a)) (q (w 0x10642c682bd1b62 0x1c2c376844b010a 0x1ecc096805b0296 0x64c259839d13ee) (w 0x4ee01a813a81e3 0x586299841904a6 0x35a40b0893d0579 0x4b4078877b0e16))))) (q (q (q (q (w 0x64c02d850d0f66 0x3c6259839d13ee 0x10d20d3c2bb0e15 0x1bb20d6c4851766) (w 0x149c1bb897f0daa 0x12140d684630356 0x16c2c4837f034e 0x64c07880050a1a)) (q (w 0x161ce89f70966 0x1420c84b3033d 0x68c259870b073a 0x1212002c4b307e2) (w 0xb403c405b886a 0x176003805c805b 0x1224096809100a5 0x82c02482ae80f3))) (q (q (w 0x305c23c81270552 0x3c64798073030e 0x61e06c82a90591 0x12e023804b024d) (w 0x2ec286810f11d9 0xe601c84a88327 0x67e5708a6f05c9 0x8e20d1c26b0315)) (q (w 0x34ac4ce40db81b6 0xdea0d5c599034f 0x9c40a41ad8342 0xcdc15f40278052) (w 0x3d405d8934838b 0x1be1b0806e8397 0x73e036818503dd 0x9720e8c1b910dd)))) (q (q (q (w 0x74e0848083014e 0x34c095811b0861 0x7560fb83ea8237 0x20520efc23f0e11) (w 0xf7407280270042 0x1dc058402185c2 0x12ec339402780fe 0x39636587048163)) (q (w 0x176410f41e18f8e 0x21404c801483e3 0x5204cca7b016e 0x26320fac44b0892) (w 0x162c0e941f78362 0x7e61ca8a8683a7 0x14bc1c485d70189 0xcc42bb80c58a6a))) (q (q (w 0xfcc1ae847683f7 0x20c05380b88417 0x1d408b8cb88173 0x2732074c3c301d2) (w 0x83e2dc85b70512 0x2eea10bc4dd15f5 0x3fc2c940dd81ba 0xa4a10cc91906f2)) (q (w 0x2024643421d93b6 0x268410f42239936 0xc8456440ef81de 0x8ce103834a845b) (w 0x29c211fc2b31081 0xdda036c06d175e 0x239a03ac07500ee 0x9c4635407793b6)))))))) (q (q (q (q (q (q (w 0x15a459e82088483 0x9bc31842478ada 0x3e4318424b86ca 0x13c408e40f98c56) (w 0x3464d480d0849b 0x162c4f4824d0029 0x42126c0430b12 0x173c01b82510276)) (q (w 0x36aa008c621029e 0x186c1af80ad0156 0x8ec15b80da8157 0x14ba056c301060a) (w 0x2bc2f440db8176 0xd5c05682368277 0xadc18040ad8086 0x8ee0218d190472))) (q (q (w 0x65a12ac4f11439 0xbd20cbc4b10c66 0x9541614257828e 0x65c0218b3505ee) (w 0x5c41ab8bbc832f 0x122464c8c310ede 0x2f1a12ec4b1001e 0x31dc27e84a90256)) (q (w 0x352095c0bd0232 0x65c052816b04ba 0x2c605884d6832f 0x520e9c34f03a5) (w 0x90408e425d8b12 0x906021846509de 0x97e1408a031005 0x26e463b85e116fd)))) (q (q (q (w 0x12a42ea892716f6 0x3c08c8807110a 0x13ac25884fd09fe 0x7d43f386da84c3) (w 0x13f419d82610066 0x2d9a130c4eb0962 0x3c13087b70b32 0x13ac25884fd0886)) (q (w 0x65c42f80a5107a 0x13ac007812a84c3 0x7d436d412b8962 0x13ac27e8c990066) (w 0x1dd2132c12b0962 0x4ac132826790e6 0x217c0528261001e 0x27a42b7412b832e))) (q (q (w 0x4ac37687a7191a 0x18d414f86ec832f 0x4ac0cb87a7095a 0xc0c12480d0832f) (w 0x34544f185cf1592 0x267c1a7808315ce 0x1bb408c824d023a 0x14dc0e881430ef6)) (q (w 0x10c10887bd08da 0x6a41248c0881a3 0x152c46a852d0dda 0x724181824f005a) (w 0x36b44f180110ba2 0x267c1a7858b15ce 0x13ac0a581191b62 0x15520d4c0430a1a))))) (q (q (q (q (w 0x2174098827b0e52 0x2541e1816302d2 0x3ea0e4c4eb022e 0x440a6803b025e) (w 0x462c4808502c2 0x3454516802d1781 0x27422085a7197a 0x7240088015077a)) (q (w 0x1e4419886ed1a7e 0x1f1428681a90ef6 0x11b427589e901a2 0x8443de814b01c6) (w 0x4609581970086 0x9c516899706ed 0xb604e809f004f 0x4c407d80810471))) (q (q (w 0x216468a814d025e 0xb400a8085035e 0x13ac02189e91a7e 0x440cb846d0dda) (w 0x13ac013402d8256 0x1d405c8238804f 0x2140a6812f0262 0x26c04e8859002a)) (q (w 0x27a40748d3f004e 0x4401686ed0086 0x152c41b40118256 0x2541e3830318b6) (w 0x31ac2e785d30292 0x119412c8133128e 0x34fc04180250896 0x14044cf823b0dda)))) (q (q (q (w 0x1ef423684eb0232 0x1e443bd87d1107a 0x65c071814b0c6a 0x4ac00887d10676) (w 0x90405d8ac8804f 0x20c08485cf0292 0x119412c8133014e 0x1bb43bd8d3f023a)) (q (w 0x140441787bd10e6 0x1f440cb846d09d6 0x4ac0088635004e 0x336467d40118086) (w 0x4ac008870a804f 0xb60648d0e8023 0x11fa014c0290735 0x2f6a01dc4e509d2))) (q (q (w 0xec4271409b8722 0x9a45ec8262813b 0xef412e409f86ca 0x3460218238814f) (w 0xbe207dc04310b1 0x10c41041098086 0x4ae02183108233 0x36b2098c0431a31)) (q (w 0x10c69641498086 0x586021898e829b 0x4720cbc0431a29 0x10c542411d8086) (w 0x3ec61480d08087 0x21c0f641a9805a 0x2bc2f34087836a 0x72631f87a0836b)))))) (q (q (q (w 0x5420e8c0bd03b1 0x9644fc403b8076 0x13fc5bf8c7482a3 0x7dc56942118a0a) (w 0x134a0fbc3b30b32 0x2dd425c84e117fa 0x1f243ca83b31472 0x4b43e287b3020a)) (q (w 0x8e600887b30fa2 0x137425c86611839 0x1f141d98a3916ea 0x443d987c90f2a) (w 0x90620588f08477 0x1f243ca84b9183a 0x17c412042498be2 0xf0400287808483))) (q (q (w 0x2ec49a87970422 0x1607a850d0326 0x18d40028a210f79 0x243c3bd89010c0a) (w 0x94401a8322800b 0xddc15e83a30a66 0xd5c4854035842a 0xd40ed8115060a)) (q (w 0x52c41e87bd0a1a 0x12dc3858901000a 0x243c3bd8241183a 0x1f243ca87a70492) (w 0x181431a823b0676 0x181431a8d6b0472 0x2c2390022 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,136901613223976),(2,1116958684527312949),(3,8120885333),(4,1499188),(5,15302025316),(6,1139528365683712054),(7,2040039),(8,14429388853),(9,68177841807427),(10,14631420108),(11,71335183677961896652873934),(12,37178380090782722382463042),(13,139102583488633),(15,15089796977652427563026),(16,4575269958573405675525),(17,37936372719621),(18,17181565073),(19,574474002144125892280053973142),(20,11953940565911115702309),(21,68177841971287),(22,788209658779205672),(23,12839496884085181808716),(25,16711901399),(26,623990999141892270428219555893),(27,14228693133),(28,8486502191785355755670),(29,136904567349461),(30,1139514068072964164),(31,59243416400315122732539956),(33,1040453574210543748),(34,2069053393272436344053318998622212),(37,4764893191),(39,81922609545268),(40,100615448461398),(41,1139537163924963430),(42,139104932528284),(44,7674768858908179103879),(45,7859195782093310427188),(46,9298122900026224730167),(47,954831848600141879),(48,67076048461901),(49,1026907036435193956),(51,932341339865022599),(53,2150079035656135283372299070357508),(54,391843407372558341),(55,8389451823),(58,80274080735272),(59,14647012062340917280772),(60,1139477233024032821),(61,8707908163813706997813),(62,68727664648200),(64,936843839980740648),(67,56628003282952),(68,4612185977915450081338),(70,37782953514402599168942084),(71,139104932773974),(72,139102516093015),(73,8389099567),(75,139103523487799),(76,65894131807251809006846087),(77,5704908805),(78,12913184774591148113991),(79,495439943167262767),(81,32040002613043131822039084),(82,16913473660),(83,76473302887773656263090375),(84,16979533911),(85,32038969437732522105651204),(86,122108297007137874055258152),(87,136904835899432),(88,12839492375537953374258),(89,959370085260206214),(92,7674624743720103247912),(93,128108608659496),(94,136901614297128),(95,3422707720),(96,309517049750045019376686645252),(97,563008234450509890),(98,584377824689692690899568074804),(99,6912868399),(100,97318524297256),(101,9187505487084369928276),(102,125359291662422),(103,90718635196456),(104,12483674284),(105,101717106917416),(106,116556286443604),(109,8707903660214080274472),(110,50583239565331),(114,16980426854),(115,9445872501803837989052),(116,1040449721154461736),(117,56628070424613),(118,117107988783156),(119,846774597017706548),(120,262473816140659328914825748500),(121,9335016388727627497524),(122,127005875298344),(123,55529901105197),(124,60479448195092),(125,139100905914525),(128,563017030409297997),(130,8322211925),(132,103915527053364),(133,6912720934),(135,125905155432488),(136,122060287959187),(137,9335119972062236155957),(140,65592084914381524219076742),(141,968374534258720808),(142,8191322743263783526545),(148,55531041775623),(149,139100905914420),(150,139103723774005),(152,12819292332),(154,1139547059529613432),(155,32040260844942165752725508),(156,1026915284114505769),(157,1153058409173942312),(158,16980279380),(160,1134975281590337590),(161,136355080093737),(163,128108541542441),(164,1153060608197116061),(165,136351857418281),(166,1139506374780362900),(168,75566313294082265570648221),(169,262473816915476627055050080276),(170,2150158270770637147322208630128644),(171,981901281026252884),(172,8560320698773867495464),(173,846777896962129972),(174,70126147164355527891656745),(175,828760198978109492),(176,8191178622027387027601),(179,68725651185684),(181,16711868629),(182,558498586837925936),(183,8053940326),(184,122609774280788),(185,218259904036963),(186,224307217989731),(187,1139536064412590180),(188,7711666876494554235013),(189,3691151367),(190,118211594469559),(193,9187442375658234634281),(195,3557064723),(196,454917444138770437),(197,262474118076930293647676858374),(198,563006585048571949),(199,486444291670253573),(200,1031427681042202664),(201,1040457422299242536),(202,10773348923201055662084),(203,1139506373773656209),(204,127558851682359),(205,1842040974185308206),(206,15052993570293917220868),(207,972895727079186494),(208,125905154768936),(209,274854729018971232707811794950),(210,846777896961998900),(211,2515291168794979525488231972208684),(212,626449649481590099767108632616),(213,307040263272383566469988220972),(214,8449437548705657290792),(215,936844939492425768),(218,1153058409174204456),(223,963886880704634934),(224,1761493),(225,2535563669437339004807913268527150),(226,68723436593172),(227,139104998785085),(228,8486457105753718882357),(229,1040457421293019176),(230,2150183033198864486649485104529412),(231,29140279697413),(232,1121522215793647656),(233,9335083920729994043432),(234,32039854985043497655418929),(235,1139547059529613399),(236,1121522215793655848),(238,8560118003803140194344),(239,5369208877),(240,15436054630),(241,59380540940329),(242,999899184713875598),(243,7382474811),(244,118761551593651),(245,3911173650675619242025),(248,950362886475251764),(249,136903559790678),(250,14631444625),(251,828762945139564631),(252,55531914567757),(253,574473395282612384192801513524),(254,5704736821),(255,8389607501),(256,138552828133500),(257,3911124121526621863942),(258,56630687752233),(259,86321663098932),(260,7181353014),(261,307041170003619249240553308180),(262,8389099575),(263,653098920910372972),(265,8449568153646620778548),(266,117108525670534),(267,552153297376305179599493939204),(268,17613995112392062347396652754325020676),(269,213861857525859),(270,262463237744594297130596884484),(271,846774597487591476),(272,846777896022474804),(273,8449626689443103203413),(274,1806001728584532012),(276,7382474797),(277,139102583947420),(278,574473397053855650222317936692),(279,8389304397),(280,60476696707117),(281,8449455563654527238196),(282,3911137635074820415554),(283,222108462866476),(284,1116960885362630709),(286,29140346839060),(287,1017933926738911284),(291,876630),(293,51680737927215),(298,1031446924644491461),(299,9335174024063388155945),(301,55531981676597),(303,309517050155999506832642555952),(307,8486321997764897710133),(311,61026586763311),(315,103916265185332),(316,117661972529273),(320,8389451870),(325,13221224527),(328,55528357437448),(336,55531042119757),(344,12282388532),(346,12013690932),(348,118211795460148),(349,117108525670452),(350,1135037408762560565),(352,262464748901864310168371920935),(354,7382482989),(361,139100905775156),(362,139104932839640),(370,6912786494),(374,8191327250710694903953),(375,47834460495894),(378,139104932921560),(393,1139532766214004893),(398,68727664918605),(399,855785096552194183),(402,1035945576267456614),(403,70126147029240944149037108),(404,972894631594532916),(406,8389115957),(407,122407170722233867368308757),(415,846763051340308532),(416,37480611392548597437677612),(417,1139537163924217958),(419,118208037281844),(420,6936714396142232043541),(424,8412674679793524121652),(443,9798992004),(444,46732801286166),(448,1153060607123234868),(449,653098920910577745),(454,17614319690375608294463698737041571844),(460,901179),(464,1031444175261311109),(466,125358554316997),(467,116561924366468),(468,125358017388676),(476,60480052453383),(477,807167736395668423811933470726),(485,262473816841743702751833014276),(489,490921499461754888),(494,1491011),(497,633901773121796015282944852021),(503,1139527816062410804),(505,55531042127892),(506,68727664525357),(508,46733808074805),(512,11953940565910712549380),(513,8412422442476639387748),(518,9335097462319832473652),(522,20771337580030681127386425495774412844),(531,712783),(533,1842030525603495980),(535,1139497027320774708),(537,1130504672546816052),(538,950360687451996212),(541,37782842978072038698663998),(542,8389255176),(543,71939609680689989180268552),(558,14757823148216879308818),(560,539806542519015968166157926460),(565,563010433809465410),(574,2535563674273300546690661021499436),(576,770095),(581,6912663574),(585,1135033565236215900),(586,1182078347344515509260360530214406964056834054),(590,11073355817),(613,1139547610292068500),(654,6107619350),(658,1139547610292068540),(661,4026982441),(676,139104932765844),(690,6308732979),(696,1031443076219117701),(698,309521885969958428692221280316),(713,2150098843603716459575852614696964),(718,17181638871),(726,16040706222),(751,37480722248663321169739820),(754,14026653737),(778,14497210513),(786,118761148891286),(795,1751936540138848260),(797,1769950938648330244),(799,68725651447861),(800,1751958533056086060),(801,1823994134176776196),(802,3318039),(805,117110606110867),(808,963870381587267632),(809,25994340335139282386731012),(810,262470492037476332793191841836),(826,1783483730447679532),(828,1819512527466643500),(833,6912983078),(836,3318085),(839,3285319),(842,14942340130748496445506),(845,1040450275608510599),(848,1153060608130351317),(849,3318109),(851,37480611536681379444654146),(852,3318111),(869,139103657238630),(874,936828446482432135),(878,3763527634444456624148),(888,122105418752059091603234853),(903,110016271339964432059277349),(905,68726255394893),(920,68725852823612),(950,2150098844208105591415721020260358),(964,59380540940373),(967,52232909922372),(978,5839020053),(993,68725584339004),(999,8389484597),(1003,138554371514557),(1004,8389378110),(1008,6308913214),(1011,46733271162933),(1014,8188125246),(1016,118761551274131),(1019,33539064520726),(1025,32040039506532928642973762),(1029,120411020501140),(1030,37782953658532082238308398),(1031,8188051511),(1047,68726255427637),(1053,3691397158),(1054,68726255165481),(1058,2150190453584585897409895756611588),(1067,34088551882790),(1072,486444291267928132),(1078,8389492828),(1082,1026920778988101686),(1084,8389255216),(1085,113260906021007),(1087,8389607469),(1088,68727664451629),(1093,130300517498972),(1096,4698177577),(1098,1026920776303419446),(1100,647209),(1107,1777731),(1112,67627213692996),(1122,391851654649405462),(1124,6308683814),(1125,68726389776469),(1128,140752387096617),(1140,47832447131668),(1148,563000534983155732),(1150,876585),(1152,117110270566547),(1154,120409140994196),(1159,8389378103),(1164,3221561382),(1174,495452589698629654),(1175,139104932765880),(1177,8188125278),(1187,120407060562062),(1193,6913040422),(1196,8389509214),(1203,68726255288356),(1208,8389361724),(1222,60480052453414),(1226,262463237744594295481530769412),(1230,7248601136),(1231,999900284628361366),(1241,77380587557302186171629781),(1242,8389509182),(1245,1135032458745126981),(1247,47833453936695),(1253,1135007721545826428),(1261,1787965339640979460),(1262,262472003489939295253937274900),(1268,139102919516317),(1270,68726724927508),(1273,47832917008403),(1274,4161200147),(1275,14430150852),(1276,1031444175731146949),(1281,6375989296),(1284,843843),(1285,6913040454),(1290,999917327528108167),(1295,16912310332),(1296,8389435452),(1307,548905),(1308,6912983127),(1312,60480052568151),(1314,262474118076966323544475885574),(1321,770107),(1323,118211795779732),(1326,309517049860838085356178350126),(1329,55528558764037),(1333,12818792542),(1339,8449590689239293116622),(1342,50583642480708),(1354,14462706768234515324934),(1363,923341288241266833),(1375,5838921781),(1376,12027736550504988786756),(1380,8560320698774942154901),(1387,68726859538480),(1392,6912983102),(1396,120410819035284),(1399,972895731307823254),(1408,1139528367697477686),(1409,14430150804),(1412,8523368657785120546951),(1416,222109738287157),(1418,1135037410843009172),(1419,5704802357),(1421,118761551708293),(1424,4026982448),(1428,1116993323036344440),(1431,1842008535035191302),(1438,8188182583),(1446,1040453574143393927),(1449,3691397142),(1450,3691421718),(1459,7382630441),(1467,17181687889),(1472,32946955232168386186657838),(1474,7382425622),(1492,6912925751),(1497,136351858475049),(1500,8389115949),(1505,7382458423),(1506,6913015895),(1510,17181638863),(1514,139104932921557),(1516,5369094183),(1518,140752388202693),(1522,7382720599),(1523,60477300727830),(1524,382851053470777349),(1533,252559716987521837668862312452),(1541,262460819745340580137078677510),(1542,60478978646078),(1543,139104932782264),(1554,8188166223),(1559,2535563671855448907461402672087084),(1560,8389451838),(1567,454892702644117512),(1568,6913040471),(1572,46732801130504),(1575,6912786470),(1576,60480052453427),(1577,463901001410486280),(1583,283753167957860360),(1592,6912925718),(1598,218257487446025),(1599,8389492796),(1604,29140078370836),(1607,8191322751510926254246),(1608,3221561380),(1610,117661570228367),(1612,8389451831),(1618,7248412713),(1619,4161241129),(1621,68726725271643),(1631,16912310325),(1632,13429788191944442880044),(1633,119688268305299409180672066),(1637,1139536612424048813),(1640,1842018981268070406),(1642,6375989316),(1646,884783),(1654,59243416400319521383055493),(1661,1044962122310992038),(1668,69823325278526929424998548),(1698,8187789359),(1702,9298276023519174172727),(1714,262470492369526738817313333252),(1721,6912958551),(1729,999471),(1730,5369077797),(1736,7248412733),(1752,1040432681274671254),(1753,959370085260206213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2694903 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x142cf84e112b1 0x1600887b30472 0x8541d1810f19d9 0x240403a81151652) (w 0x76c0e9816083b7 0x1dec26e86ed0e16 0x1f1451c81351752 0x443d987d1025a)) (q (w 0x6ac1e9899c83a7 0x13843ca8073052e 0x1f4409687c51472 0x1ef40e980110f66) (w 0x4b43e285991482 0x35cc00887b30fa2 0x1ecc3e8812d0f8a 0x6cc48c412d8022))) (q (q (w 0x144b841ab851a 0x1062002c12d0676 0x36a045c08b0b1a 0x2ec2a740db8a1a) (w 0x15d2096c50d01ea 0x20406841d38be2 0x4ec49780ca8103 0x69a068c633017a)) (q (w 0x69e14b85991ae6 0x3c3828ba90e01 0x29402a80bd0df2 0x26cc0fa850480ab) (w 0x18cc36882f5028e 0x8ac02a800f0966 0x1560028011014a 0x76e0078c990e09)))) (q (q (q (w 0x1c140e88a0b0e05 0x1be2108c4b3001e 0x1c041d9821103b6 0x1400787050022) (w 0xcec3f386fe83b7 0x7de05e81f68423 0x84437c800f0e0a 0x14008870103b6)) (q (w 0x35cc0e941db80aa 0x20344ce4211884e 0xd841ad842709be 0x1c1414b8a391862) (w 0x1540ed86fb001e 0x15600280110e02 0x1a82047c08f0f69 0x6d62598633036a))) (q (q (w 0x18cc4d98bcd07c5 0x3c5ea81470966 0x51e00280a5036a 0x1b2c0688ba90edd) (w 0x51c0528055001e 0x44002808f020a 0x13740b086e081a3 0x89c6388a3901fa)) (q (w 0x81458080cb0292 0x18cc02a800f0d96 0x23c0828147014a 0x32e0688011000a) (w 0x3c0088c990f59 0x2afc068c0cb000a 0xd841ad82c0828f 0x6345058c3112a6))))) (q (q (q (q (w 0x1eb43b881d10f56 0x1400780110f5e 0x74451087b68293 0xcec259800f0eea) (w 0x1ee40e88776831b 0xecc5058a090422 0x11b419d8149031a 0x32c00284b3028e)) (q (w 0x6d60f48306831b 0x139c34189f90362 0x27e40da41db89ba 0x5a4176813310f6) (w 0x14431281db02ca 0x1eac2b88c3106ae 0x443d68771107a 0x1400780550966))) (q (q (w 0x4ce0c680cb028e 0x1b5409885e1063d 0x1414042808b02ba 0x7d400a89f90baa) (w 0x185404a894714ee 0x15c41bb81150dce 0x12cc3f887750f6e 0x51c002800f00aa)) (q (w 0x22e0c680cb107a 0x28e426e85e509f9 0x22c098c4b30b32 0x22e002818d0266) (w 0x43c0ee81b1189d 0x19405c816100a2 0x43e22283b107ae 0x134408788030501)))) (q (q (q (w 0x13d427c863f099e 0x1dc40a480bd0276 0x1eac37180af01a2 0x1e0c0658055105e) (w 0x1400787ad0f5e 0x346008808b0f3a 0x43e0078c990f41 0x1e8408781f70edd)) (q (w 0x32c0458005001e 0x2b41ba410f81a2 0x75463e812701fa 0x5cc2e682a70552) (w 0xcec2708cc30d2a 0x133c26880e308a2 0x2b62f8882f0c7e 0x1d40978a6b02c9))) (q (q (w 0xbbc07e81610172 0x13d427c85f1015a 0x99c05e81d10bd2 0x20bc3db86e7015e) (w 0x2b6007878b0f82 0xcec2cc8c51058d 0x43c05680bd81c6 0x3440658055000a)) (q (w 0x1344267825e80ab 0x1eb43ce80e311f2 0x22c00887830f5e 0x15414b80cb0676) (w 0xde2008c005001e 0x134426781cf1aca 0x1f043d081c9084e 0x1dfc10840ad8f16)))))) (q (q (q (q (q (w 0x4405680bd0f46 0x32c14b833b0116 0x16002800f00aa 0xf7433a818b00ed) (w 0x9bc04f401185c2 0x4b437c4055854a 0xf5a03bc7050e06 0x3512025c0690096)) (q (w 0x1f1a034c28d18be 0x3614165408b8686 0x1a8c058409f83be 0x65432e86630436) (w 0x37423a83f3080e 0x194c154818708aa 0x12e071809b0096 0x7e45ec84450795))) (q (q (w 0x44022885704b6 0x840bd836f0672 0x7f407182a50fce 0x5fc0e382ca8023) (w 0x2ec03d85310c26 0x38c1c488950a1a 0xdcc0b687e08043 0xfe423a847706de)) (q (w 0x1594164404581c6 0x14c44ee817f0596 0x8428680bb088a 0x1141c4838b112a) (w 0x27a427581f50a02 0x38c3ba86f90db6 0x15dc03d40218022 0x165c28680bb0b6e)))) (q (q (q (w 0x1ea056c0770e06 0x143405d81cb014e 0x4740fa80b8814f 0x13ac4f480a70dca) (w 0x3941c780ad0163 0x113c1d6817c815b 0x194056847507a2 0x38c04f804b1892)) (q (w 0x3e2025c0210022 0x1d2032c0770b2e 0x2c405386e50016 0x394071806513d2) (w 0x1941c7820a80cb 0x12c222844713ba 0x4f407180110042 0x4741138cfa8043))) (q (q (w 0x1df428680bb01ea 0x11400884eb1376 0x1f1c3d4870d0dde 0x1bea008c1c10042) (w 0x1dfc5818b09042a 0xf743c588a7162e 0x16400a40118022 0x17dc11a402183ea)) (q (w 0x12546c180550496 0x2d54288804913ea 0xa9404b883b06be 0x6a2025c7b50f06) (w 0x454028821500fe 0xc4c0fa80b902c2 0x85202ac90100ea 0x21405c81a90daa))))) (q (q (q (q (w 0x13b4273801503ea 0x1dc4480807500aa 0x1ed438086e30096 0x143405d807a8097) (w 0x114089838f02ee 0x1eb43da804b0f3a 0x4600280110f06 0x224407e83ad15dd)) (q (w 0x27dc06b8389024e 0x11603984ad1606 0x80c522816d0901 0xde40fe80490432) (w 0x28dc123813d01c6 0x6140c089191132 0x2aa024c2971922 0x332a025cb5501fe))) (q (q (w 0x1666d88303069e 0x8541d18d0901f5 0x16408a80510166 0x1c04371804b0ee2) (w 0x394024804502ee 0x246461f81850362 0x177414b814b1922 0x91c0088073146e)) (q (w 0xeb44684049800a 0x12c275877d191e 0x324448c81850362 0x1ed414b814b0c6a) (w 0x91c0088a370092 0x1672008c0050bba 0x181400285dd0c6a 0x942304049895a)))) (q (q (q (w 0x1a8c26a84b70e62 0x7fc31a89710dc6 0x1242f8833b1622 0x181400285dd08da) (w 0x12e58b877e8093 0x1b8425b81570a01 0x21e420a81d302e2 0x18d4049837106b6)) (q (w 0x220419d832d03fe 0x12c30285dd0be2 0x32fc00280110092 0x2b82008c0110c0a) (w 0x360c22284470032 0xb2a00cc0c706c2 0x2c0a024c23d01d6 0x1664114804901ae))) (q (q (w 0xb942fb809c8097 0x1462cc835f167a 0x16629e82c10a7d 0x1704163836f0fd9) (w 0x1aa402880590b92 0x16641cc80f90cf2 0x4f2032c01900a3 0x47c5aa81411606)) (q (w 0x19603280d701c6 0x38c03bc13d0f51 0x194114804b0092 0x282c200404b8b32) (w 0x3640928643076e 0x1a2402880e301be 0x1462cc83990cf2 0x24cc3ce84dd00a9))))))) (q (q (q (q (q (q (w 0x194402485c501c6 0x1441148231052a 0x12c3da87010dc6 0x442cc8a090032) (w 0x12611480488097 0x17c4440806f00a1 0x12e008804b1412 0x1461db81bb0a85)) (q (w 0x2672024c5990091 0x61c14b8b670e1e 0x10ac32286c7021a 0x1243b681e70cf2) (w 0x1440f58073024e 0x15651b80190b32 0xa5c1cc86f11921 0x15406f80d90c86))) (q (q (w 0x16640288a370032 0x46123804b0022 0x9a00cc1f50a01 0x64c28680bb1396) (w 0x17146c181530f7e 0x4c01582c70546 0x1407a84890402 0x2544a38020804f)) (q (w 0xcc46d980b31396 0x24040128075004e 0x1df431a870d0dde 0x80404585dd0dba) (w 0x1400880790912 0x155402b83828043 0x14342d68035087e 0x1efc0d882270106)))) (q (q (q (w 0x3c448c80251b62 0x322414b86350296 0x3f4377870d1202 0x1cc47481270efa) (w 0x1e404582010042 0x4c01584890bba 0x302a010c0050022 0xb1c6c181e7034e)) (q (w 0x26341dc85c90b82 0x31042138bc50092 0x4c0108ba90b32 0x8600280110056) (w 0x2f9463e85af07b1 0x19d401484d507ce 0x2c4404986890d46 0x143e7833b000e))) (q (q (w 0xaa42bf85790b02 0x27b40b382c70596 0xba013c1c50676 0x82014c3e107d2) (w 0x251a010c011004e 0x72c4e58017192a 0x8040c9850d0176 0x111c10b8500802f)) (q (w 0xbe1c680278886 0x73400b84091949 0x9c01783d90f7e 0x94092811f0a3a) (w 0x18d415e877d0dde 0x1e4045870d157e 0x35c00384890bba 0xac01080d901be))))) (q (q (q (q (w 0x1400884270026 0x2cbc090819c802f 0x166462083b9125a 0x1c00980170766) (w 0x8406f80050022 0x7fc1978970802f 0x17c43d2833b1622 0x2cc0208636804f)) (q (w 0x1c1c19886a50dd2 0x9c3d18a1f0052 0x181406c80df000e 0x8400b80050f4a) (w 0x2d341bb40058022 0x111c00f86b8800f 0x33543c7880309c6 0x36006877c8023))) (q (q (w 0x5e570848d05c9 0x7e26884cf0875 0x864828aa70029 0x1c32013c005047d) (w 0xa600287b50572 0x122c04580bb0331 0xbe01481070912 0x167c3fb804d02a9)) (q (w 0x14744df89f505d6 0x41c1af8b851642 0xbc01ac29700da 0xbe01487cd0f32) (w 0xbc024c0090019 0xa600280290912 0xd7c5c280fd033d 0x13c34d87050b32)))) (q (q (q (w 0x11b458182b9095a 0xdda017c00508be 0x46c0d6821301da 0x12e00282b101a6) (w 0x14622384b71005 0x1402ac2b90df1 0xca2025c02f0096 0x1415d82d303e2)) (q (w 0x32405080b680af 0x2cc02b807509f2 0xb4c1c081970c96 0x24400d86e30576) (w 0xa400281a1000a 0x954003401b8096 0x1be2003c45f0746 0x12e0028bb307de))) (q (q (w 0x6a032c0050011 0x2ecc079406d808a 0xa404885dd05c2 0x124002801b00da) (w 0x76200dc00500da 0x1f42014c0050006 0x1b600d8049814a 0x1400d82b90e15)) (q (w 0x2ca44cf40798076 0x34c0c882130256 0x2ea426e877b0562 0x1ee00287c51472) (w 0x840a6807500cd 0xb4c02b864b0232 0x1bb438582bb000a 0x143405d8159081a)))))) (q (q (q (q (q (w 0x1f4403c87b300f6 0x15e00281a10036 0x1945d983ef0e15 0x1400d80570fa2) (w 0x24bc13b85248037 0x4ea02bc0050996 0x1b2033c0050006 0x2cf200dc01b00ae)) (q (w 0x1f5c29840578b32 0x6c30280bb01b6 0x13f2036c0050342 0x3b40af407983ea) (w 0xed40d1407b856a 0xfd417585690556 0xd7c59e8b53118a 0x1fe08385f11752))) (q (q (w 0xaec38240838036 0xa8c2bb821f01b6 0x117427185cd1956 0x167c11286b902ea) (w 0x351419883350336 0x2cf443f8c3113ea 0x91c1af820d121e 0x68423685110be2)) (q (w 0x2c52042c0050036 0x181428680db00da 0x1415d81a10036 0x20e041808480db) (w 0x1c1203dc00500f5 0x1cc62987ad0572 0x1942042c005052e 0xaec15c82210662)))) (q (q (q (w 0x1a6c027408b800a 0x117c256800714ae 0x5fc03d808b0e02 0x11b414b80851922) (w 0x1404182e11766 0x1c47e8034800f 0x1e04182e107ba 0x1dc2027c80d1949)) (q (w 0x156003800500aa 0xf74061806d0ee9 0x15437c801b0eee 0x54402d4055800e) (w 0x940bf8433086a 0xa5c5d986351922 0xaec00d80550c0a 0x1be400386db000a))) (q (q (w 0x1e0028009000e 0xa400340098076 0x1eb43b881830077 0x12cc003800f0012) (w 0x1415c4009800e 0x1c259803a80ab 0x16e00283288077 0x1b9c15d880b00f1)) (q (w 0x81448784dd0e0a 0x1400d8007001e 0xec00480070966 0x6c09887748037) (w 0x24003800f0076 0x7ec436400780ca 0x312004c00512e2 0x88200dc0051116))))) (q (q (q (q (w 0xee0028007045a 0x1b61af81b90215 0x68400180af0075 0x414047403b800a) (w 0x20e002815a80f7 0x87a042c0050349 0x14110408b800a 0x24e00282ba8123)) (q (w 0xb4a04ec00504ed 0x14084409f800a 0x29e00283468143 0xd42055c0050691) (w 0x141a040ad800a 0xfe002803e8163 0x10d2059c005085d 0x141f740b7800a))) (q (q (w 0x2f600282068173 0x232061c005067d 0x14193408d800a 0x31e0028158818b) (w 0x682001c0050005 0x1406740c9800a 0x33e00282328197 0x18ba002c00501dd)) (q (w 0x22068c5f70972 0x17c4da8569003e 0x261af83dd000e 0x133c3e183310035) (w 0x26d42b4843a8037 0xdc2eb80c6803f 0x32400380b30116 0x17645a6405f813e)))) (q (q (q (w 0x20e0488083017a 0x7bc0d982430161 0x330423840b183da 0x111c1c586c30b6e) (w 0xec40de86550c82 0xb9408585c30bee 0x2f0c1af82c50fda 0xc60740b38b32)) (q (w 0x91c059807681a7 0x1c1ee85111932 0x18ec6688be88167 0x200c27186af0d72) (w 0x170c2fb853d0846 0x27d457081030b82 0x3662cc8be70c5a 0x277206dc4890165))) (q (q (w 0x243c2cf83310156 0x7844da820d045e 0x32424483dd06be 0x1c06d87a10f82) (w 0x37604a81e481b7 0xf4400a80511191 0x153c1d683bd0362 0x12242cb859f0a9a)) (q (w 0x2e145e18994802b 0xd7c66e8015058a 0x15dc24483dd048e 0x104c1d3801d0712) (w 0x31c00380c90a5e 0x5606d850d0176 0x79405a813f0109 0x25408b85d902c6)))))))) (q (q (q (q (q (q (q (w 0x27a406781f5169a 0x5b4101405189d6 0x6dc0bf8a530156 0x246464888990162) (w 0x91c198807700e6 0x12241ee8007194e 0x25600a829706be 0x403880230775)) (q (w 0x12fc2e682ad00d6 0x1a4c0ba8ca50112 0x2ee419a819b16ee 0x15a42d084dd194e) (w 0x26d431a87d910f2 0x12241ee85110bba 0x15c14b835f0c0a 0x604a85f1002a))) (q (q (w 0x277407089db0181 0x21fc1178c2f0cea 0x6ac4da890f0b3e 0x329a011c5f106be) (w 0x12241ee8023066a 0x406a816f06be 0x2542f88057000e 0x16c421f4001802a)) (q (w 0x7c2cb8cab0b5e 0x17c403e89b50fb2 0x80403d8134802b 0x8e0f987b2803f) (w 0x2b24004805f0401 0xc9413c850d0176 0x1c06480010166 0x24054805c8013)))) (q (q (q (w 0x802004c001000e 0x17609a80579a9a 0x2600080070012 0x17e2ee8c990045) (w 0x6bc01b81450189 0x2ea438286e70142 0x80402f80c9000e 0x19c014863309f2)) (q (w 0x3c05780030076 0x2600080070012 0x80c058816d14a5 0x226419880ab002a) (w 0x5fc0db850d194e 0x1b40f781ed064a 0x1ebc3d9835f052e 0x1c00083dd0f3a))) (q (q (w 0x15a014c00900e6 0x4003802903ae 0x8c64c808e8053 0x1b402940238bba) (w 0x24014800f0402 0x26a01dc0070002 0xcd419e8593088e 0x14ac4fa891914ba)) (q (w 0x6ac1af8297121e 0xec10287a10f82 0x24014800f0046 0x600083dd000e) (w 0x88c299828b0d29 0x15dc11b80590a0e 0xa0418e846b10fe 0xf742f88c3100de))))) (q (q (q (q (w 0x16641cc80c90eee 0x2600380010ede 0xddc08b80dd0131 0x27a404f81f50186) (w 0x8e27580a700ea 0x1b6c004877d0df2 0x9c04040098002 0xef41e883a10886)) (q (w 0x83c2cb854d075a 0xe9c36d8031005a 0x15dc2098389006e 0x143405d852f018e) (w 0x1c06480090eea 0x17dc00d40098002 0x5fc12286550bbe 0x2d9c0f7899d088e))) (q (q (w 0x144414b83991132 0x50c2cc877707ba 0x1cc04385370bba 0x400480070ede) (w 0x9e16a877c8037 0xa5c4ce808d1921 0xe408b8377003a 0xe64618806f06ae)) (q (w 0x9c27585990a6e 0x6c3bd84b10222 0x6e00084eb0012 0x2ecc37c809f00a1) (w 0x1dd400780090db6 0x70a00ec0010036 0xd6c5d980cf0662 0x8bc21e87770df2)))) (q (q (q (w 0xd5c50a85f100d2 0x143400e877d002a 0x13ac1ee848900e6 0x1dd400780090db6) (w 0x4003876f0036 0x18340308a5c8013 0x30c41b0835b101a 0x17c451c842709be)) (q (w 0x1dd400f877707ba 0x1dc40df877b001e 0x1c000876f0012 0x1a3c560400180ca) (w 0x138c35386b30542 0xf44078b3d0852 0x1e1c7835f01a2 0x261ca857b10c1))) (q (q (w 0x18c45f3821d1405 0x62200ac59f1786 0x167c00a862d0b82 0x1ef40bb87be802b) (w 0x2c6c021401b8002 0x76256845f09d6 0x7b431d81b91529 0x7e17083dd14c6)) (q (w 0x1c2a013c0970ef5 0xa619880850126 0x4e2016c5d90159 0x53c002808b04a6) (w 0x25a002c0010126 0x176400240318002 0x404b8b00800b 0x2740734037814a)))))) (q (q (q (q (q (w 0x1dcc03687b68073 0x1b4382403b8002 0x1c0c01186e4807b 0xe92021c0010f7e) (w 0xddc0658ced17ba 0x1f1c03a80e9017a 0x1dc06c84eb014e 0x18d4377870d00aa)) (q (w 0x782028c00106be 0x91c017807701b2 0x44051402f86be 0x11dc004847114fa) (w 0x91c19880f7000e 0x2fec1754007871e 0xf441ec80470246 0x261c789f50136))) (q (q (w 0x16cc2da88b11679 0x1c1ba828f0012 0x14dc00e8077071e 0xd7c4fa8051005e) (w 0x26021824707ba 0x1df437c80230db5 0x6dc00f40098012 0x26ec03989191122)) (q (w 0x1c3402a87a9002a 0xf743e687bf13ea 0x41af8009052e 0x1c0c24e80828023) (w 0xec65380cd0662 0x1da00ac001052e 0x329c4fa8045000e 0xd7c0368011002a)))) (q (q (q (w 0x1e0048bb307ba 0x1dbc1f98041026d 0x1be402580d7017a 0x2ecc65383310122) (w 0x1732008c0010ee6 0x2e0422d85f7017e 0x5628481e3108a 0x291400e81290edd)) (q (w 0xd841ad80150eea 0x2464148817f0022 0x298c03988991922 0x1c10487730efa) (w 0x41ee8009052e 0x100c065803e800f 0x3a403180750712 0x1b94381800b1582))) (q (q (w 0x3442bc85af0926 0x1a4c35c84e31956 0x16842cf820d0336 0x32643ec89b50ad2) (w 0x4003860506be 0x15423e876e8013 0x1be42d08335067a 0x21d42358c7f184a)) (q (w 0x17c41ee82090ee6 0x64372400b8002 0x32942718579096e 0x329c0cd8b770d72) (w 0x21e426e85690b42 0x2414b87d9136a 0x181431a800b06be 0x1e0328001000e))))) (q (q (q (q (w 0x3c052825701a5 0x1a004c0010962 0x1e4372400b82d6 0x352008c001019a) (w 0x1c00485dd1862 0x13ac03c401586be 0x3c00a88cb0dce 0x1c00484b10066)) (q (w 0x1dd43c4876e802b 0x2c0088579002a 0x24258800f0066 0x1ed2003c065000e) (w 0x3642004c0070062 0xcd419e86550e26 0x31fc25c85a10b3e 0x1e0c3ec89b510da))) (q (q (w 0x242bc835f0f5e 0x1dc400080070f56 0x5a003c065000e 0x16640038b8506be) (w 0x2e032800c8013 0x2600384890012 0x36003859f1819 0x62c5fd8b81031d)) (q (w 0x1342d085c90556 0x14745c28b5305d6 0xac0098107137e 0x6c00689f30012) (w 0xd7c2ee80070912 0x1c0158013006a 0x2600384890016 0x2e004807f000d)))) (q (q (q (w 0x329c19a8b77009d 0x21e42d084dd09be 0x2c14b89b50fb2 0x181431a800706be) (w 0x82005c5dd0012 0x1be404986db004a 0x21d40df8c7f0662 0x1c24483dd0016)) (q (w 0x177400486050c6a 0xea004c0650002 0x400487bd001e 0x24bc61880a48017) (w 0xd7c3db800b0006 0x243de8773001e 0xc013400b8002 0x400480070912))) (q (q (w 0x344978026801b 0x400480070912 0x466208006801b 0x112c57481790751) (w 0x1374012850103ea 0x24049890f0dda 0x1dec31a870b0002 0x3402480030027)) (q (w 0x4c02440038012 0x259a009c009001a 0x121c05b838902fe 0x56259809300b6) (w 0x3c00a80110e09 0x3402480030026 0xe2001c00b0012 0x2ecc25985490c66))))))) (q (q (q (w 0x2e4385400d8002 0xc004800d125e 0x16c1988004801b 0x24024803d1442) (w 0x1dd2002c4b3001e 0x15e40078005133a 0x2400680490016 0x1c2a002c003052e)) (q (w 0x28841988029005a 0x3402480051766 0x4004800b0006 0x122402e877a8007) (w 0x160018009000e 0x2e0038489006d 0x1c0078ba90f6d 0x168456b400d8002))) (q (q (w 0x5bc19a8a5d03aa 0x137c27080090022 0x4045108007121e 0x3c00680110f42) (w 0x31043ba40098be2 0xf7400380090ee6 0xc002800b001e 0x650002)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h16 h28 h32 h36 h44 h52 h56 h58 h59 h63 h64 h79 h100 h110 h112 h120 h122 h123 h127 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2694903 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1026,(R u37 Z1906 37),(R u121 Z3150 121)⟩,⟨Z285,(R u85 Z1169 85),(R (R Z2166 u110 110) u122 122),Z3602⟩,⟨(R u12 Z516 12),(R Z1390 u123 123),(R u112 (R (R Z2485 u80 80) u110 110) 112),(R Z3951 u14 14)⟩,⟨Z894,(R u101 (R u65 Z1692 65) 101),(R u56 Z2768 56),Z4082⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1048 21),(R u37 Z1961 37),(R (R Z3209 u110 110) u122 122)⟩,⟨(R u79 Z343 79),(R (R Z1234 u96 96) u120 120),Z2214,Z3701⟩,⟨(R u12 Z567 12),(R u85 Z1478 85),(R (R Z2566 u58 58) u178 178),Z3995⟩,⟨Z924,Z1757,(R u63 (R u56 Z2815 56) 63),Z4117⟩⟩,⟨⟨Z88,(R u21 Z1080 21),Z2009,Z3323⟩,⟨(R u1 Z420 1),Z1296,(R u37 Z2290 37),Z3774⟩,⟨Z703,(R Z1525 u14 14),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4020⟩,⟨Z957,Z1810,(R u57 Z2923 57),Z4148⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1130 21),(R u121 Z2096 121),Z3493⟩,⟨(R u12 Z474 12),Z1341,(R u63 Z2399 63),(R Z3907 u8 8)⟩,⟨(R (R u79 Z771 79) u80 80),(R u63 (R u32 Z1562 32) 63),(R (R Z2698 u100 100) u120 120),Z4043⟩,⟨Z989,(R u37 Z1876 37),Z3096,Z989⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1030,(R u37 Z1911 37),Z3178⟩,⟨Z290,Z1182,Z2170,Z3639⟩,⟨Z528,Z1422,(R u57 Z2490 57),(R Z3956 u14 14)⟩,⟨Z899,Z1712,Z2796,Z4088⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1061 85),(R u37 Z1972 37),(R u63 Z3231 63)⟩,⟨Z383,(R u57 Z1245 57),(R Z2221 u123 123),Z3747⟩,⟨Z618,(R u85 Z1488 85),Z2583,Z4001⟩,⟨Z928,(R Z1761 u100 100),(R (R Z2853 u120 120) u127 127),Z4122⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1103 85),(R u112 Z2046 112),Z3328⟩,⟨(R u65 Z440 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3823⟩,⟨(R (R Z719 u80 80) u110 110),Z1543,Z2627,Z4026⟩,⟨Z962,(R u36 Z1819 36),(R u57 Z2927 57),Z4156⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u21 Z1141 21),(R u121 Z2109 121),Z3500⟩,⟨Z491,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u112 Z2413 112),(R Z3912 u8 8)⟩,⟨(R (R u79 Z775 79) u80 80),(R u79 Z1596 79),(R u37 (R u21 Z2716 21) 37),Z4048⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1885 37),(R (R Z3100 u122 122) u123 123),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1036,(R u101 Z1935 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z322 u5 5) u8 8) u15 15),(R u32 Z1193 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3649⟩,⟨(R u79 Z551 79),(R (R Z1441 u76 76) u96 96),Z2541,Z3982⟩,⟨Z903,(R u36 Z1727 36),(R Z2801 u120 120),Z4093⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1066 85),(R u101 Z1986 101),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z401 u80 80),(R u121 Z1265 121),(R u112 Z2255 112),Z3753⟩,⟨(R u79 Z647 79),Z1500,(R Z2591 u122 122),Z4006⟩,⟨Z936,(R u36 Z1771 36),(R u56 Z2863 56),Z4128⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1107 85),(R u57 Z2067 57),Z3420⟩,⟨(R u65 Z449 65),Z1326,Z2346,(R (R Z3896 u8 8) u14 14)⟩,⟨(R u79 Z761 79),(R Z1547 u96 96),(R Z2644 u123 123),Z4031⟩,⟨Z971,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u121 Z2940 121),Z4165⟩⟩,⟨⟨(R u36 Z157 36),(R Z1154 u151 151),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3517⟩,⟨Z503,Z1372,(R u79 Z2426 79),(R Z3941 u14 14)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u32 (R u16 Z1614 16) 32),(R u101 (R u85 Z2742 85) 101),Z4055⟩,⟨Z1016,(R u101 Z1891 101),(R u63 (R u57 Z3106 57) 63),Z1016⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1040,(R Z1957 u110 110),Z3199⟩,⟨Z333,Z1214,Z2201,Z3665⟩,⟨(R u79 Z557 79),(R u21 Z1449 21),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3986⟩,⟨Z920,Z1732,(R u63 (R u56 Z2811 56) 63),Z4099⟩⟩,⟨⟨(R u65 Z69 65),(R u85 (R Z1075 u69 69) 85),(R u101 Z1996 101),Z3318⟩,⟨(R Z405 u80 80),(R u121 Z1277 121),(R u37 Z2278 37),Z3757⟩,⟨(R u79 Z657 79),(R u32 Z1511 32),Z2610,Z4013⟩,⟨Z945,Z1785,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4142⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1111 85),(R u57 Z2080 57),Z3446⟩,⟨(R u12 Z462 12),(R Z1337 u122 122),(R Z2354 u14 14),(R Z3901 u8 8)⟩,⟨(R u79 Z765 79),(R u32 Z1554 32),Z2677,Z4037⟩,⟨Z981,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u121 Z2944 121),Z981⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u85 Z1159 85),Z2147,Z3524⟩,⟨(R Z507 u76 76),Z1379,(R u112 Z2478 112),(R Z3945 u14 14)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1666 1) 37),(R u56 Z2764 56),Z4060⟩,⟨Z1021,(R u101 Z1896 101),(R u63 (R u57 Z3118 57) 63),Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1027,(R u37 Z1907 37),(R Z3155 u127 127)⟩,⟨Z287,(R u85 Z1170 85),(R Z2167 u122 122),Z3613⟩,⟨(R u12 Z520 12),(R Z1391 u123 123),(R u112 (R Z2486 u80 80) 112),(R Z3953 u14 14)⟩,⟨Z896,(R u101 (R u65 Z1698 65) 101),(R u56 Z2769 56),Z4083⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1057 21),(R u37 Z1969 37),(R (R Z3210 u110 110) u122 122)⟩,⟨(R u79 Z344 79),Z1235,(R Z2217 u123 123),Z3703⟩,⟨(R u16 (R u12 Z570 12) 16),(R u85 Z1481 85),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3996⟩,⟨Z925,Z1758,(R u63 Z2823 63),Z4118⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1081 21),Z2011,Z3325⟩,⟨(R Z429 u137 137),Z1305,(R Z2299 u173 173),Z3810⟩,⟨Z705,Z1532,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4021⟩,⟨Z958,Z1811,(R u57 Z2924 57),Z4149⟩⟩,⟨⟨Z139,(R u21 Z1131 21),(R u121 Z2100 121),Z3495⟩,⟨(R u12 Z475 12),Z1352,(R (R Z2404 u15 15) u48 48),(R Z3908 u8 8)⟩,⟨(R (R u79 Z772 79) u80 80),(R u63 Z1566 63),(R (R Z2699 u100 100) u120 120),Z4044⟩,⟨Z990,(R u37 Z1878 37),Z3097,Z990⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1032,(R u37 Z1913 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z293,(R u32 Z1187 32),Z2181,Z3641⟩,⟨Z532,Z1424,Z2511,(R Z3958 u14 14)⟩,⟨Z900,(R u36 Z1723 36),Z2797,Z4089⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1062 85),(R u37 Z1974 37),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z386,(R u57 Z1248 57),(R Z2222 u123 123),Z3749⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u85 Z1490 85),Z2586,Z4002⟩,⟨Z929,(R Z1762 u100 100),(R (R Z2854 u120 120) u127 127),Z4125⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1104 85),(R u112 Z2052 112),Z3385⟩,⟨(R u65 Z441 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3854⟩,⟨(R (R Z720 u80 80) u110 110),Z1544,Z2630,Z4027⟩,⟨Z967,(R u36 Z1822 36),(R u57 Z2928 57),Z4157⟩⟩,⟨⟨(R u36 Z151 36),(R u21 Z1142 21),Z2112,Z3501⟩,⟨Z492,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u112 (R u79 Z2415 79) 112),(R Z3913 u8 8)⟩,⟨(R u79 Z776 79),(R (R Z1601 u96 96) u127 127),(R u37 (R u21 Z2719 21) 37),Z4051⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 (R Z1888 u5 5) 37),(R (R Z3101 u122 122) u123 123),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1037,(R u101 Z1937 101),Z3186⟩,⟨(R (R (R Z324 u5 5) u8 8) u15 15),(R u56 Z1195 56),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3651⟩,⟨Z554,(R (R Z1443 u76 76) u96 96),Z2547,Z3983⟩,⟨Z904,(R u36 Z1728 36),(R Z2802 u120 120),Z4094⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1068 85),(R u101 Z1987 101),(R u112 Z3302 112)⟩,⟨Z402,(R u121 Z1268 121),(R u112 Z2261 112),Z3754⟩,⟨(R u79 Z648 79),(R u32 Z1501 32),(R Z2592 u122 122),Z4007⟩,⟨Z941,(R u36 Z1773 36),(R u56 Z2869 56),Z4130⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1108 85),(R u57 Z2070 57),Z3427⟩,⟨(R u65 Z450 65),Z1328,(R Z2350 u48 48),(R Z3898 u8 8)⟩,⟨(R u79 Z762 79),(R Z1548 u96 96),(R Z2645 u123 123),Z4032⟩,⟨Z972,(R (R (R u36 Z1841 36) u52 52) u164 164),(R u121 Z2941 121),Z972⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u85 Z1156 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3519⟩,⟨Z504,Z1373,(R u112 Z2466 112),(R Z3942 u14 14)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u32 (R u16 Z1620 16) 32),(R u101 (R u85 Z2745 85) 101),Z4057⟩,⟨Z1017,(R u101 Z1892 101),(R u57 Z3111 57),Z1017⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1041,Z1958,(R (R Z3205 u110 110) u122 122)⟩,⟨(R u79 Z334 79),Z1220,Z2205,Z3666⟩,⟨Z558,(R u21 Z1452 21),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3990⟩,⟨Z921,Z1737,(R u56 Z2812 56),Z4100⟩⟩,⟨⟨(R u65 Z70 65),Z1076,(R u101 Z1997 101),Z3319⟩,⟨Z406,Z1282,(R u37 Z2281 37),Z3765⟩,⟨(R u79 Z660 79),(R u32 Z1513 32),Z2613,Z4014⟩,⟨Z946,Z1791,(R (R u56 (R Z2882 u52 52) 56) u184 184),Z4143⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1112 85),(R u57 Z2083 57),Z3447⟩,⟨(R u12 Z463 12),(R Z1338 u122 122),(R (R Z2355 u14 14) u48 48),(R Z3902 u8 8)⟩,⟨(R u79 Z766 79),(R u63 (R u32 Z1557 32) 63),Z2682,Z4039⟩,⟨Z982,(R u37 Z1873 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z982⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u85 Z1166 85),Z2152,Z3525⟩,⟨(R Z509 u76 76),Z1381,(R u112 (R Z2482 u110 110) 112),(R Z3947 u14 14)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1672 1) 37),(R u56 Z2765 56),Z4062⟩,⟨Z1022,(R u101 Z1898 101),(R u57 Z3124 57),Z1022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1028,(R u37 Z1908 37),Z3158⟩,⟨Z288,(R u85 Z1171 85),(R (R Z2168 u110 110) u122 122),Z3632⟩,⟨(R u12 Z521 12),(R Z1392 u123 123),(R u112 (R (R Z2487 u80 80) u110 110) 112),(R Z3954 u14 14)⟩,⟨Z897,(R u101 (R u65 Z1703 65) 101),Z2770,Z4084⟩⟩,⟨⟨(R u1 Z43 1),(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),(R u63 Z3225 63)⟩,⟨(R u79 Z346 79),(R u57 Z1239 57),(R Z2219 u123 123),Z3742⟩,⟨(R u16 (R u12 Z576 12) 16),(R u85 Z1482 85),Z2579,Z3997⟩,⟨Z926,(R Z1759 u100 100),(R u63 Z2824 63),Z4119⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1083 21),(R u56 (R u36 Z2017 36) 56),Z3326⟩,⟨(R u65 Z434 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2313 101),Z3816⟩,⟨Z714,Z1533,Z2623,Z4023⟩,⟨Z959,(R Z1813 u100 100),(R u57 Z2925 57),Z4151⟩⟩,⟨⟨Z141,(R u21 Z1133 21),(R u121 Z2102 121),Z3496⟩,⟨Z479,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u112 Z2409 112),(R Z3910 u8 8)⟩,⟨(R (R u79 Z773 79) u80 80),(R u63 Z1571 63),Z2700,Z4045⟩,⟨Z992,(R u37 Z1879 37),Z3098,Z992⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1033,(R u101 Z1932 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z296 u69 69),(R u56 Z1189 56),Z2188,Z3644⟩,⟨(R Z538 u15 15),Z1429,(R u121 Z2516 121),(R Z3959 u14 14)⟩,⟨Z901,(R u36 Z1724 36),Z2798,Z4090⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1064 85),(R Z1983 u167 167),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z392,(R u57 Z1251 57),(R u112 Z2250 112),Z3750⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u85 Z1493 85),(R Z2588 u122 122),Z4003⟩,⟨Z930,Z1765,(R (R Z2856 u120 120) u127 127),Z4126⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1105 85),(R (R Z2060 u100 100) u120 120),Z3390⟩,⟨(R u65 Z446 65),Z1316,(R Z2325 u110 110),Z3866⟩,⟨(R (R Z721 u80 80) u110 110),Z1545,(R Z2641 u123 123),Z4028⟩,⟨Z969,(R u36 Z1825 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4158⟩⟩,⟨⟨(R u12 Z155 12),(R u21 Z1143 21),Z2117,Z3505⟩,⟨Z495,Z1368,(R u112 (R u79 Z2417 79) 112),(R Z3915 u8 8)⟩,⟨Z830,(R u32 Z1608 32),(R u37 (R u21 Z2720 21) 37),Z4052⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1889 101),(R (R Z3102 u122 122) u123 123),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1038,(R u101 Z1938 101),Z3188⟩,⟨(R u79 Z331 79),(R u56 (R u32 Z1197 32) 56),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3661⟩,⟨(R u79 Z555 79),(R (R Z1445 u76 76) u96 96),Z2551,Z3984⟩,⟨Z906,Z1729,(R Z2803 u120 120),Z4097⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1069 85),(R u101 Z1988 101),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨(R Z403 u80 80),(R u121 Z1271 121),(R (R Z2273 u76 76) u100 100),Z3755⟩,⟨Z650,(R u32 Z1504 32),(R Z2593 u122 122),Z4008⟩,⟨Z943,(R u36 Z1774 36),(R u56 Z2875 56),Z4131⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1109 85),(R u57 Z2074 57),Z3428⟩,⟨Z455,Z1331,(R (R Z2351 u14 14) u48 48),(R Z3899 u8 8)⟩,⟨(R u79 Z763 79),(R Z1550 u96 96),(R Z2646 u123 123),Z4034⟩,⟨Z979,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u121 Z2942 121),Z979⟩⟩,⟨⟨Z173,(R u85 Z1157 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3521⟩,⟨Z505,Z1375,(R u112 Z2467 112),(R Z3943 u14 14)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u101 (R u85 Z2746 85) 101),Z4058⟩,⟨Z1019,(R u101 Z1894 101),(R u57 Z3112 57),Z1019⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1044 21),(R u37 Z1959 37),(R Z3206 u122 122)⟩,⟨(R u79 Z335 79),(R (R Z1230 u96 96) u120 120),Z2207,Z3668⟩,⟨(R Z562 u76 76),(R Z1470 u157 157),(R (R Z2564 u52 52) u178 178),Z3991⟩,⟨Z922,Z1755,(R u56 Z2813 56),Z4114⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1077 21),(R u101 Z1998 101),Z3321⟩,⟨(R u1 Z408 1),Z1288,(R u37 Z2284 37),Z3769⟩,⟨(R Z669 u69 69),(R u32 Z1515 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4017⟩,⟨Z954,Z1808,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4145⟩⟩,⟨⟨(R u65 Z128 65),Z1128,Z2086,Z3488⟩,⟨Z469,(R Z1339 u122 122),Z2382,(R Z3904 u8 8)⟩,⟨(R u79 Z768 79),(R u32 Z1558 32),Z2688,Z4040⟩,⟨Z983,(R u37 Z1874 37),Z3052,Z983⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u85 Z1167 85),Z2158,Z3559⟩,⟨Z512,Z1384,(R u112 (R (R Z2483 u80 80) u110 110) 112),(R Z3948 u14 14)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1677 1) 37),(R u56 Z2766 56),Z4063⟩,⟨Z1023,(R u101 (R Z1904 u69 69) 101),(R u121 Z3137 121),Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1029,(R u37 Z1910 37),Z3167⟩,⟨Z289,Z1180,(R (R Z2169 u110 110) u122 122),Z3635⟩,⟨(R u12 Z522 12),(R Z1393 u123 123),Z2488,(R Z3955 u14 14)⟩,⟨Z898,(R u101 (R u65 Z1704 65) 101),Z2778,Z4087⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1060 85),(R u37 Z1971 37),(R u63 Z3227 63)⟩,⟨(R Z349 u69 69),(R u57 Z1242 57),(R Z2220 u123 123),Z3746⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u85 Z1487 85),Z2580,Z3998⟩,⟨Z927,(R Z1760 u100 100),Z2851,Z4121⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1085 21),(R u56 (R u36 Z2023 36) 56),Z3327⟩,⟨(R u65 Z437 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2316 101),Z3817⟩,⟨(R Z718 u80 80),Z1536,Z2626,Z4024⟩,⟨Z960,(R Z1814 u100 100),(R u57 Z2926 57),Z4152⟩⟩,⟨⟨(R u12 Z149 12),(R u21 Z1140 21),(R u121 Z2106 121),Z3498⟩,⟨(R Z484 u14 14),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u112 (R u79 Z2412 79) 112),(R Z3911 u8 8)⟩,⟨(R (R u79 Z774 79) u80 80),(R u79 Z1591 79),(R u37 (R u21 Z2710 21) 37),Z4047⟩,⟨Z995,(R u37 Z1882 37),(R (R Z3099 u122 122) u123 123),Z995⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1035,(R u101 Z1934 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z298 u69 69),(R u56 (R u32 Z1191 32) 56),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3647⟩,⟨(R u79 Z550 79),Z1435,Z2537,Z3981⟩,⟨Z902,(R u36 Z1726 36),Z2799,Z4092⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1065 85),(R u101 Z1985 101),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z400 u80 80),Z1256,Z2252,Z3752⟩,⟨(R u79 Z645 79),Z1496,(R Z2589 u122 122),Z4004⟩,⟨Z932,(R u36 Z1770 36),(R u56 Z2862 56),Z4127⟩⟩,⟨⟨(R Z113 u131 131),(R u85 Z1106 85),Z2064,Z3417⟩,⟨(R u65 Z447 65),Z1325,Z2335,Z3868⟩,⟨(R (R Z723 u80 80) u110 110),Z1546,(R Z2642 u123 123),Z4029⟩,⟨Z970,(R u36 Z1831 36),(R u121 Z2939 121),Z4159⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u21 Z1144 21),Z2135,Z3506⟩,⟨Z502,Z1369,(R u79 Z2421 79),(R Z3916 u8 8)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u32 (R u16 Z1609 16) 32),(R u101 (R u85 Z2736 85) 101),Z4054⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1890 101),Z3105,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1039,(R u101 Z1941 101),Z3193⟩,⟨Z332,(R u56 (R u32 Z1200 32) 56),Z2198,Z3663⟩,⟨(R u79 Z556 79),(R (R Z1446 u76 76) u96 96),Z2560,Z3985⟩,⟨Z908,Z1730,Z2806,Z4098⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1073 85),(R u101 Z1995 101),Z3317⟩,⟨(R Z404 u80 80),(R u121 Z1274 121),Z2276,Z3756⟩,⟨Z651,Z1507,Z2594,Z4012⟩,⟨Z944,(R u36 Z1775 36),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4141⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1110 85),(R u57 Z2076 57),Z3445⟩,⟨Z459,(R Z1336 u122 122),(R (R Z2353 u14 14) u48 48),(R Z3900 u8 8)⟩,⟨(R u79 Z764 79),Z1553,Z2675,Z4036⟩,⟨Z980,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u121 Z2943 121),Z980⟩⟩,⟨⟨Z179,(R u85 Z1158 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3522⟩,⟨(R Z506 u76 76),Z1378,(R u112 Z2469 112),(R Z3944 u14 14)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1659,Z2753,Z4059⟩,⟨Z1020,(R u101 Z1895 101),(R u63 (R u57 Z3117 57) 63),Z1020⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1046 21),(R u37 Z1960 37),(R (R Z3207 u110 110) u122 122)⟩,⟨Z336,(R (R Z1233 u96 96) u120 120),Z2211,Z3670⟩,⟨(R u16 (R u12 Z566 12) 16),(R u85 Z1475 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3992⟩,⟨Z923,Z1756,(R u63 (R u56 Z2814 56) 63),Z4116⟩⟩,⟨⟨Z87,(R u21 Z1078 21),(R u101 Z2000 101),Z3322⟩,⟨(R u1 Z414 1),Z1293,(R u37 Z2287 37),Z3773⟩,⟨Z702,Z1518,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4018⟩,⟨Z956,Z1809,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4146⟩⟩,⟨⟨(R u65 Z129 65),Z1129,(R u121 Z2093 121),Z3491⟩,⟨(R u12 Z473 12),(R Z1340 u122 122),(R u63 Z2394 63),(R Z3905 u8 8)⟩,⟨(R u79 Z770 79),(R u63 (R u32 Z1560 32) 63),(R (R Z2696 u100 100) u120 120),Z4042⟩,⟨Z985,(R u37 Z1875 37),Z3095,Z985⟩⟩,⟨⟨Z284,(R u85 Z1168 85),(R (R Z2164 u110 110) u122 122),Z3560⟩,⟨(R u12 Z515 12),(R Z1389 u123 123),(R u112 (R (R Z2484 u80 80) u110 110) 112),(R Z3950 u14 14)⟩,⟨Z883,(R u37 (R u1 Z1678 1) 37),(R u56 Z2767 56),Z4081⟩,⟨Z1024,Z1905,(R u121 Z3138 121),Z1024⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
