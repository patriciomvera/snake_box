import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2739385 : Store4 := (node (node (node (node (node (lf 57349) (lf 1433773) (lf 1513271052884099148) (lf 16980598971)) (node (lf 11611021453) (lf 1080961229026328744) (lf 1826911) (lf 3195163)) (node (lf 1543675913) (lf 12819325083) (lf 131407277777063) (lf 3252619)) (node (lf 99517413499013) (lf 56630687883271) (lf 140203773452463) (lf 117659958689846))) (node (node (lf 2483101701) (lf 11879686309) (lf 1761491) (lf 141304224653501)) (node (lf 13892706439) (lf 33538661834789) (lf 17114587355) (lf 3260715)) (node (lf 12684796045) (lf 16980091067) (lf 1958123) (lf 16912613500)) (node (lf 88859811120685952419553314) (lf 5369266184) (lf 141303419363565) (lf 15034138710))) (node (node (lf 2617319431) (lf 3154436111) (lf 1761367) (lf 141304358756543)) (node (lf 14161191059) (lf 1499191) (lf 6913040483) (lf 3260747)) (node (lf 122056126677134) (lf 140200551866551) (lf 139104396091621) (lf 15435874339)) (node (lf 8486285992611741450374) (lf 6241755205) (lf 1007699) (lf 138553766936676))) (node (node (lf 2751537159) (lf 1450033) (lf 15101272279) (lf 3162371)) (node (lf 5838659603) (lf 855784546461073558) (lf 130307497435301) (lf 3277151)) (node (lf 55528357437477) (lf 6778626117) (lf 62129856897103) (lf 126455112319016)) (node (lf 101716705222821) (lf 5302181903) (lf 1126034062429536434) (lf 101716705222821)))) (node (node (node (lf 1106053) (lf 1532079) (lf 132506252353741) (lf 9372081034554964132026)) (node (lf 13758472325) (lf 3691421747) (lf 1576329145188302926) (lf 3178789)) (node (lf 1269787) (lf 9224227824150620029082) (lf 1071984270166999206) (lf 1179683)) (node (lf 6641602578041397330052) (lf 127008023044231) (lf 8855513644349823500462) (lf 15772074038))) (node (node (lf 4630814725) (lf 12684992677) (lf 14430134419) (lf 1153060609606910140)) (node (lf 792713258540826760) (lf 32988906012692) (lf 17114587343) (lf 3195187)) (node (lf 12617728140) (lf 16980091053) (lf 68727060930661) (lf 12080021539)) (node (lf 100617059377319) (lf 1695949) (lf 132507057856721) (lf 131955757547606))) (node (node (lf 4765048839) (lf 4058562945784431820814) (lf 51682885648406) (lf 1153061709118554302)) (node (lf 3556941843) (lf 30239925518358) (lf 1876069) (lf 3211601)) (node (lf 1335331) (lf 17114325175) (lf 139104396091565) (lf 16107044899)) (node (lf 22542605918217) (lf 15906513101) (lf 679987) (lf 138553901154406))) (node (node (lf 73733) (lf 3288703017) (lf 6241869907) (lf 3252619)) (node (lf 47832446984211) (lf 12416614568) (lf 9003056068993060733092) (lf 3195235)) (node (lf 29140078338053) (lf 15369609413) (lf 69826438291535) (lf 139649252048936)) (node (lf 128105521160357) (lf 14027448519) (lf 2007269) (lf 128105521160357)))) (node (node (node (lf 1204359) (lf 1053944579064430754) (lf 1080987069898670284) (lf 68726792364093)) (node (lf 148439304617999) (lf 3691405331) (lf 123710025162959) (lf 3211559)) (node (lf 1269907) (lf 68723570860085) (lf 132506789404901) (lf 12214992950)) (node (lf 30239724216359) (lf 1035945575395639430) (lf 62129856946257) (lf 14362894422))) (node (node (lf 11074117765) (lf 15906349229) (lf 14161584277) (lf 69827243663455)) (node (lf 936845489248256136) (lf 134702859493557) (lf 141302345441489) (lf 3350935)) (node (lf 14966546583) (lf 8523341883) (lf 68727060930605) (lf 1597475)) (node (lf 127005875314855) (lf 1794255) (lf 132506789224625) (lf 15436873830))) (node (node (lf 13355786375) (lf 16040468655) (lf 119311441649815) (lf 141304359002353)) (node (lf 1220755) (lf 105015777091751) (lf 59380406698052) (lf 3277139)) (node (lf 811043) (lf 516145) (lf 130307497500845) (lf 17046683683)) (node (lf 26391030841352) (lf 15906480269) (lf 2007251) (lf 17047576702))) (node (node (lf 92918464454789) (lf 11216124826914795126824) (lf 6376087579) (lf 3326211)) (node (lf 14429642899) (lf 4094124059) (lf 56631493189671) (lf 3244397)) (node (lf 88253503491431971867082756) (lf 1026932878448541828) (lf 13503584176538181550126) (lf 15033860148)) (node (lf 6789194545579406164104) (lf 16040714439) (lf 8523849851) (lf 6789194545579406164104)))) (node (node (node (lf 1597587) (lf 7315267629) (lf 1728595) (lf 68726725247036)) (node (lf 11745239183) (lf 12148170899) (lf 15101321423) (lf 3326247)) (node (lf 14698373275) (lf 68723570810925) (lf 128108541542568) (lf 15302000740)) (node (lf 56627600613383) (lf 5436383241) (lf 62129789829168) (lf 1925315))) (node (node (lf 13221798021) (lf 3288719399) (lf 134154915823764) (lf 69827176415294)) (node (lf 3422724115) (lf 9002857885867424759956) (lf 140752589668560) (lf 3342661)) (node (lf 12819030159) (lf 69823216705591) (lf 59930162339885) (lf 1835043)) (node (lf 127005338427527) (lf 1679437) (lf 9445818464107209818288) (lf 17047486590))) (node (node (lf 13355901063) (lf 12819226767) (lf 999917878962176150) (lf 141304291885296)) (node (lf 1482901) (lf 855785096552530086) (lf 486444291670442020) (lf 3293533)) (node (lf 1859747) (lf 1630403) (lf 9298240007368015970476) (lf 13087604776)) (node (lf 101716705222823) (lf 6376005711) (lf 2056371) (lf 101716705222823))) (node (node (lf 92368641532036) (lf 97318390276241) (lf 16846119067) (lf 3178773)) (node (lf 14429905047) (lf 12819341499) (lf 56631426072614) (lf 3244399)) (node (lf 125905692598437) (lf 6912925767) (lf 140203907735759) (lf 131953475846196)) (node (lf 8560118009301034123400) (lf 8781650092566125265038) (lf 8523833403) (lf 8560118009301034123400))))) (node (node (node (node (lf 155653) (lf 1417379) (lf 132506252353743) (lf 17114816731)) (node (lf 13758505101) (lf 1080961229026295952) (lf 69825364451415) (lf 3244315)) (node (lf 188425) (lf 16845889723) (lf 128108608413863) (lf 3187075)) (node (lf 125906229502117) (lf 127008023109831) (lf 131407143362735) (lf 15033876534))) (node (node (lf 4630585349) (lf 12685025453) (lf 1794259) (lf 1153060609606975724)) (node (lf 13892968591) (lf 29140480991253) (lf 140202699579599) (lf 3309867)) (node (lf 103364428988556) (lf 12685058221) (lf 1925347) (lf 17046831230)) (node (lf 88859811084653856798556166) (lf 745549) (lf 132507192107217) (lf 125358687682646))) (node (node (lf 4764803079) (lf 7449468967) (lf 52232641470487) (lf 140204578824415)) (node (lf 14161207443) (lf 34638307581975) (lf 1594330349893869602) (lf 3293515)) (node (lf 122058542629014) (lf 17114325179) (lf 132507057823949) (lf 15436374118)) (node (lf 8486322024707295297670) (lf 7315497029) (lf 1007667) (lf 139653278580836))) (node (node (lf 73735) (lf 3288719401) (lf 15034163414) (lf 3187075)) (node (lf 3691175943) (lf 101717107974313) (lf 9003074085041039229124) (lf 3293535)) (node (lf 29139809902597) (lf 5167947781) (lf 62129856897071) (lf 15771959336)) (node (lf 97318121808009) (lf 7449862223) (lf 16980549861) (lf 97318121808009)))) (node (node (node (lf 1204357) (lf 1925295) (lf 123709085556881) (lf 2072701)) (node (lf 13758734477) (lf 3959857203) (lf 123710025195735) (lf 3227941)) (node (lf 155035032051730) (lf 1548349) (lf 1044962122311188646) (lf 1335440)) (node (lf 8412490009117514285188) (lf 1035945575865442498) (lf 9372026984762365821102) (lf 131953610063926))) (node (node (lf 10000343173) (lf 11611185293) (lf 14698569875) (lf 1139548161054703804)) (node (lf 936828446616682632) (lf 29140413874196) (lf 9371954918371161194702) (lf 3227955)) (node (lf 12617678988) (lf 1135011022429913260) (lf 62129722662989) (lf 12080930868)) (node (lf 96218610196615) (lf 1679555) (lf 132507057660081) (lf 138552827412566))) (node (node (lf 2582715319200744800263) (lf 11879702695) (lf 47834259308566) (lf 1153061709118423230)) (node (lf 3556941829) (lf 34088551759894) (lf 59930162520133) (lf 3244369)) (node (lf 303139) (lf 17114325167) (lf 132507057627309) (lf 16107462768)) (node (lf 26940786663433) (lf 14027432077) (lf 67076786634802) (lf 139653412798566))) (node (node (lf 2751537157) (lf 62125695672361) (lf 8255152219) (lf 3260675)) (node (lf 47832446984199) (lf 1531963) (lf 9003074083391570215076) (lf 3309923)) (node (lf 55528894341157) (lf 13758931077) (lf 69826438291503) (lf 100067638165556)) (node (lf 101716705222793) (lf 16040730831) (lf 16443547829) (lf 101716705222793)))) (node (node (node (lf 1335431) (lf 1417261) (lf 1080978823360118928) (lf 68727664902236)) (node (lf 9731956871) (lf 92484965266054652776169490) (lf 140202833862871) (lf 3227943)) (node (lf 1532059) (lf 4094074925) (lf 128108608659625) (lf 1597584)) (node (lf 56628003282983) (lf 5436399685) (lf 62129856946225) (lf 1835203))) (node (node (lf 13221601413) (lf 15906218125) (lf 14564237461) (lf 69826438225983)) (node (lf 936845489248239752) (lf 101716973625493) (lf 1153045214564909264) (lf 3178821)) (node (lf 12819062927) (lf 4228309039) (lf 62129722466349) (lf 1597603)) (node (lf 127004935774343) (lf 1925327) (lf 9445818464107210014928) (lf 1925344))) (node (node (lf 11208351879) (lf 12819226791) (lf 122609976631495) (lf 141304359002337)) (node (lf 12147925139) (lf 105015777091735) (lf 59380406698020) (lf 3178845)) (node (lf 1351843) (lf 499761) (lf 139104127393965) (lf 17046986878)) (node (lf 26391030824968) (lf 1062963875027648652) (lf 2007219) (lf 138554572243056))) (node (node (lf 79174032212100) (lf 97318524493969) (lf 4501428942933745877018) (lf 3350935)) (node (lf 118209782145171) (lf 4228341811) (lf 61029808136231) (lf 3309933)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 140203907735783) (lf 125356405981236)) (node (lf 8560118009301034123428) (lf 13893165199) (lf 8389615707) (lf 8560118009301034123428)))) (node (node (node (lf 873787397950718084) (lf 4094009381) (lf 6107619411) (lf 141304224768237)) (node (lf 13892722831) (lf 12550856883) (lf 17114603743) (lf 3162411)) (node (lf 10403094669) (lf 11658900734477227950124) (lf 131957033582760) (lf 15436218470)) (node (lf 56628540203047) (lf 5369282628) (lf 508967238280806448) (lf 16107724912))) (node (node (lf 7231862348606289805445) (lf 4228259887) (lf 1098997070428668052) (lf 69826371108926)) (node (lf 3025491222364862709779) (lf 9002839869819446395028) (lf 1153045214564909264) (lf 3162443)) (node (lf 14966513807) (lf 69823216672815) (lf 13429734148748914294828) (lf 1835171)) (node (lf 127005875298439) (lf 5436448837) (lf 9445818464106941382832) (lf 126459138850916))) (node (node (lf 13356032135) (lf 16040583343) (lf 972895731106496662) (lf 141304291885280)) (node (lf 12147925125) (lf 855785096552530070) (lf 59380406452260) (lf 3342685)) (node (lf 1351717) (lf 1728707) (lf 9298226494919463764140) (lf 117659019165736)) (node (lf 128104984289447) (lf 7449747535) (lf 1859795) (lf 128104984289447))) (node (node (lf 9731940485) (lf 132503030833321) (lf 1126021967331868826) (lf 3277077)) (node (lf 118209782145159) (lf 12685107379) (lf 60480052314150) (lf 3285391)) (node (lf 99517145063557) (lf 5839052807) (lf 140203907735727) (lf 138550545711156)) (node (lf 385069) (lf 1712209) (lf 13946306041455445753914) (lf 385069))))) (node (node (node (node (lf 155655) (lf 1925293) (lf 123709085573265) (lf 17114816699)) (node (lf 112711552868493) (lf 1080961228892078224) (lf 69825364418639) (lf 3277083)) (node (lf 172041) (lf 12550824091) (lf 131407143297191) (lf 3219847)) (node (lf 125905692565637) (lf 118211393151111) (lf 140203773255855) (lf 125356540198966))) (node (node (lf 2483200005) (lf 11879686285) (lf 1728659) (lf 9445872513900345131196)) (node (lf 927837190414786694) (lf 33538661720085) (lf 14967038159) (lf 3326251)) (node (lf 10335977612) (lf 139100905971885) (lf 2056427) (lf 11274616867)) (node (lf 88859811120682653817520134) (lf 745551) (lf 132507192107185) (lf 126458199326806))) (node (node (lf 2617434119) (lf 4228243471) (lf 52232641372183) (lf 140204578824383)) (node (lf 7748434236364146507923) (lf 34088551858214) (lf 15504023779) (lf 3342667)) (node (lf 122058542629006) (lf 12819292335) (lf 132507057823917) (lf 1925155)) (node (lf 1384489) (lf 7315628109) (lf 811091) (lf 15772467302))) (node (node (lf 2751537159) (lf 62125695688745) (lf 1794139) (lf 3195139)) (node (lf 5838659591) (lf 12416630964) (lf 9003074085041039229092) (lf 3318163)) (node (lf 55528894308389) (lf 6778560517) (lf 69826572574799) (lf 131952670539816)) (node (lf 128104984289445) (lf 7449731087) (lf 2072821) (lf 128104984289445)))) (node (node (node (lf 1335429) (lf 1532067) (lf 132505178579089) (lf 68727732019293)) (node (lf 918828891648401540) (lf 3557187603) (lf 140202833862875) (lf 3309861)) (node (lf 155037179535378) (lf 4094124085) (lf 1071984270166769830) (lf 11275468840)) (node (lf 8412526040113556504708) (lf 963883583311200390) (lf 9372022478413690945710) (lf 138550679928886))) (node (node (lf 11074084997) (lf 15906218149) (lf 14564352197) (lf 1153060609204256956)) (node (lf 7674638247921714299016) (lf 32988905898004) (lf 123710025179345) (lf 3178813)) (node (lf 10403111055) (lf 1564735) (lf 62129722662957) (lf 12214255651)) (node (lf 127005338443943) (lf 1794253) (lf 141303419314385) (lf 139652339056726))) (node (node (lf 10134560903) (lf 12819243183) (lf 51682885550102) (lf 1153061708313116862)) (node (lf 1243022085866012676) (lf 105015777091763) (lf 55531981545509) (lf 3293521)) (node (lf 319523) (lf 1144019321196298414) (lf 139104127590605) (lf 16912449571)) (node (lf 26391030841380) (lf 15906480325) (lf 2056437) (lf 16108052592))) (node (node (lf 335881) (lf 7583703085) (lf 6376087635) (lf 3293443)) (node (lf 10256777044238822162438) (lf 4228358203) (lf 9003074085041038983332) (lf 3342691)) (node (lf 55528357404677) (lf 125907840311429) (lf 13503521126143398363182) (lf 13087703092)) (node (lf 128105521225897) (lf 14027448463) (lf 2007221) (lf 128105521225897)))) (node (node (node (lf 1597575) (lf 3288703013) (lf 1080987069898670224) (lf 68727664902204)) (node (lf 96216999387271) (lf 12282405043) (lf 15101321431) (lf 3260711)) (node (lf 1794203) (lf 8389107765) (lf 132506789404841) (lf 14362476630)) (node (lf 30239321546759) (lf 4765294601) (lf 62129856716849) (lf 15302418532))) (node (node (lf 11074183301) (lf 8707709976289488437388) (lf 134154915823812) (lf 69827176546398)) (node (lf 1204243) (lf 6936804533563976614036) (lf 123709958062288) (lf 3227973)) (node (lf 14966546575) (lf 8523341879) (lf 68726792429645) (lf 14362001443)) (node (lf 100617059360903) (lf 1794243) (lf 9445818464107210014896) (lf 16107962480))) (node (node (lf 13355835527) (lf 11745419407) (lf 122609976533143) (lf 141304358904033)) (node (lf 12147925125) (lf 101717107859607) (lf 486444291670442020) (lf 3244381)) (node (lf 1368227) (lf 4161241136) (lf 9298240007368016167084) (lf 98967321215016)) (node (lf 97318121824421) (lf 1695823) (lf 2056419) (lf 139654083887216))) (node (node (lf 92368171745412) (lf 132503030849705) (lf 16846151899) (lf 3244303)) (node (lf 12282159239) (lf 8254906427) (lf 60480052543558) (lf 3342701)) (node (lf 99517413531813) (lf 5839118407) (lf 132507192058063) (lf 126455917625396)) (node (lf 8560081976655523119240) (lf 16040845519) (lf 8389615675) (lf 8560081976655523119240)))) (node (node (node (lf 1089541) (lf 7315234853) (lf 5839151123) (lf 141304224768189)) (node (lf 113811198713999) (lf 12282388627) (lf 140202699612375) (lf 3195179)) (node (lf 12684845205) (lf 12685107381) (lf 131957033566376) (lf 1925264)) (node (lf 56628540137479) (lf 4698177544) (lf 62129789599792) (lf 16913031292))) (node (node (lf 1105927) (lf 7449485359) (lf 134154513055892) (lf 141304358985967)) (node (lf 10134659219) (lf 9002857884217955877012) (lf 140752589619408) (lf 3195211)) (node (lf 14966841487) (lf 11732696719070832541742) (lf 13429788193594314162220) (lf 15301640227)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 9445818463007429755056) (lf 15772450916))) (node (node (lf 7305658333200028598407) (lf 16040452239) (lf 999917878962077846) (lf 141304291786976)) (node (lf 1237015) (lf 828762948696850582) (lf 125909316706469) (lf 3211615)) (node (lf 29140078370853) (lf 1859779) (lf 1957999) (lf 15033761832)) (node (lf 101716168335497) (lf 6375989319) (lf 1859763) (lf 101716168335497))) (node (node (lf 95117487743109) (lf 132503030833297) (lf 191321265094732) (lf 3326229)) (node (lf 963870385950048390) (lf 12685107355) (lf 128108608643271) (lf 3309935)) (node (lf 125906229469349) (lf 6912794631) (lf 132507191861423) (lf 139650057355316)) (node (lf 483373) (lf 7583965263) (lf 17114833147) (lf 483373))))) (node (node (node (node (lf 1161947396767268868) (lf 1433763) (lf 132505178595473) (lf 16846119099)) (node (lf 11610988677) (lf 1466419) (lf 1576312102422495310) (lf 3293467)) (node (lf 1476558856) (lf 16845856923) (lf 1071984270166999238) (lf 3277179)) (node (lf 125906229436549) (lf 127007486173319) (lf 9372026984762366017742) (lf 126456051843126))) (node (node (lf 4630683653) (lf 15906250925) (lf 14698602707) (lf 1153060609606975676)) (node (lf 114908697043081) (lf 32988906012708) (lf 17114587351) (lf 3211569)) (node (lf 12617728148) (lf 16980091061) (lf 1941613) (lf 11275624488)) (node (lf 88859811120685952352403462) (lf 181425459019852) (lf 132507191877809) (lf 15772336214))) (node (node (lf 4764917767) (lf 7449600047) (lf 51682885648454) (lf 1153061709118554334)) (node (lf 1220629) (lf 34088551858198) (lf 8634112179769926238370) (lf 3178833)) (node (lf 122058542596238) (lf 140200551833775) (lf 139104396091597) (lf 1925283)) (node (lf 26940786663461) (lf 14027432133) (lf 811059) (lf 131956831289446))) (node (node (lf 2751537157) (lf 7583703087) (lf 6376104027) (lf 3227907)) (node (lf 5838921751) (lf 12416630952) (lf 8707908163813707907236) (lf 3342687)) (node (lf 55528088969221) (lf 1459221259950268420) (lf 69826572574767) (lf 138549740404776)) (node (lf 101716168319113) (lf 4058707078566841466894) (lf 16980549813) (lf 101716168319113)))) (node (node (node (lf 1597573) (lf 1925307) (lf 132506252353681) (lf 68727732019261)) (node (lf 148439304364038) (lf 3959873587) (lf 15101321435) (lf 3326245)) (node (lf 155037179789339) (lf 8389107771) (lf 1071983720075411622) (lf 12080775220)) (node (lf 1368103) (lf 1035941177349128326) (lf 1974385) (lf 139650191573046))) (node (node (lf 13221568645) (lf 12684992653) (lf 14564352149) (lf 2089087)) (node (lf 936845489248256140) (lf 103916265447589) (lf 141302345490649) (lf 3277119)) (node (lf 12819062935) (lf 4228341815) (lf 68727060930637) (lf 12215148598)) (node (lf 100616656707719) (lf 1695939) (lf 141303419314353) (lf 15302656100))) (node (node (lf 11208302727) (lf 11879702671) (lf 122610110881991) (lf 1148555359906676926)) (node (lf 12147925139) (lf 101717107957927) (lf 59930162274341) (lf 3227987)) (node (lf 417827) (lf 516157) (lf 139104127590573) (lf 16912769148)) (node (lf 22542538801160) (lf 13758931085) (lf 2007267) (lf 16913358972))) (node (node (lf 92918464454791) (lf 7583703081) (lf 8255168603) (lf 3318163)) (node (lf 12282159251) (lf 4094124083) (lf 1892455) (lf 3178861)) (node (lf 55528894275589) (lf 15369543813) (lf 13503584177088541343790) (lf 117659824472116)) (node (lf 128105521160329) (lf 14966972615) (lf 2056315) (lf 128105521160329)))) (node (node (node (lf 1335443) (lf 4094042157) (lf 1080987069898653840) (lf 68727664771132)) (node (lf 113809185431687) (lf 12550840499) (lf 140202833862863) (lf 3309863)) (node (lf 14698111123) (lf 8389107757) (lf 132506789388457) (lf 1835152)) (node (lf 56628540153895) (lf 5436399625) (lf 62129789829200) (lf 15436636262))) (node (node (lf 13221666949) (lf 1433647) (lf 118761350267028) (lf 69827176546366)) (node (lf 1543675923) (lf 9002857885867424759972) (lf 140752589668568) (lf 3293509)) (node (lf 14966841499) (lf 8523341871) (lf 68726792429613) (lf 14362632278)) (node (lf 127005875364007) (lf 1053962173398220994) (lf 8892402629997261095088) (lf 16913268860))) (node (node (lf 11208417415) (lf 16040452263) (lf 999917878962176198) (lf 141304224686305)) (node (lf 1220741) (lf 105015642742935) (lf 55531914428452) (lf 3277149)) (node (lf 1466531) (lf 1614019) (lf 8855504637150434525356) (lf 100066832859176)) (node (lf 128104447402149) (lf 5436465223) (lf 2056403) (lf 139654889193596))) (node (node (lf 92368641532038) (lf 132503030849681) (lf 14967070875) (lf 3326223)) (node (lf 14429642887) (lf 4501284810151336230938) (lf 60480052543526) (lf 3211631)) (node (lf 95119098552453) (lf 6912860231) (lf 132507192058031) (lf 15772057652)) (node (lf 8560118005452542083208) (lf 16040714383) (lf 8523833435) (lf 8560118005452542083208)))) (node (node (node (lf 1409359877) (lf 7315365933) (lf 1522266157846519826) (lf 139105067180221)) (node (lf 11745222791) (lf 1482805) (lf 14967070935) (lf 3244331)) (node (lf 12684845197) (lf 139100906021045) (lf 1941739) (lf 16107307120)) (node (lf 88858040197222780681601030) (lf 5369282568) (lf 62129655382064) (lf 17047249022))) (node (node (lf 1543577607) (lf 4228243495) (lf 134154915709076) (lf 141304358887647)) (node (lf 10403094675) (lf 9002857885867424645268) (lf 1859683) (lf 3244363)) (node (lf 104463940632718) (lf 12819325111) (lf 13429788191944442740780) (lf 15302156388)) (node (lf 8486322024707362447522) (lf 7315529805) (lf 1007715) (lf 131956697071716))) (node (node (lf 1122313) (lf 8781505959783715618958) (lf 999917328870719638) (lf 141304157569248)) (node (lf 3691175955) (lf 855785096552431766) (lf 130307766132933) (lf 3244383)) (node (lf 24741763391493) (lf 1613893) (lf 69826572574823) (lf 125355600674856)) (node (lf 128105521160359) (lf 7449731143) (lf 1728691) (lf 128105521160359))) (node (node (lf 112709673787525) (lf 132503030800529) (lf 191323345494092) (lf 3293463)) (node (lf 188437) (lf 16845873339) (lf 131407277777095) (lf 3342703)) (node (lf 125905424130181) (lf 56630687948871) (lf 140203773452495) (lf 13087719478)) (node (lf 1342104577880981538) (lf 7583965261) (lf 16980599003) (lf 1342104577880981538))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xafa3ecc379088d 0xb6a15ac2b50ba6 0x5ec15a42bf852a 0x17c431c47db81aa) (w 0x1f7e2e086388fbb 0x12640a3805907f1 0x2323f0c24d04a2 0x1734314408d879e)) (q (w 0xde422646298c5a 0x139c2e784ec8c5b 0xcec0c882c489cf 0x1a2434f817303fe) (w 0x198433386630cd2 0x177428444ed800e 0x1f962af86368fc7 0xaf40be81750aad))) (q (q (w 0x1f9e2ef8431079a 0xb1a3f4c5d70c8d 0x1fb631c87eb8b86 0x1fbe24c848f076d) (w 0x10da3f8c5c90891 0x10e221bc43f0ba2 0x1794311843f8bae 0x1fd614482c68fe7)) (q (w 0x1fde2f285fd0c45 0x48a3fcc5f10c2d 0x1a523fdc111019e 0x130427a46958df6) (w 0x1ffe38286bc8ffb 0x842400c5fd0c4d 0xd2416f48038696 0x201e1a482da900b)))) (q (q (q (w 0xaaa404c5f10c69 0x170431a480b8512 0x18da407c447101b 0x17f431248118be2) (w 0x5f43de82109027 0x18e240ac15302ea 0x6cc02e4817866a 0x206e32988009033)) (q (w 0x1b74340c7050d01 0x207e0ba8210903b 0x90612282410589 0x18a2122c5270c55) (w 0x19bc33f48218a82 0x1a8c37286c28cdf 0xb7233fc1ff074e 0xf944074823835e))) (q (q (w 0x19cc35243e187c2 0x108421c43e583fe 0x20962e384d68d4b 0x209e19385e70c4d) (w 0x10e2414c6010421 0x884108482b8bca 0x20be2a38628905b 0xa74418c1110189)) (q (w 0x6c4286483381a2 0x20de19382b8906b 0x20da41cc1a905bd 0x20de2f280d9052a) (w 0x10f241dc3410421 0x20fe15e883d8bbe 0x18a2420c4c109ad 0x177c16e48438a4e))))) (q (q (q (q (w 0x211e2ff847a908b 0x7fa424c28705b9 0x179440d46a38d46 0x21362af863a9097) (w 0x188a427c3f10b19 0x45c23d48518ba6 0x157c27a41178856 0x1f7c224442b8982)) (q (w 0x55c16e872e90a7 0xcd4162485582aa 0xfbc23b84aa90af 0x1bda23bc147027e) (w 0x15b4255c3a70ffe 0x216e1af839a90b3 0x217642b85c3102d 0x199a42fc5fd0c8d))) (q (q (w 0x2186003869f0e02 0x218e18f83250421 0xaea432c5d90c9d 0xa24153481f903e) (w 0x21a62df84d290cf 0x1392435c11508f5 0xa24162486d8a9a 0xc84194821090df)) (q (w 0x504180834c90e3 0x19cc3384301828e 0x19ce14c80c48ce3 0xae419f82290421) (w 0x21ce14a82bf0576 0x73243ac29b0bc1 0xa6c108487782ca 0x21ee2f8861290f3)))) (q (q (q (w 0x1e2a43ec33510dd 0xeda43fc7850a52 0x16ec2da83e90a96 0x39c165488186b2) (w 0x16ec11385b29107 0x221e3028210910b 0x742444c5310c29 0x164c30a488b84de)) (q (w 0x19a43338006911b 0x19a61fd85ba8ccf 0xe72447c1130285 0xc5430b489180da) (w 0x22561f286fe9127 0xb6a44bc3c30c25 0x21e60aa81b710f2 0x178244cc295056d))) (q (q (w 0x84443c829b0606 0x84244dc1b702aa 0xcb431b489d835a 0x218643081fe913f) (w 0xc54450c5c30551 0x1a7c0ff48939126 0x228e2e382c48d3f 0xe9a452c5bf09a1)) (q (w 0xc7410846bf8d7e 0xbfc40f48a78646 0x185a40fc5250bb2 0x128443548a98b82) (w 0x9bc43b48ab8c06 0x22b6016807490ef 0x1c32457c2290571 0x153c27248b180da)))))) (q (q (q (q (q (w 0x22d62e186389167 0x19863318661000d 0x221a331c0dd0899 0x4541db48878a4a) (w 0x22e62fe8648916f 0x225245dc32d0595 0x18e4123856d0662 0xa2416448958c6a)) (q (w 0x22fe1b784e8917b 0x193a460c5290c25 0x5940e748c38692 0x231e0888126918b) (w 0xb6a464c081015d 0x9f405748cb850e 0x233e1b78436919b 0xaa4468c0c70879))) (q (q (w 0x235603688c491a7 0x235e212829d0bc1 0x20ca418c0d11061 0xd0c3274833884a) (w 0x236e08a812691b3 0x178246ec42108b1 0x1852182c307060a 0x1b72183c5310632)) (q (w 0xcaa3ffc3a70ffe 0x181446c48df85fa 0x238612a80a491b3 0x22da471c0dd0895) (w 0x1fbc0a3814307e6 0xd7c21b48b786b2 0x239e1f484b491cb 0xaac474c5c709a5)))) (q (q (q (w 0x23b603681d091d7 0x23be22585c509e9 0x18d2478c0990161 0x20409548f38abe) (w 0x23de2c0821091eb 0x115a47cc49108ad 0x192a47dc4270916 0xd7c27548fd8936)) (q (w 0x240626084f691ff 0x240e02c805b05b9 0x4aa482c3f10b15 0x15ac33f49078456) (w 0x171427c49098ad2 0x243626285089217 0x13d2487c55f09ed 0x1ddc3f749118b7e))) (q (q (w 0x14a430a47ef8eda 0x24561b9850e9227 0xb7248bc3fb0979 0x97a48cc45b0a06) (w 0x6dc16c491b8132 0x247e20c844a923b 0x1304490c37909f1 0x24962ae84f49247)) (q (w 0x18d2493c90b0895 0x44c18449298aba 0x237623088dc8613 0xad2495c35f09ad) (w 0x49a496c02b005a 0x242c223492f8226 0x1504312490b86f2 0x24ce31287ce9263))))) (q (q (q (q (w 0x20b249ac3790895 0x144285482d849a 0x24e62408146926f 0x202249dc373073d) (w 0x177415d493d8abe 0x19c4003493f8b9e 0x1314288850a8ce3 0x250e1bc84fa9283)) (q (w 0x20ea4a2c099028d 0x61c15d483b868e 0x157432449478bd6 0x252e12b82d89293) (w 0xa5415f825305b9 0x253e1b98446929b 0x1162457c8af0575 0xcb416f49518926))) (q (q (w 0x16624aac18f12a7 0x157432749578abe 0x256e137871e92b3 0xd1416f8255028d) (w 0x257e20780b292bb 0x21ca4b0c4c109f1 0x8ac0564873929a 0x2596128888692c7)) (q (w 0x221a4b3c4c50a0d 0x25a6326864b0af6 0x17bc163832d0c95 0x200c4b4496b8b86) (w 0x13aa401c57311b2 0x192a4b6c6230baa 0x25be44382110686 0x25c6018822b0315)))) (q (q (q (w 0x2382046c0330119 0x54c4b848e180a6 0x6fe0aa81be92e3 0x1632304c5250c11) (w 0x14842c3458d8a42 0x162629085888b0f 0xe3a1c5c3590715 0xd74263438f86b2)) (q (w 0xe361ac838c898f 0x6f21b8c35706e1 0x5540e141bd82aa 0x7060aa81c08387) (w 0x162a1c8c3590721 0x147c2ab458b8a42 0x156628f85588aaf 0x156a2aac51f0aa9))) (q (q (w 0x54c0c5455b8a3e 0x6260a981888317 0x213a0c6c1530319 0x54c416484f8a42) (w 0x24162908904905b 0x67a0d2c14d0349 0x5340d3419f829a 0x6860a681a0834f)) (q (w 0xa4a0d1c14d0345 0x52c0b84293829e 0x5ce0a5817282e3 0x22ca436c5e310d9) (w 0x17a445f48b38bc6 0x25b62f1896c917f 0x207a440c2051101 0x147c3f3481f8b9a))))))) (q (q (q (q (q (q (w 0xf8624283e08fcf 0x13b2127c24f0fc1 0x19b400344ed8296 0x199633280068cdb) (w 0x7fa003c66b000d 0x1a740ff466b8d36 0x7fe35081fe8d37 0xa4a34ec6ab0525)) (q (w 0x1aec1d342938d52 0x1aa635e83a68d43 0xe9a355c6c1074d 0x1b141d346bb8d86) (w 0x1af6367841e874f 0x130a20fc6d1083d 0x1ba426146c18dda 0x130e37584c28d87))) (q (q (w 0x19aa2fdc7070bf5 0x1c0c350466b8e06 0x199638286648d43 0xa4a34dc7050d35) (w 0x1c1435442938e0a 0x1b0e38286c28d53 0x1a4a345c7010d15 0x1c0435a46938e02)) (q (w 0x1a76380869c8d6b 0x1a35ec7010d79 0x1bec0ff40078df6 0x1aae37d86aa83ff) (w 0x1ada343c6e50d0d 0x1b9436646b78dca 0x1b3637286d88d8b 0x19b2367c6e50dc5)))) (q (q (q (w 0x1b9435d466d8dca 0x19de35886768d77 0x1a62347c6b10d1d 0x1ac433e46998d62) (w 0x1ac63cc801a8cfb 0x6a1d7c3af0035 0xd5c00d435b86b6 0x1b46398801a86af)) (q (w 0x6a1acc3590035 0xeac00d435d86ba 0xed61da801a8757 0x6a36cc7590035) (w 0x1e7400d46e38f2a 0x1ba63cf801a8dcb 0x6a375c79b0035 0x1dfc00d46ed8f22))) (q (q (w 0x1c063cb801a8df7 0x6a381c7930035 0x1c4c00d47058eda 0x6600c83b68037) (w 0xeda383c733076d 0x541db400f801e 0xede3a38706802b 0x131a358c7470d61)) (q (w 0x52436844c782b2 0xd760ac835c8da3 0x130a360c1510d81 0x54436144c382a2) (w 0x1b6639386d88d87 0x1b92371c73f0dc5 0x1d4c37446e58e9e 0x1bae3a586ea8dd3))))) (q (q (q (q (w 0x1bea376c7370dd9 0x1d0c38046fb8e5e 0x1c0e39d87028e03 0x6a382c72b0e09) (w 0x21e416f401b8e16 0x1c4e2e887e68e0f 0x13aa398c16511d5 0x59426d47338a4e)) (q (w 0x59441282a68eb3 0xa3414588608edb 0xab415481630eff 0x1e4e0d8850a8f23) (w 0x16ce2a184090b65 0x155c3cac2310c4d 0x10dc1e685d70f2f 0x1e663f985e50872))) (q (q (w 0x19fa3cdc2890551 0x134c26b82190786 0x1e7e1bc87748f3b 0x113420e837b0ccd) (w 0x5ec15d47e18892 0x1e5e3cb86228fcf 0x1e5a3f9c4030965 0x20b243cc435079a)) (q (w 0x7e40fb82d90682 0x6c42b985150fc6 0x20b60d885088683 0x145c26288eb8ae6) (w 0x2596111896492e7 0x10f24bac165054d 0x170c4ba497786be 0x157431b49799226)))) (q (q (q (w 0x25ee2ea85ef0a1e 0xb1a4bec2330165 0x16fc309497f850e 0x89c414498189a6) (w 0x2182414c6290c4e 0x192a4c1c1930332 0x1ab418d49858bfa 0x37c333431b8cd6)) (q (w 0x261e2c5850e8d5b 0x11ca4c4c52b074d 0x65c48044738bee 0x916122859e9317) (w 0x7324c6c2970611 0x21aa4c7c14d0296 0x26462ff849f084e 0xa6421480f10189))) (q (q (w 0xaf24c9c0cf0222 0x1bcc29f497f92fe 0xa4416349958d76 0x172a4ccc0df132f) (w 0x43417b44cb8996 0x26762ae859c9337 0x193a4cfc5c9058d 0x180431349a1894e)) (q (w 0x26960cb84f89347 0x56c4d3c06d03a5 0x179c06c84389353 0x26b606d84389357) (w 0xb224d7c5c30589 0x5437449b1832a 0x165a4d9c7d1001e 0x20405449b58a4e)))))) (q (q (q (q (q (w 0x134c3e149b78126 0x544269873c9373 0x38c35649bb8296 0x26f606681068d5b) (w 0x13424dfc35f11a1 0x17c448949c18a52 0xf3c01983709387 0x364095843d138b)) (q (w 0x17d430b49c78bda 0x272e04a80b09393 0x25c415e85df138d 0x64c27b49cd8256) (w 0x8f431b49cf8ac6 0xa5417349d18476 0x14f24e9c2b5057a 0x14f61df86a10dde))) (q (q (w 0x8ec11c89af13a1 0x1b1e35086c6935f 0x33633086790199 0x217a33cc3451235) (w 0xd244c2491b8ca2 0x275e2e384f893ab 0x276611d82390595 0x276e0a6814f10ad)) (q (w 0x1b40a6814b039d 0x277e18789c893bb 0x14d41dd88a50c25 0x278e02384f893c3) (w 0x13d24f2c4c109a5 0x73a4f3c3dd07c6 0x1144f149e980da 0x27ae19682c493c7)))) (q (q (q (w 0x13424f6c5730b75 0xf1426d49ef8982 0x3e417049f18782 0x27d60c789e893e7) (w 0x189a4fbc32713a5 0xe824fcc2bd0bb2 0x17e431c49fb8782 0x179c4fc49fd8662)) (q (w 0x27fe26089e293f3 0x18aa500c4210879 0x149c3114a03864e 0x281e036839e940b) (w 0x282629b82170c29 0xd5a452c8a50c29 0x21a45044a0b8072 0x6dc1704a098a6e))) (q (q (w 0x6400a86e2941b 0x15cc32f4a0f801e 0x74a508c64b0c9e 0x742509c16700ce) (w 0x6ec1704a15831e 0x108406c843c942f 0x286e19686389433 0x15b2505c1531415)) (q (w 0x17e431b4a1d8df2 0x28862bc885e943f 0x288e04d8407015d 0x200244fc55d113d) (w 0x14ea512c5e70ca2 0x15b2513c6bb0de6 0x9a43514a298dfe 0x3644fb4a2b84c6))))) (q (q (q (q (w 0x15dc0db850893ef 0x3c00a86ec945b 0x2732517c7a70032 0x1abc19e4a3181b2) (w 0x28d62ea864e9467 0x18aa51bc42108bd 0xd941ce4a398c02 0x141c12b82109477)) (q (w 0x15242ea86010a16 0x2ba51ec6290c4e 0x34c21c4a3f80f6 0x290e2bb850c9483) (w 0xdc2522c35f0739 0x17542834a47801e 0x644d94a498c8e 0x3e440349b38fa2))) (q (q (w 0x29361f8864e9497 0x293e29286470fa1 0x29460ab8153056d 0xaea527c521149d) (w 0xdcc22f4a538bb2 0x25c40914a5581ba 0x9dc0574971857a 0x6400a86ea94af)) (q (w 0x34c1ac4a598f9a 0x1fb619a87ec94b7 0x1622263c523098d 0x261442f8a5d84b6) (w 0x2986214835a94bf 0x1fda531c0830255 0x2640574a658a8e 0xd2c3244a6784ee)))) (q (q (q (w 0xd1448e4a698af6 0x36445382b8923b 0x29b604980a894d7 0x5c2537c3eb0b15) (w 0x53c164468f8d1e 0x36415e4a71829a 0xd8429a84d094e7 0x29de1e6837094eb)) (q (w 0x29e6199819b0589 0x1ab453dc19d0591 0x29f6351869f0cda 0x29fe1ed83d709e9) (w 0x15ba540c3730735 0x127422b4a838dee 0x2a1e07886e2950b 0x1852475c51511d5))) (q (q (w 0x11541c64a89862a 0xb7a22ac05907de 0x9640524a8b81ba 0x1662052c1430282) (w 0x195c31142598a52 0x2a3e2408446951b 0x2292548c5410c45 0xfa41c64a938a52)) (q (w 0x2a5e29384e6952b 0x2a4a027c04f126d 0x149c2684937862a 0x15841bb84f49527) (w 0x2a6e1bc839a9533 0x10f254ec54f0c55 0x60c2724a9f8846 0x13142724aa18a8a)))))))) (q (q (q (q (q (q (q (w 0x252e12d894a9547 0x2a9607780f50db1 0x248a553c42108b5 0x702554c2d9031e) (w 0x159431a4aab80ae 0x3840728670955b 0x2abe35f83a70fc2 0xdd41f0c3e107cd)) (q (w 0xd7c21a43e78aca 0x2ace23086a49563 0x2a9a4a3c0d5128d 0x4c40924ab581f6) (w 0x2ade073844a8263 0x10e24bcc31512f1 0x282a55cc435006e 0x10f415a82b90532))) (q (q (w 0x223644686369577 0x51a55ec57b0c99 0x2b063268abf84ba 0x195c561c40f0971) (w 0x2b1e0518146958b 0x239a564c5730c8d 0x75428448e78922 0x2b3624b864c9597)) (q (w 0x15fc2874acf8af2 0x2b4e270843c95a3 0x1932563c499158d 0x12a43264ad58936) (w 0x17943154ad78af2 0x29a62fe8a6895b3 0x116256dc5f1102d 0x134256ec45700b2)))) (q (q (q (w 0x3dc22f4adf8c1e 0x2b8e2a084e495c3 0x2b962a0854706e1 0x29763238a5d0c95) (w 0x117a573c18f0595 0x178c5484ae9870a 0x93e12780b09523 0x2b72575c52715b1)) (q (w 0x157c4084aed8bae 0x2bc624d84b895df 0x13a2579c2330ab1 0x122c4234af5898a) (w 0x24c62f18930908f 0x11ea57bc33506a9 0x4a257cc48d0c06 0xc5c4444afb8106))) (q (q (w 0x2bf619a82c69113 0x8c42ac4aff8512 0x2c0e137859c9603 0x2ca582c315054d) (w 0x2082583c40d0106 0x19445344b09864e 0x2c2e2be85b494d3 0x7da586c38f08ad)) (q (w 0xd241704b0f8362 0x2c4e19683549623 0x188a58ac6571041 0x178c2fe85410ca2) (w 0x2c66121856e962f 0x1fda58dc5e50869 0x6c416e4b1d8ca6 0xcb41308354963f))))) (q (q (q (q (w 0xa542f582ba9643 0x2c9624986469647 0x622510c4971441 0xb8c15c4b278456) (w 0xb8c0be8b229653 0x21964328b109647 0x2632595c7f10591 0x221c453898d8686)) (q (w 0x2cb613e82770422 0x117422c838914c1 0xe24049881894c3 0x2cbe04181249033) (w 0x16d2598c2510b15 0x18a4438857704ea 0xf1423383a69667 0x2cde2b9850c966b))) (q (q (w 0x2ce619c833b0cfd 0x67a59dc0390311 0x2cf627a84f90486 0x28e259fc4c50f25) (w 0x19ca51cc21110e2 0x14fa5a0c42501a6 0x211a29fc165062a 0x194c47e4847884e)) (q (w 0x20ec45c4b438bae 0x2d1e3f882c6968b 0xbe41084b4981ce 0x2d2e31386230462) (w 0x2d363e6874b10e1 0x29663e6800f14b1 0x2a123bfc77f0551 0x9e40fa4a85884e)))) (q (q (q (w 0x13aa5a7c07102ee 0x144c59f4b518aa2 0x3ac4d88172967f 0x1a8c34f866d0d16) (w 0x2d5610e861896a7 0x2d5e12e83f70b11 0x2d5618c8b55054d 0x3ac16480490895)) (q (w 0x52c0a78b0496b3 0x3543684b5b8e52 0x5440a6892096bb 0x1d2448787409243) (w 0x277439285130a2e 0x1f9a5afc151029a 0xae23f3c5ed01b6 0x3cc069894d103e))) (q (q (w 0x207e17185ed052a 0x1b44411c0fb1045 0x1cd42f087e7103e 0x14543a084c71242) (w 0x14a4392874905c6 0x1cf44ee89bb0832 0x17c42f68b5f0b96 0xa540a88149029e)) (q (w 0x75c41d82d8898f 0x1d140a482bb115e 0xb720ebc2e3052a 0x34c36881af01ea) (w 0x1d4414a82e303ae 0x1c9239ec5ed098e 0x1cf639e881f93ba 0x1cf406d81d7103d)))))) (q (q (q (q (q (w 0x75e26387510bda 0xb72263c26f131d 0xb8c41b473d81f2 0x207c0eb874d106f) (w 0x6bc0678b5c83af 0x2536171829505ba 0x263e0bd802b03ed 0x263c4eec0f50da1)) (q (w 0x2f417181d705ae 0xb6402b8b5c83af 0xa544a680bd03ae 0x52445341d785c6) (w 0xd1416f494d8e8a 0x27725aec1a9131f 0x6a41a282df01de 0xae415d817b129a))) (q (q (w 0x75c17182950bda 0x2536240844883af 0x6dc48649dd8c9e 0x2d864908740921b) (w 0x207a406c80d0891 0x177c15d41d783ae 0x29c60738a70903f 0x18aa5b1c5731171)) (q (w 0x20625b2c5270616 0xf0c1cd481980de 0x1574240864c96cf 0x2dae2eb845e96d3) (w 0x243a5b6c48111e5 0x1cb2487c151029a 0x23725b7c1d714e2 0x2dbc39a8b71894e)))) (q (q (q (w 0x53416480dd0e72 0x1cb44ed8751029e 0x6b4521414d83ae 0x14241f8838c83af) (w 0x290e0a68b5a93b7 0x1e4a5adc55d0b2d 0x2dce0278b6f93b6 0x155a421c30b1085)) (q (w 0xaaa5bac3d10466 0x534394814b029e 0x2de6185862696ef 0x23925bdc5d70879) (w 0x17945bc4b7d818e 0x2dfe13988f096f3 0x3d43a088b712cd 0xdc4368892116be))) (q (q (w 0xcb42ae8033079e 0x10643ef8635087a 0x1d342f287450b82 0x2486538872d1486) (w 0x1c9459f890f0e81 0x8cc3a48557098e 0x2de456c865707a2 0x172c22385ef06e6)) (q (w 0x29c439681511242 0x1d3409381110256 0xa9c18580c71486 0x1ca45bb814f0296) (w 0x3d40a34151829a 0x2541a281468e83 0x204368821101ea 0x544240870900f6))))) (q (q (q (q (w 0x4ac09381110226 0xa9c396830b0e72 0x53c5bb80c714e2 0x1ca40a587450292) (w 0xef42cf4151829a 0xc2614d83088da3 0x144c28485810422 0x52441d84c50362)) (q (w 0x26ec2a78b610e8a 0x131c53887250e5a 0x149c31386510e92 0x17f4153830b15b2) (w 0x52c0a781510ea2 0x1ca4521874d0bca 0x17943134149829a 0x151c20485bc82a3))) (q (q (w 0x17942308438898f 0x17a44e247098842 0x10e409584370e4b 0x1cd423087388e5b) (w 0x20ac3a647398292 0x1cd406384211486 0x53c15587390292 0x5260a687290296)) (q (w 0x2d8a0a5c3d115e5 0x17b450c414d8ca2 0x1ca62f689ac829f 0x75a39ac0f71031) (w 0x17b452041d78a2a 0x1d162f68a6a8e73 0x14fa3a4c5ed1575 0x854504453f8436)))) (q (q (q (w 0xf9e24283e68e9b 0x1e23a8c5151665 0xa1203bc0770012 0x105203cc2830402) (w 0x1ce2141c4170752 0xef44f04285884a 0xf9e1fe83e6882b 0x2b4a20bc1651015)) (q (w 0x189c31489f90bae 0x29da39cc0d9064e 0x18a42eb843d0072 0x364193882713f2) (w 0xf442ab48198bca 0x24865ba812a921f 0x278c43049ad8c52 0xa9c11d82ed016e))) (q (q (w 0x21bc16481cd0556 0x21860a481970512 0x21840e68217054d 0xaaa430c1970512) (w 0x73c1448861003e 0x21860b284c1032e 0x217a4ddc16f0555 0x195456149e18ca6)) (q (w 0x28260cb82c893f3 0x112a334c55d0cd1 0xde450cc41d01c2 0x8ec45184f69483) (w 0xde427a423b847a 0x25da521c4c11147 0x111c1cd89778832 0x29c6073810694d7))))))) (q (q (q (q (q (q (w 0x283a55dc25114dd 0xc943144a0f8f7a 0x2d2c4b44ad38a92 0x123442f857b0462) (w 0x206c3118547141e 0x17f439f87bd1442 0x2bce020819e92d3 0x1222599c0e10891)) (q (w 0x13425afc6a90dba 0x2d862e283610a56 0xb2252dc0db14b5 0x15c25b1c0e90522) (w 0x39c5954b758486 0x2dde1b8843c9657 0x9742be838b00b9 0x2de62c0850c8afb))) (q (q (w 0x244a5c0c5810c9d 0x23da434c52910d2 0x6a47bc50f0a42 0x1c7400a800f0032) (w 0x2e16249845e9707 0x16725c3c4090971 0x2ab25c4c2390486 0x118458d4aad8b82)) (q (w 0x107e236841e9717 0x185a594c2951651 0x16c22e4b8d862e 0x14b433f405780ae) (w 0x52426b84d30786 0x17dc2418634971f 0x2e4e3f586369723 0x52424184850cfd)))) (q (q (q (w 0x102c202800e972b 0x275632989d4972f 0x2e663cb854f0c45 0x2e6e2e785db0879) (w 0x242244ac1491129 0x5243c849098292 0x260e0a489828f23 0x19823cec1490f39)) (q (w 0x52400346618292 0x19960a48664800f 0x199a338c1490ce1 0x52433646678292) (w 0x1a8e0a486a28cdb 0x1a7a1f2c14907c9 0x524335469f8292 0x1a6e0a4869a8cd7))) (q (q (w 0x1f820ffc14903fd 0x52433f47e18292 0x28ae0a48a2a8cff 0x33218dc1490635) (w 0x52435640cd8292 0x29f60a48a7c8d5b 0x2ce2557c149155d 0x5243bf4b398292)) (q (w 0x5260a48b528eff 0x13425a9c0d10db1 0x1a5c0d14b9d86c2 0x19b43514b9f8cda) (w 0x19b434b819e9743 0x2e961be84f89747 0x13140d885130a11 0x5cc336868c974f))))) (q (q (q (q (w 0x1a7c349819e9753 0x2eb6242863a9757 0x6400780150e05 0x19c41d34baf8f66) (w 0x2ece0cb89229763 0x2ed616485c709ed 0x21425dbc1650555 0x8c409548518bb2)) (q (w 0x55444e4bb98466 0x1a84369847c913b 0xaa40128ba89777 0x6142734ba9854e) (w 0x18d41ec8596830b 0xdd42234bbd8aca 0x7fc5194bbf890a 0x2f060b582a69467))) (q (q (w 0x15b25e1c2e31131 0x20ec3274bc5847a 0x1f9e17187e6978f 0x2f262f680db0879) (w 0xb1a5e5c18f1229 0x2f3e1448bcd81ce 0x143a5e8c1b10a1d 0x2f2c4764bd3831e)) (q (w 0x2f562918521140e 0x147c29285e50c49 0x2f66028838c97af 0x74a5edc5110a11) (w 0x2f343c44bdd82ca 0x2f3615b8899050e 0x148c29081e51595 0x142402d85069597)))) (q (q (q (w 0x2f86291852117bf 0x143a5f1c06d14e1 0x148c29081bb1206 0x245e48b839a9207) (w 0x143a570c38915c1 0x179c3124be5871a 0xb12312c51f0a4a 0x65c0e84be7832e)) (q (w 0x2f9e1448be697d3 0x23fa5f5cbd70f9d 0x74c1d088ff82b6 0x1e225f6c5230a3e) (w 0x148456a4bef85b2 0x2fce298867e97e3 0xb6a5fac1971655 0x1782555c2d91556))) (q (q (w 0xdcc2864bf78842 0x6c4476876297f3 0x148c2908509031e 0xb841b9866297f7) (w 0x23fc1ce46638a1e 0x147c28e806d03a6 0x1f3a47fc7630a46 0x172455b4bfd95b2)) (q (w 0x30060738bff8592 0x2cee2728b3b09c5 0x300e291851f040a 0x1782602c0e90891) (w 0x149420c8c078bda 0x9845fd4c098a46 0x14241058be1037a 0x230a5f0c5210a46)))))) (q (q (q (q (q (w 0x2fee29085250902 0x302e01b80bf06b1 0x23b2606c18f0a11 0x125425d4c0f831e) (w 0x2f842d885af0f66 0x12ee10582050502 0x12ee25d84610f65 0x1f4424180e11761)) (q (w 0x111c22583d906c2 0x224401e80591622 0xe3414a8c09140e 0x594287877706e6) (w 0x284c0e881d3031e 0x148c1d9852100da 0x12ec3d3876304c2 0xa045f085110f7a))) (q (q (w 0x2faa25dc20b040a 0xa9c5f5c30b062a 0x1922608c28902ca 0x2bdc3e88c139626) (w 0x16bc13085210a4a 0xa045f084bb0f12 0x49a60ac20b040a 0x14943248647026e)) (q (w 0x305418580d90a42 0x12ec3c48c110eee 0x2f842d785110f7a 0x1d8c10582050502) (w 0x120425c87b2982f 0x305c3e883350fba 0x305418586250f9e 0x12ec3c48c110eee)))) (q (q (q (w 0x16bc2d885110f7a 0x8143b1828117c2 0xc2c56c44bb8416 0x188a608c35517c3) (w 0x305628f85250bca 0x82c3de881509c9 0x305e291851f041e 0x20b629185211059)) (q (w 0x1ac260cc8b50589 0xc2c15a80d5019e 0x1494327832d06aa 0x7640d982610a42) (w 0xd6260dc4bb03aa 0x50c28380bf01aa 0xb2c18580dd056a 0x1f441a6833515ee))) (q (q (w 0x6cc0ec81d51836 0x82c3a38521031e 0x12ec1308523041e 0x267c55b40bf8582) (w 0x14224cfc0e703b3 0x2fe2918521017e 0x148c2908c0d10dd 0xcd432787d0981b)) (q (w 0x306e2908525065a 0x306c05f8c0d0eed 0x149418a8bfc817f 0x1e9a5fec30b0a3e) (w 0x33c1ac8389133e 0xad41b987470fb6 0x2b2c2878bfd0eee 0x7b40ed85230a42))))) (q (q (q (q (w 0x12ec05f83550616 0x1f3a05fcc1b04c2 0x2e2a565c3150c56 0xe6c1af8b8b8842) (w 0x17942108ab8981b 0x11664228458983b 0x307e05f80f90f11 0x1162565c30b1595)) (q (w 0x6c43d98c1f08c2 0x2fc3c4882d03da 0x2b2c1aa44598976 0x174c14a832d0eee) (w 0x1644818acb85be 0x143c0f68459071a 0x2fc3c481b1105a 0x147c1d985210a4a))) (q (q (w 0x2fe25d82610a46 0x1f441aa864117d5 0xa5419687770c72 0x12ec1308b1f05be) (w 0x1e2222cc0bf0902 0x11342e0845901ce 0x120425d81ed088e 0x16c05f845506e6)) (q (w 0x16c28483890f4e 0x1a6a22cc5230a42 0x68c5c786910436 0x15942b385bf0bee) (w 0x27f431d8817008a 0xcd460c87ed15ee 0x12040e284ef04c2 0x1f3428987bd017e)))) (q (q (q (w 0x1f42320c4bb0a2a 0x240e05f8641094e 0x1f425c7c4a7017d 0x2fc2408b8f10ba) (w 0x14842918509031e 0x2b2c48c485d9206 0x1e240d8882d03da 0xe34227845310ba)) (q (w 0xecc292845508b2 0x2fc25d82610a3e 0x148c2908bd0817f 0x23dc32087d0889f) (w 0x1d1c29082050a1a 0x113c3c48523041e 0x76c28344538976 0x12ec291852108a6))) (q (q (w 0xc4c5e040bf817e 0x19fa22ccbab08a7 0xefc10f8a7f14f2 0x287c2e185bf0bee) (w 0x157c3f289570b3a 0xcd405f87c504c2 0x190613f871c8977 0x2bdc25dc4bb0f9a)) (q (w 0x228a42ec2610e8f 0x157c481c7e50b7e 0x1c7413f87cd1233 0x23ba565c0bf0f8a) (w 0x2fc3e2855f06f2 0x24ae495843c971f 0xa9c143828917dd 0x13925e0c15b03c2))))))))) (q (q (q (q (q (q (q (q (w 0xcb45e08bd18bd2 0x984291851f06aa 0x29fc1cd4bc197fa 0xccc33f4bef86ee) (w 0xcd44d087d0983f 0x1494249864e9343 0x24c1c74c218a42 0x51c2ef871d08be)) (q (w 0x1e2407c849505c2 0x1ecc61087d115ee 0xecc5fe8355065a 0x2eaa611c0bf04c2) (w 0x255c07289010a5a 0x9fc3e68b8f0abe 0xcc419a83370e3a 0x2fc3e281c504c2))) (q (q (w 0x309e24d864e984b 0x14941968c250fa2 0x2b2c3e84c258a42 0xc543e786290ca6) (w 0x147c61283550616 0x1e9c3d98c2584c2 0x2f065e087bd1846 0x1eca611c17b0d61)) (q (w 0x1484292864f0936 0xb62589c2611626 0x1e24614c2e3052a 0x2c4c3e88b2115ee) (w 0x2c4e5e0877704c2 0x2c863de85eb182d 0x1dda60bc4450595 0x37449a4c2b8bda)))) (q (q (q (w 0x30be16e8c09185b 0x2fc3e282e3052a 0xde44cf4c318f4e 0x2fc3e2834f1867) (w 0x1e9c5898c310f12 0x2682589cbc10eee 0x26862908525065a 0x30c610d821f09a5)) (q (w 0x14a41b2817109a5 0xc6c20a84011382 0x1b2434f868b038a 0x158c2b08c310d36) (w 0xc3c29485990b3e 0x278432a87cf0f9a 0x14842538a4f0f66 0x2fc3e284c104c2))) (q (q (w 0x7da18dc4bb0fa2 0xb8c14a88231846 0x268418d83548977 0x3cc25d431b84c2) (w 0x1e24171829505ba 0x2f043bb8b210636 0xa5439e431b9626 0x1ac4037871c8977)) (q (w 0xc2c49682b5019e 0x12ec3c489a106aa 0x2c4c18d81eb03c6 0x78e1308bc10eee) (w 0x7ae29085251649 0x260a18dc0f905bd 0x29fa25dc28b051a 0x1b2c3de84010982))))) (q (q (q (q (w 0xd7c1dd866709ce 0xe740cc815b0052 0x290450381d103a6 0xde4130851f00da) (w 0x1e9a365c0bf0f8a 0x208e3d986cb08c2 0x12542108add1619 0xab2496c0bf0766)) (q (w 0x1b2c3d34a4f862a 0x163c3d98823125a 0x1d8c10582050502 0x275c42b41e383c6) (w 0xc5c33f46cb832e 0xa545fe87769047 0xe040758926925b 0x275e345869e924f))) (q (q (w 0xc2c1aa832d184d 0x2c861b784ea9627 0x14842928b130569 0x2c9606c8b1384c2) (w 0xcb42908525184d 0x1ddc18a83551783 0x7940f68b251847 0x16bc32982810f9e)) (q (w 0x78c130820b040a 0xc546094b258f66 0x304e13085210a4a 0x13ac1af8433122d) (w 0x147c60987770bd6 0x2fc3e283790a46 0x308a48bc1eb0f4e 0x245e13089171626)))) (q (q (q (w 0x147c29285e30c45 0x2c4c48b87ce9627 0x2c940f181e503da 0xd2447e49178f66) (w 0x14940368be90f12 0x2c4e05f87c504c2 0x1484609c32d15a9 0x245c58987629847)) (q (w 0x146248bc7b3164a 0x30ac5e64b13817e 0xd5418583150eee 0x7b40f28c2304c2) (w 0x7ac3d381e31626 0x79648b87b3164a 0xc2c3128c250eed 0x2c4c611826106aa))) (q (q (w 0x2c940f587a703c6 0x1f3c48b87bd0f66 0xc6c3c441e583ca 0x1f4218dc32d066a) (w 0x1b2a48bc1e510ba 0x1f4405f87c506e6 0xada589c76303ca 0x56c22f82870ba2)) (q (w 0x2f9c0e6830b0eee 0x9845898af710ae 0x65c0f287d1066a 0x2fc3e289170ec6) (w 0xadc2408c18856f 0x1f1448b8763032e 0x7943e88335017e 0x245e0cb82ca856f)))))) (q (q (q (q (q (w 0x37448b87470ec5 0x2fc3e28261056e 0xade0f287d1066a 0xb0415b81ed05cd) (w 0x17ac5fb42b783c6 0x1f3c18a8777052a 0x148c29285191262 0x16bc15b8789017e)) (q (w 0x78c10582050502 0x1d1e13083550616 0x149418583151265 0xa5417449178a3e) (w 0xc6c07c82e11263 0x7943e88747065a 0x1cf23a3c2b70f12 0x7b418d8355125a))) (q (q (w 0x1f440f182610e8e 0xade15b878903ca 0x1e9c05f8c2f0f89 0x120425c473d856e) (w 0x18943e787dd0e8f 0xcb41aa830b0f66 0x9846048c2d05c2 0x16c42d780bf0f8a)) (q (w 0x82c10281ed0502 0x78c15b87a70e7a 0x1f622d8c1e50fa2 0x7b417446258902) (w 0xcb45f583548e7b 0x1ddc130873d05b2 0x16c60f185af0b62 0x2b2c5c7832d1515)))) (q (q (q (w 0x16c43e6828103da 0x1f440f1820b040a 0x16c615b87a703ca 0xa0415b8acb0f4d) (w 0x7943e882050416 0x1e9c61987c48e7b 0x1e2419a80bf056e 0x16c60f287d10b62)) (q (w 0xcd43658c171831 0x2dc316492d832e 0x19427d86670c66 0xd7c1bc839d0392) (w 0xcdc3de869f09d6 0x58c0b2815d0662 0xa9c154835502b6 0x1e2414a8777122e))) (q (q (w 0x1d8c14085af125a 0x148c28f820b040a 0x2fc3e281e304c2 0xadc3d381e50fa2) (w 0x2de2d885d3050e 0x2a2c3c441c98c82 0x1cf41968335171e 0x7943e881c90f9a)) (q (w 0x2dc0f682b70f4e 0x16c55a40b783c6 0x70a0e4c1c1037e 0x11844a8805705ae) (w 0x2fc10584931842 0x15e3d98421016e 0x2fec32789eb0f11 0x2dc0c785210a4a))))) (q (q (q (q (w 0x75427241c38902 0x171c0e141d583b6 0x2dc0c7890b09f2 0x70e05f87c506f2) (w 0x2dc291851f03a9 0x15c0e187a683ab 0xb4444c877680af 0x51c1858bfd02b6)) (q (w 0x6fc1aa81cd00a6 0x120431987630382 0x24d422381d501ba 0x13ec3de85c50bd2) (w 0x82c1bc892309f2 0x1f4405b818f04c2 0x6fe05f87c500ae 0x6bc1c7849508ad))) (q (q (w 0x11840e484210766 0x70e10580bf016e 0x7240e1885d0f11 0x1f4405b820b08c2) (w 0x6fc3d380bf00ae 0xf9437f40578f66 0x2fe32b8628816f 0x27920dfc5630cfd)) (q (w 0x72629481c382ca 0x2bba0eac5f10c29 0x19b434b41db866a 0xab20f2cb3d03c7) (w 0x14ac33f42b782b6 0x1541c742d18a5a 0xece1968bce85af 0x16be06580c914f9)))) (q (q (q (w 0xaa22d8c0350311 0x32c4dd46418616 0x260a42eca7d0e7b 0x7406483110632) (w 0x6240e782ab054e 0x1ddc3b1820502b6 0x242e0648bb09133 0xd9a48bc28b054d)) (q (w 0x1c72499c6710d72 0x14842db8951881e 0x12d2545c0570a3e 0x1dfa565c49508c2) (w 0x15ac0348063020a 0x1e9c1bc8a43073e 0x17c430a85371596 0x11a43ec4b13862a))) (q (q (w 0x2b2c5dd87a708ce 0xc543fc8b1314fe 0x2c4e2608a750f66 0x1a403184831761) (w 0x290c1cf8a6b0ad2 0x2b2c3d383791482 0x130453a85ed01b2 0x120c2234b258eee)) (q (w 0x1e9c5c7c3790836 0x100436486a91596 0x29d45898b2514fe 0x145c3e287bd0982) (w 0x1f4454585ad0a2a 0x1b263e687b30caa 0x260a545c66b0ddd 0x74c00e828b04d2))))))) (q (q (q (q (q (q (w 0x56c0c48899039e 0x29041ce835f09d6 0x2b2c2f487a706f2 0x148c28f8205053e) (w 0x73a102c76300da 0x13ac408815b09e6 0xe845f6835f06a2 0x1b4291851f140e)) (q (w 0x2c4e5dd87f89133 0x2efc22383530906 0x10f40ad841903a6 0xe741af83bb09d6) (w 0x36456587a706f2 0x8143bb85eb1132 0x1b429184ef0a32 0x1f443b189510b6e))) (q (q (w 0x14843e680570f66 0x9a40e942058a3e 0xd4c3fc489982c2 0x63c24188ed1776) (w 0x1e9c1ba850f112a 0xe841b983611596 0x22642f88523140e 0x1f1428887bd00da)) (q (w 0x147c29080570b6e 0x2c963d987cd12a2 0x1b1a5e6c6c70801 0x1b1e44a84010906) (w 0x1b1c1ed83d90c69 0x2c9420a8acb0f4e 0x1f1428887bd1132 0x1b44a885b7040a)))) (q (q (q (w 0x1f442f886c90ec6 0x147c29087b30caa 0x20c2102c7cd00ae 0x1b1e212829d01de) (w 0x1b260cc838112c1 0x8142dc89510f65 0x1f3402b851f0a42 0x20c64bb839c840b)) (q (w 0x1f3c3e686570f65 0x8143e78c15040a 0x1f361938ad8840b 0x111a4a8c331143d) (w 0x300a4bbc3d7155a 0x147c29285e31406 0x147c29287cc9407 0x23fc48a851a8f9b))) (q (q (w 0x5943de85e31406 0x63c0e987cd0eee 0x148c29088ed00da 0x8143b1826f0b1e) (w 0x18542c88bd491ff 0x17c43ee8635069e 0x2f5248ac20504de 0x12e2501c20504de)) (q (w 0x12045018aad87f6 0x12045564915922a 0x1f142af88f30b3a 0x8143b1826f122a) (w 0x23fc3e786590be2 0x8143d9862f0b1e 0x2456036810691ff 0xe82501c19713d1))))) (q (q (q (q (w 0x1f343bb4b2580da 0x2fae11f81d097ab 0x2fb634f81950ccd 0xd525fbc26f0b3d) (w 0x2fc41968bfb84de 0x8143298bd70616 0x2f5e47f87d10ec6 0x274a5f8c349184d)) (q (w 0x1f425fec0d91352 0x1ecc47f8bc19782 0x1d8c2f68bfc91ff 0xd5418583150eee) (w 0x1ecc5eb87cf11fe 0x1d8e102876304de 0x23fe2f984670c25 0x2f5e07080e50ce1))) (q (q (w 0x10e25fecc070eed 0xc4430a4c0388c6 0x133c1534c078bea 0xdcc3de82870736) (w 0x6c422785130cc6 0x16742af87c5105a 0x81429185210b3e 0xdcc227482d8ec6)) (q (w 0x23cc604c4470f8a 0x1d8c10285f70836 0x32c0b482ac982f 0x25dc1ff867f155e) (w 0xd3c3e68777105a 0xcc419b832d040a 0x20b619a8789182e 0x1f444bbc6531845)))) (q (q (q (w 0x3022416c7b3105a 0x18ec3ef87890abe 0x308e3b182051692 0x20b46118b1d0fa1) (w 0x20b63e787b30a3e 0x1f1422783731819 0x2cc1fd859d0abe 0x24c358807100f6)) (q (w 0x50c0a3871d0222 0x3e43b1820500ae 0x303661087d1092a 0x1f3a611c5d30c55) (w 0xcb44d08789181a 0x147c2928c10981b 0x30962b3869e9823 0x20b43d38c0d1821))) (q (q (w 0x13da416c7cf0f66 0x20342df80e51756 0x19fa606c55f11e6 0x1ef422383e716c2) (w 0x1f142278ba706e6 0x14841988c17181a 0xb043b181c5040a 0x1f4419a87891823)) (q (w 0x3034604497792ee 0x71410289fd0fbe 0x30263b18b490f12 0x30243e886531829) (w 0x814136826712ee 0xb8c15f49778f9e 0x302624a88dc857f 0x26843c48c0d81f2)))))) (q (q (q (q (q (w 0x2e9c5ce87bc982f 0x15942c987c50cfe 0x27f42df85f70abe 0x1d8c29086390c76) (w 0x2e76102826704da 0x68a0f5c65303d5 0x1e2460c87eb008a 0x157c34d8691173a)) (q (w 0x71431c863b13fa 0x814133826d0ec6 0x7ae0f587d1182e 0x1e9a5cec2170cfd) (w 0x1ecc416897703d6 0x222460841eb8f9e 0x2b6c2f883370f12 0x1ecc0f58bc1040a))) (q (q (w 0x14842928bf0905b 0x2d243e8878912ef 0x7ac3d9882d0fba 0xc541718776905b) (w 0x2e9c3de89130636 0x148447987c50362 0x1f442f882050ec6 0x1e9c3d9832d1842)) (q (w 0x1f4218dc1eb105a 0x7ac3d987dd12ee 0x26843d3431b8636 0x268618d8789105a) (w 0xb1c143828917f9 0x149421088dd01ba 0x4cc05445238a46 0x148e24985229783)))) (q (q (q (w 0x9b41aa4bf18f12 0x1f7429187d097fb 0x20b43d381eb0f66 0x7ae4d0831b0f12) (w 0xc6e2ce82190b2d 0x148429286530c8d 0x20b61bd86668a47 0xa3407f80cb0896)) (q (w 0x87415382ad0b92 0xefc3bb86bf0cfe 0xd442ce85990f9a 0x1794315830b040a) (w 0xcdc19885250a3e 0x1f4424184850c66 0x26860f584810a46 0x266e2fc828b1335))) (q (q (w 0x1a16355867f0d0a 0x30461ff837b073d 0x199c341899b0d3d 0x41406486851822) (w 0x120c24282050196 0x1794315830b03d6 0x1f343bb85250a3e 0x1ef41b0839a8d07)) (q (w 0x16542278ba706e6 0x1f9431b86850f8a 0x1a0c15485c3051a 0x9b413387cd0eee) (w 0x18ac18589a106aa 0x1f4424284830bca 0x147c29085250a46 0x7ac2408763040a))))) (q (q (q (q (w 0x2f52227c7b30f9e 0x194c3e88335179e 0x1f3c2278789182a 0x1bc536444f8f66) (w 0x1c7409080d10d62 0x307421c876300ae 0x179423084210c56 0x147c292844f0f4e)) (q (w 0x19fa02bc7b30f9e 0x1045ff444f84ce 0x21a228fc0e70086 0xaec18587bd02b6) (w 0xb8c14a8b291646 0x148610280570ec6 0xa3c291c69b0d21 0x159c02485258346))) (q (q (w 0x2bbc40882cb058e 0x17c419a8889133e 0x81402b8763038a 0x267c1a8859c8d07) (w 0x1a161ec83dd07c6 0xd3c1a886d10c31 0x36429046b18a5e 0x20544bf45218bda)) (q (w 0x185c294830b069e 0x82c2f9846711fe 0x15c0f58763041e 0xd4c368420b840a) (w 0x1ac43f586150c26 0x3641058b5f0a5e 0x17b40f586830d0a 0x15c290878901ce)))) (q (q (q (w 0x120460d420b840a 0x1e9c1058776841f 0x18542978bba8417 0x17c424284830ff2) (w 0x1ecc0f589770fa2 0x15c18a82050f4e 0x83c5e745218416 0x1e9c0f585210f12)) (q (w 0xef42cb420b8416 0xe6a107c52f0c26 0x12da290c3d907ba 0x12042c7865908c2) (w 0x82c3d9860b03d6 0x15e10280570c5e 0x68a0f5c0f911b9 0x25dc5f842058a46))) (q (q (w 0x15c3e88c21065a 0x193202bc7b30416 0xcc4351420b8cbe 0x24443f24683866e) (w 0x254c3f246858abe 0x35c46746b1831e 0x1c763ef87d88da3 0x249a3b1c5bf09ed)) (q (w 0x91c27b4777833a 0x71c1534789847e 0x71e144835510de 0x1e9e35d81610d45) (w 0x1ece03080e5020d 0x1ef61f183d90b39 0x27523e2c8ff16bd 0xa40e947cd8936)))))))) (q (q (q (q (q (q (q (w 0x19c41c0844a8f9f 0x9540e047d197ae 0x2c441a4814700a6 0xe9c24189fc902b) (w 0x11ae23585ca9223 0x202240ac49b1029 0x1214223892787be 0xbce17985ca92a7)) (q (w 0x19324bbc49b13f1 0x126c4bfc3490caa 0xc9c4e6499b8ae6 0x273629b86149343) (w 0x73c0e98239034d 0x112c02481ce93ab 0x1852030c0e500c2 0xcd431b49f98bea))) (q (q (w 0x2fc65ad864e97ab 0x19c2608c4f30595 0x1df260ac3a706f6 0x1dac3bd87710f9a) (w 0xc4c0b582ac982f 0x273618b89cc9833 0x306e2c0834b1171 0x1f3a610c30f13f1)) (q (w 0x6ec28547cf8046 0x17bc50d82da984f 0x7c01281d29857 0x1e0c3298826803f) (w 0x1a444ea48278bfa 0xf5c1ef8596985b 0x30c618982ac985f 0x17dc1d34c3582ba)))) (q (q (q (w 0x30e610c81d2986f 0x594144815d09d9 0x30ee049805c89db 0x30f62fc82ed0c71) (w 0x9940e882430b35 0x14442b989668b37 0x1ebc3e687c2987f 0x1aec2614c418f0a)) (q (w 0x9ac132869e9887 0x245e1888916988b 0x1e2c2a7883b1309 0x17f454886230e96) (w 0x1ed2623c0570bc6 0x25b2624c6530ca2 0x1504410830b056e 0x25b601f839e856f))) (q (q (w 0x2c9e2758031164d 0x312e0ab815505b1 0x2f6e262857317b5 0x1961bd80650739) (w 0x1de2626c19709f5 0x138a627c7710cae 0x195c3c54c518baa 0x16044f04c538f06)) (q (w 0x315e28884e298ab 0x622074c0e9132d 0x27ac32641898a9e 0x313427c855d0b8e) (w 0x131462b4997832e 0x84602b821098af 0x226a383c0570e0d 0x15c439489b80ae))))) (q (q (q (q (w 0x21c602b887090e7 0x22da453c057114d 0x15c40148b780ae 0x20ee02b883a9007) (w 0x25ba431c05710c5 0x15c1a0496f80ae 0x3e02b800e8683 0x52414c0571051)) (q (w 0x15c00c401580ae 0x28f602b8a3c8033 0x1d12523c057148d 0x15c5a5474580ae) (w 0x2d1602b8b449697 0x2cb23a8c0570ea1 0x15c51c4b2d80ae 0x2e5e02b8b969473))) (q (q (w 0x22725e3c057178d 0xef41cd405780ae 0x3ac1bd844a913b 0x316e007870498b3) (w 0x2d7a62ec0f505bd 0xccc3514c5f87ba 0x318e2338b5e98c3 0x3196121823f1021)) (q (w 0x2d7a265c4cb10f5 0x2ee42ab4b399672 0x4ac512862b07a2 0x3c00c86fa944b) (w 0x31a62bb867898cf 0x1e3a635c1b704ee 0x2b143c54827904e 0x643724c6d8e22)))) (q (q (q (w 0xcbc0ff86e098df 0x2892638c4890666 0x289619385fd0bce 0x3c00c80150e01) (w 0x31d61b9844a98e7 0x238a5acc28916b1 0x5462d4c7786e6 0x6436c4c5b8032)) (q (w 0xd2c55e4c79801e 0x31ee1a58210957b 0x178c4f085a31359 0x12e42fe86270c52) (w 0x31fe4f18b3c98fb 0x1862640c07b0075 0x170c1534c83862a 0x2bd62898af4990b))) (q (q (w 0x31be007801518dd 0xa9c5d4821506a9 0xc3418986a2990f 0x322e07786e29913) (w 0x2b02646cc850c2d 0xf2425c4ac18696 0x155a647c6230f2e 0x4ac31580810106)) (q (w 0x2e061a58b809923 0x324e00b800d0df5 0x44410880870df5 0x324c09581270226) (w 0x32562ae864c9927 0x325e2f5817d15e9 0x2a264cc15b1081 0x4ac096887104e6)))))) (q (q (q (q (q (w 0x2a264dc07b024a 0x21c463e4c9d8132 0x2cfc3cf4c7d8ca6 0x9ec1084c9f86e6) (w 0x21c46494ca184ea 0x44c1084c938e5e 0x4ac09380811947 0x1a240b94ca590e2)) (q (w 0xaa41438806994f 0x1d9c3e687569953 0xd1419f82109957 0x1a442608b3c995b) (w 0x32be1148628967b 0x2eba658c29d0e09 0x1f4a659c4a10952 0x2eba65ac6530caa))) (q (q (w 0x31245484cb78942 0x31f265cc5fd0f6a 0x2b06329849b1582 0x31be202840b18dd) (w 0x319a63cc01518f1 0x24bc1084c67802a 0x68a63ec871125f 0x149c2694cbb847e)) (q (w 0x32fe0d882d8997b 0x3172660c5dd05b1 0x743384cc3835e 0x3bc07a8702998b) (w 0x332632c84b8998f 0xe72665c5670c6d 0xfe1bd844b007e 0x33365e181751959)))) (q (q (q (w 0x7de0d9851303ed 0xe82666c8631999 0x24145d34ccf877a 0x6cc6494cd1967e) (w 0x168c2864c93835a 0x335610e82a699a7 0x1a0c31b859306a9 0x17c418a8615060e)) (q (w 0x3366341881099af 0x2f1631b8bc506a9 0x195c66dc4030971 0x32b4447821099bb) (w 0x337e4e88354911f 0x2afa670c5670b31 0x1e4c2848905068a 0x55c58f8742957f))) (q (q (w 0x15042f18c50963f 0x5ca628ca910a2e 0x338e15582a90436 0x14224edc9db0a15) (w 0x2d5c0a24ce5920a 0x7e65ec81f899cf 0x1422674c1791165 0x221c4c64ceb8aee)) (q (w 0x103c25e498d8422 0x126466e4ced8cae 0x194c24d8c8e99df 0x1bc4db4cf18bfa) (w 0x33ce32b8a90936f 0x33d62a0851709c9 0x193a67bc54f0421 0x15742844cf98696))))) (q (q (q (q (w 0x7ca67ec63719f7 0x338267fc1ad04e6 0x159c5cf4d0193a2 0x842681c63700d2) (w 0xae415a829702ea 0x1c0c01e866c9a0b 0x26de13c89b69a0f 0x2fca684c11f0289)) (q (w 0x240c64bf38a5e 0x167c1ed85989a17 0x343e11b8b9e9a1b 0x34460f781ed0161) (w 0x193a689c3230579 0xfec5404d158b0a 0x27862bf89e09503 0x337a68bc4c519e9))) (q (q (w 0x99c6704cdf866e 0x39403181069a33 0x34761bc842a9a37 0xe3254bc35f152d) (w 0x2d5c3274d1f8afe 0x1ef45af4d21828e 0x122433386de9a47 0x307e1978c1e9a4b)) (q (w 0x349e07780f50dc9 0x4aa587c513161d 0x2a2c29d4d298296 0x34ae1a282e09517) (w 0x2a3a696c1b119a2 0x4540924d2f86e6 0x34ce0ce8ba09a63 0x84269ac9050f25)))) (q (q (q (w 0x5ca69bc27904e6 0x19b434149d793ae 0x34ee43889ac9a73 0x34f619783331741) (w 0x206a630c32f18c1 0xc2c0954d3f90e2 0xa6c67582109a83 0x350e65682e10bba)) (q (w 0x75e0eb88711479 0x23ba51ec3530b3d 0x189a6a2c0e50702 0x33d43a54d4790e2) (w 0x58c2764d4982a6 0xfbc1f484b889db 0x353602a838c9a97 0x160c1fa83f70601))) (q (q (w 0x74c3498c448603 0x123c63343f793aa 0x354612b82de9a9f 0x210e15688430e61) (w 0x354e0a685491075 0x13a223bc25d08ed 0x6262f184e30312 0x1422571c5e315c5)) (q (w 0x5f468b4d558b02 0x33942854d178bd6 0x84423b850a99cb 0xb3e14d82cf0fc6) (w 0x355223bccd10e85 0x8426aac21100ae 0x28b43148d578a92 0x356631385d50c02))))))) (q (q (q (q (q (q (w 0x23c26adc1b710e1 0x3d41c64d5d84ee 0x33bc2868d431abf 0x11ea6b0c871036e) (w 0xc241084d638232 0x95c12585ba8613 0x35961088cad05c2 0x21c4194857b1689)) (q (w 0x2cec11084e49acf 0x18d419889088443 0xd0c63d4d698c72 0xca42bb8d608687) (w 0x32b40a34c7b90e2 0x2a8e2888aa29ac3 0x2d126b5ccad1419 0x32b43834d6d8b02))) (q (q (w 0x32b42ee82ce9adf 0x19b464442cf9ade 0x33de3008cf69ae3 0x18ac2a78cad0611) (w 0x35ce2a686228613 0x35d631185d51675 0x23f26bbc3bf1329 0xf243cb4d79865a)) (q (w 0x189c67b86289af7 0x35ec3114cf790e2 0x35f66bb8b029af7 0x21c410885530c51) (w 0x34ae0db8d2a9aff 0x22ca6c0c35f00c9 0x13aa459c54f195e 0x16044864caf8452)))) (q (q (q (w 0x6fe2b081be9b07 0x35aa6c2c15d054d 0x178c4598cf7059e 0x283451c42cf898a) (w 0x5743514a0d995a 0x27c12e8be49ad7 0xa543f34d878146 0x30762308c1c8fcf)) (q (w 0x1ce2510c6531441 0x195c26347398bd6 0x33d62f18cf4898f 0x35ca6a4c1591a91) (w 0x229c4c64d738bc6 0x29465288d04931b 0x33da682c6511acd 0x19444b44cf78bc6))) (q (q (w 0xc062bf830092d3 0x15f26b3c2551b0d 0x66c11d457d8aee 0x30ae2ec8c2a8477) (w 0xc22649c1b11925 0x3464d43098bc6 0x75e28a81d69937 0x13843a4800914ed)) (q (w 0x176431585df087a 0x36415a85e70572 0x1ce440c4749864e 0x20662f18d488e73) (w 0xc222bec2570af9 0x31545a5430990e2 0x35dc2ce4c55930a 0x35de65682d89a93))))) (q (q (q (q (w 0x189c31486011aad 0x33a41084d5790e2 0x361e18485d50c02 0x2afa6c4c335179d) (w 0x17641704abf8362 0x363655e8d569b17 0x223a10fc21f0b31 0x15c24a2ccad128a)) (q (w 0x4540a14571816e 0x36460b182aa9b1f 0x3456254834b1a29 0x29426c9c4050971) (w 0x160c1c64a5190c6 0x22861a788a09b2b 0x131455182291675 0x32844408d549677))) (q (q (w 0x20642a087509b2f 0x1ba23a8c6570b1e 0x179c5284d9981ea 0x218c4d1821094a3) (w 0x15cc28449a38bce 0x366e0aa81590ea6 0x5400c800f06b9 0x17542e786269b3b)) (q (w 0x177414d8d549b3f 0x6c441d82d91b43 0x369612d8cd09b47 0x369e0fe830d1751) (w 0x1cbc6aa82091a7d 0x29662468a589b53 0x35626d5c28715f9 0x31ac6ab4dad98f6)))) (q (q (q (w 0x5944214c6b8e2e 0x36be14682aa9087 0x3064156816f0efd 0x36ce07284489b63) (w 0x2c526dac0ef0e09 0x36de28885411676 0x160c6b78d5f0a15 0x33dc45981b7121a)) (q (w 0x177c48e4d5f898a 0x36ee20284b49b73 0x36f606884251055 0x10da6dfc5770b75) (w 0x1e543fb4dc1806a 0x1b8a3cac5e50bfa 0x2ae26e1c7050e62 0xc242938dc308c6))) (q (q (w 0x177c14e81bb15b2 0xb7c10083290bb2 0xba4625870705b6 0x152431547078bca) (w 0xb726e1cd6f10e2 0x1efa6e2c15702aa 0x10f26e3c7790e62 0xa2c1554db99b72)) (q (w 0x6dc1084dc987ee 0x12046c9870c9b97 0x154c2ff8c2b18f2 0x1da42f286290c4e) (w 0x19443dc4dcd8f9a 0x1e546b74dcf8cae 0x1f0a6e8cdc50f72 0x206c6b788430a9e)))))) (q (q (q (q (q (w 0x374e2f28dc50c52 0xb7462081b719ed 0xaa4156828702ca 0x37146e88dd30616) (w 0x210c67b87ae9ba3 0x374e6e28d6f0402 0x153c1fd8bf71b8d 0x120444d84b90a92)) (q (w 0x175c2ec8c2b05ba 0x18a46cf86270a4e 0x356c16e489b8bca 0x226c18582a9050e) (w 0xba46e28dd11ba6 0xb742ec83089ab7 0x17542d6804e9b8f 0x9f438180a9015e))) (q (q (w 0x197406b81331b86 0x8041a4812b0252 0x1c1c41980810652 0xba46e287171ade) (w 0x371c62045ad8bca 0x74c0e88165031e 0x1f546b7826f0402 0x5943df47079b8a)) (q (w 0xa1c2ec82ab0612 0x35c37581bb05ba 0x80438f80810256 0x370e4198dc51ade) (w 0x18ac2938d191ae1 0xb7419685d906aa 0x7440b1818f05be 0x17946e1826f03a6)))) (q (q (q (w 0x195c3838d6f0652 0xba46e285ad0ca6 0x1c1e0b189d48b5b 0x1ecc22085ad1ab5) (w 0x16b606e810301c2 0x89c28e804f0151 0x17642ee862b0612 0x6ec04982dd1ab7)) (q (w 0x4ac32b80d70e0a 0x20cc19480811136 0x305c6b7870f0402 0x37142d685e50ee2) (w 0x16b6174860b01ba 0x35ba44dc91d10e1 0x35c0954dc39b8a 0x16b448a4dc580f6))) (q (q (w 0xb7432b8d5a8b5b 0x1b640dd80931b9a 0xca4040812b01ae 0x1c9c6b788330402) (w 0x2e5c05549158bca 0x4946adc115025a 0x1ec06b805f1b8f 0x245406e8aa5020e)) (q (w 0xba42d6875d0e1a 0x245603687568b5b 0x1e4464481630cd9 0x33dc3c582371b92) (w 0x13bc42187851b6e 0x1dac61a85e50e5e 0xefc29f4dcd8eae 0x69c1aa8d191712))))) (q (q (q (q (w 0x19b437a86910d06 0x7440b18bd70cca 0x194c1378dc90f1e 0x41c0708dcd18a6) (w 0x1e0c3d98c35122a 0x13bc2d687570ed6 0x245604d81468b5b 0x37143814dc98932)) (q (w 0xda42754dcd9066 0x167a6e8c5e50a9a 0x7d26e9c21d042a 0x9341084dd59662) (w 0x37661338db09baf 0x14243c98d2b1209 0x6c43138d9f0bb2 0x2dbe0d88b6e9bb7))) (q (q (w 0x14226eec3ff0b2d 0x32b46c54ddf94de 0x2484095862b010e 0xcc5bd4de181ae) (w 0x35c490812b0c56 0x379606b8c9a9bc7 0x35646cf801316dd 0x31ae39d8c6a9bcf)) (q (w 0x15741a786370f71 0x189c6cf85ef0a12 0x376a6f4c8010362 0x367c2fe879318ee) (w 0x37a415485c90c4e 0x7d40388cc698ef 0x1c5c43882731a56 0xab4143815b0e76)))) (q (q (q (w 0x6c463b830b0552 0x142263bcc6b0ee2 0x17542f78d8b113e 0x227e6a185490c56) (w 0x35c02f8c9b0e2d 0x37a606e8cc7020e 0x373c39d81b1113e 0x21c413f8c689bd7)) (q (w 0x6c46f5873b0e2e 0x7d41138ad898d3 0xa6c1558d5502b6 0x6c414381570bba) (w 0x37ae0d88b110bfa 0x37ac6e685dd009d 0x326a6e6c1b11622 0x373466380d700e2))) (q (q (w 0x17246974dcd8e2e 0x21c41548b8116f2 0x6c439d8dcd0616 0x5fc45f4b798bfa) (w 0x2de43b84d2f898a 0x16b463b8c690cba 0x31a6139867896f3 0x24125bcc5e516f1)) (q (w 0x14243c9825b1bce 0x6c43138d9f1b16 0x4dc2ea8abe98ef 0x375209bc1290c56) (w 0xaac3c9815b07e2 0x6c414385dd0fc6 0x1e4c02c8b6e9b9b 0x31de2208c771b3e)))))))))) (q (q (q (q (q (w 0x2dcc2ea81591695 0xcb41aa826103ea 0x2dce0d882e11a56 0x12e428685a71575) (w 0x17c240837303ea 0x172408387f10896 0x169c06e8b728b4f 0xaa4156828702b6)) (q (w 0x6c42208c770616 0x134c1e18b948b4f 0xa8445a8ccb09ae 0x262255dc5c30b8e) (w 0x159c68c8bad1722 0x26ec5eb86670d3e 0x38460c830d1576 0x37641aa498981ca))) (q (q (w 0x1ba24c4c0e51312 0x37846568833136e 0x1c625b9c7530e46 0x18ac4db852709a6) (w 0x120455f85d506ba 0x31de2e382a1116a 0x375638c89890e3d 0x18ac05985d51bbd)) (q (w 0x6c40fa822d0456 0x20cc1ae422d84f2 0x2d3c116806f16de 0x1cfa116c1b10882) (w 0x32b46ecc74b1312 0xcb46958dd5045a 0x6c41708d2d16e6 0x89c1128136845b)))) (q (q (q (w 0xab463b82aa826f 0x378c09b81f502b6 0x6c45b9832d1066 0x89669a8508826f) (w 0x17c09b8cad02b2 0x34ac696822d020e 0x2dba09bc1b105c2 0x8b62ee8dcd009e)) (q (w 0x41c4388dd90ea5 0x56c13081f500be 0xcb418582ad06aa 0xb846958d2d026e) (w 0x4de220822d0362 0x8b63918de50dd1 0x31de1ae83590f25 0x3d463b8d2f1bc5))) (q (q (w 0x81c1124d3581de 0x21c2112c1b102b2 0x7d41b9850d04a2 0xab42e4815b0896) (w 0x17c69a830b0552 0x6c409b80dd020e 0x36945d34137844a 0x169c32b8136844b)) (q (w 0x195c6d641378f9a 0x47421e45a78e56 0x97445b813f079a 0x177c3f188510f26) (w 0x21c46568d2b0bba 0x1cac6ed81b10652 0x37943874d358f9a 0x3bc083870500be))))) (q (q (q (q (w 0x1c3a6d2c0dd01ea 0x32b46f18705136e 0x1cac0d882e11a5a 0x2c6a696c8330f9a) (w 0x2afc25787ef079a 0x17642ee85df0c56 0x20aa696c7cd1a5a 0x974257813f023a)) (q (w 0x17742ef87e3157e 0xca44388cad141a 0x1cac0d88d2d0c42 0x169c6d28d350f9a) (w 0x2aea09bc1370882 0x97615682ab0516 0x355c13f840f1b7d 0x1e546b645a78cae))) (q (q (w 0x16b2310c6531a7e 0x4de2f28b79026e 0x10d455c8d7f06e1 0x34ac19f8b4b0bae) (w 0x21e44284abb85c2 0x2aea43cc5d90bbe 0x21e632e88790e76 0x10d455c8a770c55)) (q (w 0xa1c2ef82a90616 0x37a443c85fd1622 0x118c3b885e50362 0x2f0409448798882) (w 0x7b40f788710102 0xb8416e8d2b195a 0x1ec6ad4abb8362 0x2f066ea872296f3)))) (q (q (q (w 0x17fc4bd83870029 0x34b643886271afe 0x178409984fd00b9 0x2484119842f0252) (w 0x22c00a442f8c56 0x186c4bd8235070e 0x106405d44fd8bfe 0x2c6c08482a10cda)) (q (w 0xdc40948db11912 0x149c2a982331a32 0x34b427e862b085e 0xf412e81070042) (w 0x1c6400d87231782 0x21c455d8de30e3e 0x34ac3e685131066 0x7bc0f681e9067e))) (w 0xcb4656821305ba 0x42628a81b105c2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80274013601924),(15,26391030702085),(31,47834259292167),(39,1044962122310688903),(43,1040433780048076967),(48,391858250309730311),(50,47833319546887),(59,11275468937),(60,131953274978448),(70,108313439240333),(82,8191282194922742087814),(91,201764276387884),(95,1139543212715417788),(102,234198726703366148),(116,47832917008403),(132,23112715648390675122807271848089716485952297672724),(139,137453853434003),(152,122605681148044),(155,626467786099160087338596876308),(164,16617114660564635238629881849370001412),(165,138554573168781),(166,1148557009375518910),(167,14430011573),(168,140754468946108),(184,10773132750418941878276),(185,10773348923201055662084),(194,8707908163811694452869),(196,626467786025566774630070681732),(197,1026915284316102788),(198,1026919682631049348),(207,10846928735012546469894),(208,10847144912193109426215),(209,10847144907794660253702),(210,10847144912192706764806),(211,10847144912193109417990),(222,819750800968704134),(223,34156250045217882449068076),(224,1035923583082487942),(225,486445391383273513),(227,279256165937225769),(228,4612194981816908029993),(234,69827377856572),(235,633901773675301928530991194274),(236,391851654649405462),(237,572025879736934455),(241,162179173105668),(242,255045269358156281734655688708),(245,123709958054071),(251,69823915520285844989608071),(252,574468863360720706075104714918),(255,220455974060076),(258,30829748429675369062522886),(261,77078319240440526988361918),(263,563017031214809165),(264,102266259734690),(271,508967235126427693),(272,604186074354943536044875063464),(274,76775645023141754001875113),(278,628950010750743425675093393534),(285,56628540219439),(288,30239925592079),(290,76473782561643820831342640),(295,557135889458781340596358414471),(300,563012083211083824),(302,2576145824641227597773957146902548),(321,131956429430928),(322,14496997523),(329,14499402080404399087634),(346,846777897163456660),(347,77380587593330981645754388),(351,855784546662424726),(359,348491351847931261391477028045072689807510),(360,34156176249234388490338350),(363,126457663250575),(377,549493036112404539),(384,1076487318427582614),(386,1099002567986733211),(387,563017031214342189),(388,9335178527110239469730),(397,62129789599789),(416,77077913371508819166044296),(417,140200551743650),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,124804368744580),(440,125358017388676),(453,126458200178887),(454,117661570228358),(455,126457663250566),(456,126458200121478),(467,224306412503116),(469,923326993851793540),(471,932334193106534532),(473,105009199374389),(474,986377388634980484),(475,119860593524899),(496,38387453479846891496267846),(498,224854020571180),(499,69826572378191),(507,279805278626961644643747430406),(522,68726255394893),(523,454893802491289620),(527,1801492083522560018),(533,572019281996062790),(539,14497120404),(543,138005085618324),(551,34155475169369098174210092),(553,55528894382125),(554,14966907031),(556,2048666987335829961805140569939974),(565,441403896880578610),(569,4685896383670841393178),(571,628946083955583097558875267174),(597,201766424133708),(605,31131795439656287464644612),(609,222108194734179),(611,9335137996365679403184),(613,314474553411810015116620505138),(627,1062977070777794724),(630,314454301432251563378183651334),(655,47832446869511),(656,6375989316),(657,162181857787948),(658,252556392626012362523747344390),(670,37480832969667858198544428),(671,110016271317446433922424869),(682,1135039063399366828),(683,1080994217999302828),(684,1135039063399170220),(685,1135037413527748780),(696,38085258954455229361668140),(702,72846599139315178533879943),(707,1144046262788341966),(708,1080995317645164718),(709,1144046262788145326),(710,1144045712428351662),(717,4169450593401734242312),(723,5132053817309384844319634679414929),(726,76473081297127646855348244),(727,255033179546553315131432206357),(728,810742502202318997),(729,77380144857964065217847501),(765,14757962780698666025018),(772,1144052860663316666),(784,77078356151939224693039266),(786,122602459422802),(788,140754468831420),(790,56631157776406),(800,103907406004244),(816,213856219611140),(817,4827785482278566801817606686490711),(818,216055242866692),(819,218254266122244),(820,9445818460804647608401),(821,213858904293420),(822,222652312633348),(823,3318039),(824,224851335888900),(825,7748447747163028619411),(827,3350799),(828,8781474434586324025489),(830,3350805),(831,3320765255823988736044),(832,3219739),(833,222109872152620),(834,572019281995808830),(835,3318043),(837,3252517),(839,15089670863666976956420),(841,3252519),(842,3285287),(844,3350823),(845,216057927548972),(846,14646976032994075500562),(847,217707194990636),(848,213861052039244),(849,222105241501740),(850,134154915864724),(852,216060075294796),(853,220458121805900),(854,218256749289476),(856,455617248347862556790955499559),(858,3252549),(859,3318085),(861,222657145061452),(862,1787978535861379090),(863,217709342736460),(864,224307217989731),(865,216060880781411),(866,3318097),(867,1499283),(868,463926292795170823),(869,572013782222954537),(870,3318109),(871,3318111),(872,15369699461),(876,756685010740740136),(881,1026900988382969956),(882,1134987379439861884),(884,1143994578694602878),(885,1080944183911415920),(886,963850593599782998),(893,819735405523927094),(896,1035908187637710950),(897,123155101302916),(898,810728206269186100),(899,727939572700690847966047551493),(900,139103322169492),(905,72544293883936524698296489),(910,572013783833829438),(914,16443285645),(916,118761350144133),(918,118761350201492),(920,486444288650321940),(921,9003042556542897651821),(922,1040449722765156487),(924,17181941941),(926,55528894382085),(928,999903583162974343),(930,828761849185288354),(931,140752589553759),(932,16980050101),(934,68726255132717),(936,9335137995816192188585),(940,486444289657053225),(945,67627347927078),(950,454900949786730537),(955,56630687752199),(959,18135842856281024290144260),(964,56631426015279),(968,18135842856281025699545094),(969,8560329705973257527465),(970,140754603188397),(971,77380587633871627583520972),(972,9445872508401713086612),(973,32989040254996),(974,250093509938992619872183500836),(975,1035926876180766772),(979,250091091644622525645348741157),(985,47831507435527),(990,62128782958640),(994,4649142515908232200268),(998,140204712927415),(999,37936372719621),(1000,15089900570890291265540),(1004,56631157776466),(1005,846777897163497605),(1006,69827377741886),(1007,69825297276990),(1008,1787980734951243780),(1009,1071984270166614182),(1010,572024230469492798),(1011,100617462030469),(1012,1153061708313116883),(1013,67624126308374),(1014,69825297047574),(1015,1013432525396541492),(1016,51682885394454),(1017,9445818456959444779215),(1018,34088551882774),(1019,140754603188460),(1020,69827377725500),(1021,103366240919692),(1022,60480052568134),(1023,192970331111500),(1024,1153061709319930044),(1025,77380661380308377741394082),(1026,1148519072331514006),(1027,1148519072331612310),(1028,69827377872990),(1029,30240126828564),(1030,572017632124526614),(1031,572017632124526662),(1032,69827377872958),(1033,9445881522748867313852),(1034,77077507516117049700319382),(1035,69827176415287),(1036,1139536611148849264),(1037,1148557009576796348),(1038,2875675),(1039,9002961468658854166676),(1040,1153060609002873020),(1041,37782252628212985899728942),(1042,55529901023268),(1043,1139510773430599734),(1044,77380587606819239265419426),(1045,139102718148756),(1046,1787976885586771972),(1047,1153060609002676412),(1048,1098959678509465608),(1049,12282151059),(1050,8781695141206178586793),(1051,139100503318697),(1052,7010591510958125162646),(1053,1148522920622260386),(1054,134153573392532),(1055,9002893916863466864788),(1056,56631627382820),(1057,9445872431973909471252),(1058,950360688727212182),(1059,1139534415481462938),(1060,828762947891413043),(1061,140204712927420),(1062,572019281996005438),(1063,1144045712428294318),(1064,140754468831411),(1065,572008835561537558),(1066,101166009729078),(1067,69822679760934),(1068,33854018585810625662386222),(1069,13221101638),(1070,2089338270595511465460598718169106),(1071,1153061709319880926),(1072,463926290647785513),(1073,1139514621721690274),(1074,77077802650515278797258902),(1075,32989040255012),(1076,563012082606768164),(1077,137453853434066),(1078,9335097462319832735908),(1079,34088551882790),(1080,139100905914530),(1081,73751264222569753256050836),(1082,9224471039422762541239),(1083,508962286787174438),(1084,42041703717000056068013969209104719892),(1085,69827377856604),(1086,69822679785510),(1087,8855464076159572877366),(1088,633898146676441616215547707565),(1089,47832917008422),(1090,9445818464106941382829),(1091,1148555905367113890),(1092,68727664943149),(1093,62125158744072),(1094,38388007008284184792236081),(1095,8191178623127905386646),(1096,4698177577),(1097,68725651185684),(1098,38387896282777701094899756),(1099,563017029805252677),(1100,55528357437448),(1101,76473081337668846038171810),(1102,51132458647620),(1103,344406301666496353439742540221680511533183),(1104,67624193400852),(1105,60480052543575),(1106,563009333827764284),(1107,103915996954786),(1108,68725651431484),(1109,17114554578),(1110,92370050818182),(1111,9002839869819446468756),(1112,11275468809),(1113,9445872504003733766317),(1114,69825297104947),(1115,1013422079700615318),(1116,1153061709319880894),(1117,105007051751446),(1118,30240126844950),(1119,1044961022799282309),(1120,563017031214735452),(1121,1148555359906676919),(1122,454892702174330888),(1123,12617678995),(1124,936845491127328910),(1125,855785096552300595),(1126,8892267487367984693388),(1127,125908578107525),(1128,134154513055765),(1129,9002956971648175480882),(1130,55528894308390),(1131,1126034062429315219),(1132,140203706269883),(1133,14698381460),(1134,123709958054038),(1135,1135011022027194523),(1136,113260906021007),(1137,83018967040070),(1138,14496727109),(1139,1013428677844263111),(1140,59380406312996),(1141,9408924972110828724393),(1142,3221561382),(1143,495452589698629654),(1144,936845491261546632),(1145,572024230469492830),(1146,103365704056977),(1147,631419243840446821342454792354),(1148,8302007728900404797638),(1149,1013430327178879174),(1150,1153061709118447806),(1151,68726725271643),(1152,60480052568102),(1153,4685981961960171429950),(1154,1144046262788087982),(1155,103365704196244),(1156,38387490413869084560539692),(1157,27203708975707365268570116),(1158,8781695141208258961583),(1159,1080994217999040653),(1160,15053115169133661093947),(1161,563017031214735420),(1162,999912929481638033),(1163,68723436593188),(1164,572019281995948094),(1165,1148557009375576286),(1166,1040432681274720431),(1167,116004315774998),(1168,1080994217999171732),(1169,56631627538470),(1170,131398552535110),(1171,572025878461669447),(1172,131400163344478),(1173,9002956945262648246308),(1174,572013783363805225),(1175,846772399001321620),(1176,101717107957928),(1177,3689691126247949647876),(1178,56630687973398),(1179,563012082606833717),(1180,104463672131679),(1181,13355319304),(1182,572025879736934494),(1183,1022418282630906004),(1184,1085494519158849702),(1185,60480052453414),(1186,8191178622027722571921),(1187,1031425481885761669),(1188,1153061709118161007),(1189,1076461478293684399),(1190,122601385639958),(1191,109407715909714),(1192,8523726907),(1193,572025877991931983),(1194,828762946816958503),(1195,572019282331623472),(1196,1148555358832672879),(1197,131951059410985),(1198,999900284628361366),(1199,8892344050210917417096),(1200,56631627399206),(1201,62870636653088117823225992),(1202,9408970012502665863330),(1203,1071984270167023814),(1204,77078356151944722452848740),(1205,9445881505698315427862),(1206,43985162919943),(1207,9445881505701738938530),(1208,604183654879774629128886763668),(1209,9408924972111030050985),(1210,454896551270432809),(1211,140203907621009),(1212,563012082606710825),(1213,9261305965378909757502),(1214,8744693536429454794888),(1215,9408924975959052632247),(1216,563009333827960868),(1217,31131979875570177766735876),(1218,1153061709319749822),(1219,628946084029563746231822696614),(1220,314470925859524853243891081236),(1221,495452590638030889),(1222,1148517422460141730),(1223,828762948495523990),(1224,16980336855),(1225,14429888659),(1226,37480722248671019093557292),(1227,77380661294669605875671081),(1228,4161200147),(1229,1148550411634614455),(1230,131399223476272),(1231,47833453936695),(1232,9335151504962585165972),(1233,9445872475962495828130),(1234,463924642386993193),(1235,3221561380),(1236,11073355817),(1237,139102718148789),(1238,9445872508401712857236),(1239,69822679752751),(1240,247725470047715335),(1241,1144034165945630846),(1242,130299712094288),(1243,95119098388615),(1244,9371972879435973804068),(1245,454892702778163205),(1246,10182836927964131688452),(1247,134154512015381),(1248,563012082607079492),(1249,572025879736918076),(1250,15302434957),(1251,125358419968181),(1252,68725651243067),(1253,7674638264414590009479),(1254,68727664844845),(1255,508963389318750249),(1256,69827176046639),(1257,9002857884217284788372),(1258,88859811120683203371794438),(1259,30225285519868054475153412),(1260,30239858483222),(1261,8560329705974331129990),(1262,77078245444430635421286422),(1263,8389361723),(1264,9408979015306290381007),(1265,56631425687559),(1266,59380540940324),(1267,56631426277455),(1268,2751774756),(1269,105007051849766),(1270,77380661380308928101482672),(1271,59380540940356),(1272,55531578957860),(1273,968378385771675814),(1274,11207516196),(1275,1139544858291404964),(1276,68726724984891),(1277,51132660031496),(1278,8523595835),(1279,56631627014151),(1280,134154848600212),(1281,56628540153892),(1282,1153060609606975597),(1283,5369282601),(1284,463901001544704022),(1285,108312969494662),(1286,5132053815798190460114580356219030),(1287,1026940575633997924),(1288,77078319285472674971369662),(1289,55528558764037),(1290,91812442480648),(1291,8523251546600273789063),(1292,5839044627),(1293,105011884277854),(1294,14610325770565971460142),(1295,69826370846779),(1296,1148557009375469775),(1297,1085481321462112396),(1298,1148557008502694036),(1299,33853944789827131569438764),(1300,15053047628335000698926),(1301,222105241526313),(1302,8892375605650314944687),(1303,981902380337037398),(1304,1099003666021916840),(1305,4648863265240792809516),(1306,1148548762098712766),(1307,122060220711062),(1308,9335151509360161947810),(1309,55530034888709),(1310,62129655382077),(1311,936845489248256133),(1312,6912925715),(1313,60480052568151),(1314,13221019656),(1315,1026940575633998021),(1316,77380661366798129219485894),(1317,1148536114828992690),(1318,9408965499558397796542),(1319,68723033800724),(1320,76471347307691621823561876),(1321,9261364504478491115668),(1322,999917328869679127),(1323,8892267488467496321164),(1324,77077876451020516003250288),(1325,896315842521899142),(1326,77380661420845722727334094),(1327,77380661434356521609445582),(1328,69823657410009289765077124),(1329,112712559526033),(1330,1153061709319905485),(1331,1085481871150817420),(1332,140204713058479),(1333,9002677692397997654086),(1334,792713258406576263),(1335,1144046262788169902),(1336,47832446959624),(1337,1098981675319574692),(1338,68726255534157),(1339,130307430326404),(1340,56628540227631),(1341,463901001544548359),(1342,255033179546539802133392408580),(1343,56631426162767),(1344,14027382852),(1345,14462814868921438027822),(1346,1148538315999994054),(1347,8412683654553561759844),(1348,68727664902197),(1349,33853944789819433645621292),(1350,9335178535360469500129),(1351,122601385640006),(1352,1153060609606951141),(1353,130298906689604),(1354,117661771554950),(1355,1044961018638082117),(1356,62129319985231),(1357,56630687957060),(1358,9335178535359663800493),(1359,134155117035668),(1360,73753367372096930460377261),(1361,9003096605238333579428),(1362,824251100920053800),(1363,118761685827734),(1364,57430765657770606170251351),(1365,69520245219352135872135336),(1366,140752589668433),(1367,3468393257657849970692),(1368,134154915823685),(1369,134155519844500),(1370,972895730301067399),(1371,47834259308599),(1372,134154915823749),(1373,5132026579604397997276223379783825),(1374,1153061708514443439),(1375,5152326320672602221560673210802326),(1376,9408979012003527049364),(1377,1153054010859307153),(1378,1139543211977195665),(1379,1013423728363954326),(1380,9445881521099398504670),(1381,15101255888),(1382,9445881514501254799550),(1383,9445881516150522241214),(1384,9408879933364501004454),(1385,1153060609002479789),(1386,1153061708313141438),(1387,1153061708514320574),(1388,139105000063164),(1389,69827377741879),(1390,999917878962176135),(1391,4612240016713468903485),(1392,1040453574143393927),(1393,9335137996365948010660),(1394,1139543212782297220),(1395,91813382119446),(1396,8191322758109539254407),(1397,139104999669869),(1398,1130525566757953671),(1399,572025879736934462),(1400,140754602959056),(1401,10846928735012546469897),(1402,9003051565391419875492),(1403,69823015346224),(1404,1148541614736162970),(1405,112712559575185),(1406,69822679760918),(1407,69822679785494),(1408,1135039063399170237),(1409,62129789599785),(1410,68723033915428),(1411,1085480221950484616),(1412,1153060609002873013),(1413,77380144848956864486310063),(1414,69521425955105635693084806),(1415,69823915520293541906776200),(1416,1148518522240155798),(1417,4686035994158905786428),(1418,1139543212245655740),(1419,140204713058533),(1420,13503584177088541343783),(1421,139102718148804),(1422,140204713017569),(1423,6789226070776596316262),(1424,9003074083391569952901),(1425,1031424932129874068),(1426,5369266217),(1427,604186074244249544311061151885),(1428,9002857885317668872340),(1429,51682885427238),(1430,9408924944619749523601),(1431,112710277824657),(1432,1144046262788145329),(1433,51682885648403),(1434,1837528577726980174),(1435,9408924972660920205478),(1436,28715308981103267223625772),(1437,4949504701725126823706373920293032),(1438,118478530806414892184436742),(1439,1040457421293019305),(1440,99516138307731),(1441,1148557008301613246),(1442,77380661434355418943291554),(1443,423386197889835030),(1444,51682885484599),(1445,77380587633871624294744226),(1446,1139542659805069424),(1447,8560068465856640852101),(1448,73752924623204367514050724),(1449,756686660008181800),(1450,563000534513369133),(1451,131957436235919),(1452,391858251249393671),(1453,131399223705680),(1454,828762948495548566),(1455,567505785891438668),(1456,62129185644621),(1457,47832447107091),(1458,1139548161053663293),(1459,59928753053766),(1460,1153061705090981983),(1461,1130525566690705558),(1462,1004372544080191591),(1463,70126220951341721758015622),(1464,140202833797270),(1465,2832539046515035343003262739016952803115581566),(1466,13503584176538181550119),(1467,9003038044147713998980),(1468,8301732974134400450693),(1469,138005085454484),(1470,14496079893),(1471,936844941103079560),(1472,1148555359436914863),(1473,119860593524880),(1474,9408852905719624155286),(1475,1153054010859307213),(1476,62127776063527),(1477,139103322169540),(1478,68727664771117),(1479,69825901322327),(1480,69826371084375),(1481,572017629976780822),(1482,38386900045993434027507756),(1483,1013429776952729733),(1484,77380587633871627583324333),(1485,15235317908),(1486,27203708975711765798461486),(1487,30829305680793252013326340),(1488,2140029502323630850052),(1489,16322195845417701916852228),(1490,56631425810439),(1491,1071983720276615337),(1492,247606143699950350403966746630),(1493,17531416839961858464342022),(1494,572017631654699070),(1495,123159933731020),(1496,3320765255821304053764),(1497,463926292795285545),(1498,495452587550883862),(1499,454892702778335252),(1500,15906218132),(1501,51133331128396),(1502,572024230469533775),(1503,69824827506767),(1504,5152326319460466042388900714045460),(1505,9002857885317668872356),(1506,906210496653181138926179958844),(1507,77078245444448234050519202),(1508,115461875736709),(1509,1071983720074371111),(1510,504452641725202508),(1511,47832917008437),(1512,1062977070778040484),(1513,1071983720075411495),(1514,69827176546359),(1515,224855966539780),(1516,117661570228361),(1517,1148550411634647206),(1518,454892702644117512),(1519,1071984270166999175),(1520,139105000063037),(1521,47832447131668),(1522,71939609680763667063554182),(1523,463904850171043881),(1524,463901001410486280),(1525,283753167957860360),(1526,143617668984422448746939432964),(1527,56631426146372),(1528,77078245372373043128402000),(1529,37783101318059662709833774),(1530,463922444504588329),(1531,62129655382057),(1532,1071984270166507591),(1533,62126568210473),(1534,62126568210477),(1535,391851654179504150),(1536,47833453879334),(1537,1099001468743729300),(1538,423386199232012307),(1539,68726724976693),(1540,15101255830),(1541,7342691439533838475398),(1542,15101255863),(1543,11207573545),(1544,4095641094161963606038),(1545,1153061708313141311),(1546,27204041026120539034501124),(1547,810717210481180724),(1548,55528894341140),(1549,1153061709319823535),(1550,139103322169477),(1551,3320765255824324354092),(1552,8389492795),(1553,1139548160517439667),(1554,14610393325660497461292),(1555,8560329705973257527431),(1556,855784546662424742),(1557,9261094287949012394078),(1558,118478493701241618152095750),(1559,62129655373895),(1560,29140078329876),(1561,56630687809591),(1562,29140078370836),(1563,1837538475210555468),(1564,490917101146767368),(1565,7305658333200229924999),(1566,69825297096763),(1567,1148550411634647238),(1568,1139536058506838070),(1569,3763586205431351590988),(1570,1783487578738401321),(1571,77380661434350473757720630),(1572,141304359002224),(1573,104465954168995),(1574,495452588557656105),(1575,1157564204535644212),(1576,9445872508951535845545),(1577,1157564204669861942),(1578,5192928284428645734138162731270306),(1579,9003096605238333579460),(1580,47834259185671),(1581,981897982156111924),(1582,855785096552431751),(1583,567505785891422279),(1584,222105577119788),(1585,567505786092765260),(1586,69827377356839),(1587,981897982156128310),(1588,8781474434036165558417),(1589,77380587606848379947843767),(1590,9335065933271196893238),(1591,9298172442926566744188),(1592,38084668604601675463188524),(1593,1035947774888738918),(1594,109407246106646),(1595,574474000446768720772995268740),(1596,981897982156013608),(1597,5132046386949029117389278486651042),(1598,1139506374780403860),(1599,88859848212345678522023959),(1600,7231862348606625349765),(1601,68726725247029),(1602,67623992074276),(1603,247606748421128088847904817158),(1604,222105442885678),(1605,8412539539365485903972),(1606,563000534983155748),(1607,633901773896676373164203974878),(1608,626473226745220430660149346449),(1609,9335092925730896642102),(1610,1153061707239112815),(1611,1040457421158785193),(1612,90716622331972),(1613,76470793770247126453911685),(1614,792729751416569992),(1615,69217755492009345446109236),(1616,1085469776657326242),(1617,95669055668379),(1618,1139506374109200529),(1619,14315123785353289572356),(1620,77075810226492934210363412),(1621,9408852879875328360488),(1622,105015642783906),(1623,73753182891143743202107565),(1624,6752319077325906935860),(1625,140202766753996),(1626,1157565307067269232),(1627,1148541065248751820),(1628,1148557008570155120),(1629,10847144917140509089798),(1630,130298906689572),(1631,8523251547150365376681),(1632,1022421581367271590),(1633,855785096552456327),(1634,224859053506566),(1635,123157584470148),(1636,9372081028507046232272),(1637,572024230469156911),(1638,626471411400879405884952092834),(1639,51132458631176),(1640,76775645023141753464930473),(1641,72846525433434467273851046),(1642,490925348289396781),(1643,1819524076835577909),(1644,1819524076835553324),(1645,1153054010859307215),(1646,1139543211977195727),(1647,69827176136751),(1648,572019282331172911),(1649,88255274419400942389723140),(1650,76775645027646455489609894),(1651,8855513642150263242906),(1652,9335097462319832473769),(1653,8892375605650314879142),(1654,1139543211977146513),(1655,139104395993295),(1656,9408979022454122643681),(1657,1139548160853319905),(1658,9335137994716478775460),(1659,1153060608197116066),(1660,1148555359906676911),(1661,1044962122310926447),(1662,70126220951315329720467518),(1663,70126220762169095992148113),(1664,572024230469533743),(1665,21103969166862463760612204384528441350),(1666,9408979020801432281250),(1667,14942871586294475145220),(1668,999903583565627533),(1669,1026919682631049351),(1670,62129655373872),(1671,52894267924096489921495044),(1672,8597119588787312271502),(1673,9002826357370961297556),(1674,140204511453359),(1675,9335137995816191828137),(1676,69826572550191),(1677,5838635015),(1678,572019281996062807),(1679,9408915964910768808070),(1680,77078245453459833969164438),(1681,4649088465565542613040),(1682,38084668604601672442888196),(1683,1135007721545826428),(1684,1135039063399039124),(1685,1040432131183337622),(1687,1044962122512277637),(1688,14698053772),(1689,255033179546521786635035754500),(1691,837766848812695697),(1692,4685756745689214271492),(1693,77380587588826830787068052),(1694,2324537475457372700676),(1695,9408979022453115568290),(1696,9933258813),(1697,596757225156310956348273868950),(1698,60480052453383),(1699,9445872513900344623266),(1700,2515298598551167508531403343396908),(1701,140752589545671),(1702,117661570228367),(1703,8302039249149591207990),(1704,8818399452329718177942),(1705,77078356138431724748464290),(1706,631419546256495266526410383522),(1707,9445872510601608413346),(1708,5192923329948073403047622707962018),(1710,1085481871150817416),(1711,5192923326320926995802115993428130),(1712,8191178622027722571918),(1713,1126021967331868859),(1714,42540184500298837219543457506650243222),(1715,1040455773099253903),(1716,38387896242240906133602348),(1717,14905230449475850674213),(1719,8523224525002107011222),(1720,2250741493062791380996),(1721,1153060609606852813),(1722,5192923329947888935605785563857064),(1723,6789226075725002752162),(1724,1153061709118447679),(1725,77380587633871627583520977),(1726,2515298598551167508531403343364137),(1728,108307734142983),(1729,9408884439714383716527),(1730,270245118056177705),(1731,76473118411300428192227490),(1732,69824827285557),(1733,1130507972356915350),(1734,77380661434358721370898594),(1735,122060489080982),(1736,238718270792957957),(1737,1153045214564835473),(1738,8818584116408188526726),(1739,2854842513474000280329566383196065650500247714),(1740,9371770231199187894398),(1741,1085495069048594558),(1742,124809201172684),(1743,140754468757692),(1744,631419546256301607894142754978),(1745,631419546256306113692793381026),(1747,30225322444884697820577798),(1748,347130056044206347990163706845502266220598),(1749,98414813962262),(1750,42540427918934617317766145566670512290),(1751,29139474219027),(1752,3726512548007116963846),(1753,51682885648391),(1754,6752319061932744146996),(1755,626471413245770012429722747048),(1756,73752998275061127786651796),(1757,1013431976446255249),(1758,16980312211),(1760,118760410488965),(1761,1040432681274671254),(1762,12617654405),(1763,68007648936645620202012805),(1764,1013423728363749521),(1765,8523233532201361793186),(1767,141304224686206),(1768,1139536614974398628),(1769,62127776047141),(1771,860289795288826018),(1774,62129789829197),(1777,9335151511562809213061),(1778,9334813692656918528133)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739385,get4 s2739385 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739385 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9220f4cc891b61 0x23c0f482670ace 0x199c34b8675034a 0x2d942cf408f8cda) (w 0xdcc1cb835312f6 0x1074146844b0552 0x8403181a5811e 0x10be4c4825d020e)) (q (w 0x41c25880af1781 0x4a402f8b1b0266 0x154c11981f106e2 0xcb41668cad044e) (w 0x2512166c5df0f9a 0x13f625784b112fa 0x28402a8d67130d 0x7bc27e81470036))) (q (q (w 0x110416682df03da 0x17743e685150362 0x29dc58d84af053a 0x189c6f185df0a26) (w 0xaac185815b0c56 0x42414385d90552 0x143a084c5130a2a 0xdcc1cb8353133a)) (q (w 0x1074146844b0552 0x41c0b78063011e 0x3064196898904ba 0x1d2c39f82e107ce) (w 0x4240ab81590ea6 0x14540d881c509de 0x912084c7cd0a26 0xdcc1cb835312f6)))) (q (q (q (w 0x1074146844b0552 0x9161f384ef011e 0xcdc12ec34f1b61 0x1a403181a5059b) (w 0xb344bd41a587ce 0x1b8c1ac85e100c6 0x36c227ec35d06b6 0x21c438c823700c6)) (q (w 0x35c6f18c9b0616 0x3bc07a81b109fa 0x69439f44fd80be 0x69608384ef0e96) (w 0x1bac37180630489 0xc2c1a780211bc6 0x13f414382a90556 0x41c02f822d034a))) (q (q (w 0x42406e80f501de 0x144c28a81c50f9a 0x10ba010c5ad0362 0x4261f38c1909de) (w 0x25120d2c34f0551 0x29dc4db8b1b095e 0x378c31586270e0a 0x2a2116c8330e56)) (q (w 0x26409f81ef023e 0x21c41a2883904e6 0x2aec2ec85df045a 0x8b639585130a2a) (w 0x41c382805f1bc9 0x8b406e80f501de 0x17942d680210e1e 0x16b4289851510f2))))) (q (q (q (q (w 0x106c2394021826e 0xe9c2958ddc826f 0xd94412422d9722 0x8b2122c16f1376) (w 0x5ac338877f0ace 0x8b615482ad051a 0x1f8420d8b610d7d 0xf1c1b8442f8892)) (q (w 0x2d406b86fa88e7 0x42404781b31926 0x13bc0838063059a 0xf9c3c28245038a) (w 0x144c2f28cf10f1e 0x262227ec5150f16 0x13f407080e51a72 0x1e2c2f28cf10f1e))) (q (q (w 0x1e1460c82450a2a 0x1bea27ec7830a26 0xc2c0d980b51bc6 0xb341168109011e) (w 0x13bc034806307ce 0x1e143c58107038a 0x1c442d38cf10f1e 0x23e27e85e50e5e)) (q (w 0x170c1468ccb1ae1 0x2d615682ab069e 0x7dc1ab80d118f9 0x2d40ad84e919fe) (w 0x33a46978da90f1e 0x1a4031808f098a 0x17c38885a70f16 0x13f42f2872f020e)))) (q (q (q (w 0x123c2638c66811f 0x1e2c6368cef04fe 0x1c4433686831312 0x306407280e1048a) (w 0x126c62a40b58f0a 0x7e2084c5fd0ca6 0x142428583011662 0x11fc085813683ef)) (q (w 0x1a1c36686bb172a 0x34642cf8c8907fe 0xc341a9862b0a4e 0x42e305830b0626) (w 0x7da09bc0d10df5 0x4dc64941f78882 0x131406e81f70366 0x4243c780b51a5e))) (q (q (w 0x13f4047872f0bca 0x4243c780b50ea2 0x13f42f2872f011e 0x8417287830ed6) (w 0x1bc61d40218b5a 0x20ec14d82e0811f 0x4de14582a8816b 0x15741968cc10a1d)) (q (w 0x113440687df06e6 0x340c53841f78892 0x267c1bd82cb01d2 0x267a0fcc0e70fd6) (w 0x39c5c9855d17f2 0x145423fc0e715ce 0xcd40fc877909fb 0x7e60e284ef1b12)))))) (q (q (q (q (q (w 0xa24163834f0f35 0x4243b8452b81ce 0x169e3be85e50e56 0x7e601081f90a56) (w 0x1d522d6c0d10e09 0x840fc852b17c6 0x44c57d85568043 0x9e413982111472)) (q (w 0x186e06888c683f3 0x351a180c3010b15 0x2e5c1b846758bca 0x20961e383e90826) (w 0x21e60aa81ad1aad 0x231e2ea85ef19f9 0x168c0fa8bd90a19 0x145425c8cdd0b56))) (q (q (w 0x4c65084c68b47 0x10f42ba838d148e 0x18042ff85090a16 0x14542f285d50bae) (w 0x291c1f5850e8b57 0xca41e3882500ae 0x17fc21e89ad0972 0x17542eb8601104b)) (q (w 0x132406384810bca 0x132424085e5191e 0x168c685838c92f7 0x145425c8cd319ba) (w 0x189c31182310b47 0x11044bd88790b56 0x132424085e5018e 0x17542eb882492f7)))) (q (q (q (w 0x17944d68d7b0642 0x541c648258972 0xda428583e912fb 0x18042ff843d00ae) (w 0x144c26285e50bae 0x2dbc02c8abe930f 0x267628984c5167e 0x33ec2cb49bb8f16)) (q (w 0x149c19080571376 0xfec4c386270c46 0x22cc2f2862f0972 0x25f24c3c513098a) (w 0xda4285850907e2 0x18042ff843d00ae 0x144c26285e50bae 0x261e4c3882492fb))) (q (q (w 0x26ee3c2873f1b59 0x11044c385150ea2 0x12042f28021018e 0x1e4a4bdc02112f6) (w 0x118c3cc4a3998ea 0x3d454a4a778882 0x9d42bb8d430b76 0x35640eb8d570652)) (q (w 0x75e0d885e50a2a 0x144c6978cc7059d 0x1e0c39d81d714ee 0x18bc063844112f6) (w 0x24a433142cf8042 0x286c2ea85d90bde 0x253c28746638bde 0x18d4557855d0836))))) (q (q (q (q (w 0x126463383e70772 0x17bc2ff86630f16 0x3fc22449298baa 0xf344a7c43d0832) (w 0x15c49486230f2e 0x20944d683290642 0xc8606385e50196 0x2e9c1b9855d101d)) (q (w 0x12646a7480f967e 0x261c4be8d73101e 0xc8428984c51166 0xc862208021018e) (w 0x123c1db81d718cd 0x189c1948cef0b46 0x17942d586230a8e 0xc8443c87510882))) (q (q (w 0xc862f28021018e 0x1cec0eb880f14ed 0x31c22083210f06 0x226a167c2cf0042) (w 0xc2c3b687570e4e 0x247469d4321935a 0xd7c19087850e7e 0x323c2eb85d9087a)) (q (w 0x247467b45a38bca 0x2c942d5c7270eae 0xd7c25c83fb0ea3 0x17942eb85d9087a) (w 0x165c11b8b4c90f3 0x172c2fc86310d3e 0x130c4ea82a302ba 0x199433686670d22)))) (q (q (q (w 0x16ac503806d06f6 0x32c27785df0832 0x1d5a261c4c90192 0x1d4459281571abe) (w 0x130c21e835f09be 0x188c29386270882 0xfec2f280c710f2 0x31c2d184810972)) (q (w 0x291c21e44c38902 0x137e2f285d70bfe 0x16ae3938c7b0ead 0x18c60b288e9054d) (w 0x149c2d489bb0b56 0x137c31386230616 0x17945c38cef0972 0x130c2d4c5e51b6e))) (q (q (w 0x8406384410902 0x3740fb44c385d2 0x1d5c4388dc3036e 0x28322d5c3290e4e) (w 0xc8409887850e7e 0x187c21e835f079e 0x17942eb85d909be 0xc8624c89ad0652)) (q (w 0x4044fe816507ed 0x11243c5878501ca 0x10f409884191b86 0x188c3cb83cd07a2) (w 0x179427785ab0642 0x168c06389ad0652 0xd7c4a74321818e 0x12e41fd80c7164a))))))) (q (q (q (q (q (q (w 0x21e431385e50b56 0xd5a1fbc5e5018e 0xda41db80150032 0x3746b7461f86de) (w 0x2e6422483b718ce 0x10f42eb84191ae6 0x179424c848f0c3e 0xc8406383f70ea3)) (q (w 0x31e42d5882e8643 0x10f41e7813087ef 0x17942eb84df1856 0x16ae1ad843c89bf) (w 0x540078a470032 0xd7c3b64797876e 0x175c26f843d0f0a 0x151c41786230616))) (q (q (w 0x126424783f70f2e 0x31c22085a90bca 0xfde2f28db70042 0x2f9226fc1b71aad) (w 0x370c67785dd01ea 0x15dc0db8201123a 0x130c1fb83208b53 0x2112190c02105d2)) (q (w 0x1e64368818f198e 0x9bc23188ed1056 0x31ac3ae80c70f6a 0xb3c17483210f06) (w 0xb3e2f280210882 0x189c06e83291b85 0x137a190c66303ee 0x27145cd43f782aa)))) (q (q (q (w 0x24c1c6858b0a1e 0x6c468880b30136 0xe82261c1ed03de 0x137e1fd84b111ca) (w 0xd7c1b98b9b0f25 0x2e6a417c3a1073e 0xdec5b7839d06be 0xffc1d38671007a)) (q (w 0x3052422c441105e 0x21e61d0839f06c2 0x18ac44dc37116f5 0x378c490812b0116) (w 0x22ce2f2887118fa 0x2440d0837b0095 0xe9c33b86990ce2 0x2dfc38c887907fe))) (q (q (w 0x22ca025c1c5046e 0x7bc02584c30e16 0x137c2778441108a 0x267424284830123) (w 0x68624084410c5e 0x344403780ef18ed 0x9cc5bf8945147e 0x1c7c45982010132)) (q (w 0x41426f81a10e96 0x32406580c701fe 0x11043178481133a 0x3bc64d86ea8343) (w 0x17c38f894501ea 0x19e438f44c38e96 0x7b40ac80911166 0x157459f850d0a1e))))) (q (q (q (q (w 0x203420d837307be 0x3fc0828449089a 0x18bc0d880c90196 0xf7c50e4091818e) (w 0x19de226880d0fc2 0xd5a048c1a10121 0x177c14e843d005e 0xd1448e804b1986)) (q (w 0x6862f284ef1166 0x19c42f0837b123d 0xffc09383a70c3a 0x1cfc6258879025e) (w 0x6840ab8159163e 0x13bc07f810509be 0x120c2f280c90196 0x1104240899d090a))) (q (q (w 0x1c7a097c0c70c5e 0x1bac21e802f16fe 0x330c2ef829d09be 0x8041a2891d0986) (w 0x1794097874b1166 0x18bc2208481133a 0x22ca097c091018e 0xb7c58f8201044a)) (q (w 0x4bc0fb80dd1b86 0x18bc06384ef0122 0x10945bb40918362 0x1c405786fb0106) (w 0x12c04c827300de 0x22cc08284df0e22 0x179406480cb018e 0x121424180ff0e5e)))) (q (q (q (w 0xdcc1fc404b8f16 0x51400c844b04b6 0xa9c08881170b92 0x2bc0ad86fb0106) (w 0x2dfc1398cff00de 0x42c26f87110132 0x179406480c7020a 0x25f463e84850902)) (q (w 0x13142898d2f19d2 0x31c27784410096 0x12e3c580ff0e5e 0x15743c285130a19) (w 0x1134406842f06e6 0x3fc649804b07ce 0x31c04882e50f16 0xb3c317865d0196))) (q (q (w 0x3654285404b8042 0x25742ee87e301ea 0x172048c1b7123a 0xe1c05081bb01ea) (w 0x20430f835700ee 0x4ac30d843d010e 0x21c463e85d70bfe 0xd5a050c5e50612)) (q (w 0xa7407a843d06de 0x28448e895d0bbe 0xa941aa40a18bca 0x9bc082832d03a6) (w 0x22ca097c7271896 0x246050851d0122 0x22ca050c12f0e95 0x10dc2ef861f123a)))))) (q (q (q (q (q (w 0x12bc24c848f1056 0x1104050812f8122 0x84317865d018e 0xf0c2cc40a185d2) (w 0x1f840328633172a 0xcc4341869f0cda 0xa940ae8355066e 0x3fc137810503a6)) (q (w 0x32c050878b0eae 0x12c16780210192 0x21c407a889e8097 0x20ac2ed8ceb16de) (w 0x6c428a85e508c6 0x2752050c73b0882 0xc2434887af02ca 0x106401f891d0cca))) (q (q (w 0x20ac1af85d70bbe 0x1104231806d086e 0x6863ae873b09de 0x195c62980a105d2) (w 0x32c063804b0b1e 0x12e16780210192 0xd9a050c6651859 0xeec1ce41f78d66)) (q (w 0x130e4ce8824859f 0x10f409885df1a55 0x22cc31183cd07a2 0x12043f7880f0cc6) (w 0x18bc22081b10986 0xc82261c5e50e56 0x2441378481181e 0x1de426182e90eaa)))) (q (q (q (w 0x1cac01080c70882 0xc86025876b0bca 0x355c0eb82e90b51 0x1cac220832103af) (w 0x1dc4025876b0bca 0x1bc6da43218096 0x2645bf8945147e 0x41426f870f04e6)) (q (w 0x22cc100872b018e 0x130e063872b133a 0x177c10081311419 0x20ac45983cf079a) (w 0x12bc3f7880f086e 0x31c22084c30902 0x12be2f2872b0c5e 0x197425782e9025d))) (q (q (w 0x18bc01080c70882 0xc84025876b0e56 0x12bc2c78c4e895f 0x1f7a025c04b0642) (w 0x19dc4068449048e 0x12be211886a8643 0x9426a44c38bfe 0x2e7c3b982d1004e)) (q (w 0x120c28985c7051e 0xb1c16580e91996 0x1fb423f83e706f6 0xcd43f584ef133e) (w 0x33226ac1c501ce 0xb2c074801f032a 0x1de426a875504de 0x13f226ac33501ce))))) (q (q (q (q (w 0x226434d45a9866a 0x1dcc2b6806d0dee 0x1214288828f0322 0x11fc16382cb1726) (w 0x163c2d487550fda 0x13bc6c4833509aa 0x12e02580e70042 0x5260b2815d0291)) (q (w 0x32246e2861b1a0d 0xdd435f44d58616 0x11343f0841b16c2 0x187624085a98892) (w 0x31043cc8463104a 0x2112331c4410a26 0x12e424084490836 0x19de41783fb07fa))) (q (q (w 0x1ee438b8c1b1949 0x198e33186770e76 0x252c037829d0dd1 0x19e451f80b11a22) (w 0x22cc139809909be 0x6c432987530e46 0x16044ee46778a26 0xd244158ca50832)) (q (w 0x1cec23187170bfa 0x110433b86998cba 0x211423289b28cef 0x2bc1fe85830106) (w 0x26441784df0cf2 0x1d4c3918ca504e6 0x19dc34c81b10ca6 0x1d42331c4410cc6)))) (q (q (q (w 0x24622080910902 0x24433bc7cd0ea5 0x1ee460d8cf68123 0x168a048c0910e76) (w 0x31043cc84630c3a 0x8406384410122 0x1d4c097409185d2 0xba404881a10ca6)) (q (w 0x31c22081050cc6 0x8406480cb0096 0x3244041889a8123 0x4be2f2812b1b8a) (w 0x1cbc3c781090f05 0x2462f2804b0122 0x1f543da86210f15 0x2420d0c5e50e96))) (q (q (w 0x8402581a101fe 0x52614481488123 0x2e7c5ac837b1061 0x4141a782a70292) (w 0xb2406480cb018e 0xccc197828901ce 0x13bc2f281a1979e 0x19d2048c0910042)) (q (w 0x622d1c5fd1836 0x17940eb4117822e 0x75c0d0878e83af 0x17943a984ef0882) (w 0x12c01080911b9e 0x151c24687968343 0x2c745648a21162e 0x373c06381a10bfa)))))))) (q (q (q (q (q (q (q (w 0x12c01080910bca 0x1cec2d187b88043 0x12c0488dcf0042 0x2462ae88c28043) (w 0x12e010804b0b4d 0x686019802f0155 0xb442cc41d786e2 0xcdc19883510c66)) (q (w 0x143c0ef85068b47 0x106c22441df8baa 0x14cc61245a78906 0x31141ff859f0b3a) (w 0x1074602461d8d7e 0xcec0c8886e8c43 0x106c3f0861c8cc7 0x24c05546998892))) (q (q (w 0x1d4607589b08e17 0x18c23ccc8e912e9 0x2a4431187af0a4e 0x210c4df876c8fbf) (w 0x2df415647e18bca 0x28a23f6c1650eda 0x178c55147ef87ca 0x203e1448974901b)) (q (w 0x28222fdc1ff0bf5 0xfbc1c648258512 0x4c0aa81590a1e 0x15042888b3a905f) (w 0x21162e284469063 0x24aa44dc0e71049 0xe9a44fc4190b8a 0x108c2f048e98836)))) (q (q (q (w 0x55c0ac83b7123b 0x17f41a58b4a923f 0x31442ff861e9253 0x70c3d8492b9522) (w 0x70e3b8875d0f5e 0x17943f085d70fbd 0x1d661af87588fbf 0x18a42eb8527087a)) (q (w 0x1f7c4a7c30b0c4e 0x1f7e2f28843018e 0x2a324aecd1b0efd 0x25d42eb85c7197a) (w 0x253c0b285e50fc2 0x210e2f28843018e 0x1e7c5218669140d 0x1dcc3aa85190eea))) (q (q (w 0x25ee421873e8cd3 0x179421e80c7056d 0x33741fa85b8856f 0x16c421e49878806) (w 0x130a4cec4eb0b63 0x1eea4d6c769091a 0x1f0a4d8c7851136 0x17944d6884312d2)) (q (w 0x26b62468ac892d3 0x26ee507884318f1 0x27163e188430ed1 0x151c4b489bb1442) (w 0x25a43fb89c492d3 0x26ee4e2877c92d3 0xadc4e2c35f1121 0x1da43e58a0986f2))))) (q (q (q (q (w 0x17946db8b170efa 0x135a506ca910bae 0x355a50dc16706ca 0x28762f2873b14d2) (w 0x33a46508b0b0421 0x145c2a085d50c02 0x5ac122895c9453 0x2af4108495d855a)) (q (w 0x108c2468af905fa 0x15ec1d9864c948f 0x123457c82fd0422 0x147c33642fd8846) (w 0x1794523881a8767 0x3414633457b8f2a 0x1794532881b0af6 0x291e247886a8af7))) (q (q (w 0x1f2a53bc5ff0846 0x16e428a855d1486 0x2a343008ca1098e 0x29dc4d985470812) (w 0x131e2f2857b0f86 0x19322bdcb9f0591 0x28a44954a959252 0x28a65b488ee9257)) (q (w 0x2aee0cb83791801 0x10f420c894d1309 0x2f3c3cd832d018e 0x32524c2c0e70bca) (w 0x39c4cf88ef065a 0x2afe4ad89a6957b 0x2782573c3b706b5 0x32c12249e1892e)))) (q (q (q (w 0x268e56989a295f3 0x39c55e84810899 0x2bee39c8770957b 0x283a585c32d16d1) (w 0x19b258fc4a90942 0xa340138a2b00c2 0x1db415685c90516 0x253a3b6c16512ea)) (q (w 0x1da420b8975018e 0x11624a7c2890bca 0x15ac598c9ff0b92 0x248c521862d0fb2) (w 0x1f7c3ae4b3b93fa 0x1dca3efcafb0f5e 0x149c3cc4b4d8e72 0x179431387f70616))) (q (q (w 0x362a3ccc5fd02ca 0xde44484b65831e 0x2dde13b821096d3 0xa7c4188a090f61) (w 0x2a442eb875d0bca 0xb82418cafb0fbe 0xcb419a8783198e 0x1f7c418882096fb)) (q (w 0x1de43cc87d48fbf 0x88c14047998f7e 0x166419689488503 0xc2c3fb852706aa) (w 0x1ed43dc826f0bfa 0x35d23fbc75d0fbe 0x13bc4ab85270a36 0x175c50248218bca)))))) (q (q (q (q (q (w 0x18c62f287e10c62 0x1ebc02588210f61 0x1ce419487710c62 0x1ed413787f70616) (w 0x1ec2318c75d0fbe 0x20043dc47e18096 0x1f823fbc6310bca 0x9bc3fb852712ae)) (q (w 0x1f7c14f875d0f6a 0x18c439c86290ee2 0x1f7e06c8a248c63 0x1ff23f0c92115b1) (w 0x1d023fbc56106fe 0x25642cc47418126 0x179406c89a09003 0x5944fb877c9043))) (q (q (w 0x15b2418c5e502b6 0x1aca490c635048e 0x2ac41ce49598cc2 0x26863ec83790832) (w 0xde42e28c7f0899 0x63c45d4a058fb2 0x289600a835a9177 0x18b2558c55f1721)) (q (w 0x90c5414b9981ba 0x2a0e52189230d52 0xe7c1cd802306cd 0x2f961bc8abc9783) (w 0x2fe606580c90ce1 0x3644d58713086d 0x19446c64c0188c6 0x30560d48678980b)))) (q (q (q (w 0x13440ad835f107d 0x1794315852713ca 0x3bc6cc44d18982 0x306e6568cc2907f) (w 0xc7c14b87130bc1 0x322a389c5fd1aaa 0x268c65688391986 0xd6a4d1c2e315a6)) (q (w 0x21843b84ad381ea 0x1ec43ae87830f5e 0x253e4a787c290c3 0x1dac3ba8bb30ee5) (w 0x2bfc4a74bb38eaa 0x1d5c1bc80e7157a 0x210c4d8494f8ec2 0x218432b8bb3129e))) (q (q (w 0xde43658dce90c3 0x1ec4318875d0f06 0xde419a899e8d97 0x2ece3b087571363) (w 0x1b2c612c6570e71 0xadc62d486190c2 0x261c25c861f0812 0x2bdc40b82610902)) (q (w 0x17bc32b86290616 0x150454685d70bfe 0x28243b542b78bca 0x283415b87570f0e) (w 0x150454685d70cae 0x2c2436588610bca 0xade43086cb0cae 0xe7c365c3bb1799))))) (q (q (q (q (w 0x12142418861873a 0x118c03689a1130f 0x163c2f2844106f2 0x28263ae86311b9e) (w 0xe741af80d9086d 0x28361bc846300da 0x1e5a504ca090f61 0x12042618b8719ba)) (q (w 0x25a44ae8b3b018e 0x1d5432b85e50616 0x1d7c52189230486 0x15242ec8d769613) (w 0x63c58486290c4e 0x1c9c3b0875f1246 0xba432b82c10bca 0x2182584ca09056e))) (q (q (w 0x1f642e2841b14fe 0x1b45038861930e 0x195c2c7896906f2 0x305c198898292d3) (w 0x2244130836506aa 0x1b452089611132 0x25a43cf87730cd2 0x2c2432b82c10c16)) (q (w 0x25a61858a09056e 0x195c3ba88430f75 0x35944c38b989677 0x283c1bc806d0806) (w 0x195c2c7884312f6 0x8441258d769087 0x26ec421872b0cd2 0x15242ec86010bfe)))) (q (q (q (w 0x18a440d86270a8e 0x14645848b3b12d2 0xadc17486570bca 0x32bc4ce42b79412) (w 0x1464677861e8a33 0x33cc2ea85d70bfe 0x179415b8541162a 0x19c448842b79412)) (q (w 0x22641b28a7f1306 0xeec26086c91246 0x195c39c82b68cd3 0x2f844ba42b79412) (w 0x149c2968a1b0976 0x1ebc0e188770982 0x70e3b8875d0f62 0xccc197806b0291))) (q (q (w 0x2f9c5f48b63039a 0x3304274406b832e 0x63c1af815b0692 0x23b45b482e903a6) (w 0x70c035878300da 0x1d7413785e50ee2 0x1ed4318865d0bfa 0x283415b851b0f62)) (q (w 0x1ae22087b10eba 0x5263058abd1955 0x6641d38cc50311 0xf9c45184fb097e) (w 0x2904503835f0776 0x157c5c8837916d2 0x1e545a2894e8313 0x347452187690aba))))))) (q (q (q (q (q (q (w 0x1c9c3aa87650ebe 0x19a43cc41c3856e 0x59460b46318f7e 0x19c435c83671a3a) (w 0x7440e981990052 0x281c1dd863104de 0x2aec0368a4116d2 0xadc0e1860b06f2)) (q (w 0x37435841c38e72 0x228c47784fb0b7e 0x5243b48bb30abe 0x1f520a4c3790eca) (w 0xde43c587cd10c2 0x6640b189328c63 0x62447681d3182e 0x281c1dd863104de))) (q (q (w 0x52455d806d16d2 0x146c30583791482 0x1ac0e182e90992 0x2f5c35c4149856e) (w 0x52639c81488313 0x1d943af842b0ed1 0x2da43348a068387 0x1efc3ea8a4100da)) (q (w 0x74a334c3790386 0x9bc3e1806d1062 0x194c1bc81c30cd2 0x1ac615b806b0292) (w 0xefc4ca821d134d 0xf9c4ab8b031722 0x9bc358855f1a3a 0x182c1bc81c30cd2)))) (q (q (q (w 0x1ac0a48653056e 0x16741df86a88387 0x67c136869112ae 0xcc419b83351756) (w 0x2e442df80450fca 0x157c45188ef09f6 0xde43b2876907ce 0x66401489328cd3)) (q (w 0x281c47681d307fe 0xde4520806d16d2 0x13243ea86b184de 0x1b43188a068f33) (w 0x19a43cc892d06f2 0x194c33486b10ca6 0xadc0a481c30992 0x20843ba414980d6))) (q (q (w 0x1eec03681d302ca 0x5243b087c704de 0xfec57841c3856e 0x2c74329852717ee) (w 0x2fdc54b8b248c63 0x2e5406e86988cd3 0xcb4198833705be 0x120c615469987ce)) (q (w 0x3845eb810b074e 0xd54152810701ba 0x5746c487870d32 0xf9c174877502c6) (w 0x42e3b0806d04de 0x187c639854d09cd 0x27da34cc499091e 0xffc08586b18bca))))) (q (q (q (q (w 0x74c0c7815b0cd2 0x18c43e5806d11da 0x1d843e3826f0386 0x179428d806b0292) (w 0x24a45a1406b856e 0x171c3c4410b8ca6 0x70e21188aa8293 0x1cec1848d15196d)) (q (w 0x3d417042b78bfa 0x19a63cf8abc8c63 0x1e6652186330c59 0x14f64f7853d0735) (w 0x20c620d8b6116bd 0x248c161862d126a 0xb0e19a87d50fee 0x247a421c5e519e1))) (q (q (w 0x21863a985fd14ca 0x13041bc8c7f0f31 0x244610a895690ef 0x24ce6e78a1d0f71) (w 0x1a444d080690cc9 0x1e6443b863313fe 0x11042318a411486 0x25a606b843c929f)) (q (w 0x18d41c085c308b1 0xcdc19889010ffa 0x1134598844688b3 0x34c528497b89e6) (w 0x331c38189879072 0x1cec17187e71986 0x7144d8894e932b 0x78c63f494f8bca)))) (q (q (q (w 0x2ae420c893513fe 0x26761bc84c1003a 0xb8429e82131959 0x10e421b85df06be) (w 0x91426a87168a7b 0x331c29e80c712ba 0x15a4241818f133a 0x290c38e89230ad6)) (q (w 0x110423183791482 0x13564d887830e76 0x114c4ff80e11741 0x27f445a88530ad6) (w 0x14f645a873d0c76 0x7142f2860b09a9 0x333226ac94f0b1e 0x1cec2f28995068a))) (q (q (w 0x1cf426a87708e7b 0x1ebc49989b10f06 0x114c520885c89ab 0x19a43be48538512) (w 0xcbc429885d984a 0x1e2403584d50cae 0x19dc39748538982 0x195c67784c68cef)) (q (w 0x13544298677098f 0x2f3c42e485380d6 0x214c03584d50cae 0x131c2f2886090a7) (w 0x135432b8cef10a6 0xbf4263485380d6 0x206c3ca8773141e 0x1cfc3e18c2514ca)))))) (q (q (q (q (q (w 0x195c2f28cef10a6 0x34e217ec06b09aa 0x11243f8841d08a6 0x19b407f81e8898f) (w 0xe0426380e10f2b 0x26c422c897b09f2 0x116619b83310982 0xb32263c6331485)) (q (w 0x131c22c80010196 0x10242618b82859b 0x12045628cdd0972 0x116616686570a7a) (w 0x1e6443b89ff03c5 0x1a451d41e39482 0x7141bc81e3098f 0x1204562870e83c7))) (q (q (w 0x78c32b87390e3a 0xbf44d881c508b2 0xaa20f1c06b09aa 0x1a6c33283130196) (w 0x281407285c90d22 0x1166520862d0fb2 0x11642408ac50e31 0x1e6619b83311362)) (q (w 0x214e39f87e71345 0x2e1c2618cef141d 0x1dcc3cc871d0902 0x26c40f1878510a6) (w 0x71426a865705fa 0x32c33641e380d6 0x114c1548c610192 0xbf63bb8289069e)))) (q (q (q (w 0x135620e80e113b9 0x24043fe83811745 0x106c17a82f28f33 0x199c35786bf067a) (w 0xe0422642f3800e 0xee417942f581ca 0x12a425084d5175e 0xbce3dc832d0c7e)) (q (w 0x1e6219ec41d1665 0x1ee417984d58122 0xbce3c184c10f12 0xbcc12ec0cb04b9) (w 0x1e243fb82f5067a 0x692179c2fd0982 0x1e620d2c28d0192 0x1ff41c081a504ba))) (q (q (w 0xbca0d2c4c10f12 0x157445c864f0902 0x1ee42fe82fd034a 0x36426842f3865a) (w 0x18fe3b884d1864e 0x1ee42fe81c505e6 0x18fe5e7863e85e7 0x9846488c1510e1)) (q (w 0x32240f48355018e 0xcf43cc866d0aba 0x1e0c38b873b038a 0xde452081e48d5f) (w 0x135626a878283cb 0xaa417884710bf5 0x32405d84530b96 0x135420e80e1051a))))) (q (q (q (q (w 0x71430586af0902 0x2be43dc85fd0982 0x1e64240809085e3 0xbc4002800105ea) (w 0x1e0c3dc85fd038a 0x21c457585988123 0x24411b82670ac6 0x17f431f873b0bca)) (q (w 0x1dc2048c7b50f72 0x18fc3c180910e7a 0x1ed43dc85fd05e6 0xbc63298be48123) (w 0xbc617884d10ef9 0xbf417885fd0585 0xb0e0f1806b0122 0x1f540d28c491291))) (q (q (w 0x13040f241a5865a 0xbd4418844a85e3 0xbc2179c0e50702 0x7143fb82f304ba) (w 0x1ac16184c10f12 0x1f542fe81a484bb 0x78c03581c504ba 0x134460b41a58586)) (q (w 0x1ba212ec5fd0c16 0x1f9c661883f130e 0x9743c7877d05c6 0xcb41618677034a) (w 0x6960f1806b0122 0x32c33c855d0f31 0x36c40d482730192 0x9760e2830b10e2)))) (q (q (q (w 0x24c4db890f0151 0x2b640fc86e900de 0x1d4c2f28de30c36 0x21c411b825c83f3) (w 0x1d4c17981f90587 0x1c8c3fb8bcf0f1e 0x2dcc6c541f98faa 0x186c41f86e9035e)) (q (w 0xbcc16185e51bc6 0x1e3c3fb872303f2 0x2f3c42187d50ea6 0x6940f1806b0122) (w 0xb0e60d86e883f3 0x210c3c788370ef9 0x2440d281f91866 0x3102048c1e300d6))) (q (q (w 0x206c1858653130a 0x2d343d785e50f86 0x206c1188557079a 0x1ebc3e18b1d0ca6) (w 0x2460f185e50122 0x1e2c3a5825d0e3d 0x107407080ba834b 0x5bc150810f0cda)) (q (w 0x36c42698687061a 0x2b64063852703d2 0x2ee26081a50fc2 0x1f8438f8c6910e1) (w 0x63c0208107018e 0xe043cc89610aba 0x2ec002800101ca 0x2ee3c5874b038a))))))))) (q (q (q (q (q (q (q (q (w 0x1c7a087c56b1485 0x3d46c58cad136e 0x378c30d86eb035e 0x1e2c3a585e5034a) (w 0x31a445941a58176 0x10408380c70e3e 0x3941c08961031e 0x17bc31b855d034a)) (q (w 0x1d2c3c5810f0176 0xb3429e84831362 0x1de2020cd1d038a 0x347405dc78b106e) (w 0x3422020c9b10082 0xfec2c380af07ea 0x167413986790132 0x21c40d483510e32))) (q (q (w 0x26c43c2873f0c5e 0x43e19687bf0abe 0x2b64293835112ad 0x1b8c0d780f51b16) (w 0x17940878de30c36 0x1044d887850f7e 0xcb403581e30122 0x1043df855f1206)) (q (w 0x1060f1809100d6 0x163c40c892b19e5 0x14cc4ab40918cae 0x2eac348826d0d52) (w 0x23bc27d8045033e 0x157c5c8837907ce 0x240a087c3370662 0x43c48c419f866a)))) (q (q (q (w 0x10d41ff885a821f 0x106420d83e316be 0x24d4316846311de 0x1ee465c844106f2) (w 0x6962f280e71362 0x1f6404983491271 0x228c06e85c50e2e 0x21b20f1c37911de)) (q (w 0xadc2ee81ed03c2 0x201446182e104be 0xd241848cc7013e 0x1c0c0d781e30aba) (w 0x11042318dbd0da2 0x17f40d287830e76 0x79c25f8cf483c3 0x97c2ae857d1146))) (q (q (w 0x9d41a2809f1072 0x6bc22085171b0e 0x78c08787b483c7 0x36f43688703198e) (w 0x1cec0e2844108c6 0x6940f087b90f06 0x78639e8782834b 0x32c20d83e31a49)) (q (w 0x1ddc55b862d11de 0x29041bc80e70a56 0x153424b8a5883c7 0x1f5458e8653188e) (w 0x22ac2c28c6683d3 0x34fc085849b152a 0x15343e686530e5e 0x25120fcc5e5163a))))) (q (q (q (q (w 0x1c8c06e85c50c4a 0x1d4c1bc88ef1146 0xa861458da684bb 0x9e404083290469) (w 0x97439181790a9e 0xe7c34a8af284bb 0x2d7c24483ff0dc2 0x24d42e2841b09f2)) (q (w 0x1c8a15bc3790c5a 0x2912166c753128a 0x175433384eb00d2 0x5e42a783090d3e) (w 0x120416682010426 0x37407282a108b2 0x9742b18561056e 0x7a40fc87530f1e))) (q (q (w 0x17941bc8a4103c6 0x71426481a50122 0x1c7a0f1c04100d6 0x16fc31a8481128a) (w 0xde447788a301ba 0x7a6100878b0e96 0xa8464383131755 0x41c4df839c83f3)) (q (w 0x15ac27c81f900c6 0x18cc2e484190b8a 0x3624316893511de 0x11620fcca4106f2) (w 0x9766c4871d066e 0xc2431b832d1b15 0x13ec0f485bf031e 0x1e2c3a583791146)))) (q (q (q (w 0x32c0b48c3083d3 0xde427c81e51756 0xd8c034839c82d3 0x3224484866d059b) (w 0x5a42e38c870626 0x120c0f4856b0c66 0x37407282a104ba 0xde4520810f03f2)) (q (w 0x5a66c484c90bca 0x7ec1338d491a31 0x7140b481e283d3 0x1ac02081a50122) (w 0x1b74166866482d3 0x106c1f1848916be 0x1ddc55b88ef089a 0x78e520837901ce))) (q (q (w 0x23bc2b18561056d 0x20dc41341f986f2 0x7ee30581e3182e 0x7ec4d8810f0175) (w 0x69404881c502d2 0x3012020c06b0082 0x17943a188430936 0x1043e580410f62)) (q (w 0x130c5c387968177 0x31c06583210902 0x33bc32b858f0bca 0x17c2078b7e82d3) (w 0x355c0b481070e36 0x5a632b85e50e86 0x2a342a38a7718e5 0xd140b480dd1b16)))))) (q (q (q (q (q (w 0x195c6ab8cef0352 0x2e520b4c7430bca 0x16541ff826d143e 0x120c2d1887906aa) (w 0x22cc2178105046e 0x1d0c06380c90196 0x1e1c0b487c707ce 0x2ec03587b11b12)) (q (w 0x8b20d2c0410f76 0x694122810700c6 0x1e1c0b487c707ce 0x2ec03587b11b12) (w 0x1c6a0d2c0410f76 0x1e1c0b480c7025e 0x1ac3d880bb1b12 0x12044a2412f8082))) (q (q (w 0x91438d842f136e 0x186c38080f5025e 0x17940d2830b1bc6 0x5a43e383e70e86) (w 0x1ac3d88d890f0e 0x4be02087bb0176 0x262460c82451a71 0x4bc07280e101fe)) (q (w 0x36243c381690f8e 0x1ac3d887bb0176 0x175c4e340bb8082 0xc9c06c812f8fc2) (w 0x306c3804169984a 0x29445e180d302ea 0x1f9c1718b5d10c6 0x179406e80e70f0e)))) (q (q (q (w 0x5a43ba41a58e86 0x2ee02087b10176 0x193425c83eb18e5 0x42c24d89291156) (w 0x2c742a686530e86 0x1043d885e50176 0x12e2085c0410f96 0x97c2c383eb0932)) (q (w 0x6a41a2809904e6 0x37220b4c09119ee 0x1bc2c3870101de 0x28fc0d4834504be) (w 0x329404c827316fe 0x41438d816909be 0x18bc0488743018e 0x97c202858682d3))) (q (q (w 0xd1404c827316fe 0x26dc38041fb8352 0x186c116cdc50422 0x7ec18488710c02) (w 0x5a4083871b00be 0x5a631780910e86 0x25140f781e70d31 0x1d0c10081fb16ba)) (q (w 0x180411641e78122 0x1c6c0f3830910e2 0x1d0c0b480dd1066 0x1ac6c487870c5e) (w 0x10408580bb0f62 0x1e1c6d582bc82d3 0x69441b832701b2 0x42c0b4877502fa))))) (q (q (q (q (w 0x10403585e50176 0xb0417387488083 0x104410804a80d7 0x42e02580408177) (w 0x373c2fe8c010c55 0xc9c2f284410f72 0x5a605d810b0e72 0x18bc19a84fd0cb9)) (q (w 0x20dc39c878302d2 0x2ee05d80410216 0x2ea0b4c33508fd 0x34aa05dc10b184a) (w 0x6ec31841a5954a 0x7ee0a986b083cf 0x4c0ac8b6f0e5d 0x42c193812e845b))) (q (q (w 0x6c461440bb8176 0x42c06c80ba825f 0x18ac27082bc8177 0x2b64270843684bb) (w 0x20ac2eb83270d62 0x42c05d844108c6 0x1c4a15bc10b01b2 0x5a40f042cd8bca)) (q (w 0x325c27282cd0f72 0x33a40858d1702fa 0x179439d82b70a26 0x78602080bb098a) (w 0x2c82035c06b0215 0xa540d242b7830e 0xc9c08541a58eae 0x235c50b835a859b)))) (q (q (q (w 0x180419f8875154a 0x1d5c0d282950422 0x10405d84c50bca 0x186c07a86ea834b) (w 0x1e2c14a8cad05c2 0x74c0e7826f031e 0x60c0c381a500da 0xb3458a89d302b6)) (q (w 0x78408585e500d6 0x7ec08580d90176 0x9440fa406b8216 0x15c108804f0fc6) (w 0x696193825c80af 0xa6414b805706ad 0x11044be81a480af 0x5f464b80570bca))) (q (q (w 0x144c6978ce90216 0x10405d84c500d6 0x247a02bc10b01b2 0x5a43a985fd13c2) (w 0x17942208057045a 0x13140be8dd10a26 0x2ec0f0806b0216 0xcd43ab40418082)) (q (w 0xc3415340578ed2 0x2e7c348816f0d36 0xb1c07584530346 0x1ae144886f01d2) (w 0x95c28283f10b11 0x19342eb8d8b08be 0xb8c0f940bb8c96 0x42e230845681d7))))))) (q (q (q (q (q (q (w 0x15d44b341a58842 0x7ee2e8845683c3 0x2fb2116cbf30c29 0x149c544425d8322) (w 0xbc624c8dba859b 0xbce53f83d91089 0xb2217ec27d0421 0x324065825d0d5a)) (q (w 0x194c52f43098512 0xe0656e838e867f 0x10be0ab81590bc1 0x74a22cc05b05c1) (w 0x59403688c50472 0x143c0aa8dca89a3 0x125425b44d5898a 0xedc1ab8b8a89bf))) (q (q (w 0x102c5cb80150032 0x14ce24584b689fb 0x141a1c8c4510721 0xd5a228c57f0706) (w 0x134a29ec0fb01e6 0xc3c5ca416d82da 0x17f432e4557862e 0x2f6a2c3c6290c56)) (q (w 0x36122c4cc3f00b6 0x337c3c845958632 0x36455945a3986a 0xd6c22b45fb8bda) (w 0xb34273445786b2 0xab4154815b0b86 0x56428542cd862a 0x127462d44e782aa)))) (q (q (q (w 0x1043b7449d8946 0x18c618a83548c4b 0x10ba31fc5411019 0x276a217c4210bca) (w 0x19de0ac81550026 0x1a1e20d8467088d 0x113a34ac3c11139 0x1454371874b0e9a)) (q (w 0x5c51587270a26 0x113e35d8013001a 0x10ba34cc3c51775 0x1ffc243442f8bfa) (w 0x14a4289873e8d5f 0x1ac658185970e4e 0x247a36ec3351725 0x13ac30f83690c06))) (q (q (w 0x1b6413785990a4e 0x3400b85130bd2 0x1b860ac81530026 0x16644fc85f3089d) (w 0x1b8437185291226 0x1d2c35883ff07fa 0x3400b85730afe 0x962227c55d0026)) (q (w 0x54c5e846b184de 0x153427546e182b2 0x1c761ee867e8e27 0xe3a397c0dd0fe9) (w 0x17f4327473d87d2 0xaea3a6c64d0cbe 0x1dde0a9815701b2 0x5c19a89f30df5))))) (q (q (q (q (w 0x554009800d02ae 0x29cc3954799865a 0x1ffe19c8a1e8fcf 0x55c18583150fcd) (w 0x3e458847e782a6 0x20660aa8157101b 0x1cea373c6e7090d 0x113c180481b8bf6)) (q (w 0xdcc3a186770a1e 0x5640aa8ab7126a 0x1bec07380fd040e 0x5c009800d0e6e) (w 0x14bc366847c8603 0xb1c444861518c2 0x17242e0841b1152 0xc2c37d80e70602))) (q (q (w 0x163c2f680d9057a 0x1043a7815302ae 0x3400b881b0e6e 0x360406643018026) (w 0x208620c841d087a 0x143c2278a6f1991 0x12043a183730cee 0x208422489350896)) (q (w 0x3740368107003e 0x9bc1aa832d05c2 0x55418082e30db2 0x1ddc14f820702b2) (w 0x17b406c82bd0616 0x1d3c0a981570b1e 0x5c40d87370082 0xc0639d8013001a)))) (q (q (q (w 0x17c419a888d15ed 0x4ac04183b6889f 0xcb406381c31b92 0x36245e7879b0ea6) (w 0xc5422086fb01fa 0x5c00980410e9e 0x7e43804743801a 0xedc2028d110cee)) (q (w 0x37409681c50386 0x55c62582e105d2 0x49c31782c10882 0x1d0c0aa812b0106) (w 0x834101832b0036 0x10418087050e76 0x7e60098017001a 0x112c233852f18bd))) (q (q (w 0x17243f886170c2a 0xb8406e862f0b86 0x6c3a181570692 0x834101832b062a) (w 0xc0438280410e9e 0x5c0aa873b001a 0x31c0fc481b8026 0x1d0c1a4881b0552)) (q (w 0x80c19583150036 0x1c14020874f041a 0x4c00b800d0602 0x120c6d941f98e76) (w 0x32423e866d0836 0x11da40dc6cd0196 0xfc2d18727021e 0x54c2f484eb06be)))))) (q (q (q (q (q (w 0x1d0c160820702b2 0x163c10682030656 0x1cec29389130e7e 0x206c15485c90036) (w 0x335c2f886150a5e 0xc540fc87530ff2 0xc0438280410e9e 0x43e0098017001a)) (q (w 0x1bea0accd4b0719 0x3400b879b1032 0x31c39641f98026 0x108439d846103f2) (w 0xc5410682030656 0x43c376842f0e9e 0x3400983010e0a 0x350430a41f9802e))) (q (q (w 0x1c02101c5270296 0x1e64174822515de 0x1bec07c885505c2 0xc54489844f0e7e) (w 0x1bb40aa81570be2 0x7e42c78753021e 0x5c00683010e0a 0x102c56541578026)) (q (w 0x6c4c88dc9076e 0x1bec1a68aff01ba 0x1bb439d820d040e 0x1c140fc8753021e) (w 0x340ab874f0602 0x12540f58013002e 0x3408786ed0e76 0x2512087c013002e)))) (q (q (q (w 0xd64085415781f2 0x2ebc24a810f06b6 0x43c1d583af076a 0x18a469588708217) (w 0x9b410f41eb90a2 0xffc1fe86ae83f3 0x8362f888c0840f 0x48a10fc733141d)) (q (w 0x31c21b42258102 0xc640b58c848603 0x8a4483416b860e 0x2a22217cbb909d6) (w 0x170c0ad8913043e 0x87e18a82a9055a 0x1c1223bc55f1145 0x10f406380d9043e))) (q (q (w 0x1b941ad835706ba 0xebc0858a2f0082 0x87e08783b50756 0xffc1fe88e916b1) (w 0x15740e285970346 0x1c04285850f0a3a 0x1c141ac835d0b1e 0x17a437185290bda)) (q (w 0x42c51780410dca 0x43c1da83ab075e 0x131c53e41a3831e 0x1a4c0d183791482) (w 0xb2411f869f07ca 0x5ac0738289179e 0x17a43718529180e 0x1b9410f85ed0e0a))))) (q (q (q (q (w 0xebc0858a2f0082 0x68e08783b50756 0x7940df88ff05e9 0x290c26084c706c2) (w 0x301c1bc81c913de 0x6c428e45a38a52 0x111a396c50f0a0e 0x2a22399c41b11fe)) (q (w 0xff4133867f0be6 0x15742cb859907fe 0x1bec2d187010e5a 0x14a40b58c070346) (w 0x17b42f487050dc6 0xd641ae858f043e 0x42c51780410dca 0x43c1da83ab075e))) (q (q (w 0x68e3078a3c82d7 0x141a10fc48b15b9 0x175430186051b2e 0x195456485730a2a) (w 0x168e2e0844a876b 0xe0c2f084790031 0x1444580460f898a 0x61c15b89d309d2)) (q (w 0x1d0e2628b2306de 0x1e665a084250609 0x2a7a40cc6031239 0x159440448278bda) (w 0x131428548318f7a 0x20de06486649067 0x20e6202840b1365 0x796034806303c9)))) (q (q (q (w 0x3702421c38303c1 0xfb405448458072 0x150c27143ed8166 0x214e137863090a3) (w 0x215607880f70dd1 0x1ba242dc2891609 0x3643be485d81a2 0x178423a89b290c3)) (q (w 0x2ad426e8369070a 0x17a4210843515ba 0x137623087b888eb 0x202c3c786e908ea) (w 0x1df41558287006a 0x364068815b018e 0x11d42f486a488eb 0x269c3b4447589ba))) (q (q (w 0x218e1c188f88d4b 0x4aa436c8410f95 0x17b41e7818d0452 0xe4210843906e2) (w 0x21b43e1418d89ba 0x116c1c4885c8453 0xd7c210815b0452 0x11d40c684330072)) (q (w 0x293a01cc03910aa 0x10dc0ad8861018e 0x2c6c3eb418d8072 0x137401c8421031a) (w 0x18541f28b348073 0x1fac1ba828f0c2e 0xd445a3899f058e 0x269c131835304d2)))))))) (q (q (q (q (q (w 0x39c02087d702b6 0x2d7a0c6c0390f5a 0xf3e225846706ea 0x17b406c889f0892) (w 0x1df40be87c308b7 0x56c1e2861110ce 0x1da407380410fae 0x16fc0be89b888eb)) (q (w 0x56c43386150efa 0x1f0c4f8845a89bb 0x137418a877d02fa 0x1043eb815b08ea) (w 0x1df223ac76901ce 0x260464187c302fa 0x33453844dd82b6 0x3a41658049072a))) (q (q (w 0xd941a780e7133e 0xccc2918cba819b 0x171416382c918b2 0x8a426b84ef0b8e) (w 0xdd460f42298f86 0x185c22585f30fd6 0x14d411480cd1152 0xa7c0be87c30a6e)) (q (w 0x13744ef80e702b6 0x1f5c0c6876908ea 0x1df401c87ad0082 0x1eb402087d710b6) (w 0xb0a066c15b0072 0x636171875301a6 0xb8c3a9883f10e5 0x5ec3be85ed031a)))) (q (q (q (w 0x1fc20c6c77d02ea 0x3234114c0ff079e 0x1da40c68315055a 0x1eb402087d702b6) (w 0x1db44d3418d8b92 0x119c3ec42c3862a 0x1a5c36b89d508fa 0x1724030866d000e)) (q (w 0x38422d439580da 0x33430b8365072a 0x1df42e384d70b86 0x1eb402087d70586) (w 0x269a161c15b0072 0x14d40c682c306a6 0x1eb402087d702b6 0x636066878f0072))) (q (q (w 0x299c6e480831365 0x103c1a2883f08ca 0x61c3dc821108fa 0xa2c4ef877d0306) (w 0x1bcc33586cd05d6 0x1f5c3a9853b0dde 0x1e3c01c87ad0082 0x1f540c687c3019a)) (q (w 0xf0c1df8b248587 0x9bc13187230586 0x9a44d342c39352 0xb0e0ad82c305d7) (w 0x32341e285c90451 0x5f43be8315055a 0x6343e182c30ed2 0x1eb402087d702b6))))) (q (q (q (q (w 0xd4c4d4418d8072 0x17b406c8b290ed2 0x1854544830b0efa 0x1043eb85c3031a) (w 0x3343c780390f5a 0x8a60ad86a4831b 0x5ec3a2883f16b9 0x1d4c11482c385c6)) (q (w 0x634582877d052a 0x1eb402087d702b6 0x8a6066878f0072 0xb0e14a87530585) (w 0x357416f804d1159 0x17b44578745195a 0x26ca1cac0d9052a 0x20fc08a8cad1b92))) (q (q (w 0x3714093822b0106 0x63c1ca82af0256 0x1b43ea81cf081e 0x1c8c161876904de) (w 0x3343c787530f72 0x2c143be80d90452 0x1043eb815b031a 0x4aa01cc0390f5a)) (q (w 0xd9a066c12511be 0x16fc56f418d8776 0xb0e1b78c808453 0xe5610b82150559) (w 0x316a1e7c65513d9 0x143a22dc40b080a 0x288c2c6447596b6 0x3dc078845689af)))) (q (q (w 0x102462d445794c2 0x3cc38244dd8806 0x122c22d452381f6 0x202225ec4b7097a) (w 0xfcc16b458d8aba 0x1a5e54985b485af 0x14b44ab821513c9 0x1a961c48ab48a5b)) (q (w 0x167a379c28f04b9 0x44c091426b84d6 0x187c2a18c568edb 0x215630f84348a87) (w 0x16c242ec4610ee1 0x17a462b84e90a8a 0x117a2d8c511098a 0x86181f2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80274013601924),(15,26391030702085),(16,1139537711398051893),(28,17047003262),(31,47834259292167),(32,2072663),(37,139103724535895),(39,1044962122310688903),(43,1144014372185038888),(48,391858250309730311),(50,47833319546887),(53,252570296601175567708568535080),(59,11275468937),(60,131953274978448),(70,108313439240333),(71,7305671852795540676743),(72,1139543212245655721),(80,252556090025577527100190015492),(82,8191282194922742087814),(90,77075920906969478210011286),(91,201764276387884),(93,633902377990552206066352316566),(95,1139543212715417788),(102,1135006073687801996),(116,47832917008403),(117,70124449861227770748911780),(132,9408979022453518639266),(133,968354193227153521),(135,1335409),(139,1126021966459404435),(151,1040435979809628329),(152,122605681148044),(155,32989308690452),(164,56629077106735),(165,138554573168781),(166,1148557009375518910),(167,14430011573),(168,140754468946108),(171,8191322743263783567505),(172,1153045214027899014),(180,1044962115666501687),(181,80273342496881),(182,486444291670253573),(184,10773132750418941878276),(185,10773348923201055662084),(194,8707908163811694452869),(196,178676478173188),(197,1026915284316102788),(198,1459221260285812740),(207,4685981961960171429943),(208,936857034120347781),(209,563017580970377277),(210,123709958054086),(211,10847144912193109417990),(222,819750800968704134),(223,34156250045217882449068076),(224,1035923583082487942),(225,2089179),(227,279256165937225769),(228,4612194981816908029993),(234,69827377856572),(235,8412652158497456267406),(236,391851654649405462),(237,572025879736934455),(239,9261337508720391168169),(240,8892375605650516467910),(241,69276145475639),(242,3800470679780029956105),(243,1040435979809603719),(244,314474250848354254927784689711),(245,77380587570814082149007510),(251,1747451636101980164),(252,62129789444141),(253,1103503968993730758),(255,220455974060076),(257,9298240007362243960954),(258,30829748429675369062522886),(259,508958990735687761),(261,77078319240440526988361918),(262,572025879736918108),(263,563017031214809165),(264,102266259734690),(271,8302021240249378291847),(272,604186074354943536044875063464),(274,846771848037433489),(276,563017580164972605),(278,309521886228212842424412094510),(285,56628540219439),(288,30239925592079),(290,55528894136325),(295,557135889458781340596358414471),(300,563012083211083824),(302,17531453724441157293981700),(309,508966136889843753),(320,1080967826297438376),(321,131956429430928),(322,14496997523),(329,14499402080404399087634),(336,3689614556259667820550),(346,846777897163456660),(347,9003074083391570092165),(351,855784546662424726),(353,8449347457471455756421),(358,8560320682276428357652),(359,44535388880904),(360,34156176249234388490338350),(363,15436669071),(373,3020234788),(376,123709555335313),(377,463918595811434566),(378,56631157776391),(382,8892168410377152118929),(384,14497120277),(386,1099002567986733211),(387,563017031214342189),(388,119988027666791615414214677),(397,62129789599789),(400,38387527302855832113430532),(414,6308945939),(415,77078356133924276428062926),(416,77077913371508819166044296),(417,140200551743650),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,124804368744580),(440,125358017388676),(448,69521425955105635693084871),(453,126458200178887),(454,117661570228358),(455,126457663250566),(456,1035947224662728838),(458,29140346839060),(467,224306412503116),(469,923326993851793540),(471,932334193106534532),(473,14942254543110095839236),(474,77077913371531361771659426),(475,119860593524899),(487,77077913376038260135559344),(496,38387453479846891496267846),(498,224854020571180),(499,69826572378191),(502,932341889620869256),(507,77380587606848379947507879),(522,68726255394893),(523,454893802491289620),(527,1801492083522560018),(533,572019281996062790),(535,9003042556542897725588),(539,14497120404),(543,138005085618324),(551,572025879736582199),(552,9408884439714182652111),(553,55528894382125),(554,14966907031),(555,8523395679932774629508),(556,7342659925882862485639),(557,8302016732799110881332),(565,441403896880578610),(569,125358352932996),(570,69823804902870144825262160),(571,572019281996038231),(575,8560329651539981877303),(590,9408843898519966613556),(597,201766424133708),(599,16779034843),(605,31131795439656287464644612),(606,77379554463065165572218932),(609,16980361435),(611,6778568709),(613,314474553411810015116620505138),(616,55528894357545),(618,71939609694265668510605484),(619,628946386556184552972693414028),(622,8892344073304956895284),(623,140752589619415),(627,127558852591779),(630,314454301432251563378183651334),(638,76472860107361394892587153),(652,4949492320208892330055405242056872),(655,47832446869511),(656,6375989316),(657,7932924209393097015348),(658,252556392626012362523747344390),(661,47832447229972),(662,572019281996062765),(665,1153045214363582679),(670,7932987261437885997188),(671,110016271317446433922424869),(673,73753367367593330296340685),(682,1135039063399366828),(683,38388006886672702141603886),(684,1135039063399170220),(685,1135037413527748780),(696,38085258954455229361668140),(701,2068941968090061800866585428148228),(702,72846599139315178533879943),(707,9335151511563346378940),(708,1148550411634647175),(709,1144046262788145326),(710,131400163369054),(714,562979093835259945),(717,4169450593401734242312),(721,67625804152854),(723,69825095983126),(724,4169419075903608242180),(725,73751706849833787094777988),(726,810729855536627764),(727,255033179546553315131432206357),(728,72846304058983238132465832),(729,77380144857964065217847501),(765,15101255861),(772,1144052860663316666),(775,40546139675099903163493854070885802131),(781,1540243),(782,119688342123799251673104425),(783,125908712800453),(784,51682885427219),(786,139102583685172),(788,140754468831420),(790,56631157776406),(792,68723637919792),(799,1139543212379906212),(800,103907406004244),(816,213856219611140),(817,571987392802971689),(818,216055242866692),(819,218254266122244),(820,633902377621428111828247306292),(821,213858904293420),(822,222652312633348),(823,3318039),(824,224851335888900),(825,7748447747163028619411),(826,1153060609606402210),(827,127558852722851),(828,8781474434586324025489),(830,3350805),(831,3320765255823988736044),(832,3219739),(833,222109872152620),(834,572019281995808830),(835,51133398310982),(837,3252517),(839,15089670863666976956420),(841,3252519),(842,6241755206),(843,633898146676441593119226216516),(844,59929625575502),(845,216057927548972),(846,14646976032994075500562),(847,217707194990636),(848,213861052039244),(849,222105241501740),(850,1040450275608289415),(852,216060075294796),(853,220458121805900),(854,218256749289476),(855,427891448395448396),(856,563012083211083817),(858,3252549),(859,3318085),(861,222657145061452),(862,1787978535861379090),(863,217709342736460),(864,224307217989731),(865,216060880781411),(866,3318097),(867,1499283),(868,463926292795170823),(869,504452641725202501),(870,3318109),(871,3318111),(872,15369699461),(876,756685010740740136),(878,69826370789398),(880,129757943210147),(881,1026900988382969956),(882,1134987379439861884),(883,1837520880809984078),(884,1143994578694602878),(885,1080944183911415920),(886,963850593599782998),(889,16624611785777595736539140),(893,819735405523927094),(896,1035908187637710950),(897,123155101302916),(898,810728206269186100),(899,727939572700690847966047551493),(900,139103322169492),(901,936828446482432135),(905,76473561133181838802059428),(910,28715308972093318854197292),(914,16443285645),(916,118761350144133),(918,72544330867513709645316279),(919,83017289097269),(920,486444288650321940),(921,563009333156831302),(922,1040449722765156487),(924,17181941941),(926,126457864577158),(928,999903583162998919),(929,5111771404683307822774393356058757),(930,828761849185288354),(931,140752589553759),(932,16980050101),(934,9408920472359358152894),(936,391843407506776071),(940,887268506998317097),(945,67627347927078),(950,103366643581068),(955,134152768102563),(959,18135842856281024290144260),(964,56631426015279),(968,18135842856281025699545094),(969,8560329705973257527465),(970,30527332507319428324573188),(971,9003038048545895186580),(972,9003029024302532051091),(973,32989040254996),(974,250093509938992619872183500836),(975,1035926876180766772),(979,250091091644622525645348741157),(985,47831507435527),(990,62128782958640),(994,4649142515908232200268),(998,140204712927415),(999,37936372719621),(1000,15089900570890291265540),(1004,56631157776466),(1005,846777897163497605),(1006,69827377741886),(1007,140204712951989),(1008,9335178533160573436052),(1009,1071984270166614182),(1010,572024230469492798),(1011,134151358357565),(1012,1153061708313116883),(1013,67624126308374),(1014,972833048876195881),(1015,33854018585804027250196524),(1016,51682885394454),(1017,9445818456959444779215),(1018,34088551882774),(1019,508963389520404559),(1020,69827377725500),(1021,103366240919692),(1022,60480052568134),(1023,69826370822199),(1024,77078245372373043128401968),(1025,77380661380308377741394082),(1026,1148519072331514006),(1027,1148519072331612310),(1028,69827377872990),(1029,30240126828564),(1030,1148536114761842854),(1031,454896551404675113),(1032,69827377872958),(1033,9445881522748867313852),(1034,77077507516117049700319382),(1035,69827176415287),(1036,1148552060566462642),(1037,122408425127858525367083029),(1038,2875675),(1039,9002961468658854166676),(1040,604159472636698611614824439812),(1041,37782252628212985899728942),(1042,463901001746030614),(1043,120409678061716),(1044,77380587606819239265419426),(1045,139102718148756),(1046,1787976885586771972),(1047,1071983719874216099),(1048,572025879736737840),(1049,1044962122512515238),(1050,8781695141206178586793),(1051,1769943792024076292),(1052,9371959419221404950654),(1053,1148522920622260386),(1054,134153573392532),(1055,1144014920800567422),(1056,56631627382820),(1057,8892375605650516533455),(1058,14496866437),(1059,1139534415481462938),(1060,828762947891413043),(1061,140204712927420),(1062,572019281996005438),(1063,1144045712428294318),(1064,73753367372096930460573892),(1065,563012079989465129),(1066,9003042552146193694926),(1067,69822679760934),(1068,33854018585810625662386222),(1069,68723168157732),(1070,119311441494068),(1071,1153061709319880926),(1072,999917328870719671),(1073,8523409190731657134287),(1074,77077802650515278797258902),(1075,32989040255012),(1076,563012082606768164),(1077,137453853434066),(1079,34088551882790),(1080,139100905914530),(1082,9224471039422762541239),(1084,250091091976681944363867111428),(1085,69827377856604),(1086,69822679785510),(1087,8855464076159572877366),(1088,633898146676441616215547707565),(1089,47832917008422),(1090,9445818464106941382829),(1091,1148555905367113890),(1092,68727664943149),(1093,62125158744072),(1095,8191178623127905386646),(1096,4698177577),(1097,68725651185684),(1098,38387896282777701094899756),(1099,563017029805252677),(1100,55528357437448),(1101,463918594066391081),(1104,67624193400852),(1105,60480052543575),(1106,563009333827764284),(1107,103915996954786),(1108,68725651431484),(1109,17114554578),(1111,9002839869819446468756),(1112,11275468809),(1114,69825297104947),(1115,1013422079700615318),(1116,1153061709319880894),(1117,105014568083478),(1118,30240126844950),(1119,1044961022799282309),(1120,563017031214735452),(1121,1148555359906676919),(1123,9261310487120478986302),(1124,936845491127328910),(1125,855785096552300595),(1126,8892267487367984693388),(1127,125908578107525),(1128,134154513055765),(1129,9002956971648175480882),(1130,55528894308390),(1132,140203706269883),(1133,14698381460),(1134,123709958054038),(1136,113260906021007),(1137,83018967040070),(1138,14496727109),(1139,1013428677844263111),(1141,9408924972110828724393),(1142,3221561382),(1143,495452589698629654),(1144,936845491261546632),(1145,572024230469492830),(1146,103365704056977),(1147,631419243840446821342454792354),(1149,1013430327178879174),(1150,1153061709118447806),(1151,68726725271643),(1154,1144046262788087982),(1156,38387490413869084560539692),(1157,27203708975707365268570116),(1158,8781695141208258961583),(1160,4685981960860659458085),(1161,563017031214735420),(1162,999912929481638033),(1163,68723436593188),(1165,1148557009375576286),(1168,906210496653181138927253831743),(1169,56631627538470),(1170,131398552535110),(1171,572025878461669447),(1174,572013783363805225),(1175,846772399001321620),(1176,101717107957928),(1178,56630687973398),(1179,563012082606833717),(1181,13355319304),(1182,572025879736934494),(1183,1022418282630906004),(1184,1085494519158849702),(1185,60480052453414),(1186,8191178622027722571921),(1187,1031425481885761669),(1189,1076461478293684399),(1190,122601385639958),(1192,8523726907),(1193,572025877991931983),(1194,828762946816958503),(1195,572019282331623472),(1196,178671847522308),(1197,131951059410985),(1198,3726634149045816639508),(1199,8892344050210917417096),(1200,56631627399206),(1201,62870636653088117823225992),(1202,9408970012502665863330),(1204,134154513055877),(1205,9445881505698315427862),(1206,43985162919943),(1207,9445881505701738938530),(1208,604183654879774629128886763668),(1209,9408924972111030050985),(1210,454896551270432809),(1211,140203907621009),(1212,563012082606710825),(1215,9408924975959052632247),(1216,563009333827960868),(1217,31131979875570177766735876),(1221,495452590638030889),(1222,1148517422460141730),(1223,828762948495523990),(1224,16980336855),(1225,14429888659),(1227,77380661294669605875671081),(1228,4161200147),(1229,1148550411634614455),(1231,47833453936695),(1234,463924642386993193),(1235,3221561380),(1236,11073355817),(1237,139102718148789),(1238,77380661420846272550281435),(1239,69822679752751),(1240,69825901289527),(1242,130299712094288),(1243,95119098388615),(1246,10182836927964131688452),(1248,563012082607079492),(1249,572025879736918076),(1250,13221019689),(1251,125358419968181),(1252,68725651243067),(1253,7674638264414590009479),(1254,68727664844845),(1255,508963389318750249),(1256,69827176046639),(1257,9002857884217284788372),(1259,30225285519868054475153412),(1260,30239858483222),(1263,8389361723),(1265,56631425687559),(1266,59380540940324),(1267,56631426277455),(1268,2751774756),(1269,105007051849766),(1271,59380540940356),(1273,968378385771675814),(1274,11207516196),(1276,68726724984891),(1277,51132660031496),(1278,8523595835),(1279,56631627014151),(1280,134154848600212),(1281,56628540153892),(1283,5369282601),(1285,108312969494662),(1287,1026940575633997924),(1288,77078319285472674971369662),(1289,55528558764037),(1290,91812442480648),(1292,5839044627),(1295,69826370846779),(1296,1148557009375469775),(1297,1085481321462112396),(1298,65894242622850079749456004),(1299,33853944789827131569438764),(1300,633902376145341804362129260566),(1302,8892375605650314944687),(1303,981902380337037398),(1304,1099003666021916840),(1305,4648863265240792809516),(1306,1148548762098712766),(1307,122060220711062),(1308,574474002033251765351130742806),(1310,62129655382077),(1311,936845489248256133),(1312,6912925715),(1313,60480052568151),(1315,137454054760658),(1316,77380661366798129219485894),(1317,1148536114828992690),(1318,9408965499558397796542),(1321,9261364504478491115668),(1322,999917328869679127),(1323,8892267488467496321164),(1325,896315842521899142),(1326,77380661420845722727334094),(1329,112712559526033),(1330,1153061709319905485),(1331,1085481871150817420),(1332,140204713058479),(1333,9002677692397997654086),(1334,792713258406576263),(1336,47832446959624),(1337,1098981675319574692),(1338,68726255534157),(1339,16980386011),(1340,56628540227631),(1341,463901001544548359),(1342,255033179546539802133392408580),(1343,56631426162767),(1344,14027382852),(1345,311994743623349231121865490508),(1346,1148538315999994054),(1347,8412683654553561759844),(1348,68727664902197),(1349,33853944789819433645621292),(1351,122601385640006),(1352,1153060609606951141),(1356,62129319985231),(1357,56630687957060),(1358,9335178535359663800493),(1360,73753367372096930460377261),(1361,9003096605238333579428),(1362,824251100920053800),(1363,118761685827734),(1364,57430765657770606170251351),(1365,69520245219352135872135336),(1366,140752589668433),(1367,3468393257657849970692),(1368,572019281995980887),(1371,47834259308599),(1373,56630687752233),(1374,9445881440274957778999),(1375,131951059345444),(1376,9408979012003527049364),(1377,1153054010859307153),(1378,1139543211977195665),(1379,1013423728363954326),(1380,9445881521099398504670),(1381,15101255888),(1382,9445881514501254799550),(1383,9445881516150522241214),(1384,9408879933364501004454),(1385,7785350246907816067204),(1386,1153061708313141438),(1387,1153061708514320574),(1388,139105000063164),(1389,69827377741879),(1390,999917878962176135),(1392,1040453574143393927),(1393,9335137996365948010660),(1394,1139543212782297220),(1395,65894242622850078675615876),(1396,8191322758109539254407),(1398,1130525566757953671),(1399,572025879736934462),(1400,140754602959056),(1401,10846928735012546469897),(1402,9003051565391419875492),(1403,69823015346224),(1405,140754468732980),(1406,69822679760918),(1407,69822679785494),(1408,1135039063399170237),(1409,62129789599785),(1410,68723033915428),(1411,1085480221950484616),(1413,1153061699789250623),(1414,69521425955105635693084806),(1415,69823915520293541906776200),(1416,1148518522240155798),(1417,4686035994158905786428),(1418,1139543212245655740),(1419,140204713058533),(1420,13503584177088541343783),(1422,140204713017569),(1423,1148543264271990884),(1426,5369266217),(1427,604186074244249544311061151885),(1429,51682885427238),(1430,9408924944619749523601),(1431,112710277824657),(1434,1837528577726980174),(1435,9408924972660920205478),(1436,28715308981103267223625772),(1438,118478530806414892184436742),(1439,1040457421293019305),(1440,99516138307731),(1442,77380661434355418943291554),(1443,423386197889835030),(1444,51682885484599),(1445,77380587633871624294744226),(1447,8560068465856640852101),(1448,73752924623204367514050724),(1449,756686660008181800),(1450,563000534513369133),(1451,131957436235919),(1455,567505785891438668),(1457,47832447107091),(1458,1130507972356784167),(1459,59928753053766),(1460,56630687858729),(1461,1130525566690705558),(1462,1004372544080191591),(1463,70126220951341721758015622),(1464,140202833797270),(1466,13503584176538181550119),(1467,8892168410377017901201),(1468,8301732974134400450693),(1469,138005085454484),(1470,8264943077023875588159),(1472,1148555359436914863),(1473,119860593524880),(1474,9408852905719624155286),(1475,1153054010859307213),(1476,62127776063527),(1477,139103322169540),(1478,68727664771117),(1479,69825901322327),(1480,69826371084375),(1481,572017629976780822),(1482,38386900045993434027507756),(1483,1013429776952729733),(1485,15235317908),(1486,27203708975711765798461486),(1487,30829305680793252013326340),(1488,2140029502323630850052),(1490,56631425810439),(1491,1071983720276615337),(1492,247606143699950350403966746630),(1493,17531416839961858464342022),(1494,572017631654699070),(1495,123159933731020),(1496,3320765255821304053764),(1498,495452587550883862),(1499,454892702778335252),(1500,15906218132),(1501,51133331128396),(1502,572024230469533775),(1503,69824827506767),(1504,1459221260218761286),(1505,9002857885317668872356),(1506,906210496653181138926179958844),(1507,77078245444448234050519202),(1508,115461875736709),(1509,1071983720074371111),(1510,504452641725202508),(1511,47832917008437),(1513,1071983720075411495),(1514,69827176546359),(1515,224855966539780),(1516,117661570228361),(1517,1148550411634647206),(1518,454892702644117512),(1519,1071984270166999175),(1521,47832447131668),(1522,1153061699252314167),(1523,463904850171043881),(1524,463901001410486280),(1525,283753167957860360),(1527,56631426146372),(1528,77078245372373043128402000),(1529,37783101318059662709833774),(1530,463922444504588329),(1531,62129655382057),(1532,224853684822022),(1533,62126568210473),(1534,62126568210477),(1535,391851654179504150),(1537,1099001468743729300),(1538,9408979022454189703330),(1539,68726724976693),(1540,15101255830),(1541,7342691439533838475398),(1542,15101255863),(1543,11207573545),(1544,4095641094161963606038),(1545,1153061708313141311),(1548,55528894341140),(1550,139103322169477),(1552,8389492795),(1553,1139548160517439667),(1555,8560329705973257527431),(1557,9261094287949012394078),(1559,62129655373895),(1562,29140078370836),(1563,1837538475210555468),(1564,490917101146767368),(1565,7305658333200229924999),(1566,69825297096763),(1567,1148550411634647238),(1569,3763586205431351590988),(1570,1783487578738401321),(1573,104465954168995),(1574,495452588557656105),(1579,9003096605238333579460),(1580,47834259185671),(1581,981897982156111924),(1582,855785096552431751),(1584,222105577119788),(1585,567505786092765260),(1586,69827377356839),(1591,9298172442926566744188),(1592,38084668604601675463188524),(1596,981897982156013608),(1598,1139506374780403860),(1599,88859848212345678522023959),(1600,7231862348606625349765),(1601,68726725247029),(1603,247606748421128088847904817158),(1604,222105442885678),(1612,90716622331972),(1614,792729751416569992),(1615,69217755492009345446109236),(1617,95669055668379),(1618,1139506374109200529),(1619,14315123785353289572356),(1620,77075810226492934210363412),(1622,105015642783906),(1624,6752319077325906935860),(1625,140202766753996),(1626,1157565307067269232),(1631,8523251547150365376681),(1632,1022421581367271590),(1635,123157584470148),(1637,572024230469156911),(1639,51132458631176),(1640,76775645023141753464930473),(1642,490925348289396781),(1643,1819524076835577909),(1644,1819524076835553324),(1645,1153054010859307215),(1647,69827176136751),(1648,572019282331172911),(1649,88255274419400942389723140),(1650,76775645027646455489609894),(1651,8855513642150263242906),(1653,8892375605650314879142),(1654,1139543211977146513),(1655,139104395993295),(1660,1148555359906676911),(1664,572024230469533743),(1666,9408979020801432281250),(1670,62129655373872),(1671,52894267924096489921495044),(1673,9002826357370961297556),(1674,140204511453359),(1676,69826572550191),(1678,572019281996062807),(1679,9408915964910768808070),(1680,77078245453459833969164438),(1681,4649088465565542613040),(1683,1135007721545826428),(1684,1135039063399039124),(1685,1040432131183337622),(1688,14698053772),(1689,255033179546521786635035754500),(1691,837766848812695697),(1694,2324537475457372700676),(1697,596757225156310956348273868950),(1698,60480052453383),(1702,117661570228367),(1704,8818399452329718177942),(1705,77078356138431724748464290),(1706,631419546256495266526410383522),(1707,9445872510601608413346),(1710,1085481871150817416),(1712,8191178622027722571918),(1713,1126021967331868859),(1715,1040455773099253903),(1716,38387896242240906133602348),(1717,14905230449475850674213),(1720,2250741493062791380996),(1724,1153061709118447679),(1726,2515298598551167508531403343364137),(1729,9408884439714383716527),(1732,69824827285557),(1733,1130507972356915350),(1735,122060489080982),(1736,238718270792957957),(1737,1153045214564835473),(1741,1085495069048594558),(1742,124809201172684),(1743,140754468757692),(1744,631419546256301607894142754978),(1745,631419546256306113692793381026),(1751,29139474219027),(1752,3726512548007116963846),(1754,6752319061932744146996),(1756,73752998275061127786651796),(1761,1040432681274671254),(1762,12617654405),(1763,68007648936645620202012805),(1764,1013423728363749521),(1768,1139536614974398628),(1769,62127776047141),(1771,860289795288826018)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739385 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b603480630ccd 0x21ce61f85890719 0x1daa43bcce70c9d 0x2fda446c0e70692) (w 0x1ad45e0489d8a52 0x1674133869f113f 0x11941fd89df037e 0x22b6294852f0a62)) (q (w 0x2a143be855f19b1 0xddc3b786bb08c2 0x1dc445683730f3e 0x13bc23285310a5e) (w 0x1e7c542876e915b 0x68c30948b386e6 0x68e45683fb0c32 0xa41d3826d0d1d))) (q (q (w 0x29d454c889d0b3e 0x130429489e513de 0x11941fd87730d1f 0x22cc32c84bc913b) (w 0xe6c54d876f08c2 0x104c30583fb06be 0x13bc1d6858f0762 0x8c0318958897b)) (q (w 0x2a6c34a839f1782 0x11843b7879f1482 0x13242f484bd086a 0x13bc21183fb113a) (w 0x13044e041a38346 0xec40d18410897b 0x10420d1c58f075a 0x18aa44ec3ad0762)))) (q (q (q (w 0x211c415811d136a 0x1df42af889d08c2 0x17fc2c7842307f6 0xcfc20848478c4a) (w 0x17943128847093a 0xec427781a30ef6 0x37120d1c58f075a 0x278c53d433f8616)) (q (w 0x127c2528c5a893b 0x227621388aa908f 0x128e2bc84a31235 0x18e2421c5111085) (w 0x3cc16e48ab9242 0x35c2d648ad853a 0x22ce24a87708b5b 0xdcc1cd83fb0969))) (q (q (w 0x10e421b81fb06be 0x22ce45984210ee2 0x20241238c3d1045 0x2b2a411c5f10c72) (w 0xeb43b8870f08b6 0xe144358c5a918b 0x211c07b845d15da 0x231445984210b5a)) (q (w 0x10d4605847a870b 0x14540d881f488f7 0x28fc53382fc908f 0xc442342fd80f6) (w 0x24c04d8705071e 0x22ce13f80b30162 0xe12462c093015d 0xdbc500438590ba))))) (q (q (q (q (w 0x1944532485d8bd2 0x2d2c12d885e91af 0x301242fc5fd0c96 0x3dc57448df8bca) (w 0x118447381a491d3 0x23e612d858a91cf 0xbca41bc0cb106d 0x88c6eb42f387ae)) (q (w 0x57c4d343d785f2 0x225437b82690cca 0xe7403283751156 0x1154170415f80da) (w 0x14540d887e30a1a 0x7442ae8bd284d3 0xf4a480c26f1606 0x22c40834903964e))) (q (q (w 0x241e3998bba9163 0x171463f490f90f6 0x293248cc44d088e 0xf4a1f7c38d07de) (w 0x19ca03fc36b00fe 0x19ce14a82b905aa 0x243448dc25b05c1 0x3cc1c6491d836e)) (q (w 0x142c28482e107e2 0x10942f083030022 0x247e2f584c5052a 0xbfc48f80d30ce5) (w 0x131421285e1060a 0xaf2339c5eb052a 0x1394118891f819e 0x13140db82110306)))) (q (q (q (w 0x19cc00b85eb052a 0x13942a288f89243 0x178410882b30c8a 0x30448e82e105ba) (w 0x5c2f58295017a 0x142428583f10ce6 0xaf205ec4c51242 0x17ac0c184e50462)) (q (w 0x844077891c8183 0x5c33980bd0182 0x2a8205ec295098a 0x214400a43f18bd6) (w 0xc0c2f084230c3e 0x14141c6805905c2 0xfc410885eb052a 0x15d433b84c5145a))) (q (q (w 0x61c4f486d88ce7 0x21460dd818f02b6 0x248627488bf06ad 0x6ec4908b3f10a1) (w 0x17ac05e86730a16 0x2482339c677098a 0x141c0dd8359030e 0x2f42f584c50a12)) (q (w 0x5ac37548518cee 0x2484495c1871253 0x10c427449338bd6 0x20ec2f081830182) (w 0x247417089050c8a 0x24cc0dd850b00b2 0x2f42f58295098a 0x214433988510cee)))))) (q (q (q (q (q (w 0xd644fa89408183 0x56c0be81870db2 0x131405e89211266 0x3ac36c44318bd6) (w 0x16941b9835f1122 0x1b8427384e90a12 0x54c0aa810f0e96 0x131405e8431001a)) (q (w 0xe2461340bd8bd6 0x2f626280c1017a 0x1822060c10f0e95 0xc0c2a8854d1076) (w 0xdb438940eb875a 0xdb62f58187001e 0x13aa218c1831a25 0x106c22544e79602))) (q (q (w 0x1acc35c86a117ae 0xa40c683ff07fa 0x9bc44889a7140e 0xabc19384e68aa3) (w 0x269c3ad44e78bd6 0x45424781408b4b 0x16407783588c8b 0x61c0c18cad05c2)) (q (w 0xdbc2734673852a 0xe341d480ef06b2 0xd1416c82e100b2 0x3042818295098a) (w 0x30445380bd0a22 0x29ca273c0bd0a22 0x140c2f582950ce6 0x139c05e85110182)))) (q (q (q (w 0x3ac33984ea89cf 0x2d04170860f06d2 0x178442e835901e6 0x139c1c4842114b6) (w 0x17ac14a84c50a06 0x3ae05e85110182 0x139e21083690879 0x11e427384a50031)) (q (w 0x3ac0798b4108be 0x131414a84210bc2 0x42c37544798bd6 0xfd432188f889cf) (w 0x6ec22f850f05c2 0x36c42e450381f6 0x139c06984788c1f 0x10842f085030c1e))) (q (q (w 0x14442f58295098a 0xaf223cc0eb017a 0xc962f58183064a 0x84426a81b71235) (w 0x2f428880c1052a 0x1e6421884e781d6 0x13142f580d3052a 0x181447b40d381de)) (q (w 0x17ac14a84308a07 0x1d0c07a83568863 0x139c30483ad087a 0xa542f080d30182) (w 0x2f428885eb098a 0x61c07a83ae8c1f 0xc0c2c582bd05c2 0x140c307820905fe))))) (q (q (q (q (w 0x2f428880c10a1e 0xa542f080d301d6 0xaf2181c5eb098a 0x6ec26a82ff1256) (w 0x144421883030a02 0x178406980eb017a 0xc0e2f584c5052a 0x8442c1861f0879)) (q (w 0x17fc300832509aa 0x2f428880c10606 0x131414a85e101d6 0x4c425c43038bd6) (w 0x52c1e4843708c6 0x28921d7c6591602 0x13ac1d7836d1ba2 0x187c06085eb055e))) (q (q (w 0x61c569436d8846 0x252c2c1836d057a 0x135427382110b02 0x3042f58295098a) (w 0x11e407580bd0a22 0x1ea21b6c30301a6 0x2d421d7c75b1116 0x79a218c5eb0306)) (q (w 0x143c26ac58b1076 0x144406082950376 0x8241d480eb017a 0x13141b4843106da) (w 0x61c18e82bc8a03 0xc0c1b6850106b6 0x144406085eb052a 0xda421880d3017a)))) (q (q (q (w 0x82426a4303898a 0x139a104c0c1052a 0x6ec287820901ea 0x30418180db0756) (w 0x34c07580bd0a22 0x13141b484310752 0x5440c88f88413 0x196425c87b88607)) (q (w 0x1eda1d5c7ad0082 0xeac40886590972 0x1a4c0d383ae8863 0x1ea430e806d03d2) (w 0x17dc21880410eb6 0xeac40889510c6e 0xf541fa857f07d6 0x1324160832d0606))) (q (q (w 0x144c2f5829509de 0x157401e82090a22 0x3ac26281bb0a1e 0xa540f380bd08f2) (w 0x15fc40c801481d7 0x153c18f836c834f 0x61c15b8743057a 0x824075892901b6)) (q (w 0x14442f58295098a 0x24a205ec0d3017a 0x742069c0cf01aa 0x1ed2075c06d12b6) (w 0x138a0f4c75d1606 0x2d410842098c3e 0x144c57a8d8302f2 0x8262f48208816b))))))) (q (q (q (q (q (q (w 0x6ec40280bd05d1 0x2d215bc92900b2 0x16415b85e90c3e 0x2d649481bb0182) (w 0xade0dd838715a1 0xc0e170893105bd 0x164c1f1846710b1 0xd5431c8637047a)) (q (w 0x1fe42f88a89078a 0x27043bd431f862a 0x14921b6c7730ef2 0x10c16582c70396) (w 0xf041d08695088a 0xf1425541cb877a 0x17c43fc8615178a 0xf8c2f8861708ce))) (q (q (w 0x35521c3c8110fba 0x31621d5c5d50c0a 0xe4c23a43af8b92 0x171425f844b06e6) (w 0x1caa1c9c4db09a6 0xfd63f383150bda 0x10c64b08b190ff9 0x195424d8ac30035)) (q (w 0x4c087874b0e76 0x217a087c017001a 0x249432744458ca6 0x1aba23ac5ef0b7e) (w 0x167a23cc7bd07fe 0x2fcc1ff887b0396 0x2224227830f0aae 0xf8c24183350ace)))) (q (q (q (w 0x220a0e5c5f1102e 0xc3c18b87ef0486 0xf8c19a81cb070e 0x1dbc3b585f1102e) (w 0x18520e5c6250ef6 0x12ae18b83550432 0xf6c29d83650735 0x2d9a26ac6bb07ce)) (q (w 0x136e34a887b077e 0x13541ed896d0ccd 0x111c20d841d0cfe 0x2e5437a8809089a) (w 0x135635183e50d3e 0x139e3ee82471011 0x302280c1130289 0x126c65945259b36))) (q (q (w 0x18062f687768b07 0x16b21c8c0590721 0x14440f045ad81b2 0x87e213821e83c3) (w 0x13f2084c5e50211 0x35c16144fd880a 0x140e2ea85028587 0x1462307c0c91b5d)) (q (w 0x1b40f245198bd2 0x1eb457b878083cb 0x52c5dc80cc8c87 0x23604680cc8ce7) (w 0x12e2359c1690fad 0x180c4d646eb891e 0x149c0ea47138caa 0x1d2e087883a8e87))))) (q (q (q (q (w 0x14221dac49b0769 0x1dde2ea88870496 0x2d23ccc40307f1 0x2cfc5b780110012) (w 0xeb61d683a9098a 0x1f9e32688bb0a11 0x44440cc00f1251 0x310c2e54851822a)) (q (w 0xe9c24188aa90bf 0x21ea445cc370dfe 0x1a843698bf308fa 0x17cc23386168da7) (w 0x23e6193812a9177 0xbbe17782ed058d 0x295a482c49315b9 0x13f4565491b881e))) (q (q (w 0x1e944c880410f4a 0x125456244fd8082 0x249602087a49243 0x249a27ec4fd0e35) (w 0xd8c35d492787ba 0x112419086fd0836 0xf6440443639156 0x21c456c43d987b6)) (q (w 0x24ae02087668dfb 0x24c611f824709f5 0x6361cf818d0739 0x157427c8b651185) (w 0x12de24784b69273 0x371a0fdc38103f5 0x23da1c0c07b01ae 0x45443b494987de)))) (q (q (q (w 0x128432548778c06 0x58c338494f8c06 0x25862e68a5292b7 0x156a4b3c5d1103d) (w 0x2c4a119c23307a2 0x1dec26d85691046 0x13d420d84410c4a 0xe7a1e8c5c506f2)) (q (w 0x1be4354886d059e 0x2bca167c56f0dee 0x18c3328691157a 0x2fbc1cf8a070046) (w 0x1df432a82cf07b6 0x106c3b8877907a2 0x13e427a8243083a 0x2222011c5c506f2))) (q (q (w 0xe1431243d18be2 0x271421b455b8ef6 0x24140d285ad06e6 0x1dc421084610926) (w 0x91c3d384d28adf 0x244c1aa85bf0be6 0x9bc12c83db13f2 0x1aa62948bf7082a)) (q (w 0xdcc1cb8a150a19 0x8a41cc81d0872f 0x2eec33f88c10486 0xc5c28e83970e66) (w 0xf6c20a86a9061e 0x1dbc12c8bf70aba 0x163c0e284c90ade 0x9bc2ad87750a52)))))) (q (q (q (q (q (w 0x1ccc28e83968453 0x105433f83850ede 0x9645fb8ce10aba 0x17c41e88c21177a) (w 0x71426482290efa 0x156c3ba85290b1e 0x384316422984de 0x260c47f83850ede)) (q (w 0x284c53a81bf11da 0x14a4114826f0982 0x1aa42ad41bf8ab6 0xc3c0df8258872f) (w 0x9bc0368899072e 0x137457841bf8ab6 0x1de412cc6550e26 0x2f5c4de41bf837e))) (q (q (w 0x2864445867d072f 0x105443c439989b6 0xf46338888b0746 0xf6e1b084150741) (w 0x120c05c8bbb0995 0x2f5c19e841d020e 0x2c941bd836507a2 0xf6c44585f1140e)) (q (w 0xdac21b40b980da 0x10764a58aaa87a3 0x7ea265c27d16ed 0x1a4448c41fb8ba2) (w 0x17462c881d48adf 0x1d5233ec5e91545 0x1f8c1704691940e 0x37434885150362)))) (q (q (q (w 0xf64196855d089a 0x1dec3ee8809124e 0x316a348c4850096 0x1a0c35d83b9095e) (w 0x2e4431b82130902 0x15742ba82111012 0x177414d87e319d6 0x1a442f8872b0bb2)) (q (w 0x12c3bd81b10a2a 0xcb40f38b6e8d53 0x1104284855d0c6e 0x136235dc1b10a2a) (w 0x7430981710782 0x3bc382868b0a6a 0xb840f3869f172a 0x27341968331066e))) (q (q (w 0x17c1cc44d98be2 0x13bc00e8177108e 0x9ec025877b0d22 0x131c5d843998ef2) (w 0x12c3bd803d09b6 0x22ca37cc3730ee6 0x10f41cc808d005e 0x1b1c2d684dd0e0a)) (q (w 0xdcc50c86f910d6 0x136431b855d106a 0x1aec2ea85db097e 0x1aa40d88515038a) (w 0x273444a84830902 0x13bc3bc86910ee6 0x236025877b0be2 0x136417085c511c5))))) (q (q (q (q (w 0xdcc2ae8637065a 0x2342e787930a12 0x13bc3b989cd112a 0x14540e286910be2) (w 0x1aa4025877b0362 0x131435d408d8ef2 0x12c3bd85f1011a 0x16c2046c7790d52)) (q (w 0x2c94211877306be 0x13bc1fd84dd0172 0x12c3bd87710ef2 0x3746e140b98eaa) (w 0x22540af821306c6 0x23320afc4ef067a 0x24c6e183638102 0x1a640ea439981ea))) (q (q (w 0x1c1419f84d98ff2 0x120c363870f0732 0x1d542f880b902be 0x234174804b0ef6) (w 0x2363b887790d22 0x23c1b984db121d 0x1b1c6e2870501ea 0x244c294830b0e1e)) (q (w 0x19fa047c5f107ce 0x8dc26d8b9112a2 0x2e9c6688c9f0aba 0x6c4444808f0ee6) (w 0x1dec1f3858f0be2 0x23e3be808d0096 0x15741fd87471011 0xdcc0c7850f1202)))) (q (q (q (w 0x9bc2a8865911da 0x1df4025877b0b1e 0x8a43b984c500da 0x1dc4047875509de) (w 0x1dba025c77d011a 0x12e025808d870a 0x2f32047c40f0969 0x178c54e40b987b2)) (q (w 0x6c4402804a82bf 0x1cc01781848453 0x7cc5878279044e 0x144c02c8da302f2) (w 0x1c3a039c1b1167e 0x9e4387418580e2 0x36d21ccc1b103e2 0x8a41cc804d030a))) (q (q (w 0xe660268db4830b 0x18941c985290ef5 0x3ec08543938ede 0x1de406e8393115a) (w 0x56c0bb83990682 0x1cc3b981b1030a 0x1ce395804b0452 0x23dc2c084550c9d)) (q (w 0x17642ee829b0422 0x1cac039883b197e 0x1ce11481b10096 0x27ca085c0ef1621) (w 0x12c395883b1b42 0x2d3c38741778362 0x21920bbc1b102ee 0x117a0c2c349094e)))))))) (q (q (q (q (q (q (q (w 0x2c440c285df09fe 0x5dc02581b1094e 0x32c4588417781f2 0x1c3c0bb85230e6a) (w 0x193a0bbc1b10096 0x5e40fa418584d2 0xa6c6d0870f1a6e 0x17a45b7804f034e)) (q (w 0x25cc5d38513075a 0x6c40bb872b098a 0xfec4b142298096 0x13c02a859703ea) (w 0x1f8c5b787930aba 0x15613c81b10bba 0x7d4446815b0725 0x1e4c02c804f05c2))) (q (q (w 0x15413c876f16de 0x8a43b985290e1e 0x6c40bb86250ef6 0x42c38242698096) (w 0x134c0ad81f500de 0x9e402a8269097e 0x18943bd8529169e 0x1dcc38781b102ee)) (q (w 0x2d7a02ac04b0452 0x120447f8bf107fa 0x29d41b683650b52 0x1dcc3bc85290c5e) (w 0x12fc51c410b8ef6 0xb8406e810b0b8a 0x1541d5883b1b42 0x5dc3b786250e56)))) (q (q (q (w 0x1de4114804b0362 0x15741078bba80ab 0x119c29083730e5a 0x133446084490896) (w 0xe32134c5bf0b8a 0x13fc02c825f013a 0x9a204ec503110e 0xe4c04e810b097e)) (q (w 0x1dec3b782e101ba 0x1c3c0d881770c4a 0x7b411487730ef2 0x1cac41d807300aa) (w 0x160412f409d8096 0xa6c4a48211012a 0x20ec04e85d90bba 0x1c3c0d881770e56))) (q (q (w 0x1cc02a81ed0096 0x316c04280b2812b 0xffc133867f08ca 0x165c2cc83fb07fa) (w 0x216109855d0afe 0x193c324849b0cbd 0x7b40f78095010a 0x14a43878c2100aa)) (q (w 0x1dec3bc82290ee6 0x12c03981770c4a 0xfa41f980ac813b 0x77c02c838d0102) (w 0x254042809d1b16 0x308402a81ed03de 0x8a43b985290e1e 0x5dc312877b0ef2))))) (q (q (q (q (w 0xd2402580730362 0xd240c240558096 0x15447585730baa 0x6fc3b840558096) (w 0x1ce02a87550096 0x175c20c8a8f0c9d 0x187c5a88c5a810b 0x221c43a40958bd2)) (q (w 0x271462b409d8422 0xdcc042809d0a8a 0x15cc2888c3f121a 0x13143aa804b0e56) (w 0x1dcc2f480550ede 0x25404e408580e6 0x70c2c0857f0bbe 0x63c0ad850f05b2))) (q (q (w 0x154447689a706e6 0xba4262804b0e56 0x9bc03987730bd2 0x1dbc3aa80850ef2) (w 0x2ea02ac38500aa 0x1414327407381f2 0xd2402a408588be 0x116c387404b8096)) (q (w 0x2db425c81a300ab 0x1de43bd85f10eea 0x18bc1c286250cb2 0x2eec5c640958ee2) (w 0xcdc3cf84db172a 0x20245c88637090a 0x1dec2f8876f12a2 0x2b602583850c4a)))) (q (q (q (w 0x2c4a011c0230fb1 0x42e24180bb8aae 0x163c3cf84db0046 0xe143b786250ef6) (w 0x12c3ba85690ad6 0x8e0258095015a 0x1a403189591781 0x1c3a04ac39f0d1e)) (q (w 0xbcc04a877912ee 0x8c3be8a4118c6 0x18943bd84670ee2 0xe143b783790d2a) (w 0x251204ac04b0eea 0x1c143aa80f5136e 0x185c460833f0aa2 0x1de43b7837908ea))) (q (q (w 0x25dc60683490d8e 0x8c3be872b0e1e 0x120402587750ee2 0x17942224095812a) (w 0x2b404a877a815b 0x1df43b884810e56 0x30343b840958046 0x223449c88a2815b)) (q (w 0x1f6431685c501ba 0x1df4025877506f2 0x2b43b780950046 0x1dc4011877d0936) (w 0x12e199866a8047 0x72a04ac53104d5 0x1dec40882cb032e 0xe143b7862501ce)))))) (q (q (q (q (q (w 0x1d54011876b066a 0x1df412c8770815b 0x304c3b84177815a 0x1dbc1b98b84830b) (w 0x171c06e80e7134a 0x6143f482c50596 0x8c3b581970936 0x175c6bc41858ee2)) (q (w 0x171c3b782c5170a 0x13dc06e80e706e6 0x6142ae8bb509f6 0x8c3b581970ee2) (w 0x1df432a81770eea 0x2b63b88755015a 0x1dbc3b581e30ee9 0xe1431781778046))) (q (q (w 0x68e608899e830b 0x1894073877b1022 0xe14011876b0ede 0x1dd40c2877d066a) (w 0x2320c2c0230ed6 0x8c3b5833508fe 0x23605681850a2a 0x61404683b50ef9)) (q (w 0x2363b8872b015a 0x1dd401186690ed5 0x1c3c0e1845a815b 0x126c25a41bf8ee2) (w 0x2d7a0dfc1bf0ee2 0x167c617844907fe 0x9b42e085f30b46 0x1faa0efc8890a62)))) (q (q (q (w 0x18520f6c5f318e2 0x7be1ff852f147a 0x15fc0d3861f1205 0xa1c285850f0a26) (w 0xb1c2f484c5031e 0x1dcc30d87050596 0x149c185833f069e 0x119c47f88bb1182)) (q (w 0xdd40f681ef16be 0x5dc0e1870f06e6 0x1dec3be80e703be 0x2343bc876f0c4a) (w 0x348a0bbc0230ed6 0x112c1a881ef0836 0x39c0bb899f0b46 0x2343bc80230ed6))) (q (q (w 0x5de3b786250ef6 0xdd42e0841b0459 0x11241978333069e 0x39c0bb8b49089a) (w 0x1dec04687790ede 0x5de011876b0c4a 0xcb4325860300a9 0x8c3b587711692)) (q (w 0x83c1098b38834f 0x18142ae85810422 0x1cac196864b0c9a 0x2343bc80230ed6) (w 0x2dd410b80b683db 0x2fcc30a85970b3e 0xb2c1638b89051e 0x39c4b583fb03da))))) (q (q (q (q (w 0x1de405684ef034e 0x12c425680230ed6 0x6fc3b8808d02ee 0x1df43b786250ef6) (w 0x147c034857a816f 0x281c1cf89d90b92 0xdd43de844b1432 0x119402a41ed81ce)) (q (w 0x13bc0d381ed016e 0xfec25884ad015a 0x1dac3b781bf02ee 0x2343bc87710046) (w 0x227422d40558efa 0x1dc43be80550e1e 0x1dc45658054811b 0xe140e54055811a))) (q (q (w 0xcd40c284ef1022 0x154011876b0ab6 0x15624b8cda8047 0x28ba046c3c1112d) (w 0x73a056c48d092e 0x37c53e40b78202 0x616333861c82ef 0x69e262851107e1)) (q (w 0x299a0dfc3af0ea1 0x72e04c8145023e 0x12ca0f6c57312fd 0xbec06242298cae) (w 0x283c10886e30846 0x4fc04d80990126 0xbfc10840c58e7e 0x4ec04c8a0f095e)))) (q (q (q (w 0x20c040873f0136 0x1b1c07a86e28277 0x123c24c8a0e845b 0x1e8c07b8a8684b3) (w 0x96612c87ae84d3 0x204062813b028a 0x47c090807b0106 0x283c1b88826818b)) (q (w 0x30c21e413b880a 0x2c402683710dc6 0x10419585ed0276 0x1ec04180810f5e) (w 0x9640a082690242 0xf5c17c834d0132 0x47c0628cad0686 0x1ec04180810e7e))) (q (q (w 0x29e05383f88187 0x1343d78405049d 0x26430d86e3002a 0x454041807b0186) (w 0x29e02880a6809b 0x29c02e83e90161 0x51c129825b049a 0x1b8c08a8015009a)) (q (w 0x1ec041861b024e 0x20c12c80990186 0xd0c2548144809b 0x1cfc026892e80bb) (w 0x1e12026c0c30102 0x37411687c315fe 0x20c0a2813f163e 0x24c06c80230236))))))) (q (q (q (q (q (q (w 0x1ec02680d10dc6 0x9643978140814f 0x364011811b0106 0x13406886e30126) (w 0x32b43c2832d00f6 0x136040873f014e 0x44402680d10249 0x10342a383d2814f)) (q (w 0x31614886f28187 0x34606b80d11251 0x38c27680b71015 0x21bc412833901be) (w 0x8ec12440b7832e 0xcec120856b0336 0x4864d782488237 0x4ee3088759086d))) (q (q (w 0x1fd4164823f1a65 0x1043e9419b8512 0x3ec0798928845b 0x8ee10e82ac81f7) (w 0x1e82124c31903aa 0x1043d1424d8082 0x966065890a849f 0x96e15480c91751)) (q (w 0x363a134c3eb0821 0x170c544426b8942 0x371430d816a8523 0x1cc4063813a8537) (w 0x9a209dc1651302 0xc5c1f242698796 0xa4614882a885f3 0x4aa17dc9790f55)))) (q (q (q (w 0xdd426a4339914e 0xe0c286433f912a 0xa6448f43418aea 0xdb61e8800e869b) (w 0x1aa1c2c08b0255 0x129c22b406b8472 0xe661fd870a8727 0x31616380c50595)) (q (w 0x71a1d5c57f1599 0x108c21c43ad862a 0x14a447288a4875f 0x71c3a88d3c876b) (w 0x6e447b43c18512 0x2641a581448373 0x263445382248797 0x33c08883cb044b))) (q (q (w 0x4545c0822487d3 0x2044c642258c06 0x972091c3cb0246 0x3c57343f19426) (w 0xc8c18e81b887e7 0xfc20dcc013114e 0x207a1f8c8ed061e 0x36e39480db108a)) (q (w 0x111600c80151031 0x2144092807b0825 0x17dc35740098012 0xfce00a83f28827) (w 0x1e6a22ac2390409 0x63c59b445b862a 0x1a7c1848be288ff 0xa2407382c90322))))) (q (q (q (q (w 0x12361ba8bba8593 0x18520fbc6a103ed 0xb22250c31919aa 0x1a7a164c2890b2a) (w 0xa242ca879b0612 0x12e197804a8613 0x2cc04c82810255 0x1ec01b802f0342)) (q (w 0x179423d8438806f 0x127c6b141a18bfe 0xbfc3044281884e 0x11ee254891485ff) (w 0x12b603480cb020d 0x832266c5cd16f5 0xcec369420d9776 0x20443ff820f090a))) (q (q (w 0x134e2f88b911012 0x13760588a3f00e9 0x232405480510e79 0x1e5a276c2d70102) (w 0x280442e836b1a62 0x35c5a944ff80f6 0x22a40f7847c8a07 0x1222282c5c10836)) (q (w 0x11241ba84899176 0x1b3c1a785050896 0x1d940ef8c610d9a 0x141619a875b01ce) (w 0x8a28fc5fb0045 0x148e18a852181b2 0x31e2114c4090451 0x8a2a8cad7129e)))) (q (q (q (w 0x36419c42998532 0xce62f4854281b3 0x150e2b389d10b39 0x96a2adc21d12ad) (w 0xffc1d0425b869e 0xc8c011457b811a 0x6060c080228647 0x8a0bac1750045)) (q (w 0xae401142bb8576 0xaf615e80228573 0x8a15ac2b50045 0x1f6c01145ad8ff6) (w 0x35606a80228b63 0x8a067c0cf0045 0x179c01142b38566 0x17b62f680228bcf))) (q (q (w 0x8a2f5c5eb0045 0x5ec01142b18562 0xb8e171802282f7 0x8a14ac2950045) (w 0xc740114297852e 0x5f60be8022863b 0x8a0c1c1830045 0xa7c1744187830e)) (q (w 0xb9614f82e485d3 0x8a195c29f0655 0xc9c01142af855e 0x17ee4538022864f) (w 0x8a301c8af0045 0x26ac0114609927e 0x18764c980228c23 0x8a0a7c14f0045)))))) (q (q (q (q (q (w 0x271c011462593a6 0xa1614280228cd3 0x8a347c7450045 0x1ca4011469192e2) (w 0x1aa64a380228d43 0x8a35dcb2d0045 0x296c01146f38e72 0x1c165e480228df3)) (q (w 0x8a387cbc30045 0x263401142bf857e 0x1cae3a480228e53 0x82110c29f0441) (w 0x4bc0114021853e 0x146614f8518825f 0x8a396c7df0045 0x1804011472f9462))) (q (q (w 0x33614f80cc8c03 0x8a398c8270045 0x24cc01140bd817a 0xc9619280228e67) (w 0x19ca069c0d30045 0x23e4011429f853e 0x1cd64b080228ce7 0x8a39cc9670045)) (q (w 0x69c011434d869a 0xfa61f48022834f 0x8a112c2250045 0x6e401141238246) (w 0x36e06d80228373 0x1aba011c0d90045 0x17c431b87dd07c6 0xf64493839e81b3)))) (q (q (q (w 0x1cfe41884868e7b 0x1d160e88bcb073d 0x1bb23a3c15d0559 0x16923a4c0f501de) (w 0x824275851302b6 0x1e942f48369098a 0x24f429387a30b26 0x28bc0ea89c31012)) (q (w 0x1d460658d908b4b 0x14a45de88ff0419 0x27445ce420d8be2 0x2ef42cc88ff05da) (w 0x83c404881103aa 0xa5c2f047558be2 0x23d439447598c0a 0xc7415e476b8bf6))) (q (q (w 0x17a442a4297852e 0xbe218ec4610842 0xf2c2fd42f9861e 0x157c36e41238246) (w 0x19b4263853a8797 0x19ac35188ff0dde 0x67414784db1212 0x15ac16582c709e6)) (q (w 0x1bbe3ee89991022 0x1fe40ea88bb0d31 0x1dbe08889288d33 0x11b435e86df090d) (w 0x2e2a35ec5cb0c72 0x2fe05f8c1d15ca 0x1b7e3d58c0d0f19 0x57461c47718f6e))))) (q (q (q (q (w 0x1f842eb86688ee7 0x8123bac3270a42 0xa861508c870626 0x2b023bcc3c50a75) (w 0x329a3bdc7ad01ba 0xf5c2da404b8096 0x91c437477d9172 0x14a44eb42478486)) (q (w 0x185c5aa86190bea 0x301c0b287788f27 0x1dfa0fec1fd122e 0x5740b185c7139e) (w 0xfca3bcc2ad0552 0x11621f9c4250846 0x20ec324445980b2 0x24d405e87608f2f))) (q (q (w 0x1ec2178419019a 0x35c3868b9b087a 0x1d6c06e8aa506de 0x10ba3cfc5e9181a) (w 0x7041b780d7098a 0x954029888f1252 0x17a43cf8303028e 0x126c3e683490e4e)) (q (w 0x174c41e47a78d8e 0xba449b82db06be 0x24a404380d70046 0x51c12a8053111e) (w 0x1f6e36383490606 0x18641b0848d0b45 0x371418588a51226 0x1d9429485a911fe)))) (q (q (q (w 0x1f343b3870d12ee 0x3743af8c0d0eb6 0x1d92246caa5003a 0x14c0e081ed0fb6) (w 0x1234181814704aa 0x126c1a487270ebe 0x1542181c7cd0ece 0x123624d8655170e)) (q (w 0xd2424687a70605 0x17ec0c086248607 0x201c1748520891b 0x17342eb85d91806) (w 0x20242b484d88aa3 0x155c34d856e8b53 0x49c0898211046e 0x1c9c4d8837909b6))) (q (q (w 0x18940c18317061e 0xc542f5830b0a46 0x1d5a2b7c75f1256 0x1e9e05e851102d2) (w 0x39c19a81a317a9 0x290c2b786988347 0x15be4958809090a 0x16a418b8bab09f1)) (q (w 0xbd422385c50836 0xcc42b7863306f2 0x24ac2f881a3066e 0x1a6426d85568347) (w 0x20441bc84850ad6 0x68e49581a30fba 0xc543d385ed0e5d 0x68c3b0892b0616))))))))) (q (q (q (q (q (q (q (q (w 0x1214495869905eb 0x155e1818756888f 0xe6a047c08f1161 0x31c21b835f0172) (w 0xdcc3b384db011e 0x122c47d87690342 0x1c9c2328713043e 0x2e621084610b1e)) (q (w 0x17b429e8aff0ead 0x10e421b83d10ed2 0x23c25980c70caa 0x37423084210e4e) (w 0x31e424a81a18812 0x118421088630172 0x100c56540b981ba 0x87c0d08c78843f))) (q (q (w 0x7ec21c41a1892a 0xec4245808f018e 0x108406e80b90342 0x23e24a88dd08c2) (w 0x11842108add0a05 0x24dc3af40b9892a 0x1d9c2f685e906be 0x2e44158439086e)) (q (w 0x23c3b284610842 0x2e632a8ace811f 0x16da0d0c5f1067d 0x144405e84c50442) (w 0x68429b875f0bd2 0xf1429388090aba 0x75419884470ec2 0x17c466f81a30ff2)))) (q (q (q (w 0x25dc207876900ae 0x23c3ad892b0e1a 0x111c3ee41fb8b1e 0x7ec38689770ed2) (w 0x7ee047875b1256 0x21cc3b081e30aad 0x1cbc317865500aa 0x7ec18a85ed0616)) (q (w 0x87e047875b1256 0x7ec10f82f50ed1 0x220a0fdc08f0eb6 0x1d5c02b8237040a) (w 0x1b6405e8211007a 0x1cbc018822b0226 0x49c30d85ed0c4a 0xc3c29183150256))) (q (q (w 0x15e3b087270616 0xba41bd88cb04b5 0x1e7c05e84d5065a 0x1d5c1e289fd0fba) (w 0x1fe40ea86990ebe 0x15c66f89c3089e 0xf9c0d188890ec2 0x24ac02087690be2)) (q (w 0x7ec3b2808f0eb6 0xa3c024845480af 0xb2c0ef8355133e 0x39c0f18505058e) (w 0x1d943ad83030eae 0x23c3ad892b0c5e 0x8120d1c05703f6 0x78c28282cb007a))))) (q (q (q (q (w 0x1d5c36c823701ce 0x60c181861b0e52 0x17b4312872f030e 0xc3c2918315062e) (w 0x15c31781a30616 0x1d6c495872703f6 0x60415e403d811e 0x1aec03d8a2280af)) (q (w 0xf601e875c811f 0x9b4153821d0b31 0x1245d541a38626 0xd0c2f7880083bf) (w 0x84c444853104da 0x1ec06a812a83f7 0x150c5c48762843f 0x8e43b142218abe))) (q (q (w 0x15ac408422b93a2 0x10a4079845e84b7 0x21bc02287f481e7 0x195c1938628854f) (w 0xc0e24c8d9285eb 0x1dd21d8c61f0a31 0x29f21e8c6f30cae 0xcd44cc86bd0bf2)) (q (w 0x149c0b78b1d0f5a 0x114c4f7884117de 0x5be1448a790982 0x10a63fa89990f29) (w 0x29f442580c90c81 0x10a419a832f0f5a 0x29e4229816f06ca 0xf4414484c1093a)))) (q (q (q (w 0x1dec45e416f849e 0x1ea2223c73710fa 0x189c29386571a32 0x91c5ea85ef0c56) (w 0xcd443e82a7040a 0xc342f2884b0f5a 0x114e14484530616 0xcd411c82a70851)) (q (w 0x111c08487ad0c86 0x114c15480c70196 0xb0439b816f124a 0xf441278289038a) (w 0x2f74395416f8082 0x151c2dc423980da 0xcd431d8a2f0aba 0x29dc3d68cef0902))) (q (q (w 0x195c4bb840f158a 0x98413787a90e2a 0xb9c01e824f0472 0x5be02082c102de) (w 0x2e5211cc0d709fd 0x24f41078951066e 0x17c4444855f15de 0x1afc5e6889e87a3)) (q (w 0x15a424283e08853 0x260c5d243e187b2 0xa2c14681630ef2 0x111e15482ad0b8e) (w 0x142a229c335063d 0x5ba22ac5091a3e 0x5bc3c0449d962e 0x205c2408ac48967)))))) (q (q (q (q (q (w 0x12cc54885ef0e2a 0x195c3c0849d0f5a 0x1bcc18183b0893b 0x17542eb85ff0e2a) (w 0x150432b80911522 0x5f401e4091962a 0x17342ec82b882fb 0x12141ec8a6a8763)) (q (w 0xdcc0c78bfe8967 0x13fe07385070a12 0xb2c23fc37308fd 0x13fc51a832d133e) (w 0x21ba281c57301ce 0xbb450f406b80d6 0x129424f8bae85db 0x14661f187ee8a0b))) (q (q (w 0x148e2e188b517aa 0x332a29ec0910f45 0x6a42fd4543866e 0xb8c14a8c4b05b2) (w 0x80404981c08a8f 0xd242538157028e 0x1924206865e8aaf 0x26412b824b015e)) (q (w 0xdb212bc5510046 0x70c33c858508c6 0x15be14a88148aa3 0xa542b782e3100d) (w 0x93404182568adf 0x11ec15f8557175e 0x1c5c1a48b1104d6 0x95e14a856f0e76)))) (q (q (q (w 0xb543548aa90f5d 0x331c1a487b1052a 0x82a15fc0f90f42 0x3542a886bb04a2) (w 0x17ec02b420b8692 0x4c410580578e52 0xa5415f824d0bda 0x331c03d80d50e76)) (q (w 0x1c3a105c71701f2 0x19540ba88fd0b9a 0x16c40d489290e52 0xb8c2a38c4b05b2) (w 0x24a215fc349052a 0x3a2a8c01b12ee 0x195405c8b87129e 0xf1c38245578936))) (q (q (w 0x15a2b7c00f0972 0x17342eb856f0b0a 0x3424d88fd15aa 0x2de403c405781aa) (w 0x1ca434880a304be 0xaf40c0802d030e 0xfe20c0c0d5001a 0x1e45cb82f10722)) (q (w 0x6042fd80a304be 0x3424d85cd0c7a 0x21e043812a80f3 0x1e468a87290bf6) (w 0x21dc02b80d5001a 0x155202bc49b0aae 0xdac5cd83d30e66 0x1e604480d5001a))))) (q (q (q (q (w 0x102c1e380770075 0x22406a851b00f2 0x2240958323055e 0xa5416a8057001e) (w 0x21dc06a82bf0f9a 0x3d407785510aae 0xd2412b820b0936 0x1cd450587048077)) (q (w 0xec20e88c30bae 0x3bc15f855101aa 0xa5424d834901ea 0x123201dc2570416) (w 0x230c11b82110b9a 0x34342ae857111b2 0x18bc29486b11842 0x15e0fd803d04de))) (q (q (w 0x2e6c28e81b708a9 0x1ec5cb80370046 0x13bc02b8719044a 0x34c09780c1017a) (w 0xd240f3849b03da 0x13345c04077852a 0x1ec5cb80370046 0x126c38f8037844a)) (q (w 0x79c06980770182 0x7b41a4812f052a 0xdc39040778936 0x34c03b80c10936) (w 0xd24097829503ce 0x24a43e6849b03da 0x79c07c80ef03da 0xec14a849b0692)))) (q (q (q (w 0xbf42068bae806f 0x1ed4302812d011e 0x4c402b8a110246 0x93406a87b70386) (w 0x1cec3d78cc700f6 0x3e405e84ef0e2e 0xec01b8349025e 0x4440438928806f)) (q (w 0x50c44785fb01a6 0x2c4424d815503da 0xa541a481e71a56 0x298a02bc03b006e) (w 0x2ebc2d6870301aa 0x17ec38b847b0102 0x2c4413581550e52 0x15c1a481e71a56))) (q (q (w 0xde01d8037052a 0x151c16c89f50079 0xaec15c834502b6 0x17b429086010d1e) (w 0x102c004403b852a 0x1ec51f891b080a 0x1c2a02bc09901aa 0xe8c24340778106)) (q (w 0x14d404689ee80f3 0x15ac2b4810a810f 0x3be2f886370fba 0x1a7c509833d0ccd) (w 0xcdc1a88331172a 0x1b244e6808701de 0x152417a410b8be2 0x148419287748247))))))) (q (q (q (q (q (q (w 0x2b62091c2950246 0x6d42228d8b0a9a 0x148446d8c7d158e 0x1dd465680f5064e) (w 0x49c018876e825f 0x179c06986730c4a 0x1bca097c12f064e 0xb8c091812f0cae)) (q (w 0x248439b41238076 0x4c06080410036 0x48e0918017001a 0xc8c2fd8cad158d) (w 0x32b4563888e825f 0x60660789f28287 0x61e08880cf024d 0x520dac521024d))) (q (q (w 0x10f20dbc0f51b92 0x6dc1ab835b0bda 0x454290812b0106 0x61e0c3821f036a) (w 0x32b404085210255 0xd6c2f0412b830e 0x546ce82ff0032 0x15c24c848f0106)) (q (w 0x9dc0e580991236 0xac419185fb195a 0x50202bc40f052a 0x4aa0a2c14505a6) (w 0xdc01d812300ae 0x1c6c2ba879880af 0x2084225893506e6 0x3d4458801b003a)))) (q (q (q (w 0xf424c85ed01ba 0x60c397412b85c6 0xa540a1812f057a 0x4be24c85210bda) (w 0x4b405185fb024d 0x1484171812f0256 0x1cc45c140a38d8e 0x6c09280890066)) (q (w 0x1b1c29080f5025a 0x49c04f85fa8067 0x4cc1704089814a 0x148414a8089014b) (w 0xb82044c03311c2 0x23840198089027a 0xd142fd4033852a 0x8a044c127027e))) (q (q (w 0x22e1a28cad0116 0x8740d084f309a9 0xd440ea89a703a2 0x202427389fd069e) (w 0x22c0a384810c72 0x4545c183b900da 0x1484171803d0112 0x1c8c390803b0be2)) (q (w 0x1cba044c123006e 0x1a6438d830b017a 0x20844a98449126a 0x3d400d801d1162) (w 0x28c019808901ba 0x1c842f685210d8e 0xdc02b87150e46 0x48c01d82e3007a))))) (q (q (q (q (w 0x512019c51f0b1e 0x47c00f8821129a 0x1b40558261020e 0xf406e807509ba) (w 0x17b4009800d05c6 0x1d405540578a42 0x15c32283b70106 0x15e009800d05c6)) (q (w 0x2260aa80a50249 0x2eec051c3750965 0x20c052c3b708ca 0x2cbc05240898112) (w 0xa5402b8089025a 0xb8c29085ed0c4a 0x47c055405782a6 0x126404d814500ea))) (q (q (w 0x185c0ea83c500ae 0x17b429083f50c4a 0x1cdc00d85f1081e 0x4c0a987530e9e) (w 0x147c0198017001a 0x48c01d82e3006e 0x1f0c25e87ca8067 0xb8202bc7d70faa)) (q (w 0x4c409a80af0496 0x20c597808b0046 0xa5425c86eb088a 0x196418185210182) (w 0x22601980370246 0x45424780930289 0x102c00484451252 0x148436383030112)))) (q (q (q (w 0x48c01d80330cb2 0x2f438c4009806e 0x2fdc27984cf0e36 0x2265038b251606) (w 0x1f74404834f0ba1 0x2241fd84b90902 0x1c8432c80eb157e 0x1c7c171803d0246)) (q (w 0x2401b87230066 0x1bcc3db40098076 0x2f43d785290067 0x2263da855f0f62) (w 0x22e2f383270b0d 0xd3c45d8b950d5d 0x20444048831066e 0xefc04587b70a62))) (q (q (w 0x149c044895103d2 0x1ee43da826f0cba 0xb8c01e8009006e 0x8343ee40898076) (w 0xcc4e18415069e 0x255c3d880bd0f5e 0x1ed413780890b3e 0x1ee4171803d0cba)) (q (w 0xce01d8009006e 0x1fbc08581810f41 0x7541e2847d074a 0xcdc1a786cd0ff2) (w 0x20243ee8683065a 0xf414a85f1139a 0x27f4019858f05c6 0x2401d80370f72)))))) (q (q (q (q (q (w 0x1edc193872e8113 0xb8c26485ed0112 0x1eda044c0090076 0xc9c26586790b1a) (w 0x63c15e82970bf6 0x14844d388ed02b6 0x1cec171803d052a 0x1c5c04487af0bd6)) (q (w 0xec00480370f72 0x138439740898066 0x14840a78ad90c4a 0xc9c12686390bde) (w 0xd443ee87b70bce 0xdc3dc82e30112 0x3292044c03b0012 0x20413e82350566))) (q (q (w 0x9340ab82010a92 0xd8a045c73b064e 0x4540498015081a 0x288c10f81290e06) (w 0x55c191808104fa 0x224240873b0c3a 0x29600487170066 0xd8c0a28d5d1945)) (q (w 0x74c203809b00be 0x298c46d815b175e 0x148418583530c4a 0x1e8424286990bda) (w 0x120404587b7014a 0x1c5c171803d0112 0x2401b87b90e76 0x1e02004c0330076)))) (q (q (q (w 0x12441db40338082 0xfd40ea40378916 0x1ba41ab86e10a4e 0x22608783568077) (w 0x24a4571803b0dc9 0xee0448a0b06ba 0xdc44883730349 0x145c01e835f06d2)) (q (w 0xde49483570076 0xdc01dc4731595 0x13541bc81a0806f 0x121434c408993fa) (w 0x27340ea8cdf0112 0xee40b585f107ea 0xda402086e50dc6 0x22e1ab80370dda))) (q (q (w 0xd5c04585510ea5 0xf45b487008117 0xd7c49485170a22 0x22e0458370814b) (w 0xfd405287430dc1 0x1bb41ab80410dca 0x1d4a01bc08b006e 0x1c0c1ab8037021e)) (q (w 0x22e5c58702806f 0x53a052c0410dc9 0x179446840eb806e 0x29404586ec8217) (w 0xd32045c0370dca 0x124c05640a58bda 0x43e3038280815b 0x141208fc0f90e91))))) (q (q (q (q (w 0x195402a4123892a 0x4ae06b836c80ab 0x36a096c3a90671 0x30439940db8bda) (w 0x4c600b83e8825f 0xa4209ac23d0455 0x17c466f413d862a 0x23e006808e827f)) (q (w 0xf820a1c6510ef9 0x182c101414586fe 0x4ee09d87ec8303 0xf20c1c2790079) (w 0x5d401e418784f6 0x68628b803c82eb 0xf20dac5130079 0x9fc01e41b78a2a))) (q (q (w 0x7a613a803c8397 0xf20f6c2730079 0x1bc01e407180e2 0x5ee0bd803c80df) (w 0xf20fdc2e30079 0x6ac01e41a98352 0x6b60d6803c8357 0xf20d9c1b30079)) (q (w 0x5e401e41b18362 0x5fe0bf803c82f3 0xf20eec1dd0079 0x7cc01e41af835e) (w 0x7c60f8803c83e7 0x6f201ec1f50079 0x7140e041bd838a 0x62e0e2818a8383)))) (q (q (q (w 0x146a0fac1c505cd 0x71403a4203838a 0x7160e282e880eb 0x82e18c877303a9) (w 0x8362f5817d09d1 0x10ea10fc1b10a15 0xd6c2f6852108c6 0xab2112c441006e)) (q (w 0x170c469422b91a2 0x56c27585270c2a 0x6f2115c5e90456 0x68410641bd84a6) (w 0x14941ac85068497 0x1ba41ae89290ae6 0x1bea129c929036e 0x10dc063879b181a))) (q (q (w 0xc543818461006e 0x257454542578116 0xa2c4bb86e9027e 0xab410e83c50036) (w 0xc54449813d0552 0x1bb4045892902d6 0x2504380426b84ae 0x10641ad87d902aa)) (q (w 0xd7401b89290456 0x95c376808b062a 0x27341e2808882ab 0x17c43fc813f03aa) (w 0x554371849b0dd2 0x5ac0ac84b90902 0x95c376808b062a 0x24a4207801a8113)))))))) (q (q (q (q (q (q (w 0x1a0c077831e8037 0xc543fc81d5078a 0x17a40d084e281df 0x87410c86e3134e) (w 0xf1440d80ef139a 0x17c43fc81d50a4e 0x6c04486550dd2 0xdc494826b062a)) (q (w 0x95c376808b06ba 0x2262f484ea8037 0x148a00dc01b0e05 0xb1c165828f0486) (w 0x3ae00d80ea81df 0xd7410f867706b1 0x55649481b701d6 0x94c0aa81690df5))) (q (q (w 0x3ac3768929036e 0x106c4f38a8282b3 0x76455b844d0c66 0x1304451837901ce) (w 0x106c3e886fe8433 0x29041bc8a830862 0xe9c33d83968457 0x29fc1158b8f0d56)) (q (w 0x131c10c81e5073e 0x5ac1bc8a4114ea 0x56438084c10036 0x56607586ed0116) (w 0x86600d80090df5 0x262c5fa8b0b0595 0x2b2212bc0e7032e 0x31c01b8929099a)))) (q (q (q (w 0x2cac1ac8bd284d7 0x2f8c1358481105e 0x24a412b87010ae6 0x3ac376815906ba) (w 0x7d4300822484af 0x6c49482570caa 0xb040ac80eb0dda 0x2f544e680ee844b)) (q (w 0x24b4077c5f1066a 0x86407382250dd2 0x1bb4045816b02b2 0x220acc6e301d6) (w 0x54c2d5416b8036 0x1c04063851109d2 0x5ac37d8abb17c6 0x1bb42f681590496))) (q (q (w 0xdc1ae801b01d6 0x29c38c40379252 0x3ae0e5895e814f 0x12b45cf415380f6) (w 0xf20acc04906f2 0x8660e581b1036e 0x5aa112c1790079 0x24c038816b8d8e)) (q (w 0x1d2125c0b3015e 0x17b415e400b8016 0xac089812484af 0x844049800b0116) (w 0x1fa005c74f0132 0x1c1412b83f30462 0x184050408b852a 0xa34145898300c3))))) (q (q (q (q (w 0x25d446a81650b92 0x8d4044830b0f82 0x22c5dc82130f56 0xb4017802b1736) (w 0x2cc02f82c1003a 0x2cc125800b02d6 0x2e057809b0126 0x761a585810e99)) (q (w 0x1ff2016c1a10b6d 0x7a4108402f8ad2 0xdac4b4408b830e 0x1ae40c640af8842) (w 0x1ae41fe8bc082d7 0x18c43686710d7e 0x7543d6423180d2 0x1ce421e424b8f56))) (q (q (w 0x2adc27888bc84d7 0x1d2139c5c501ce 0x2e6c044402b8056 0x168c1af87c30302) (w 0x1f541bc8b690392 0x8449240758072 0x14a409d40218882 0x6061898bfc8277)) (q (w 0xa3425d80450141 0x5945db8245020e 0x269a13ac8d500da 0x9de0b287b504de) (w 0x10e0218047020d 0xad2023c3150fd9 0xda421b42798616 0x171c4f5864e84f7)))) (q (q (q (w 0x65c62689a50aba 0x13140bf88be84ff 0x90c1024281836a 0xac602087b6855f) (w 0xe1a159c3bd16bd 0x321a15fc335089e 0xd540748a7900d6 0xccc14481c7054e)) (q (w 0xa4013880a80d7 0xb4e1888136804f 0xb5622583dd0891 0x14bc48b895b074d) (w 0x15c42cb42d997e6 0x1ad41b34095812a 0xb6435f800100ca 0x184a032c5290a5e))) (q (q (w 0x2ce416cc52f0d2a 0xb9e1e28a8a85c7 0xba60d881b51065 0x29b2178c3ff1775) (w 0x60c04082f580de 0x96e19b825a85fb 0x1600280c90efd 0x1c7217fca4110d9)) (q (w 0x18dc3fe88090f12 0xc8e2f884c11212 0x128c4c888d7175d 0x28da192c7b7049a) (w 0x6b46754339871e 0x12443f9434d836e 0x7a425f869686af 0xd660db8577069a)))))) (q (q (q (q (q (w 0x2c321adc40f0e41 0x8aa1aec493120a 0x29d4263839f05e6 0xda6260837903ca) (w 0x1dda1b6c5110b65 0xdfe2b983cf110a 0xe3e3e48abb0f19 0xda1c8c6f90871)) (q (w 0x3e00c8015001e 0x152c2dc40158806 0x4c00d40198812 0x137a1cbc017001a) (w 0x1d4455743a388c2 0xea63ec85c90836 0xede0bc85450cf9 0x98405882690151))) (q (q (w 0xee62ae8b570b3a 0x338a1e7c08107d9 0xd2403943d38b8e 0x5ec15e4073894e) (w 0xb1c0698037050e 0xaf630e80dd01ee 0xfec03d80710155 0x2d5c07b859d006e)) (q (w 0xd443278d210aba 0x11aa055c4a7065a 0x13f43e443e188d2 0x27c07b814087d3) (w 0x3042fd80d3023a 0x20c04b8444813f 0x4f204bc8c50162 0x253c00740d38476)))) (q (q (q (w 0x3a08ec6550172 0x2440b7423b8136 0xfd61218baa87e7 0x21bc0c1818f03e1) (w 0x7c61cb832d0686 0x28ca039c65f00e5 0x52616982a90292 0xfb411a83c90821)) (q (w 0x60c11ac0810166 0x354c0a188128793 0x20320a1c5730ca2 0x621f6c1b10fc6) (w 0x191c3cb80ad030e 0x15cc0d885090baa 0x2ca056c655036e 0x2e02059c0810306))) (q (q (w 0x1e0a206c34d0baa 0x2f626280bd09fe 0x6cc03780f71875 0x60c1e744118712) (w 0x6dc2b983ec879f 0x2924045888087db 0x15cc24d88d91006 0x106632a8713036e)) (q (w 0xd2c04c81ed04bd 0x2c0220ec581035a 0x12045574431879a 0xd1c6a88bc68877) (w 0x2dac325444b8402 0x265c19680dd06e6 0x702234cbe7104a 0x177c042425584aa))))) (q (q (q (q (w 0x292c07c85d9100a 0x11ae3ac8210810b 0x17ec04f87351701 0xe7c1ef8b02813f) (w 0x2521efc06d07fa 0x14c12a40958b36 0x1864159844880a7 0x17042f98bf71a1a)) (q (w 0x9bc18b88890a62 0xace3de848884ab 0x7e033801f14e1 0x974310834f0565) (w 0x3184367832f04de 0x742033c0e704aa 0x31840338b630766 0x9bc00f80e704aa))) (q (q (w 0x9bc12a801f018a 0x2e1c007406781ce 0x4765c3811c818b 0x6f212ac3490f19) (w 0x1e140decbdb0b12 0xace18889c884bb 0xccc19783150611 0x19541a4811c8613)) (q (w 0x641eb8628823b 0x5346a98b45001e 0x1c4c2b986551442 0x1c4c1b6800e8033) (w 0xa6a0a6c5730caa 0x108468a887111d2 0x3c469043118bfa 0x7c2055c32d0156)))) (q (w 0x3484405806f02b6 0x1fd406e80ff0672 0x1ed438b83110156 0x1e0c25385fd0182) (w 0xc4430f40ab85ca 0x1c5c396814f0386 0x2ac06087b5094e 0xab8cbe)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2213848004917117214724),(3,220453289377796),(4,1499188),(5,623986465005850831371742838908),(7,14631420108),(10,1085491219885859020),(12,77078356138428425810927778),(13,80273342496821),(14,9408920468511067455663),(15,391843407372558341),(16,139095066730549),(17,95668384399412),(19,37936842579973),(21,81922811281449),(22,72846562344935913623519272),(23,572013784303525958),(25,139102583701558),(27,9798992004),(28,17047003262),(29,1026944424528617604),(30,8560081975006121230376),(31,47834259292167),(32,2072663),(33,4764893191),(35,972846245767192617),(37,30225470027841188217004036),(38,125354057506916),(39,1044962122310688903),(41,126455045546025),(42,140203907621071),(43,76776087785532471915823172),(46,9408771817283609903246),(48,2069021205924277774537687931355140),(50,20771479616322655758118899177258033170),(51,4649142518656474210345),(53,391846156621488175),(55,79723788034088),(56,79723788017704),(57,9408974516654398169271),(58,42207857010944292769537980714673578006),(59,936861432166809735),(60,1576312102153994317),(63,1062963875027230853),(66,77077544396111991228793015),(67,563017030543646797),(68,1062975421309026468),(69,1085469776657268776),(70,68727664648261),(71,9408924958911252963380),(72,9335137994716412035158),(74,20937876514619975096159613612529623048),(75,72543592894139377095082119),(78,631423172849414610433667858594),(79,42374010715944471315496129500093366324),(80,252556090025577527100190015492),(81,9002677710542489706575),(82,103365100068916),(83,15302025316),(85,636378258069159000362649567272),(86,631422266339584894192486891560),(87,134154848673925),(89,936843839980765224),(90,42374010715946587046437488984683856004),(91,572013781216305193),(92,1148550411231813822),(93,314474552415636292791356194862),(94,71939646596778060164030516),(95,1139543211977138364),(96,1966243),(97,9335137981520325779596),(98,9445818456959444795598),(102,1135001674030612533),(103,10000425012),(104,16107348102),(105,562982942327283732),(106,10000310324),(108,4686035994159442657342),(109,118759604920372),(116,47832917008403),(117,8892344033168151609384),(119,38388006963242143821783062),(121,999917328065290387),(125,1080982120351064196),(132,1148557008704381090),(133,139102315380757),(135,14698602683),(139,1126021966459404435),(141,572013781216280623),(142,1148550411231936695),(143,100615448461398),(144,38387453335714109019439118),(145,14967038156),(149,119861264629893),(150,1085494519159013581),(151,72544109497576520995094580),(152,1148539960636350516),(154,69825900978223),(155,32989308690452),(157,7969556451925133008937),(158,68726724927508),(159,69827377463343),(161,631425893596731168533163466914),(162,572025879065714767),(164,2555893126202096233561735108591636),(165,138554573168781),(166,9408924972111030395086),(167,14430011444),(168,140754468946108),(169,8892344033167883149352),(170,8523220001058964144168),(171,8191322743263783567505),(172,215423027224516386889220145170),(175,1139548160047677613),(180,1044962115666501687),(181,1837523628246237188),(182,486444291670253573),(183,1139536065151549495),(184,10773132750418941878276),(185,10773348923201055662084),(186,95118829191208),(187,255033179546539802133392449540),(188,125905692565544),(189,90718635196456),(190,125905154768936),(191,125905155432488),(192,62126568153133),(193,97318390079528),(194,2576145821316349534419402820206596),(195,132503030833192),(196,178676478173188),(197,1026915284114505769),(198,1459221259547115524),(205,255033179546553311831286497284),(207,4685981961960171429943),(208,132506789388328),(209,508967234589573165),(210,123709958054086),(211,1085494519158644788),(212,100617059360808),(213,96218475716648),(214,127005338427432),(215,100616522227752),(216,127005875298344),(217,127004801294376),(218,128108608659496),(219,132506789404712),(220,77077544414117043821928500),(222,77077913371533558714646569),(223,47832447131655),(224,1035923583015108649),(225,2089179),(226,12415574057),(227,279256165937225769),(228,4612194981816908029993),(229,132503030603816),(234,69827377856572),(235,8412652158497456267406),(236,391851654649405462),(237,572025879736934455),(238,101716033871912),(239,21460573363691889757585447),(240,1085494519158923462),(241,69276145475639),(242,463924643527835657),(243,1040435979809603719),(244,132503030849576),(245,77380587570814082149007510),(246,97318524297256),(247,68727664943181),(249,8560118009300832780328),(250,12416630825),(251,3689754181594427990020),(252,62129789444141),(253,101717106917416),(254,110016861775403971802210345),(255,220455974060076),(257,131957033582633),(258,30829748429675369062522886),(259,508958990735687761),(260,8707908163813708087502),(261,4686035973815725793288),(262,8560320698773867495464),(263,563017031214809165),(264,102266259734690),(268,72846303851792363083071528),(271,8560329705973257527336),(272,572019281995890735),(274,70126146939162904421793832),(276,9335137992517187469517),(277,311994743623349229471994052612),(278,131949717749847),(280,34155844158293768698740745),(281,138554371768461),(282,594278925639649451553334632584),(284,1098996520404000901),(285,119860458823823),(288,30239925592079),(290,55528894136325),(291,61026586763311),(292,572025875709927444),(293,9372081014205542219836),(294,16980377814),(295,139103523487844),(297,8523053361275547402280),(298,1148556456263385142),(299,846774597487591476),(300,3320765255823652986886),(301,69827377815599),(302,631422266339431771251239469097),(308,1080995317242536077),(309,9002893914663302627380),(313,463925193283657781),(314,3726485526409218695188),(315,1080987062649659433),(316,828752501322260532),(317,125908578574484),(319,77078245372325211486478377),(320,127008962027560),(321,131956429430928),(322,14496718900),(328,563009331076177940),(329,14499402080404399087634),(330,12282388532),(331,1098981124422664244),(332,12013690932),(333,103363824894065),(335,1135039063398711349),(336,16949685340738627529944577614423408646),(339,34088551882759),(343,33551454891329966674599942),(344,15033401431),(345,68725651234869),(346,846777896022474804),(347,9408879933364500881543),(348,9002857885867223187508),(349,9002839868169239298100),(350,4949502219496564026110746110099496),(351,572025878998384695),(353,1031414484353220741),(356,4612077863484497764393),(358,8560320682276428357652),(359,311994743918447590107106361362),(360,34156176249234388490338350),(361,68723436593172),(362,47834259382294),(363,15436669071),(364,563017031214538822),(369,20771662167914120205390748977428095020),(370,12416630837),(371,33853944789828779494457388),(372,1040457421293019176),(373,3020234788),(374,69826370838587),(375,33539064520726),(376,508957891224019022),(377,56630687965263),(378,792713258406567976),(380,224858516987950),(381,76170222351147474696445993),(382,95117487693864),(383,218259971039241),(384,14497120277),(385,140752589545617),(386,1099002567986733211),(387,563017031214342189),(388,562984591729008681),(397,62129789599789),(398,1031448024357462222),(399,572025878998401077),(400,38387527302855832113430532),(401,314474552710833739215743172652),(402,140203907612796),(403,16980090932),(405,1135011022429847605),(414,6308945939),(415,1416267481563153874216585487480240383430344748),(416,8892375605649576943782),(417,140200551743650),(422,1085494518957334568),(427,9445818456959042117839),(428,77380144826407523153641512),(429,1135039612349718652),(430,77077507516135194125549774),(433,1085481871016599694),(436,38085775508339036284182582),(440,125358017388676),(447,5192928283823850728894325843427490),(448,1013392939018158213),(450,112712559730836),(451,4686036006255144190012),(453,126458200178887),(454,117661570228358),(455,9298194941127789568041),(456,73752444935797556210876468),(457,9408879927867479441540),(458,29140346839060),(459,1335349),(460,653098920910577745),(465,17181712599),(467,224306412503116),(468,31133308234818612279812137),(469,9445881510652964102334),(470,562984041973194793),(471,134155117199508),(472,1130506872912248884),(474,7969660041314437996604),(475,1085494519158644776),(476,594283460661215665991413801040),(480,215419702752330950350376943620),(484,594278925639635935805375053864),(485,572019281995685910),(487,932340240353394728),(488,572025879736934487),(489,88255274626568174516207620),(492,69827377635407),(493,68726255362056),(495,7583948841),(496,53882311630898),(498,224854020571180),(499,69826572378191),(500,126458937704550),(502,9408924972110090526760),(503,9408965495159814340742),(504,309515537449040839474745253906),(505,9335137992516649533495),(506,33549831559837081724575750),(507,77380587606848379947507879),(518,9408924972110560223272),(520,1040449721154461736),(521,4686026989708967002188),(522,68726255394893),(523,454893802491289620),(524,9408924972110761443368),(526,1148544910317723688),(527,1801492083522560018),(532,4132521081956934975558),(533,572019281996062790),(535,9003042556542897725588),(536,1135039063399112893),(539,14497120404),(541,8227653228674914287620),(543,138005085618324),(546,131956026753228),(547,34155954703637576006574100),(549,631424986090452986197508898966),(551,572025879736582199),(552,9408884439714182652111),(553,572025878998343733),(554,77077581330138584218648710),(555,8523395679932774629508),(556,896320791733747847),(557,68723168157716),(564,633902377326437832633704947753),(565,631423172849414605485731233844),(570,9408839381171007447110),(571,572019281996038231),(572,4169392052106754138160),(573,1148531717184864401),(575,9408924972660919164967),(590,9335137992516650319958),(592,563017027187785773),(597,68727664525357),(598,3556950021),(599,16779034843),(603,140752589643992),(609,16980361435),(616,55528894357545),(617,4686036006805437079607),(619,628946386556184552972693414028),(620,572025878193225788),(621,69827377602630),(630,1035937327514755217),(638,139103657795686),(639,8781695141208056848439),(640,122058542899342),(641,77077913376038259933241399),(652,33854018585813373099032620),(655,15101255732),(656,1220660),(661,47832447229972),(662,572019281996062765),(665,1153045214363582679),(670,9335137992516649648214),(671,110016271317446433922424869),(673,69827176570927),(684,1135039063399170220),(685,4685981958108189401125),(696,38085258954455229361668140),(701,563017031214538760),(702,72846599139315178533879943),(705,17114587340),(708,1148550411634647175),(709,1144046262788145326),(710,131400163369054),(714,562979093835259945),(721,67625804152854),(722,4422095194197244041338364466217020),(723,69825095983126),(727,255033179546553315131432206357),(757,16443547700),(758,2007092),(765,103915527094324),(769,9002839868169843277876),(772,1022418281489924148),(775,3557064723),(776,139102718148660),(781,1540243),(782,14429610036),(783,125908712800453),(790,56631157776406),(792,68723637919792),(799,1139543212379906212),(801,9371909859826039488560),(802,123709756194958),(816,213856219611140),(817,571987392802971689),(818,216055242866692),(819,218254266122244),(820,125358419968052),(821,213858904293420),(822,222652312633348),(823,3318039),(826,1153060609606402210),(828,8781474434586324025489),(830,1085497268072390820),(831,3320765255823988736044),(832,3219739),(833,222109872152620),(834,572019281995808830),(835,51133398310982),(837,3252517),(839,828760199649312820),(841,3252519),(844,572025878528770108),(845,216057927548972),(846,14646976032994075500562),(847,217707194990636),(848,118761349750836),(849,222105241501740),(850,1040450275608289415),(854,218256749289476),(855,427891448395448396),(856,563012083211083817),(857,76776087749504217673031735),(859,3318085),(861,9408924942419719495732),(863,217709342736460),(864,224307217989731),(865,216060880781411),(866,3318097),(867,1499283),(868,463926292795170823),(869,504452641725202501),(870,3318109),(871,3318111),(872,15369699461),(873,314474553079719074496963362862),(878,69826370789398),(879,1135030809477693494),(883,1837520880809984078),(885,140752589643984),(887,314474553042884124347197653014),(889,17181941812),(894,1139548160517324962),(897,123155101302916),(899,727939572700690847966047551493),(900,139103322169492),(901,936828446482432135),(914,16443285645),(916,1148513574035144756),(917,16980049972),(922,1130504672546816052),(924,950360687451996212),(926,69827377618952),(927,866596415506733934323807469616),(928,999903583162998919),(930,71939609680689989180268552),(931,270245117720600596),(933,140200551833772),(934,9408920472359358152894),(936,29140413915141),(938,572025879736991852),(949,9408623192997408940084),(950,103366643581068),(952,138546787303478),(968,18135842856281025699545094),(969,20771479574223626224264158461368246276),(973,32989040254996),(974,250093509938992619872183500836),(985,47831507435527),(994,4649142515908232200268),(998,140204712927415),(999,37936372719621),(1000,15089900570890291265540),(1004,56631157776466),(1006,69827377741886),(1009,1071984270166614182),(1010,572024230469492798),(1011,5192928279894509769247105644683286),(1015,33854018585804027250196524),(1016,51682885394454),(1018,34088551882774),(1019,508963389520404559),(1020,69827377725500),(1023,69826370822199),(1026,1148519072331514006),(1029,30240126828564),(1031,454896551404675113),(1032,69827377872958),(1037,122408425127858525367083029),(1038,2875675),(1042,463901001746030614),(1044,77380587606819239265419426),(1046,1787976885586771972),(1048,572025879736737840),(1051,216057591799814),(1052,9371959419221404950654),(1053,1148522920622260386),(1055,1144014920800567422),(1057,1085494519158989007),(1060,828762947891413043),(1061,140204712927420),(1062,572019281996005438),(1063,1144045712428294318),(1065,563012079989465129),(1067,69822679760934),(1068,33854018585810625662386222),(1069,68723168157732),(1070,125908510998661),(1071,302088200883787143912926838834),(1072,999917328870719671),(1073,8523409190731657134287),(1075,32989040255012),(1076,563012082606768164),(1078,26642366473),(1080,139100905914530),(1081,9408924972111030304974),(1084,250091091976681944363867111428),(1085,69827377856604),(1086,69822679785510),(1087,8855464076159572877366),(1090,9445818464106941382829),(1091,1148555905367113890),(1092,68727664943149),(1095,8191178623127905386646),(1096,4698177577),(1097,68725651185684),(1098,38387896282777701094899756),(1100,55528357437448),(1101,463918594066391081),(1104,67624193400852),(1105,60480052543575),(1106,563009333827764284),(1108,68725651431484),(1109,110621398517234025747955790),(1115,1013422079700615318),(1117,68725852823612),(1118,30240126844950),(1119,1044961022799282309),(1122,936845489248239751),(1123,9261310487120478986302),(1124,936845491127328910),(1127,125908578107525),(1130,55528894308390),(1132,140203706269883),(1133,14698381460),(1134,123709958054038),(1135,1148557009375445154),(1139,123709958054095),(1140,999917328870793351),(1142,3221561382),(1143,495452589698629654),(1144,936845491261546632),(1145,572024230469492830),(1151,68726725271643),(1154,9408852906269715611783),(1155,37782916778559682309095494),(1156,38387490413869084560539692),(1160,4685981960860659458085),(1161,563017031214735420),(1165,8892344049661161619596),(1166,70126220964835477874401430),(1168,1139543211977138321),(1169,56631627538470),(1170,139103657705574),(1172,131951194325124),(1174,572013783363805225),(1176,56629546967087),(1178,56630687973398),(1179,563012082606833717),(1181,13355319304),(1182,572025879736934494),(1184,1085494519158849702),(1185,60480052453414),(1186,8191178622027722571921),(1192,8523726907),(1194,828762946816958503),(1195,572019282331623472),(1198,3726634149045816639508),(1202,9408970012502665863330),(1207,9445881505701738938530),(1210,454896551270432809),(1216,563009333827960868),(1217,31131979875570177766735876),(1223,828762948495523990),(1224,16980336855),(1228,4161200147),(1229,1148550411634614455),(1231,47833453936695),(1235,3221561380),(1236,11073355817),(1239,69822679752751),(1240,69825901289527),(1248,563012082607079492),(1249,572025879736918076),(1253,7674638264414590009479),(1254,68727664844845),(1256,69827176046639),(1263,8389361723),(1265,56631425687559),(1267,56631426277455),(1273,968378385771675814),(1277,51132660031496),(1278,8523595835),(1279,56631627014151),(1280,134154848600212),(1281,56628540153892),(1283,5369282601),(1288,77078319285472674971369662),(1289,55528558764037),(1299,33853944789827131569438764),(1300,633902376145341804362129260566),(1306,1148548762098712766),(1310,62129655382077),(1312,6912925715),(1313,60480052568151),(1315,137454054760658),(1317,1148536114828992690),(1322,999917328869679127),(1326,77380661420845722727334094),(1329,112712559526033),(1332,140204713058479),(1338,68726255534157),(1339,16980386011),(1340,56628540227631),(1342,255033179546539802133392408580),(1344,14027382852),(1348,68727664902197),(1349,33853944789819433645621292),(1356,62129319985231),(1363,118761685827734),(1366,140752589668433),(1368,572019281995980887),(1371,47834259308599),(1373,56630687752233),(1380,9445881521099398504670),(1381,15101255888),(1386,1153061708313141438),(1388,139105000063164),(1389,69827377741879),(1392,1040453574143393927),(1393,9335137996365948010660),(1399,572025879736934462),(1403,69823015346224),(1405,140754468732980),(1406,69822679760918),(1407,69822679785494),(1408,1135039063399170237),(1409,62129789599785),(1410,68723033915428),(1411,1085480221950484616),(1416,1148518522240155798),(1426,5369266217),(1429,51682885427238),(1431,112710277824657),(1434,1837528577726980174),(1435,9408924972660920205478),(1438,118478530806414892184436742),(1443,423386197889835030),(1444,51682885484599),(1450,563000534513369133),(1451,131957436235919),(1455,567505785891438668),(1460,56630687858729),(1464,140202833797270),(1470,8264943077023875588159),(1472,1148555359436914863),(1476,62127776063527),(1477,139103322169540),(1478,68727664771117),(1479,69825901322327),(1480,69826371084375),(1481,572017629976780822),(1482,38386900045993434027507756),(1487,30829305680793252013326340),(1488,2140029502323630850052),(1493,17531416839961858464342022),(1494,572017631654699070),(1501,51133331128396),(1502,572024230469533775),(1503,69824827506767),(1510,504452641725202508),(1511,47832917008437),(1514,69827176546359),(1515,224855966539780),(1516,117661570228361),(1517,1148550411634647206),(1518,454892702644117512),(1519,1071984270166999175),(1521,47832447131668),(1522,1153061699252314167),(1524,463901001410486280),(1525,283753167957860360),(1529,37783101318059662709833774),(1531,62129655382057),(1532,224853684822022),(1533,62126568210473),(1540,15101255830),(1542,15101255863),(1544,4095641094161963606038),(1545,1153061708313141311),(1548,55528894341140),(1550,139103322169477),(1552,8389492795),(1553,1139548160517439667),(1557,9261094287949012394078),(1562,29140078370836),(1565,7305658333200229924999),(1570,1783487578738401321),(1579,9003096605238333579460),(1582,855785096552431751),(1586,69827377356839),(1591,9298172442926566744188),(1600,7231862348606625349765),(1601,68726725247029),(1604,222105442885678),(1612,90716622331972),(1614,792729751416569992),(1618,1139506374109200529),(1620,77075810226492934210363412),(1622,105015642783906),(1626,1157565307067269232),(1632,1022421581367271590),(1635,123157584470148),(1637,572024230469156911),(1639,51132458631176),(1643,1819524076835577909),(1650,76775645027646455489609894),(1654,1139543211977146513),(1655,139104395993295),(1660,1148555359906676911),(1664,572024230469533743),(1666,9408979020801432281250),(1670,62129655373872),(1671,52894267924096489921495044),(1674,140204511453359),(1678,572019281996062807),(1680,77078245453459833969164438),(1683,1135007721545826428),(1684,1135039063399039124),(1688,14698053772),(1697,596757225156310956348273868950),(1698,60480052453383),(1702,117661570228367),(1707,9445872510601608413346),(1712,8191178622027722571918),(1715,1040455773099253903),(1716,38387896242240906133602348),(1717,14905230449475850674213),(1720,2250741493062791380996),(1726,2515298598551167508531403343364137),(1729,9408884439714383716527),(1732,69824827285557),(1733,1130507972356915350),(1743,140754468757692),(1752,3726512548007116963846),(1756,73752998275061127786651796),(1761,1040432681274671254),(1762,12617654405),(1764,1013423728363749521),(1769,62127776047141)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739385 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfac1a181831191 0x297432586470136 0x1c449441f18182 0x148412b431180de) (w 0xdb64b280b08673 0x3fc065804b0fe9 0xc5422d885b1226 0x94405843b39112)) (q (w 0x2d5c1dc83fb0ed6 0x1484060832d0c9a 0x17ec0ba83c884a3 0xf26060834b0686) (w 0x51c1fd836d0579 0xf243268b570772 0xecc098831104a2 0x17342f785fd0f6e))) (q (q (w 0x1e0c253871703e2 0x2ae05580c10f6a 0x17f41a480f91a41 0x2ae25380ab00e6) (w 0x1c409281110035 0x72c583808300de 0xdc04182f48037 0x221a060c239001e)) (q (w 0x26c12f864f06c6 0xcb40c78579080e 0x6c3fa88bd001e 0x70c38b80ff0396) (w 0x1e0c3db845b018e 0x496055839711be 0x7c60be81a10079 0x4c40e181cb0181)))) (q (q (q (w 0xda128c5ed0e2e 0x23a438b8131011e 0x2ac092842104a2 0x340098036824b) (w 0x239c1ae400d802e 0x4e05584610842 0xa6a00bc17f0585 0x104414d40ab90e2)) (q (w 0x1ed45c088710e2e 0x5fe00680130bfa 0x284402585ef1225 0x94607f87f48097) (w 0x84c128832d0095 0x116c065801d12de 0x1e0c3db885b062a 0x5fc32f80130f6a))) (q (q (w 0x70c095404b801a 0x1184431800d0726 0x12e02580130842 0xb841c4829d02a9) (w 0x5fe0d880fb08be 0x28041b581c30889 0x154c08b429d81ae 0x20ec1c486fd02aa)) (q (w 0x3ec0bf845f068e 0xa7400685fd0842 0x1cc02580130bca 0xe0c43040738096) (w 0x12c009842100e6 0x1112025c04b181a 0x70c0a7825306d6 0x1084570862f0c3a))))) (q (q (q (q (w 0x2a2039c04b0026 0xa0c038807d0306 0xd0c07883f904a6 0x15fc31788e90272) (w 0x1d34006838308be 0x4c21080730afe 0x24141c881a48027 0x342f6842108c2)) (q (w 0x22f2009c04b0026 0xcbc0c7869f0d5a 0x9412881f30666 0xc5442d879b02b6) (w 0x84410987830f6e 0x103446c82e50116 0x237c0928573036e 0x3a025c00d0026))) (q (q (w 0x95c2ee8451070a 0x148400681c30bf6 0x103446c821102ea 0x12c0928573036e) (w 0x11aa025c00d0026 0x2f6c26281a7035a 0x35c42e4073801a 0x218416b814680fb)) (q (w 0x12c210834901f2 0x12e025801307da 0x4c02586550745 0x209452a827e8027) (w 0x1edc3c187b10bfa 0x1ec2025c0130842 0x4c32f878308d2 0x2aa025c04b0c16)))) (q (q (q (w 0x1edc38b801d15c2 0x3402584210f6a 0x12e18483ac803b 0x76009801d0f06) (w 0x23b40c780f91009 0x4c3da81c504de 0x13b4430401d803a 0x112c04281c08153)) (q (w 0x292c40285d900b6 0x7141a480f910c2 0x4c210804b0f06 0x3400e88df0f6e) (w 0x2160fa872a803b 0x23e2f6808f0471 0x117c0078051160d 0x23c01b80f711d2))) (q (q (w 0xad2047c7170d76 0x56c3d88521013e 0x1ed413789a717d2 0x1e0c0fa801d00da) (w 0x23a04fc00d0026 0x74210861d0386 0x74004800d013e 0xd7c1808106803b)) (q (w 0x1184009889100da 0x6941b98b7101ba 0x2c2009c4a7003a 0x3a00ecb070476) (w 0x72c583801d080e 0xcec123863a811f 0x18d4450863a813f 0x111425281568157)))))) (q (q (q (q (q (w 0x342a6854f1322 0x35e00681ea8163 0x26c1b184a51ac1 0x3c600680f9080e) (w 0xd140e0805b10c1 0x30ac16d82dd0902 0x35c202dc5d70bb2 0x198c19a81c7054e)) (q (w 0x16544ba8a8a822f 0x4e62ec8c22824b 0x1b1c0e580f10181 0x55611e87ee829f) (w 0x5fe03781af1875 0x8d20d3c1b509c9 0x4441888037006a 0x804652812905ea))) (q (q (w 0x3404081830652 0x127c0548156806b 0x3a054c00d084e 0xe8a094c4050816) (w 0x3cc18841af8cae 0x55c0c180b309da 0x1bc01b40f3801a 0x15432a80c4838f)) (q (w 0x14cc1ab800e80ab 0x3392062c6570452 0x7b464e41eb923a 0x8d618c87468453) (w 0x8e61bb837d04b1 0xda11dc02906cd 0x8f62108ae10502 0x94e24584910639)))) (q (q (q (w 0x4540a082d708bd 0xddc2434259884e 0x9045c4812084ff 0x21c441441218676) (w 0x55c25280c103da 0x342f28991006a 0x17944c8814e806b 0x177c02982e08183)) (q (w 0x842029c2d710c2 0x34438414f801a 0x90600685fa8423 0x32b2141c00d0d1d) (w 0x34394429d801a 0xb0e006888e857b 0x355a16bc00d1a85 0x344a242e1801a))) (q (q (w 0xc260068d048603 0x19d2084c00d0211 0x34652431d801a 0x55e00681568677) (w 0xd0a1a2c00d08ad 0x3404e4343801a 0x176006805c813b 0x1daa011c00d0045)) (q (w 0x340a14347801a 0x22e006808a8287 0x2b21abc00d06fd 0x3420c40ad801a) (w 0x36006801886bb 0x31200cc49502ad 0x51a062c46104a6 0x1db40a7405380a6))))) (q (q (q (q (w 0x35a1b1c2290422 0x3e402940d78162 0x64c09a81d080a7 0x2a413e83008327) (w 0x291c30f4367893e 0x10bc01880cc86d7 0x24a414f836f0112 0x10fa018c5e901a2)) (q (w 0xbfc1cf436d8b9a 0x13142f481a686ff 0x88e11188c8834f 0x13140d881b50a11) (w 0xe1636380308707 0x1f8c22c85d507dd 0x6c41a48b370a12 0x1560e180548713))) (q (q (w 0x236c303822f0655 0xb5a117c4af1a62 0x7046c542d78362 0x47624d811c8383) (w 0x157c5588d7d12ad 0x9a412f432b84de 0x53c0f68229012e 0xbf404983430a02)) (q (w 0x8a607a8036812f 0x1f2a134c0b30199 0xa9430c42fd9576 0x34c404743439302) (w 0x71a1c8c07100f6 0xe4401b41c780e2 0x20426b85b48723 0xe4e100827d0a8a)))) (q (q (q (w 0x1d2a1cbc24309f1 0x2e605c8579110a 0x4821d6c0490319 0xaa2090c289048e) (w 0x11bc23c424781fe 0x150c4d7809f1712 0x604123830d040a 0x2bf46c4887d054e)) (q (w 0xa243da87b9066a 0x29f410e89108303 0x219c15480250192 0x17bc0a840258512) (w 0x76c5ea865d0f6e 0x46c3ff80250616 0xa243da87b90abe 0x10c1cf40258302))) (q (q (w 0x18c1cf415180c6 0x1b1c01a418186fa 0x35e07c80d6806b 0x163201ac0350499) (w 0xf944188383166a 0xc1c19883510f5e 0xc7c0ea89c3027e 0x1edc18a87f90be2)) (q (w 0x1ec432e8717006a 0x1ed43dc80250f06 0xd601a87b6843b 0x22ec1a886cf0e7d) (w 0x2bbc1e8893d19ae 0x197438b8035062a 0x1ed43c187b9043a 0x177c0f34025804a))))))) (q (q (q (q (q (q (w 0x2bfc06f8116806b 0x1ebc06b878301bf 0x19744d38bdd02c6 0x1b43d8871704de) (w 0x9343dc87b5004a 0x16c31140d78f6e 0x178c058865d038a 0x1c5c277807d01f6)) (q (w 0x9dc3d7824d0f06 0x1ee43db80d7016e 0x1143c8405b804a 0xc5409f807d91da) (w 0xc1c036810704de 0x23b206bc7b50be2 0x714137831f12aa 0x1ed4229878301f2))) (q (q (w 0x19b41d681ce81f7 0x185c35182a50d6e 0x2fac66541178566 0x169c5dd421d84ca) (w 0x32c06480ff022e 0x3ec3d083e701ae 0x8742bd830704ee 0x35e03687b50be2)) (q (w 0xf9c5208b8f00c9 0xcb424080530f42 0x2bbc49e87830eaa 0x35c27780b70abe) (w 0x1ee402d85f1043a 0x96012806d0f6a 0x284404b80d106d9 0x24943e4405b8386)))) (q (q (q (w 0x10d401a80d080cb 0x174c0f34035886e 0xd621b803501a2 0xff41ff841b16bd) (w 0x5641cf8ab7089a 0x32408288bd047e 0x25e29580e7179e 0xd401b83c70e15)) (q (w 0x12a42c1812b0106 0x1b1c1a4831100b6 0x1e0c0d887170386 0x1ed4231862f012e) (w 0x94009824d0f42 0xff450340358f62 0x1b44663405b86ea 0x23b4196818f05be))) (q (q (w 0x9bc42981c50f06 0xd409d87af0096 0x4c12687b708c6 0xb8a01ac7b5004a) (w 0x168c54c841b060e 0x2f3c1398ab70c5a 0x18b206bc37901ce 0xda07dc3791452)) (q (w 0xe2c095826582fe 0xd2407d80dd08f6 0x118c32f81c30d8e 0x35c3c1871709de) (w 0x1e8412687b7006a 0x3ee3da80250026 0x12b449a841b03ed 0x4ac07f82cc8257))))) (q (q (q (q (w 0x281c1af87af07fe 0x80c5b4813b00b6 0xd4277837901f6 0x1ed43d0824d0f6e) (w 0x96012801308c6 0x1fd201ac3fb1595 0x1e6c1d0834f0206 0x1c245c580c706be)) (q (w 0x1c8425b8c6e81f7 0x118407d86591596 0x12540d240fb804a 0x2e2c1af839b06e6) (w 0xd401280fb0ee2 0x1a940684035804a 0x1dc00740fb8e12 0x17dc10340778252))) (q (q (w 0xa842a18121013e 0x2bfc26480451332 0xa240b78857066a 0x1ec1b1409f8f56) (w 0xc0407a811f01a2 0xc4426181290166 0x1c2c06841038d8e 0x4a404180b306c6)) (q (w 0x40c24c848f001e 0x27c3c086c70622 0xd43d687ab0e2a 0xdcc5534035804a) (w 0xd7c083889101ba 0x11843848b8b018e 0x17640af409f80da 0x4866e182dd0652)))) (q (q (q (w 0x3441b78db90421 0x48407a811f0536 0x93c38a80df0f02 0x13f42f2809f0f5a) (w 0x23b45ee8163031e 0x1b413781c5134e 0x1dc207ac025006a 0x9bc4d3816301be)) (q (w 0xd601a80f50fae 0x182c07ac6590745 0x22ec18185a48243 0x1c54366847d08ca) (w 0x335c0f786590ff2 0x4843d685f1062a 0xd601280350c16 0x41c137831500f9))) (q (q (w 0x31c384407d80da 0xffc209884c8243 0x88419b854307fa 0xe542ad82ac8277) (w 0x1f0412984b482bf 0xfec0af80c70e12 0x157c18d852d03f2 0x17dc13f416388c2)) (q (w 0x157c19a8bd50d0a 0x13d40ef84f6834b 0xaa41a787e483bf 0x6940ef85c70b7e) (w 0x254405586a30d9e 0x81e09d81a58abe 0x3fc57f87090ee1 0x58e0b18207018e)))))) (q (q (q (q (q (w 0x19b41be842b0319 0x69406580c9020a 0x157c4a886a30d6e 0x23cc2408102834b) (w 0x68c13686430b86 0x1eac38a81a503f2 0x157c012813b02c6 0x7e40af4103806a)) (q (w 0x264441c8aca82bf 0x40c3d687d70e46 0x8c41cf4103804a 0x24f4357823907b2) (w 0x1d5429485f1041e 0x6920b1c0c90abe 0x68e2f8830704b6 0x10e41af85e900ad))) (q (q (w 0x31c2308421086e 0x11741fd893a80af 0x69624a84611596 0x3cc07c82590251) (w 0x125422d87230f1e 0x1eb4277860b00ae 0xd401281030346 0xdf40cc84fa81e7)) (q (w 0x57e2af815e8207 0x2c0c4ab83ff0a7d 0x1bd4076860f04de 0xbb435183e50cde) (w 0x1b4083815f0f22 0x4ec2af8103016e 0x25446b589a68333 0x32c064866d04de)))) (q (q (q (w 0x157c081813b0332 0xb7405881388207 0x1e3c0c787c30616 0x23b45ee8723088e) (w 0x3741378c3517d2 0x1f5c0908107038a 0xd401281030f5a 0x45a058c0f300da)) (q (w 0x32c064816308ce 0x17c4183821d00fa 0x1f60e4806d127a 0x40e11a8315088d) (w 0x40a08bc25311b9 0x182c03e87ad00ae 0x13bc01280f30162 0x4243d54035806a))) (q (q (w 0xa0408f40578026 0x14a414387a31622 0x6c418a813d0552 0x1f6009845b0f02) (w 0x1e040e283151951 0x1b408380dd0096 0x9402b801300fa 0xbc42cf407d806a)) (q (w 0xd442f9860d1a1a 0x216c19987930766 0xc54065828904a2 0x33403d811e8163) (w 0x1b1c18880b30602 0x1c5409480b10f02 0x126c30580b18026 0x187a079c1c3018e))))) (q (q (q (q (w 0x56c0448031056e 0x9bc3d189a7098a 0x1e0436382fb053e 0x31c0e180f30096) (w 0x15c305801300fa 0x4c3d28025006a 0x1f343c04057806a 0x1eac425830b0f36)) (q (w 0x164c0ef407d8026 0x171c0a4863104ce 0x116c09e82a90a62 0x1f4169862f062a) (w 0xd4012807d0206 0x4a425c407d80ae 0x1c54329849b0986 0x2c2079c0130f56))) (q (q (w 0x126c079860b018e 0x330427240b18386 0x269c476815b031e 0xd2414f81c504de) (w 0x12c3d187810bd2 0x13bc05882030392 0x4c079860b018e 0x9401a805700fa)) (q (w 0x6d469381ea806b 0x25743e08281098a 0xaa414385c30a86 0x1da02bc7d70362) (w 0xa6c69380930c8a 0xc4402b830b1b8a 0x196439086c70606 0x194012852b0f1a)))) (q (q (q (w 0x15e01a80210882 0x1de34987070ccd 0x1d1428780510731 0x204262858b0062) (w 0x370c3e0818f0402 0x71413a88ed0606 0x1b1c61a826f0cb2 0x41c3c680dd0e42)) (q (w 0x19402b806d17c6 0xd422080250042 0x1044d887d68063 0x15e02087d680a3) (w 0x150c176832b1755 0x35142e385bf0552 0xf9c23b815f1286 0x14402b855f1a3a))) (q (q (w 0xe82018c0350062 0x11f45c8886d0b22 0x1adc366869f0476 0x14c418a8cd7027e) (w 0x1f0a028c52f0a52 0x56c02887cb034e 0xab42938529051a 0xc5409e88930552)) (q (w 0x8fc318405185a6 0x1dc34f8c4511da 0x2f8c3d9810701c2 0x144036807d846a) (w 0x2d7c3ec405185a6 0x171c2e48a9908ee 0x224c154852f0d0e 0x2c61bc8315027a)))))))) (q (q (q (q (q (q (q (w 0xc601a803100a2 0x349c1048d4d0c89 0xa0426281b505d2 0xffc21d84b880a3) (w 0x40e43c80f387f6 0x7dc02883c317ed 0x3cc08183a10f82 0xc0c08280ff0b4e)) (q (w 0x196414f878d0e42 0x110401080651b12 0xc406480cb018e 0xd4012805707ce) (w 0x2fe4080816a80a3 0x157c68e8d4511de 0xd402b805106f2 0xe72028c0310196))) (q (q (w 0x3ce0fb86bf105a 0x206c3fc41038af6 0x17c418a8cd703de 0xdd41fe839e8213) (w 0x25209dc3db1776 0x3cc2fa83ff0a5e 0x25602d806d0206 0x11f409d886d0da9)) (q (w 0x244c1b08c830be6 0x4ee18a89370a52 0x3fc20d88bb0891 0x4ec3e181a7012a) (w 0xe43e58315053e 0x32406580c70212 0xd401880510c16 0x136c11881028213)))) (q (q (q (w 0x17c41f38d1d171e 0x20fc132410386f2 0xc4418180170716 0x182c3e186c70cb2) (w 0x35c3c7844109de 0xd0a06bc1030e46 0x14a43fb8a75120e 0x6320a4c3790982)) (q (w 0x1b403a815f8312 0xde4081814901ae 0x32c06480510212 0xd40128031018e) (w 0xc041c08d268063 0x1b1c09483110166 0x1e3439081c30936 0xc402080250a56))) (q (q (w 0x13141c24051806a 0x59412280a080eb 0x51c04980750f82 0x37407082550936) (w 0x1ecc083878d0e42 0x194028806d17c6 0xc40208441004a 0x349c1804051806a)) (q (w 0x4a418880b3002e 0x1e3424d81c30d8e 0x10431787c103c6 0x41c0728baa80eb) (w 0x30644ae81e5061a 0x290c491856303c6 0x1c8431780750982 0x24c0e040758082))))) (q (q (q (q (w 0x12040a38d210132 0xffc06e83a904aa 0x16c1c78a07020e 0x1c8403a806d1136) (w 0x9402884ef06f2 0x14601a80310082 0xc04066807b1a4d 0x1b1c09483110166)) (q (w 0x1c8403ac49b0386 0x10431780970f1a 0x349c6e440a1818e 0xdbc30f832d0f1a) (w 0x70c0448bfb0782 0x269c0ad82a502ba 0x1f04262829f04de 0x1c8406480cb018e))) (q (q (w 0x14402080650142 0x9401880350882 0x2241378bdc8113 0x14401280a100da) (w 0x1e32044c031006a 0x10431781e300ea 0x2f7407f812a80eb 0x16c50383ff04de)) (q (w 0x1c8403a806d16d2 0x144063808906f2 0xd40188041004a 0x1e1c0d3878480a3) (w 0x1c640ad81a680b7 0xc5409e82ad0a4e 0x1d4294813c80eb 0x8a418040758e36)))) (q (q (q (w 0x4a418880b3002e 0x1eec24d81c30d8e 0x1e1c09e8529002f 0x56c02d40898a56) (w 0x4f415685270a52 0x60c11240a1862a 0x4405a8423013a 0x11546c1857f17b2)) (q (w 0xa040da838305d2 0x460d884c50bd2 0x79c05980d10199 0xd2402683110252) (w 0xaa405382870386 0xa6a04ec041062a 0xc2c24d83490e82 0x4404e85290522))) (q (q (w 0x14ac03a80890142 0xc401a8441004a 0xadc104407580a2 0x131414081b5006e) (w 0x1c6414f81c30d8e 0x104388871b0276 0x53a044c62f012e 0x10b404d805d060a)) (q (w 0x138c1048179096a 0x17a40da805b0252 0x126c20e81c3098a 0x1e1c09d8785053e) (w 0x17631780970082 0x9a200bc13b002d 0x70c02683110252 0x5c008813b014e)))))) (q (q (q (q (q (w 0x31c064808900ba 0x104220802500ea 0x4602880350062 0x5e03682d300f9) (w 0x11242e58bd70d81 0x2542f9841b1176 0x269c5ee82a50546 0x9bc06480cb00da)) (q (w 0xc43178011002e 0x2eea008c051006a 0x22ec454856105b2 0x18b449a88ef0b46) (w 0x4040af401786f2 0x2c406580170063 0xde452083150276 0x460088051006a))) (q (q (w 0x9457f80dd1811 0x5e00880130faa 0x5c3c5846101f5 0x4401287d30f8e) (w 0x114c606878a802f 0x4c3ea8025002e 0x22ec3f840178022 0x2c4436b80dd08fa)) (q (w 0x4fc01f87d5000e 0x1efc122895d099e 0xa340ad81b1034e 0x149c1e282870b92) (w 0x4f415482ad0f16 0xc543e3852b1126 0xe72003c0410fa6 0x69c54487bf099e)))) (q (q (q (w 0x2e7c14f85a300c6 0x22f4035815b02b2 0xc543e380e710b6 0x32c06380410fa6) (w 0x5c3d480070192 0x79c1c640358022 0x1efc143830305d2 0x1a0c29b84a10e3e)) (q (w 0x196419683c51036 0x17c418f87f903aa 0x1f4c18a87c70c5e 0x8a201fc7a90082) (w 0x2cc06682c300f6 0x126c20e83110252 0x1f5436381c30e3e 0x31c01a878b007e))) (q (q (w 0x9402087c7000e 0x1e00880170f52 0x2fe415986f503f9 0xd65f181bf0592) (w 0x14ec07080770de1 0x4f40838275078a 0x1b43d98893186a 0xf1440d403f806a)) (q (w 0x1fe410581d50d06 0x3172026c315063e 0x26c11140518376 0x371403d800f019a) (w 0x4a4028803700fe 0x1343ea81c30692 0x1c7c01f80c7053e 0xd43c581c50d8e))))) (q (q (q (q (w 0x1043e9800700da 0x943e380170f52 0x4a456540078022 0x943d4871f1322) (w 0x1ea400980f50022 0x204200bc011004a 0x924484867f1262 0xde40a28b8f09b6)) (q (w 0x2d54191404d85a6 0x2eec07985c90566 0xe9c06582ff0fa2 0x2e3c26d804d0d7e) (w 0x1765208379028a 0x2eec36a82f306fd 0x185c1e2868708fa 0xd2424d84751512))) (q (q (w 0x1f540f183150f16 0x1041bc87d300ba 0x1c0088025002e 0x7cc0c78856800f) (w 0x202c0ad87170396 0xcea008c1b70512 0xcd43db82a71a1e 0x32c064871710ae)) (q (w 0x1ec41728011018e 0x463c18289000e 0x1c05f835b1595 0x961f987aa802f) (w 0x5c57f830b048d 0x1c00880250512 0x1760e581f2802f 0x5c3c081af0f19)))) (q (q (q (w 0x1e92008c0070022 0x1ee200bc7cb0026 0x29a418e406b8026 0x1eac3d686510bfa) (w 0x4c3c7407580d6 0x248439140778f02 0x9400987d700fb 0x4403a807700ff)) (q (w 0x2df44634011800e 0x3c09c862b015e 0xb5c4c883290a92 0x6dc0d8834101f2) (w 0x1c3db87b10bca 0x303403ac7a10022 0x5446d840898022 0xd7c1fd830b0216))) (q (q (w 0xd642dd85db1b3e 0x8dc0f48577069a 0x195c3d185e505c2 0x6dc04487ab0122) (w 0x1d6003807507d2 0x1eac3d685e50285 0x22600b81b700d6 0x5c0568c0d0f59)) (q (w 0x1c00880750112 0x1d6096800e8023 0xedc1a6814f021e 0x1eaa044c843098a) (w 0x1e3204ac7d70026 0x349c16b40979b12 0x72c005807b0102 0x25c39081b7081e))))))) (q (q (q (q (q (q (w 0x110403280210f6e 0x1eda04dc011000e 0x19404d87d706ba 0x1c00884410042) (w 0x26e1f487b08023 0x22440c783731281 0x315c0ad835f039e 0x1b42f185410c7e)) (q (w 0xbbc10b8ba0813b 0x65430780cb01fe 0x105c268880f17ba 0x1ebc3c188d502ca) (w 0x25d2050c01100da 0x7141a980f91092 0x1ebc46a8bdd031e 0x1b4003809d0142))) (q (q (w 0x276126809b0022 0x9842bb86790e29 0x17945ee82e107ee 0x24401287a30f02) (w 0x26c04e8657013e 0x26e008806d000e 0x1d4406f409d8f6e 0x1b7a050c78d0512)) (q (w 0x26c04e80a10582 0x343c0409b8022 0x27404f80250f5a 0x1c04d8017012a) (w 0x12b4190400d8022 0xc0c37580748137 0xeec4484075881e 0x3c0f08373140e)))) (q (q (q (w 0x121411780f3025a 0x26c06380c90902 0x163c25681070b4e 0x2a04dc4c900da) (w 0x3746e1827d0102 0x714390840f0136 0x8400387b7012e 0x3422080650022)) (q (w 0x1862e480608137 0xd4c13a89750196 0x5945ee860f1132 0x25c160809b0f82) (w 0x34010801100da 0x1e346098bce8023 0x266c2c78cb50ae6 0x19400887d70f6e))) (q (q (w 0x1c00684410042 0x1e0c008c453001b 0x16f42678a808043 0x61c582821f1516) (w 0xb5c14385dd0426 0x149c1e280f913e6 0xcc454487f9065a 0x196c18a831f066e)) (q (w 0x1ec43d081b70362 0x182c003858f0042 0x25e00685f10c5e 0x17c44e88c6503a1) (w 0xf1414381248137 0x7143fc832d05b6 0xc5418f83311512 0x1b404d85f101f2))))) (q (q (q (q (w 0x1e84003858f001a 0x1c42010c0970042 0x1e040038acb081e 0xe72008c0210022) (w 0x133c4368db10086 0xab434f8a8b051a 0xf1409f82490552 0xc543fc85f11512)) (q (w 0xa0408f82d68087 0x225204bc1b7076e 0x1b6c23e83a51176 0x25c3d189cd07ca) (w 0x30343d2831f0662 0x2a243fc813f078a 0x1c2c78011062a 0x46010800d0be2))) (q (q (w 0xcc4545835117b9 0x2a2418f87f9078a 0x1b4105809b062a 0x17c4003858f0022) (w 0xb4c0214011801a 0x169c5df84d88043 0x1a0c25080ff0b92 0xc7c19880431036)) (q (w 0x2a2418a87f9078a 0x1c2c780110be2 0x1ac3d04011801a 0x2b2c20787228087) (w 0x5c021835d0f5a 0x1dc606806a812f 0x1e82035c0970096 0x5c03587ad1336)))) (q (q (q (w 0x1c04b804b00ee 0x10e200bc011001a 0x13fc06385cf0bb6 0x1ae2b981b70a56) (w 0x15cc03583890f05 0x118c3d881b70f72 0x5c2208011000e 0x15624d805480d7)) (q (w 0x17439140978f96 0x39c45e82e5031e 0x5c00880070582 0x1c8c0e3821880bb) (w 0xe402e878f0d8e 0x440358097036e 0x1ac04b835d000e 0x1ec202ec011000e))) (q (q (w 0x233c01b406b812e 0x1b1c02380510f5e 0x118c3dc87830692 0x2f7c01b4047838a) (w 0x1d433e88bf0b42 0x25d2028c4c50a22 0x142030c16500c2 0x1c8c3c787c30d8e)) (q (w 0x97456a40978072 0x25c32a85731336 0x324035804700c2 0xd401f80c70196) (w 0x110402e806d062a 0x163c0068011002e 0xa242d7400d800e 0x5620480148023)))))) (q (q (q (q (q (w 0x13cc20080790155 0x9c1d0839d06ee 0x29f436286cf10da 0x86c1868c890d3e) (w 0x202c3cd887d1332 0x5e144811b066a 0x44ff83d313c5 0x1a2c436810701da)) (q (w 0x1c5c0608782804f 0x1dc405f8035800e 0xc002803f8616 0x1a8c34f866f004e) (w 0xd52001c00d000e 0x5c09a8337007e 0x1600680070b1e 0xa013c30d026d))) (q (q (w 0x1c2c78017000a 0x30a001c00d004e 0x3c00d80830866 0x33b420783030dd6) (w 0x1eac3d087150cae 0x23a001c0070006 0x27cc4c882db03ba 0x1edc38b878301f2)) (q (w 0x140d78770800b 0x161548287000e 0x143d5853d0f41 0x30641ca8355065a) (w 0x3400b80030626 0x91a001c0070b1e 0xcd457e82a71ae2 0x32406582890236)))) (q (q (q (w 0x19b41be818c800b 0x11c408640178d6e 0xa2c4fe85f905ee 0x9c435386810d36) (w 0xbc200403f86aa 0x6041ce818d06c2 0x1adc362866d06fa 0x1c0d78034805f)) (q (w 0x33bc00740358ee2 0x1e8438a8a770036 0x31c0028771006a 0xe003800d0006) (w 0x41401f802f0d05 0x324065831504b6 0x6c091402f8042 0x1c38b878302ae))) (q (q (w 0x10dc39284388037 0x6c066842108c2 0x15f4427401b818e 0xb408f806f02fe) (w 0x72c207807b006e 0x1c543d186c7019a 0x273400d87a10f02 0x13bc002802f0426)) (q (w 0x149c2f8860b0c5e 0x84063831503aa 0x1c2c7800d0006 0x72c054808e8007) (w 0x5da002c0130e46 0x1ee200dc28914f2 0x1f43d64021864a 0x8403f80770f9a))))) (q (q (q (q (w 0xbe0018007012a 0x3e43dc805f0349 0x1e82002c013000a 0x1401ac7ad023a) (w 0xbc22d800580ee 0x3400184ef000e 0xfe03f8020805f 0x4843d683091095)) (q (w 0x25401f80770042 0x11f41de89fa808f 0x6742f98bf90db6 0x4445e84a116aa) (w 0x94419780ff020a 0x11c002828914f2 0x13bc0038003005e 0xcc3c64003801a))) (q (q (w 0xdc45b817e800b 0x1ec041829d1a4e 0x72c207800b0102 0x1402087210d8e) (w 0x26c4220804d0562 0xe7c24286ca8017 0x3fc082862d073a 0xde42c78b8f0016)) (q (w 0x1adc031818c8017 0x46344868d0cc2 0x13e449a804507e9 0xaac2e385c91146) (w 0x66a017c37902e6 0x202c3cd84ad0436 0xce1698a4101ce 0x171c45183f509f1)))) (q (q (q (w 0xa415682ab0632 0xde40008069073a 0xc64069400185a6 0xda40008011005e) (w 0x29041bc82d30066 0x15c08e80048003 0x163c00082b103c6 0xb3a000c00b0882)) (q (w 0x23bc498841b13ce 0x2f3c1398ab70c5a 0x46520837901ce 0x106c1f18397059d) (w 0x18b449a88ef0b8a 0x2cf2017ca4106f2 0xbc0728031106e 0x2c00080cb0022))) (q (q (w 0x1c00183790b1e 0x17dc2434001801a 0x23b427980ab0c6e 0x32241a783530d9e) (w 0x30d41be83770f22 0x278a001c06d0326 0x2e3c882a90b8e 0xd4c35b87cf0319)) (q (w 0x9d400188911912 0x30d405b81930016 0x6a001c06d020e 0x2cba005c2890ea2) (w 0x14c46281330056 0x204464801d001e 0x3c41b3849504fa 0x1c8c3dc840f0032))))))))) (q (q (q (q (q (q (q (q (w 0x2c03b80350026 0x37461a8003004e 0x342778007020e 0x5a001c00100da) (w 0x1b44c186a311aa 0x432005c0c90196 0x15a42388487103a 0xcc42fc895105ee)) (q (w 0x46186828b13fa 0x2c00bc15d05d5 0x32403681930022 0x66025803e8023) (w 0x2c4c1826303a1 0x2e06480cb00da 0x3e43e181170f71 0xa2c4ba80350026))) (q (q (w 0x6403b800b061a 0x1c00180170022 0x2f32001c001001a 0x2da41dd858f171e) (w 0x2e1bc8a0705e6 0x8402b8cb50971 0xfec5af86871126 0x2da41dd83a90902)) (q (w 0x2c1bc8a0705e6 0x8ac01840118b1e 0x2c01780110196 0x2da450382f30776) (w 0x34000800306f2 0xcfa000c0070b1e 0xcc41e285f1172a 0xe1c0ea87f9027e)))) (q (q (q (w 0xeac05c81bc8007 0x195443985110806 0x1f0c00987a2800f 0x1ea400987d48017) (w 0x460f688f0801b 0x2b2200bc0910f51 0x534201849706ae 0x120c5dd40198caa)) (q (w 0x236c531800e8037 0x1f0c33e87ca803b 0x41938ad88043 0x1cc2128702804f) (w 0x42c485eb0502 0x1edc28f87aa8057 0x5a4032402f8002 0xbc22081a11362))) (q (q (w 0x1940da81688063 0x110401887d30796 0x192018c02f01ce 0x68432a801917ca) (w 0x1f5c01784410f6e 0x13c01e40198062 0x89c052812f0366 0x8341e685591602)) (q (w 0x19426281b5034e 0x5f4018801903c6 0x66000802f0882 0xe3c28880070d65) (w 0xb0401784410f6e 0x1240c240318032 0x2664165856505de 0x1b7457b85a7133e))))) (q (q (q (q (w 0x9bc00f80e7066a 0xad45c08240803f 0x2f8c0ad80c70e6a 0x78c24d8065134e) (w 0x1f4c137801f0fae 0xb0400c81f50062 0x401784410f6e 0xc600480048033)) (q (w 0x401784410032 0x2b8c2ea80268033 0x40be85410342 0x432e8afa804f) (w 0x4009851f005f 0x9e00c80270067 0x7a40d5806f03e1 0x176c30840358002))) (q (q (w 0x12740d08ae308c6 0x64020802702fa 0x95a01ec0010582 0x148419386110bbe) (w 0x7b44e5403f8002 0xa6c01f83110962 0xc9c379833b0c36 0x1043d487150a42)) (q (w 0x1040be87a10002 0x9c00c803d0002 0x9e00080270062 0x4018c2c10109) (w 0xfe0008008807b 0x31401e80458f06 0x6201ec019004e 0x62019c03d0066)))) (q (q (q (w 0xc600080270062 0x148419389a904ad 0xc400282950002 0xcc3d0801704de) (w 0x400c8041004e 0x66185801c802f 0x95a013c51f0f61 0x215c0e6828702b6)) (q (w 0xc3c0aa87ef0322 0x24b41c384ab0616 0x419a85f11022 0xb1c221885e8063) (w 0x120c2f886d3051e 0x69c21884e88067 0x5c30585eb036a 0x4201ec00102fa))) (q (q (w 0x148409883470622 0x6e2008c0010936 0x51c1d880fd00b2 0xd1c1a580991702) (w 0x424d85210262 0xdbc0388c80808f 0xe4c0a78035006e 0x17ac290861d052e)) (q (w 0xd600081a102fa 0x12e14c80cf0575 0x182c32d80350e2d 0x1ed427780170c5e) (w 0x2243da40358f42 0x10c3d080350f62 0x294091823c806b 0x69c01e820d079a)))))) (q (q (q (q (q (w 0x76c3d884c5036a 0x42c7801702fa 0xd602180350f42 0x6844d881690f61) (w 0x78c3d8404d8f6a 0x1343dc87b50056 0x15fc3f3402b806a 0xca026c4c5036a)) (q (w 0xcd456d856703de 0xce2f889b109a6 0x78c2c1804d0f61 0x3c1ea80330f72) (w 0x132429083af04f6 0x400b80e70bd6 0x118c2c7860b0cbe 0xac00b80350882))) (q (q (w 0x23fc17c86e68057 0x103c01685270496 0x148414b808b0e2a 0x5f430585eb0a3e) (w 0x157412d8adb0c5e 0x5c2f88bd50ad2 0x1543d6402d8002 0xce2019c0010a3e)) (q (w 0x90c1628035850e 0xe1c185830f0fde 0xcd4255817d005a 0x2b6c2f88bd507c6) (w 0xb600080170066 0x1ea201bc2f5006d 0xac000802d0a3e 0xa3c1bd82ae805b)))) (q (q (q (w 0x2bf40ec84ab0596 0x17c44d8833517aa 0xcb44cf404d81ce 0x264286825f06e6) (w 0x15142d0814f035a 0x1c8c01087cb00ea 0x148414b80550116 0x6840be85eb0992)) (q (w 0x5c02681e30002 0x29411380368043 0x8341e6814b0ab2 0x6d40d38281007a) (w 0x1c7c0f187c7098a 0x5c0be860b009a 0xac01680010042 0x107c01a85ca8043))) (q (q (w 0xc3c17c81ff0d82 0x2bbc4cc8ccb0616 0xcd42278adb1112 0x5c0be84c90be2) (w 0x4a4008402d8002 0x1eb40e18715006b 0xde000858f0a3e 0xf4694402d805a)) (q (w 0x5c30584c5034e 0xf6000852102fa 0x1c6c027c1c30069 0x1340f1803d0f96) (w 0x8401680170b1e 0x402540218056 0x185c17386148057 0xd4c16285c3051e))))) (q (q (q (q (w 0x2fa410a826306a2 0xb603681971406 0xb4013c0270f49 0x148400c402d8002) (w 0x1e8438b82bf1086 0x427780170086 0x1fbc0c888ec8033 0x1cf4255830f06a6)) (q (w 0x17c419a82bf17aa 0x13bc03680190066 0x6600b84c9005a 0x643d4851f0f69) (w 0x2fa401340198002 0x9e000826f00da 0x10c57b852104f1 0x11c321402d8002))) (q (q (w 0x147c15a87150616 0x56c01680010a42 0x9bc01384c5134e 0x8416081f50032) (w 0x9e00f80668033 0x1f2c016c0a30061 0x31c55d87b100aa 0x15cc05e403197c6)) (q (w 0x12e00085110f72 0x1c8c01c802b00a1 0x14440b4804b000e 0x5c22085eb0062) (w 0xb43ea40078002 0x1ed43e384c5008e 0xb042f580070e3e 0x2f8c0638abb0882)))) (q (q (q (w 0x640138001002e 0x84160801703ea 0x2eec0468cce800f 0xefc0468b248033) (w 0x17c443d8b8d144e 0xae5f98bf68043 0x1e02016c0070f05 0x1c01680010a3e)) (q (w 0xc2c3f182568063 0x53c0ea81ad0aee 0x1e1c02d83b70a4e 0x17ac14b80170992) (w 0x40d0817d0a42 0xde426d84288097 0x13243c5804b171e 0xf43c3404b802e))) (q (q (w 0x28c025858f07a2 0x429080170bd6 0x1e3c02a878a807b 0x163c02787108097) (w 0xf43c7804b009f 0xf601680070062 0x17c403680190041 0x1b0c14983e08033)) (q (w 0x22ac44a86f7171a 0x2e3c241833d13fa 0x1e3c2f880a30032 0x5c2f584c900aa) (w 0x66000858f0a42 0x1cd439c836b04d5 0x19644d3830302b6 0x182c2f5826f03ea))))))) (q (q (q (q (q (q (w 0xb42908017007a 0x18bc00080070f16 0xb401e80190e22 0x187a00bc0070062) (w 0x56c39a826b1a2a 0x7d44d381c3068e 0x148401e85eb04de 0x1c4400b878f0002)) (q (w 0xb400380190f16 0x40048031007a 0x2600082ba800f 0x148200bc0010571) (w 0x406a40198002 0xb600081708043 0xa52018c0010bd9 0x4193403d8002))) (q (q (w 0x14600082408097 0x1822029c0010c05 0x430e40578002 0x16e000869c80b3) (w 0xa1202ec0010cd1 0x4141405f8002 0x18e00086a080c3 0x147a033c0010579)) (q (w 0x439a40698002 0x1ce000873880d7 0x8a03ac0010e55 0x406d40238002) (w 0x1ee000834680f3 0x7ea03ec00102f5 0x40ba407f8002 0x60008256810b)))) (q (q (q (w 0x204418783170a31 0x18e2044c3870fba 0x362045c5f708ce 0x1c40a94091866a) (w 0x50408a808e80e3 0x1be07b809300de 0x12e003804b00b9 0x16400c806f0721)) (q (w 0x1a641a983f080b3 0x204424083e300b2 0x1edc2f889cd15b6 0x10844cc87170096) (w 0x1e0c3d087b5066a 0x22025c0070f5e 0x86018802100fa 0x172025c03f0095))) (q (q (w 0x1edc2f889130616 0x1ebc3d08421005e 0x1c025858f0c5e 0x12e042814e805f) (w 0x16603f81a9131d 0x10e2029c0530315 0x93c3e0406f8bbe 0xac4017407d800e)) (q (w 0x76460880ee810b 0x23e07383350dba 0x24e003802f0f5e 0x284c2e5841b0f39) (w 0x16e336805b02ce 0x24e04280930089 0x2344e085c715f9 0x39c2d382ef0da6))))) (q (q (q (q (w 0x14a468089c3177a 0x17c43d78093005e 0xbe0228007010a 0x1c3df87a3035e) (w 0x1f2022c0070f82 0xba022c0450882 0x1a43d1408580d2 0x1fba046c007005e)) (q (w 0x121412184f3051e 0x2f5425582cb15fa 0xcd40738adb133e 0x116022808d0be2) (w 0x184363822900b1 0x1e12010c03d0042 0xf60038045007e 0x960428025005d))) (q (q (w 0x19b400083651931 0xc2c2e586a3050e 0x22ec23680e313be 0x21c04886ef0116) (w 0x643ee84c104b6 0x17c419a84ab1332 0x2040a74045807a 0x8c09381130e2a)) (q (w 0x2241c382370616 0x940228019066a 0x1fc0104023810a 0x8c01f8780804b) (w 0x2143d44023810a 0x18c1a240238046 0x1162308421092a 0x53c0078119024d)))) (q (q (q (w 0x16dc2bb857500a2 0x3ac58382330102 0x1c0e5840f036e 0x1940db8168801f) (w 0x2e4c165899f09e6 0x110400280e7066a 0xf4047802280b3 0x2e3c05d8d6880c7)) (q (w 0x2734011808704b6 0x12a032c03d0be2 0x176c0898001069a 0xc2c02e81270bbe) (w 0x28c03280030f0e 0x17c44e680230032 0x18c0038031007a 0x1fc01180590003))) (q (q (w 0x8c01080588097 0x164010800080b3 0x5b433240018096 0x15b43f786f70a72) (w 0x90c2e3828f10b2 0x169c16583dd0092 0x267c36e8b4715fa 0x39c49683351332)) (q (w 0xf4220803f000a 0xcf402d40218046 0x13040438145172a 0x1a7c01185f1007a) (w 0x6c4ef404b8d46 0x21c0a2804b13fa 0x17c44e686c904b6 0x6e0318023007a)))))) (q (q (q (q (q (w 0x5c025c5df00b9 0x273400c80030616 0xc401e80230be2 0xfc0fa801b000e) (w 0x600080210007 0x1c028804b00c1 0x1c0298008802f 0x18c012878a8013)) (q (w 0x4011822d0006 0xe003816e8003 0x6e042802f0f56 0xc5c33f84151479) (w 0x119c2b38565061e 0x1f74408887b03aa 0x400d8529066a 0x1e0400380850f46))) (q (q (w 0xb200dc03f010a 0x6a010c66b0d12 0x8e000855f033e 0x8c016c03f0009) (w 0x2eb2011c01b0882 0xf600d80010aca 0x8145cf82d102d9 0x1242b385c7051e)) (q (w 0x169c36e8afd0596 0x3a401180e7133e 0x110403e8001007a 0x6c00f83350036) (w 0x6c220802d0002 0x7c026801a803f 0xc3c556802a8047 0x159c240848317f6)))) (q (q (q (w 0x9bc40887dd1062 0x6c01783350046 0x182c000858f0cb2 0x7200dc62f003e) (w 0xc2c00c87110606 0xbc00d887f03aa 0x182c000858f0cb2 0xfc003862f003e)) (q (w 0x1e140f1800a8003 0x2e2a00dc001000e 0x40218c1d0076 0xc126801f800e) (w 0x404a8077003e 0x11040f180048007 0x32001c0010006 0x7e00080370066))) (q (q (w 0x2eea011c0010086 0x374c30c85f3082a 0x308401083171112 0x40f140218a52) (w 0x13c00083688057 0x401587830f1e 0xe011801b0006 0xa00dc0550069)) (q (w 0x1140214003804a 0x400187cb0f5a 0xa416a80208047 0x21a445282370b82) (w 0x7418580511226 0x1f5432c85290606 0x643e180410fae 0x8600380010f72))))) (q (q (q (q (w 0x44421e8b2f06e1 0x8400781c7084a 0xc400187cb0032 0x400387b90082) (w 0x1c8c3dc802100e2 0x43c7802301ce 0x8620e807a801f 0x3c009801f0f41)) (q (w 0x1ec400d871a803f 0x11fc226401b8386 0x6dc28184811656 0xf3c033402381ce) (w 0xc2c0e3841d003a 0x17c00c83b50e2e 0x118c15887af0f6a 0x1c007801f0026))) (q (q (w 0x1c8463780108053 0xffc3e240118386 0xd3c2cf8d0d1692 0x2eea015c00106a6) (w 0xd842e085f305aa 0xac45289130c32 0x8438f87190a52 0x8c07380190022)) (q (w 0xa400380410036 0x3c001801b0046 0x843884011803e 0x3c00187870032) (w 0x72001c0250022 0x43dc400f80a2 0xc403780088023 0x7d400c80790006)))) (q (q (q (w 0x44001801308c6 0x16040074009807e 0x20c48d400f8afe 0x359c391801503ae) (w 0x15c21e8017148e 0x1a417e807300d6 0xc40fa80330032 0xc00080070f1e)) (q (w 0x40048039007e 0x28d2008c00900aa 0x1ec00780158696 0x2f8c24d80c7008e) (w 0x7d455d87c70e3e 0x1e2c3ea8013001a 0x4401f80010006 0x9c3d6400d8012))) (q (q (w 0x4600080030f1e 0x2e00080070015 0x6e003816f0009 0x126c0238015002d) (w 0x7d403a87d6802b 0x25200bc0010006 0x1c009800502de 0x52002c0170002)) (q (w 0xe3c3908019001e 0x14220801b0fae 0x16000800303ea 0x30841ef85710d61) (w 0x7440b081970322 0x1b4137807703a6 0x2c00180010a52 0x33e403d4001800a)))))))) (q (w 0x126c2ae871100d6 0x9c3c286b10032 0x1b413781d302b6 0x110400880070006) (w 0x340fa80050002 0x1f80030012 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  intro h12 h14 h15 h16 h28 h32 h33 h36 h44 h52 h53 h58 h59 h60 h64 h76 h78 h79 h96 h100 h106 h110 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2739385 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1060 85),(R (R Z2035 u8 8) u48 48),(R u121 Z3138 121)⟩,⟨(R u78 Z287 78),(R Z1230 u96 96),Z2382,Z3443⟩,⟨(R u12 Z567 12),(R u85 Z1487 85),Z2627,Z3854⟩,⟨Z926,Z1785,Z2850,Z4055⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1103 85),(R u121 (R u106 Z2093 106) 121),Z3199⟩,⟨(R u79 Z344 79),Z1293,(R u79 Z2424 79),Z3522⟩,⟨(R u78 Z714 78),(R u78 Z1536 78),(R u101 (R u85 Z2742 85) 101),(R Z3916 u8 8)⟩,⟨Z958,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2887,(R Z4124 u48 48)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1141 21),Z2170,Z3247⟩,⟨(R u65 Z441 65),Z1341,(R u57 Z2490 57),Z3666⟩,⟨(R (R u79 Z772 79) u80 80),Z1592,Z2790,Z4003⟩,⟨Z985,(R u37 Z1910 37),(R u57 Z2924 57),Z4146⟩⟩,⟨⟨(R u12 Z149 12),Z1182,(R u106 Z2250 106),Z3317⟩,⟨(R u12 Z516 12),(R Z1393 u123 123),Z2586,Z3754⟩,⟨Z896,(R u36 Z1724 36),Z2812,Z4027⟩,⟨Z1026,(R u37 Z1971 37),(R (R u121 Z2945 121) u123 123),Z1026⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1066 85),Z2051,Z3155⟩,⟨(R u78 Z291 78),(R u57 Z1239 57),(R (R Z2406 u15 15) u48 48),Z3488⟩,⟨Z618,Z1496,(R Z2642 u123 123),(R Z3898 u8 8)⟩,⟨Z930,Z1811,Z2855,Z4060⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1107 85),(R u121 Z2106 121),(R Z3208 u110 110)⟩,⟨(R Z400 u80 80),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2428 79),Z3555⟩,⟨(R (R (R u78 Z721 78) u80 80) u110 110),(R u78 Z1546 78),Z2764,Z3983⟩,⟨Z967,(R u101 Z1889 101),Z2897,Z4129⟩⟩,⟨⟨(R u1 Z104 1),(R Z1154 u151 151),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3259 u123 123)⟩,⟨(R u12 Z462 12),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2541,Z3690⟩,⟨Z830,(R u79 Z1598 79),Z2794,Z4009⟩,⟨Z992,(R u101 Z1934 101),(R u57 Z2928 57),Z4152⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u32 Z1193 32),(R u37 Z2281 37),Z3322⟩,⟨Z528,(R (R (R Z1446 u76 76) u96 96) u124 124),Z2591,Z3767⟩,⟨Z900,(R u106 Z1755 106),Z2823,Z4033⟩,⟨Z1030,(R u101 Z1985 101),(R u121 (R u106 Z2980 106) 121),Z1030⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 (R Z1075 u69 69) 85),(R Z2058 u100 100),Z3178⟩,⟨(R (R (R Z324 u5 5) u8 8) u15 15),(R u57 Z1251 57),Z2413,Z3500⟩,⟨(R u79 (R u78 Z645 78) 79),Z1507,Z2674,(R Z3902 u8 8)⟩,⟨Z941,(R Z1815 u100 100),Z2862,Z4084⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1111 85),(R u106 Z2152 106),Z3225⟩,⟨(R Z404 u80 80),Z1327,Z2478,Z3613⟩,⟨(R u79 Z763 79),(R u32 Z1557 32),Z2768,Z3990⟩,⟨Z971,(R u101 Z1895 101),Z2904,(R Z4134 u48 48)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1159 85),Z2205,Z3292⟩,⟨(R u106 (R u78 Z492 78) 106),Z1372,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3703⟩,⟨(R u21 (R u1 Z849 1) 21),(R u32 (R u16 Z1614 16) 32),Z2798,Z4015⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1941 101),(R u121 Z2933 121),Z4161⟩⟩,⟨⟨Z179,(R Z1205 u8 8),(R u37 Z2291 37),Z3327⟩,⟨(R u79 Z551 79),(R u21 Z1455 21),Z2610,Z3813⟩,⟨Z904,(R Z1761 u100 100),(R Z2832 u53 53),(R Z4041 u48 48)⟩,⟨Z1036,(R u101 Z1996 101),(R u57 Z3106 57),Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1080 21),Z2064,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z334 79),(R u121 Z1271 121),(R u79 Z2417 79),Z3506⟩,⟨(R u78 Z654 78),Z1518,(R (R Z2697 u100 100) u124 124),(R Z3910 u8 8)⟩,⟨Z946,(R u36 Z1831 36),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4094⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1130 21),(R (R u106 Z2166 106) u110 110),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z414 1),Z1337,(R (R Z2485 u80 80) u110 110),Z3641⟩,⟨(R u79 Z767 79),Z1566,Z2772,(R Z3999 u48 48)⟩,⟨Z981,Z1905,Z2909,(R Z4140 u48 48)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1169 85),(R Z2219 u123 123),(R (R Z3312 u96 96) u124 124)⟩,⟨(R u106 (R u78 Z504 78) 106),(R Z1389 u123 123),(R (R Z2566 u58 58) u178 178),Z3747⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1698 65) 101),Z2803,Z4021⟩,⟨Z1020,(R u37 Z1960 37),(R u121 Z2941 121),Z1020⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1220,(R u101 Z2322 101),Z3412⟩,⟨(R u79 Z557 79),(R u85 Z1475 85),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3821⟩,⟨Z922,(R u36 Z1773 36),Z2840,Z4046⟩,⟨Z1040,Z2009,(R u57 Z3118 57),Z1040⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1061 85),Z2045,(R u121 Z3143 121)⟩,⟨(R u78 Z288 78),(R Z1233 u96 96),Z2394,Z3445⟩,⟨(R u16 (R u12 Z570 12) 16),(R u85 Z1488 85),Z2630,Z3866⟩,⟨Z927,Z1808,Z2851,(R Z4056 u48 48)⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1104 85),(R u121 (R u106 Z2096 106) 121),(R Z3205 u110 110)⟩,⟨(R u79 Z346 79),Z1296,Z2425,Z3524⟩,⟨(R (R u78 Z718 78) u80 80),(R u78 Z1543 78),(R u101 (R u85 Z2745 85) 101),(R Z3917 u8 8)⟩,⟨Z959,(R u37 Z1875 37),Z2888,Z4125⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1142 21),Z2183,Z3251⟩,⟨(R u65 Z447 65),Z1358,(R (R Z2511 u33 33) u53 53),Z3668⟩,⟨(R (R u79 Z773 79) u80 80),(R u79 Z1595 79),Z2791,Z4004⟩,⟨Z988,(R u37 Z1911 37),(R u57 Z2925 57),Z4147⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u32 Z1187 32),(R (R (R Z2274 u76 76) u100 100) u124 124),Z3318⟩,⟨(R u12 Z520 12),Z1422,Z2588,Z3755⟩,⟨Z897,(R u36 Z1725 36),Z2813,Z4029⟩,⟨Z1027,(R u37 Z1972 37),(R u121 Z2977 121),Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1068 85),Z2052,Z3158⟩,⟨(R u78 Z293 78),(R u57 Z1242 57),Z2409,Z3491⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1500,(R Z2644 u123 123),(R Z3899 u8 8)⟩,⟨Z932,(R Z1812 u100 100),Z2856,Z4061⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1108 85),(R u121 Z2109 121),(R Z3209 u110 110)⟩,⟨(R Z401 u80 80),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2429,Z3557⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),(R Z1548 u96 96),Z2765,Z3984⟩,⟨Z968,(R u101 Z1890 101),Z2901,Z4131⟩⟩,⟨⟨(R Z113 u131 131),(R u85 Z1156 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3260 u123 123)⟩,⟨(R u12 Z473 12),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2547,Z3691⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1599 79),Z2795,Z4010⟩,⟨Z995,(R u101 Z1935 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4153⟩⟩,⟨⟨(R u36 Z157 36),Z1195,(R u37 Z2284 37),Z3323⟩,⟨Z532,Z1447,Z2592,Z3773⟩,⟨Z901,(R u106 Z1756 106),Z2824,Z4034⟩,⟨Z1032,(R u101 Z1987 101),(R u121 Z2981 121),Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1076,(R Z2060 u100 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z331 79),Z1256,Z2414,Z3501⟩,⟨(R u79 (R u78 Z647 78) 79),(R u32 Z1511 32),Z2677,(R Z3905 u8 8)⟩,⟨Z943,(R u36 Z1819 36),Z2863,(R Z4086 u48 48)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1112 85),(R u106 Z2158 106),Z3231⟩,⟨(R Z405 u80 80),Z1328,(R Z2482 u110 110),Z3632⟩,⟨(R u79 Z764 79),(R u32 Z1558 32),Z2769,Z3992⟩,⟨Z972,(R u101 Z1896 101),Z2906,(R Z4136 u48 48)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1166 85),Z2207,Z3293⟩,⟨(R u106 Z495 106),Z1373,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3742⟩,⟨(R u85 (R u65 Z862 65) 85),(R u32 (R u16 Z1620 16) 32),Z2799,Z4016⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z1957 u110 110),(R u121 Z2934 121),Z4163⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1214,(R Z2299 u173 173),Z3328⟩,⟨Z554,(R u21 Z1458 21),Z2613,Z3816⟩,⟨Z906,Z1765,Z2837,Z4042⟩,⟨Z1037,(R u101 Z1997 101),(R u57 Z3111 57),Z1037⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1081 21),(R u57 Z2076 57),Z3186⟩,⟨(R u79 Z335 79),(R u121 Z1274 121),(R u79 Z2418 79),Z3517⟩,⟨(R u78 Z702 78),(R Z1525 u14 14),(R (R Z2698 u100 100) u124 124),(R Z3911 u8 8)⟩,⟨Z954,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R Z2882 u52 52) u184 184),Z4096⟩⟩,⟨⟨Z87,(R u21 Z1131 21),(R u106 Z2167 106),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z429 u137 137),Z1338,(R Z2486 u80 80),Z3661⟩,⟨(R u79 Z768 79),Z1571,(R Z2776 u53 53),(R Z4000 u48 48)⟩,⟨Z982,(R u37 Z1906 37),Z2910,Z4141⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1170 85),(R Z2220 u123 123),(R (R Z3313 u96 96) u124 124)⟩,⟨(R u106 Z505 106),(R Z1390 u123 123),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3749⟩,⟨Z883,(R u101 (R u65 Z1703 65) 101),Z2804,Z4024⟩,⟨Z1022,(R u37 Z1961 37),(R u121 Z2942 121),Z1022⟩⟩,⟨⟨(R u78 Z284 78),Z1221,(R Z2325 u110 110),Z3417⟩,⟨Z558,(R u85 Z1478 85),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3823⟩,⟨Z923,(R u36 Z1774 36),Z2841,Z4048⟩,⟨(R u21 Z1044 21),Z2011,(R Z3129 u53 53),(R u21 Z1044 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1064 85),Z2046,(R u121 Z3144 121)⟩,⟨Z289,(R Z1234 u96 96),Z2399,Z3446⟩,⟨(R u16 (R u12 Z576 12) 16),(R u85 Z1490 85),Z2639,Z3868⟩,⟨Z928,Z1809,Z2852,Z4057⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1105 85),(R u121 (R u106 Z2100 106) 121),Z3206⟩,⟨(R Z349 u69 69),Z1305,(R u79 Z2426 79),Z3525⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z1544,(R u101 (R u85 Z2746 85) 101),Z3981⟩,⟨Z960,(R u37 Z1879 37),Z2889,Z4126⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1143 21),Z2188,Z3252⟩,⟨Z455,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2516 121),Z3670⟩,⟨(R (R u79 Z774 79) u80 80),(R u79 Z1596 79),Z2792,Z4006⟩,⟨Z989,(R u37 Z1913 37),(R u57 Z2926 57),Z4149⟩⟩,⟨⟨(R u36 Z151 36),Z1189,Z2276,Z3319⟩,⟨(R u12 Z521 12),(R (R (R Z1443 u76 76) u96 96) u124 124),Z2589,Z3756⟩,⟨Z898,(R u36 Z1728 36),Z2814,Z4030⟩,⟨Z1028,(R u37 Z1974 37),(R u121 (R u106 Z2978 106) 121),Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1069 85),Z2053,Z3166⟩,⟨(R Z296 u69 69),(R u57 Z1245 57),Z2411,Z3495⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u32 Z1501 32),(R Z2645 u123 123),(R Z3900 u8 8)⟩,⟨Z934,(R Z1813 u100 100),Z2858,Z4063⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1109 85),(R u106 Z2145 106),(R Z3210 u110 110)⟩,⟨Z402,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2466,Z3598⟩,⟨(R u79 Z761 79),Z1553,Z2766,Z3985⟩,⟨Z969,(R u101 Z1891 101),Z2902,Z4132⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1157 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3262 u123 123)⟩,⟨(R (R Z484 u14 14) u42 42),Z1368,Z2551,Z3694⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1601 u96 96),Z2796,Z4013⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1937 101),(R u121 Z2931 121),Z4155⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u32 Z1197 32),(R u37 Z2287 37),Z3325⟩,⟨(R Z538 u15 15),(R u21 Z1449 21),Z2593,Z3774⟩,⟨Z902,Z1757,(R Z2829 u53 53),Z4037⟩,⟨Z1033,(R u101 Z1988 101),(R u121 (R u106 Z2982 106) 121),Z1033⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1077 21),(R Z2062 u100 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z332,(R u121 Z1265 121),(R u79 Z2415 79),Z3503⟩,⟨(R u79 (R u78 Z648 78) 79),(R u32 Z1513 32),Z2680,(R Z3908 u8 8)⟩,⟨Z944,(R u36 Z1822 36),Z2869,Z4088⟩⟩,⟨⟨(R u65 Z69 65),Z1128,(R (R u106 Z2164 106) u110 110),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z406,Z1335,(R (R Z2483 u80 80) u110 110),Z3635⟩,⟨(R u79 Z765 79),(R u32 Z1560 32),Z2770,Z3997⟩,⟨Z979,(R u101 Z1898 101),Z2907,(R Z4137 u48 48)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1167 85),Z2214,Z3298⟩,⟨(R u78 Z502 78),Z1375,(R (R Z2564 u52 52) u178 178),Z3745⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2801,Z4017⟩,⟨Z1016,Z1958,(R u121 Z2939 121),Z4164⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1215,(R u101 Z2316 101),Z3385⟩,⟨(R u79 Z555 79),(R u21 Z1462 21),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3817⟩,⟨Z920,(R u36 Z1770 36),Z2838,Z4043⟩,⟨Z1038,(R u101 Z1998 101),(R u57 Z3112 57),Z1038⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1083 21),(R u57 Z2080 57),Z3188⟩,⟨Z336,(R u121 Z1277 121),Z2420,Z3519⟩,⟨(R u78 Z703 78),(R u78 Z1532 78),(R (R Z2699 u100 100) u124 124),(R Z3913 u8 8)⟩,⟨Z956,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4100⟩⟩,⟨⟨Z88,(R u21 Z1133 21),(R (R u106 Z2168 106) u110 110),Z3239⟩,⟨(R u65 Z434 65),Z1339,(R (R Z2487 u80 80) u110 110),Z3663⟩,⟨(R u79 Z770 79),(R Z1579 u15 15),(R Z2777 u53 53),Z4001⟩,⟨Z983,(R u37 Z1907 37),Z2911,Z4143⟩⟩,⟨⟨Z139,(R u85 Z1171 85),(R Z2221 u123 123),(R (R Z3315 u96 96) u124 124)⟩,⟨Z512,(R Z1391 u123 123),Z2577,Z3752⟩,⟨Z894,(R u101 (R u65 Z1704 65) 101),Z2806,(R Z4025 u48 48)⟩,⟨Z1023,(R u37 Z1969 37),(R u121 Z2943 121),Z1023⟩⟩,⟨⟨Z285,Z1224,(R (R (R Z2351 u14 14) u42 42) u48 48),Z3420⟩,⟨(R Z562 u76 76),(R u85 Z1481 85),Z2623,Z3824⟩,⟨Z924,(R u36 Z1775 36),Z2842,Z4049⟩,⟨(R u21 Z1046 21),(R u36 Z2017 36),(R u121 Z3132 121),(R u21 Z1046 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1065 85),Z2047,(R u121 Z3150 121)⟩,⟨(R u78 Z290 78),Z1235,(R (R Z2404 u15 15) u48 48),Z3447⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u85 Z1493 85),(R Z2641 u123 123),Z3870⟩,⟨Z929,Z1810,Z2853,Z4058⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1106 85),(R u121 Z2102 121),(R Z3207 u110 110)⟩,⟨Z392,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2427 79),Z3546⟩,⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R u78 Z1545 78),Z2753,Z3982⟩,⟨Z962,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2895,Z4128⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1144 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3258 u123 123)⟩,⟨Z459,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2537,Z3689⟩,⟨(R (R u79 Z775 79) u80 80),Z1597,Z2793,Z4008⟩,⟨Z990,(R u101 Z1932 101),(R u57 Z2927 57),Z4150⟩⟩,⟨⟨(R u12 Z155 12),(R u32 Z1191 32),(R u37 Z2278 37),Z3321⟩,⟨(R u12 Z522 12),(R (R (R Z1445 u76 76) u96 96) u124 124),Z2590,Z3757⟩,⟨Z899,(R (R Z1737 u33 33) u42 42),Z2815,Z4032⟩,⟨Z1029,(R Z1983 u167 167),(R u121 Z2979 121),Z1029⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1073 85),Z2057,Z3167⟩,⟨(R (R (R Z322 u5 5) u8 8) u15 15),(R u57 Z1248 57),(R u79 Z2412 79),Z3496⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u32 Z1504 32),(R Z2646 u123 123),(R Z3901 u8 8)⟩,⟨Z936,(R Z1814 u100 100),Z2859,Z4064⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1110 85),(R u106 Z2147 106),Z3211⟩,⟨(R Z403 u80 80),Z1325,Z2467,Z3610⟩,⟨(R u79 Z762 79),(R u32 Z1554 32),Z2767,Z3986⟩,⟨Z970,(R u101 Z1894 101),Z2903,(R Z4133 u48 48)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1158 85),Z2201,(R Z3263 u123 123)⟩,⟨(R u78 Z491 78),Z1369,Z2560,Z3701⟩,⟨(R u21 (R u1 Z847 1) 21),(R u32 (R u16 Z1609 16) 32),Z2797,Z4014⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R u121 Z2932 121),Z4159⟩⟩,⟨⟨Z173,(R u32 Z1200 32),(R u37 Z2290 37),Z3326⟩,⟨(R u79 Z550 79),(R u21 Z1452 21),Z2594,Z3810⟩,⟨Z903,(R u106 Z1758 106),(R Z2830 u53 53),Z4040⟩,⟨Z1035,(R u101 Z1995 101),Z3105,Z1035⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1078 21),(R Z2063 u100 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z333,(R u121 Z1268 121),Z2416,Z3505⟩,⟨(R u78 Z651 78),(R u32 Z1515 32),Z2686,(R (R Z3909 u8 8) u48 48)⟩,⟨Z945,(R u36 Z1825 36),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4090⟩⟩,⟨⟨(R u65 Z70 65),Z1129,(R (R u106 Z2165 106) u110 110),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z408 1),Z1336,(R (R Z2484 u80 80) u110 110),Z3639⟩,⟨(R u79 Z766 79),(R u32 Z1562 32),Z2771,Z3998⟩,⟨Z980,(R u101 (R Z1904 u69 69) 101),Z2908,(R Z4139 u48 48)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1168 85),(R Z2217 u123 123),Z3304⟩,⟨(R u106 (R u78 Z503 78) 106),Z1384,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3746⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1692 65) 101),Z2802,Z4018⟩,⟨Z1019,(R u37 Z1959 37),(R u121 Z2940 121),Z4167⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1218,(R u101 Z2317 101),Z3390⟩,⟨(R u79 Z556 79),(R Z1470 u157 157),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3820⟩,⟨Z921,(R u36 Z1771 36),Z2839,Z4045⟩,⟨Z1039,(R u101 Z2000 101),(R u57 Z3117 57),Z1039⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1085 21),(R (R Z2086 u33 33) u42 42),Z3193⟩,⟨(R u79 Z343 79),Z1288,(R u79 Z2421 79),Z3521⟩,⟨(R u78 Z705 78),Z1533,(R u101 (R u85 Z2736 85) 101),(R Z3914 u8 8)⟩,⟨Z957,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4102⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1140 21),(R (R u106 Z2169 106) u110 110),Z3245⟩,⟨(R u65 Z437 65),Z1340,Z2488,Z3665⟩,⟨(R (R u79 Z771 79) u80 80),(R u79 Z1591 79),(R Z2778 u53 53),Z4002⟩,⟨Z984,(R u37 Z1908 37),(R u57 Z2923 57),Z4144⟩⟩,⟨⟨Z141,Z1180,(R Z2222 u123 123),(R (R Z3316 u96 96) u124 124)⟩,⟨(R u12 Z515 12),(R Z1392 u123 123),Z2579,Z3753⟩,⟨Z895,Z1712,Z2811,Z4026⟩,⟨Z1024,(R u37 Z1970 37),(R u121 Z2944 121),Z1024⟩⟩,⟨⟨Z286,Z1227,(R (R (R Z2355 u14 14) u42 42) u48 48),Z3428⟩,⟨(R u16 (R u12 Z566 12) 16),(R u85 Z1482 85),Z2626,Z3825⟩,⟨Z925,Z1782,Z2849,Z4052⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u36 Z2023 36),(R u121 Z3137 121),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
