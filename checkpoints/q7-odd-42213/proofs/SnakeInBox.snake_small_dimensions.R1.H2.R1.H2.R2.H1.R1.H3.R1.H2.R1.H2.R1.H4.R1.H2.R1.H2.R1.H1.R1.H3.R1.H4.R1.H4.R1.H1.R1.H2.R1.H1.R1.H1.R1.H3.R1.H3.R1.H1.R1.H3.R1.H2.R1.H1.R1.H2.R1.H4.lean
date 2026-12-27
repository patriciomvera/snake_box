import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2738436 : Store4 := (node (node (node (node (node (lf 57349) (lf 3154436111) (lf 53332690001999) (lf 3187075)) (node (lf 11745222791) (lf 9002857884217955877012) (lf 2056427) (lf 126456051843126)) (node (lf 14966841499) (lf 17114325167) (lf 67076786634802) (lf 14966841499)) (node (lf 100617059360903) (lf 14027448519) (lf 3293443) (lf 100617059360903))) (node (node (lf 2483101701) (lf 3288719401) (lf 6510215200) (lf 11275624488)) (node (lf 14161191059) (lf 9076653869361651925142) (lf 69826572574823) (lf 15772336214)) (node (lf 303139) (lf 6778626117) (lf 9224480056518695862450) (lf 303139)) (node (lf 97318121824421) (lf 62128917192781) (lf 3309861) (lf 97318121824421))) (node (node (lf 2617434119) (lf 132503030833321) (lf 9003074085041039229124) (lf 1925283)) (node (lf 3691175943) (lf 16845873339) (lf 140203773452463) (lf 131956831289446)) (node (lf 88253503491431971867082756) (lf 118211393151111) (lf 13946306041455445753914) (lf 88253503491431971867082756)) (node (lf 483373) (lf 14161584277) (lf 3178813) (lf 483373))) (node (node (lf 73733) (lf 12282388627) (lf 131407143297191) (lf 11275305000)) (node (lf 2214764553) (lf 12685058221) (lf 141303419363505) (lf 2214764553)) (node (lf 30239724216359) (lf 1695939) (lf 140204578824415) (lf 30239724216359)) (node (lf 7315234853) (lf 135804250415255) (lf 3277139) (lf 7315234853)))) (node (node (node (lf 1106053) (lf 4058562945784431820814) (lf 69825364418639) (lf 92368640737296)) (node (lf 6493974569610265067656) (lf 34638307581975) (lf 62129722662957) (lf 139650191573046)) (node (lf 999887088542466190) (lf 4228259873) (lf 2007251) (lf 999887088542466190)) (node (lf 6715398561535624495238) (lf 14966972615) (lf 3178773) (lf 6715398561535624495238))) (node (node (lf 4630814725) (lf 62125695672361) (lf 15504023779) (lf 12215148598)) (node (lf 3556941829) (lf 101717107974313) (lf 69826572574767) (lf 15301640288)) (node (lf 1351843) (lf 15369543813) (lf 17114783975) (lf 1351843)) (node (lf 101716705222821) (lf 7583965201) (lf 3309863) (lf 101716705222821))) (node (node (lf 11208302727) (lf 1080961229026328744) (lf 9003074083391570215076) (lf 1335420)) (node (lf 47832446984199) (lf 16845856923) (lf 9372026984762365821102) (lf 1925244)) (node (lf 95119098552453) (lf 963883583311200390) (lf 68727664902204) (lf 95119098552453)) (node (lf 1532077) (lf 1761367) (lf 3227973) (lf 1532077))) (node (node (lf 92918464454791) (lf 32988906012708) (lf 9076843046387410583718) (lf 117659824472116)) (node (lf 2147647496) (lf 4228309039) (lf 9445818464107210014928) (lf 2147647496)) (node (lf 56627600613383) (lf 7315529805) (lf 9445881521099733975230) (lf 56627600613383)) (node (lf 12685025453) (lf 8191327264458147414166) (lf 3342687) (lf 12685025453)))) (node (node (node (lf 1204359) (lf 16040468655) (lf 14967038159) (lf 117657408552976)) (node (lf 7674638256168252850312) (lf 34088551759894) (lf 68726792429645) (lf 15436636262)) (node (lf 999903581216882830) (lf 34088887386144) (lf 2023635) (lf 999903581216882830)) (node (lf 26940786663461) (lf 16040714383) (lf 3326229) (lf 26940786663461))) (node (node (lf 11074117765) (lf 7583703081) (lf 55531981545509) (lf 14362632278)) (node (lf 12147925139) (lf 1531963) (lf 13503584177088541343790) (lf 1015904)) (node (lf 1351717) (lf 6912860231) (lf 16577781943) (lf 1351717)) (node (lf 101716705222793) (lf 16107839632) (lf 3244331) (lf 101716705222793))) (node (node (lf 11208417415) (lf 3557187603) (lf 61029808136231) (lf 100066832859176)) (node (lf 118209782145171) (lf 8389107771) (lf 62129856946225) (lf 17046683772)) (node (lf 125905424130181) (lf 5436399625) (lf 69827243663423) (lf 125905424130181)) (node (lf 1532067) (lf 52232641372183) (lf 3162443) (lf 1532067))) (node (node (lf 9731940485) (lf 101716973740197) (lf 128108608659625) (lf 15772057652)) (node (lf 12550627475) (lf 69823216672815) (lf 9445818464106941382832) (lf 12550627475)) (node (lf 88859811084653856798556166) (lf 6376005711) (lf 2105598) (lf 88859811084653856798556166)) (node (lf 15906218149) (lf 9076798001593970114710) (lf 3309933) (lf 15906218149)))) (node (node (node (lf 1597587) (lf 16040583343) (lf 53332689952801) (lf 15771762704)) (node (lf 5570207763) (lf 105015642742935) (lf 132507057823917) (lf 17047249022)) (node (lf 794657) (lf 1630403) (lf 2056371) (lf 794657)) (node (lf 26391030841380) (lf 7583965263) (lf 3293463) (lf 26391030841380))) (node (node (lf 7231862348606289805445) (lf 97318524493969) (lf 55531914428452) (lf 15302156388)) (node (lf 12147925125) (lf 4228341811) (lf 132507192058031) (lf 131956697071716)) (node (lf 55528894308389) (lf 56630687948871) (lf 8389615707) (lf 55528894308389)) (node (lf 8560118009301034123428) (lf 1522266157846519826) (lf 3178801) (lf 8560118009301034123428))) (node (node (lf 1122313) (lf 12282405043) (lf 60480052314150) (lf 125355600674856)) (node (lf 118209782145159) (lf 8389107757) (lf 62129655382064) (lf 118209782145159)) (node (lf 125906229436549) (lf 5369282568) (lf 69827176415294) (lf 125906229436549)) (node (lf 3288703013) (lf 51682885550102) (lf 3293515) (lf 3288703013))) (node (node (lf 96216999387271) (lf 6936804533563976614036) (lf 131957033582760) (lf 13087719478)) (node (lf 1548443) (lf 17114325179) (lf 1007667) (lf 1548443)) (node (lf 127005338443943) (lf 5302181903) (lf 3195139) (lf 127005338443943)) (node (lf 3288719399) (lf 6376087579) (lf 3244399) (lf 3288719399))))) (node (node (node (node (lf 155653) (lf 7449468967) (lf 69825498701911) (lf 3219847)) (node (lf 13892968591) (lf 9002857885867424645268) (lf 1941613) (lf 15772074038)) (node (lf 12819030159) (lf 1144019321196298414) (lf 2023669) (lf 12819030159)) (node (lf 127005875364007) (lf 14966989007) (lf 3318163) (lf 127005875364007))) (node (node (lf 4630585349) (lf 62125695688745) (lf 1859683) (lf 12080021539)) (node (lf 7748434236364146507923) (lf 9076626847213796245654) (lf 62129856897103) (lf 131955757547606)) (node (lf 319523) (lf 5167947781) (lf 2007269) (lf 319523)) (node (lf 128104447402149) (lf 53331750395921) (lf 3326245) (lf 128104447402149))) (node (node (lf 4764917767) (lf 132503030833297) (lf 9003074085041039229092) (lf 16107044899)) (node (lf 5838659591) (lf 12819325083) (lf 131407143362735) (lf 15436054630)) (node (lf 88255274378863047984037892) (lf 127007486173319) (lf 17114816699) (lf 88255274378863047984037892)) (node (lf 483375) (lf 1777861) (lf 3277119) (lf 483375))) (node (node (lf 139273) (lf 12550824083) (lf 9076870068535266394310) (lf 139649252048936)) (node (lf 2147663892) (lf 1564735) (lf 141303419347177) (lf 2147663892)) (node (lf 56628003282983) (lf 1925327) (lf 140204578824383) (lf 56628003282983)) (node (lf 4094009357) (lf 122609976631495) (lf 3211615) (lf 4094009357)))) (node (node (node (lf 1204357) (lf 11879702695) (lf 12913153249393756520526) (lf 98965710602256)) (node (lf 7674566190327676371080) (lf 34088551858214) (lf 68727060930637) (lf 14362894422)) (node (lf 999903581619568790) (lf 4094042145) (lf 2007219) (lf 999903581619568790)) (node (lf 8486322024707362447522) (lf 16040714439) (lf 3227925) (lf 8486322024707362447522))) (node (node (lf 10000343173) (lf 3288702993) (lf 8634112179769926238370) (lf 1597475)) (node (lf 1243022085866012676) (lf 12416630964) (lf 69826438291535) (lf 15435874400)) (node (lf 1368227) (lf 125357547602052) (lf 17114783959) (lf 1368227)) (node (lf 97318121808009) (lf 101553901350691461298487312) (lf 3326247) (lf 97318121808009))) (node (node (lf 13355786375) (lf 1466419) (lf 9003074085041038983332) (lf 17046683683)) (node (lf 10256777044238822162438) (lf 9224227824150620029082) (lf 9372022478413690945710) (lf 17047576702)) (node (lf 125905692598437) (lf 1035941177349128326) (lf 8389607484) (lf 125905692598437)) (node (lf 1925293) (lf 52232641470535) (lf 3293509) (lf 1925293))) (node (node (lf 92918464454789) (lf 32988906012692) (lf 9076870068535266164902) (lf 12080382004)) (node (lf 155037179535378) (lf 8523341879) (lf 9445818464107210014896) (lf 155037179535378)) (node (lf 56628540203047) (lf 7315497029) (lf 9445881521099197104318) (lf 56628540203047)) (node (lf 15906250925) (lf 9076798002144061571222) (lf 3309923) (lf 15906250925)))) (node (node (node (lf 1335431) (lf 12819226791) (lf 17114587351) (lf 9664462864)) (node (lf 7674638256168252833928) (lf 105015777091735) (lf 68726792429613) (lf 1925315)) (node (lf 1318945) (lf 4161142816) (lf 2023603) (lf 1318945)) (node (lf 22542605918217) (lf 8781650092566125265038) (lf 3162391) (lf 22542605918217))) (node (node (lf 13221601413) (lf 62125695639569) (lf 59930162274341) (lf 786467)) (node (lf 12147925125) (lf 4228358203) (lf 13503584176538181550126) (lf 17046683744)) (node (lf 29140078370853) (lf 6912925767) (lf 16577650871) (lf 29140078370853)) (node (lf 128105521225897) (lf 1728595) (lf 3260715) (lf 128105521225897))) (node (node (lf 13355901063) (lf 3959873587) (lf 60480052543558) (lf 13087604776)) (node (lf 12282159239) (lf 68723570860085) (lf 62129789829200) (lf 12282159239)) (node (lf 99517413499013) (lf 5436383241) (lf 69826438225983) (lf 99517413499013)) (node (lf 1925307) (lf 51682885648454) (lf 3195211) (lf 1925307))) (node (node (lf 95117487743109) (lf 103916265447589) (lf 132506789404841) (lf 131953475846196)) (node (lf 12550627475) (lf 11732696719070832541742) (lf 9445818463007429755056) (lf 12550627475)) (node (lf 88859811120685952352403462) (lf 7449747535) (lf 2105584) (lf 88859811120685952352403462)) (node (lf 15906349229) (lf 1777878) (lf 3342701) (lf 15906349229)))) (node (node (node (lf 873787397950718084) (lf 16040452239) (lf 6510329936) (lf 9664692240)) (node (lf 5570224147) (lf 135801968320663) (lf 131957302050988) (lf 14362083414)) (node (lf 6509830161) (lf 1728707) (lf 1859795) (lf 6509830161)) (node (lf 22542538801160) (lf 62128917192783) (lf 3195163) (lf 22542538801160))) (node (node (lf 1105927) (lf 132503030849705) (lf 59380406452260) (lf 15435874339)) (node (lf 1237015) (lf 8254906427) (lf 140203907735759) (lf 15301836900)) (node (lf 55528088969221) (lf 56630687883271) (lf 8389615675) (lf 55528088969221)) (node (lf 8560081976655523119240) (lf 1761491) (lf 3211569) (lf 8560081976655523119240))) (node (node (lf 2751537159) (lf 12550840499) (lf 131407277777095) (lf 126455112319016)) (node (lf 963870385950048390) (lf 68723570810925) (lf 141303419363565) (lf 963870385950048390)) (node (lf 6641602578041397330052) (lf 5369266184) (lf 69826371108926) (lf 6641602578041397330052)) (node (lf 4094042157) (lf 122610110881991) (lf 3342667) (lf 4094042157))) (node (node (lf 11745239183) (lf 9002857885867424759972) (lf 1941739) (lf 117659958689846)) (node (lf 846764701211852940) (lf 12819292335) (lf 811091) (lf 846764701211852940)) (node (lf 100616656707719) (lf 7449862223) (lf 3227907) (lf 100616656707719)) (node (lf 4228259887) (lf 1826911) (lf 3285391) (lf 4228259887))))) (node (node (node (node (lf 155655) (lf 4228243471) (lf 69825498701903) (lf 3277179)) (node (lf 2951695242168969035784) (lf 1499191) (lf 68727060930661) (lf 131953610063926)) (node (lf 14966841495) (lf 4228358193) (lf 2056437) (lf 14966841495)) (node (lf 127005338427527) (lf 16040730831) (lf 3326211) (lf 127005338427527))) (node (node (lf 2483200005) (lf 7583703087) (lf 6913040483) (lf 12080930868)) (node (lf 1220629) (lf 9076653869361651826838) (lf 62129856897071) (lf 14362312790)) (node (lf 417827) (lf 6778560517) (lf 16443547829) (lf 417827)) (node (lf 128104984289447) (lf 7584096337) (lf 3211559) (lf 128104984289447))) (node (node (lf 4765048839) (lf 132503030800529) (lf 8707908163813707907236) (lf 16107462768)) (node (lf 5838921751) (lf 16845889723) (lf 140203773255855) (lf 139653412798566)) (node (lf 88255274414894044026257412) (lf 127008023044231) (lf 68727732019261) (lf 88255274414894044026257412)) (node (lf 1342104577880981538) (lf 1777813) (lf 3350935) (lf 1342104577880981538))) (node (node (lf 2751602697) (lf 1482805) (lf 9076870068535266394278) (lf 100067638165556)) (node (lf 1476558856) (lf 4228341815) (lf 141303419314385) (lf 1476558856)) (node (lf 30239321546759) (lf 15705161922) (lf 9445881521099734106334) (lf 30239321546759)) (node (lf 7315365933) (lf 122609976533143) (lf 3293535) (lf 7315365933)))) (node (node (node (lf 1335429) (lf 12819243183) (lf 12913288357932669026382) (lf 100065222246416)) (node (lf 7674638247921714299016) (lf 34088551858198) (lf 68727060930605) (lf 1597536)) (node (lf 999903581619568782) (lf 4161241136) (lf 2056439) (lf 999903581619568782)) (node (lf 8486285992611741450374) (lf 13893165199) (lf 3277077) (lf 8486285992611741450374))) (node (node (lf 11074084997) (lf 7583703085) (lf 1876069) (lf 1597603)) (node (lf 12147925139) (lf 12416630952) (lf 69826438291503) (lf 1925216)) (node (lf 1466531) (lf 1630279) (lf 17114783927) (lf 1466531)) (node (lf 128105521160357) (lf 132505178595473) (lf 3162411) (lf 128105521160357))) (node (node (lf 11208351879) (lf 3691421747) (lf 1892455) (lf 17046986878)) (node (lf 12282159251) (lf 1548349) (lf 1974385) (lf 16107143280)) (node (lf 99517145063557) (lf 5436399685) (lf 8389492796) (lf 99517145063557)) (node (lf 1532079) (lf 52232641470487) (lf 3342661) (lf 1532079))) (node (node (lf 79174032212100) (lf 29140413874196) (lf 9076870067985174806694) (lf 125356405981236)) (node (lf 1269907) (lf 8523341871) (lf 8892402629997261095088) (lf 1269907)) (node (lf 56628540137479) (lf 1695823) (lf 9445881518900173848766) (lf 56628540137479)) (node (lf 12684992677) (lf 9076770979996205891734) (lf 3178861) (lf 12684992677)))) (node (node (node (lf 1597575) (lf 11745419407) (lf 17114587343) (lf 125353990062096)) (node (lf 1543675923) (lf 101717107859607) (lf 13429734148748914294828) (lf 16107724912)) (node (lf 270353) (lf 4026925088) (lf 2056419) (lf 270353)) (node (lf 26940786663433) (lf 1712209) (lf 3227927) (lf 26940786663433))) (node (node (lf 11074183301) (lf 7583703057) (lf 59380406698052) (lf 1335392)) (node (lf 1220741) (lf 4094124083) (lf 140203907735783) (lf 126459138850916)) (node (lf 55528357437477) (lf 5839052807) (lf 2056315) (lf 55528357437477)) (node (lf 128105521160329) (lf 6107619411) (lf 3309867) (lf 128105521160329))) (node (node (lf 13356032135) (lf 3691405331) (lf 60480052543526) (lf 117659019165736)) (node (lf 14429642887) (lf 4094074925) (lf 62129789829168) (lf 14429642887)) (node (lf 125906229502117) (lf 5369282628) (lf 69827176546398) (lf 125906229502117)) (node (lf 1053944579064430754) (lf 51682885648406) (lf 3244363) (lf 1053944579064430754))) (node (node (lf 11611021453) (lf 101716973625493) (lf 132506789388457) (lf 12080611380)) (node (lf 12684845205) (lf 12819325111) (lf 1007715) (lf 12684845205)) (node (lf 100617059377319) (lf 6375989319) (lf 3162371) (lf 100617059377319)) (node (lf 8707709976289488437388) (lf 6376087635) (lf 3162479) (lf 8707709976289488437388)))) (node (node (node (lf 1089541) (lf 8781505959783715618958) (lf 6510329888) (lf 139647641436176)) (node (lf 10134659219) (lf 7010591510958326464662) (lf 130307833233580) (lf 125358687682646)) (node (lf 1319057) (lf 1859779) (lf 1859763) (lf 1319057)) (node (lf 26391030841352) (lf 6510223437) (lf 3178789) (lf 26391030841352))) (node (node (lf 2617319431) (lf 132503030849681) (lf 128108474179749) (lf 15436374118)) (node (lf 3691175955) (lf 4501284810151336230938) (lf 140203907735727) (lf 139653278580836)) (node (lf 55528894341157) (lf 12027736550504854511622) (lf 8523833435) (lf 55528894341157)) (node (lf 8560118005452542083208) (lf 1728659) (lf 3227955) (lf 8560118005452542083208))) (node (node (lf 73735) (lf 12148170899) (lf 135805324288199) (lf 15771959336)) (node (lf 2214780949) (lf 11658900734477227950124) (lf 132507192107185) (lf 2214780949)) (node (lf 8412490009117514285188) (lf 745549) (lf 141304358985967) (lf 8412490009117514285188)) (node (lf 7315267629) (lf 135804250415303) (lf 3178833) (lf 7315267629))) (node (node (lf 13892722831) (lf 9002857885867424759956) (lf 1958123) (lf 12214599734)) (node (lf 12819112087) (lf 140200551833775) (lf 811059) (lf 12819112087)) (node (lf 127005875314855) (lf 7449731087) (lf 3252619) (lf 127005875314855)) (node (lf 7449485359) (lf 53332690034775) (lf 3342703) (lf 7449485359))))) (node (node (node (node (lf 1161947396767268868) (lf 7449600047) (lf 69825364451415) (lf 10939924496)) (node (lf 97316510998665) (lf 30239992635415) (lf 62129722662989) (lf 12214829110)) (node (lf 14966841487) (lf 4228358177) (lf 2007267) (lf 14966841487)) (node (lf 127005875298439) (lf 14027448463) (lf 3350935) (lf 127005875298439))) (node (node (lf 4630683653) (lf 3288703017) (lf 1594330349893869602) (lf 12214255651)) (node (lf 3556941843) (lf 9076653868811560468630) (lf 69826572574799) (lf 139652339056726)) (node (lf 811043) (lf 1459221259950268420) (lf 2007221) (lf 811043)) (node (lf 128105521160359) (lf 6510223377) (lf 3227943) (lf 128105521160359))) (node (node (lf 10134560903) (lf 797232803100295312) (lf 9003056068993060733092) (lf 1015843)) (node (lf 47832446984211) (lf 12550824091) (lf 8855513644349823500462) (lf 16108052592)) (node (lf 99517413531813) (lf 1035945575865442498) (lf 8389607532) (lf 99517413531813)) (node (lf 1433773) (lf 1098997070428668052) (lf 3178821) (lf 1433773))) (node (node (lf 335881) (lf 33538661720085) (lf 8781695141208057757862) (lf 13087703092)) (node (lf 2147663880) (lf 8523341883) (lf 141303419314353) (lf 2147663880)) (node (lf 56628540153895) (lf 5436448837) (lf 9445881521099734106302) (lf 56628540153895)) (node (lf 11879686309) (lf 9076798002144061571270) (lf 3318163) (lf 11879686309)))) (node (node (node (lf 1597573) (lf 11879702671) (lf 12913288357382577635406) (lf 13087408144)) (node (lf 7674638256168252850316) (lf 30239925518358) (lf 62129722466349) (lf 15302418532)) (node (lf 999903581619536014) (lf 4161241120) (lf 2023651) (lf 999903581619536014)) (node (lf 1384489) (lf 16040845519) (lf 3293461) (lf 1384489))) (node (node (lf 13221568645) (lf 3288670225) (lf 59930162520101) (lf 14362001443)) (node (lf 1220755) (lf 12416614568) (lf 13503521126143398363182) (lf 16107044960)) (node (lf 1859747) (lf 5839118407) (lf 16577781975) (lf 1859747)) (node (lf 128104447385737) (lf 16107839694) (lf 3195179) (lf 128104447385737))) (node (node (lf 13355835527) (lf 3959857203) (lf 56631493189671) (lf 98967321215016)) (node (lf 14429642899) (lf 4094124085) (lf 62129856946257) (lf 139654083887216)) (node (lf 125906229469349) (lf 4765294601) (lf 2089087) (lf 125906229469349)) (node (lf 1925295) (lf 47834326425623) (lf 3293511) (lf 1925295))) (node (node (lf 92368171745412) (lf 32988905898004) (lf 132506789404901) (lf 126455917625396)) (node (lf 1532059) (lf 69823216705591) (lf 9445818464107209818288) (lf 1532059)) (node (lf 88858040197222780681601030) (lf 5436465223) (lf 9408965512754617893054) (lf 88858040197222780681601030)) (node (lf 11611185293) (lf 9076798002144061472918) (lf 3244397) (lf 11611185293)))) (node (node (node (lf 1335443) (lf 16040452263) (lf 139652943757518) (lf 126453501706256)) (node (lf 3422724115) (lf 135802102669463) (lf 13429788193594314162220) (lf 1597564)) (node (lf 6509830161) (lf 1614019) (lf 2056403) (lf 6509830161)) (node (lf 26940786647049) (lf 6510223439) (lf 3277079) (lf 26940786647049))) (node (node (lf 13221798021) (lf 91882494582086001678942224) (lf 59380406698020) (lf 15301640227)) (node (lf 1482901) (lf 8254890043) (lf 132507192058063) (lf 15772450916)) (node (lf 29139809902597) (lf 6912794631) (lf 8523849851) (lf 29139809902597)) (node (lf 6789194545579406164104) (lf 5839151123) (lf 3326251) (lf 6789194545579406164104))) (node (node (lf 7305658333200028598407) (lf 92484965266054652776169490) (lf 56631426072614) (lf 11275075624)) (node (lf 14429905047) (lf 8389107765) (lf 62129789599792) (lf 14429905047)) (node (lf 125905692565637) (lf 4698177544) (lf 69827176546366) (lf 125905692565637)) (node (lf 1417261) (lf 47834259308566) (lf 3260747) (lf 1417261))) (node (node (lf 9731956871) (lf 103915996881045) (lf 128108541542568) (lf 139650057355316)) (node (lf 1269901) (lf 140200551866551) (lf 1007699) (lf 1269901)) (node (lf 96218610196615) (lf 7449731143) (lf 3187075) (lf 96218610196615)) (node (lf 1433647) (lf 8255168603) (lf 3211631) (lf 1433647)))) (node (node (node (lf 1409359877) (lf 1450033) (lf 53332622835744) (lf 11274616867)) (node (lf 10403094675) (lf 9076653869361651925158) (lf 1957999) (lf 126458199326806)) (node (lf 1335331) (lf 1613893) (lf 1728691) (lf 1335331)) (node (lf 26391030824968) (lf 7583965261) (lf 3227941) (lf 26391030824968))) (node (node (lf 4764803079) (lf 97318390276241) (lf 130307497435301) (lf 1925155)) (node (lf 5838659603) (lf 12819341499) (lf 140203773452495) (lf 15772467302)) (node (lf 55528894275589) (lf 127008023109831) (lf 8523833403) (lf 55528894275589)) (node (lf 8560118009301034123400) (lf 14430134419) (lf 3309875) (lf 8560118009301034123400))) (node (node (lf 2751537157) (lf 12550856883) (lf 128108608413863) (lf 131952670539816)) (node (lf 1543675913) (lf 12685107381) (lf 141303419363561) (lf 1543675913)) (node (lf 1368103) (lf 181425459019852) (lf 141304358953199) (lf 1368103)) (node (lf 4094009381) (lf 119311441649815) (lf 3293521) (lf 4094009381))) (node (node (lf 113811198713999) (lf 9002839869819446395028) (lf 1925347) (lf 125356540198966)) (node (lf 14966841505) (lf 17114325175) (lf 679987) (lf 14966841505)) (node (lf 127004935774343) (lf 4058707078566841466894) (lf 3260675) (lf 127004935774343)) (node (lf 4228243495) (lf 69825498701915) (lf 3252619) (lf 4228243495))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa92369c33307a5 0xa0a14ec29d0a26 0xb8413cc2790a16 0xa82141c0b302a6) (w 0x53413c42a584b2 0x14dc2ac46d58166 0x1b6627b85588daf 0x1b6e22b84fd051d)) (q (w 0x112a36ec33307b1 0xa2a222c4450a0e 0x50c0e282f102c2 0x15dc2be859d0b62) (w 0x112e00385750af6 0x1b7e289851d08c9 0x155a370c0c501c5 0x13e414646e38942))) (q (q (w 0xf52373c5590dcb 0x93414646e989fe 0x1bb629b854a8dd7 0xfa61f4851107dd) (w 0xfbe281829704f9 0x174a288c42508a5 0xbfc14e46ef8c06 0x14b417f82a08de3)) (q (w 0x1bd629b85548de7 0x155237bc24d04d9 0x1bee1e986f989ee 0x75237ec5370aad) (w 0x4a40a3814f0d6e 0x1c0617585588dff 0x166a381c17f00ad 0x7522cdc5e30c06)))) (q (q (q (w 0x144c13e4705828e 0x8400f86f68e0f 0x814100828a8043 0x81617183128403) (w 0x17622c1c5830b31 0x7141af85b50bce 0x11f425e81d48b33 0x1c2e0bd82a28e13)) (q (w 0xde61bc837d0df5 0xdf60e285870b6d 0xf4a2dbc52d0541 0x13f421c46fb8db2) (w 0x16562ff85948e1b 0x752387c3fb083d 0xbac189471183ce 0x1c5607680a28e27))) (q (q (w 0x75238bc0af04c2 0x109421c471985ee 0x1c7629e85588e37 0x156a2dac5b50389) (w 0x14cc151471f8942 0x1c8e175828a8e43 0x662392c2350629 0x13e438047278262)) (q (w 0x1cae20187298e46 0x1c2d885ff0af5 0x1cbe28c856e8e5b 0x9a2382c70504fd) (w 0x13d421b4731849a 0x1cd620183d28e67 0xc0a39bc24d0515 0xb0e08781090586))))) (q (q (q (q (w 0x28a2c2c5870b09 0x7b40ea458784ba 0xa9413f827d05ea 0x97c290473984b2) (w 0x1cf629b85468e77 0x10e239fc2eb0e6d 0x121434247418272 0xe9421047438cfe)) (q (w 0x1d1e2a181d48e8b 0xf623a4c2d70629 0x12342a4474b818a 0x1d3e05d80e68e9b) (w 0x15ee2be857b000d 0x152a2bec0ef0215 0x19c1ab4751859a 0x1d5616b854a8ea7))) (q (q (w 0x7523abc25904f5 0xe941ac475982f2 0x1cb40e2475b80ce 0x1d7627c826a8e5b) (w 0x7123afc75505ae 0x13f414545b18b62 0x1d8e27a84348ec3 0x7522eac5d506bd)) (q (w 0x1c123b2c2e105be 0x1c1624085190582 0x1ba3b3c4f70a95 0x7b413e4769805a) (w 0x7d603a81f483db 0x1dae03380630c11 0x1a3b6c4f90ab1 0xf622bac5770aea)))) (q (q (q (w 0x12043a345778176 0x1dbe1fd841c8e8f 0x38a3b8c0c101cd 0xa423b9c0bb014a) (w 0x934147477585c6 0x1de6300859c8eef 0x151a3bdc329088d 0xbfc2b7477d890a)) (q (w 0x1e0605480e88eff 0x23a3c1c1390335 0x13e42a5478580ea 0x1e26121808e8f0f) (w 0x1c523c5c0670f05 0xef438b4715815e 0x1e3617c856e8e2f 0x14823c7c74703aa))) (q (q (w 0x1522163c2c9058e 0x178a164c48d05b6 0x103c377c35f0dde 0x62417b856e8f23) (w 0x1e4e09581cd0a86 0xc523c6c5430f19 0x19c0ce4795845e 0xf5c27d84528f2f)) (q (w 0x1e6e1d483588f33 0x9643ab803507dd 0x1ec04843ef8a06 0x1e7625085548eaf) (w 0x16b23cfc4c103a9 0x1de60e281450ef2 0x9ea3d0c42508a9 0x7260e4825b02ba)))))) (q (q (q (q (q (w 0x16623d1c38b0991 0x115a3d2c4ab095a 0x10a423247a789f6 0x1eae25084548f53) (w 0x15223d6c49f08b1 0x117c15147af890a 0xea41ad47b187da 0x1ed603d821c8f67)) (q (w 0x10943dbc33308ad 0x1eee3d383d68f73 0xb2a3dec32d08ad 0xb413c47bf81de) (w 0x1e9c1e947c18056 0xccc1eb47a78666 0x1c4610687108f87 0xd623e2c04b08d1))) (q (q (w 0x128437a47c7865a 0x1f2e23684788f93 0x11922c2c585000d 0x14bc23447cd8a52) (w 0xd6a3e7c42908de 0xea426c47d180ca 0x1f560c382a28fa7 0x2423ebc07b021d)) (q (w 0xbf438c47d980ee 0x14940ac827e8e33 0xa9410982a28fb7 0x7b413f47dd84b2) (w 0x57c171829c83db 0x1f8625084d48fbf 0x115a3f1c49f0add 0x1f7439c47e5884a)))) (q (q (q (w 0x12402680888e73 0x1fa60f7808c8fcf 0x118a3f5c2110e8d 0x12f43a347ed8852) (w 0x15a23f7c56d0ad2 0x1fc63a381d505f2 0x15ae2b5850d0ad9 0x4a401881ef02b9)) (q (w 0x62e095818a8063 0x131a0f7c47d0995 0xc641a344c788fa 0xd2e18c834a868f) (w 0xd22215c31d0855 0xc5c19543498632 0x62609581888657 0x13220c6c12b0319))) (q (q (w 0x11ec24d44c988fa 0x127623d849c8937 0x56a0aec12902b9 0x4a4388415b8252) (w 0x15b623e87a28997 0x5ca0b7c12302dd 0x48c0b841738246 0x95e092825682e3)) (q (w 0x50a0a0c1210281 0x4840a241438242 0xa5e14b83ee828b 0x1c121f7c5230ef5) (w 0x7440e447058a0a 0x74620483788393 0x1a1bcc1210895 0x15e4003444b8b02))))) (q (q (q (q (w 0x1e2bf80068af3 0x7122bfc5ad0389 0x16cc0e245818b5e 0x16b62de8256838b) (w 0xd7a12bc5bf04ad 0x174c1af45af8ba2 0x16f62eb835e8b67 0xd7a2dfc5d906bd)) (q (w 0x17841dc435f8bb6 0x109e2f584268773 0x164a2a0c6050a81 0x18042fa45938c02) (w 0x15fe300857e8ba3 0x15e22d7c6010b5d 0x180c2c045798c06 0x16ce30185b28b03))) (q (q (w 0x167a2c5c5ff0b15 0x17fc2d3459f8bfe 0x17262ff85c88b4f 0x1a2d6c5ff0b59) (w 0x17ec0e240078bf6 0x16f62fd85bc838b 0x172a2c7c5e70b1d 0x179c2e745cb8bce)) (q (w 0x174e2f385de8b9f 0x112a2ebc5e70bc9 0x179c2df444b8bce 0x168e2e285a28b7f) (w 0x16422d5c5c50b55 0x1a4c00d45918b8a 0xd861b0801a8b8b 0x6a18dc31b0035)))) (q (q (q (w 0x18ac00d4317862e 0xc6618c801a8bb3 0x6a18ec31d0035 0x1a3c00d45db8ca6) (w 0x178634b801a8bbf 0x6a2f2c6990035 0x1a2c00d45e78d2a 0x17d633c801a8bd7)) (q (w 0x6a2fdc6910035 0x199c00d45ff8d1a 0x6e307801a8c03 0xd9200cc01906c9) (w 0x3c1b246038c5a 0x5600a8364801f 0x17121b2c6410c05 0x4bc21545c58c82))) (q (q (w 0x176608f85d88857 0x109a18ec12f0639 0x18842ed4427824e 0x177e31c85de8bb7) (w 0x17922f0c6490bc1 0x19142f345e58c9a 0x17ae31885ea8bcf 0x17ea2fac6290be9)) (q (w 0x18d42ff45fb8c7a 0x180631286008bff 0x112200dc6070035 0x146c301c54d0906) (w 0x9a2302c523078e 0x1cb2307c1390e1a 0x4dc315c251049e 0x572316c26f04d6))))))) (q (q (q (q (q (q (w 0xb613f81ed005a 0x5f4318c53108d1 0x194e126826a8c73 0x10e40ee836b0b31) (w 0xccc3374667886e 0xedc19a857a8cf3 0x19ba345c3d507b2 0xc4a346c6730942)) (q (w 0x53413f468f846a 0xa7c17b84ca8d23 0x11cc36f81bf037a 0x6fe0be852d096a) (w 0x12d417bc17d08c9 0x1a4e0f487ea8997 0xa8a34ac13904d1 0x1a5e29980d90fce))) (q (q (w 0x9ea34cc1190e89 0x72412d8711806a 0x10dc27a85468393 0x1e8e1d2835a8ef7) (w 0x152a3f3c3a10841 0x5a439647eb8eba 0x170416e47f382c6 0x72413e42dd8afe)) (q (w 0x2f42bd41c984b6 0x1fd603380e88b83 0xd7a38ec3ff0e39 0x14021cdc39b0742) (w 0x59c3d043a18aa2 0x1c2cb80ca8aa3 0x1fe612d87be8fef 0x1fee07382890339)))) (q (q (q (w 0xc523fec553083d 0x4840cc47ff8462 0x33c05148018246 0x3b412e83bf877e) (w 0x1c2cb4803815a 0x201612a828c8b2f 0x19c3fd4807817a 0x202e27f828c9013)) (q (w 0xa02406c4130add 0x67a407c0a50262 0x204e098881180ce 0x20560cf843309b1) (w 0x179240bc4f90515 0x2066365800f002a 0x206e03b80750111 0x48409384370c6d))) (q (q (w 0x170606085c0903b 0x39a40fc0ab01c9 0x3642f2482180ce 0x209624284349047) (w 0x177a413c5370f5d 0x43c03b807d001e 0x135a414c8030d6e 0x14e43c8482b874a)) (q (w 0x1402416c6ed0a96 0x14ec2a5482f84a6 0x20ce295856e9063 0x20d60fd81fd0aad) (w 0x9e414082590559 0x39c020819a906f 0x17b424b483980b6 0x20ee0ee83690b5e))))) (q (q (q (q (w 0x7ec0fc88171069 0x17762d785dc902f 0x10ec27e81910515 0x1624055483d886a) (w 0xbec3da483f8aea 0x39c0ca828e8f6b 0x210601380e8832b 0x1d4a421c325107d)) (q (w 0x32c41c80430866 0x77424b85ed0b26 0x19c07380e9012a 0x32c19285968b27) (w 0x3a404a88390876 0x16c22cbc06701ce 0x155a15cc2b90b5a 0x17dc173853f095e))) (q (q (w 0x16cc2cc819108ae 0x1d4c1ce85970862 0x14cc06b83f1065a 0x20ec1dd86470d0e) (w 0x3a2422c2270442 0x19c19285890156 0x201c41e83670b5e 0xffc41d884505d6)) (q (w 0x16261b883fb04ca 0x178241dc4fd08ad 0x140241ec0d901a2 0x20dc166830f0572) (w 0xfdc2cb81310862 0xcb43a9879107ea 0x29404a80bb07e2 0xe7407480e70b26)))) (q (q (q (w 0xdc40c7826500ce 0x14ac1dd85270c8e 0xfec36882270442 0xcb442187528573) (w 0x25405d80c107e2 0xae403380e901ce 0xeec2c486d10a56 0x108420e83fb0c8e)) (q (w 0xae634c82650232 0x10c60fd81f90521 0x1c8a2c4c13b0335 0x2aa2c9c123024a) (w 0x16622cbc0cb0002 0x155c24f84ef0c86 0x87c18282d10ae2 0x76c29b88350a9e))) (q (q (w 0x48c090819a860b 0x120c24883049087 0x14dc37683ff0a8e 0x10841b883950d32) (w 0x21160ed854c860b 0x19c42148478926 0x20c616888309087 0x32c3a985510679)) (q (w 0x2540558001064a 0x12c403380e901ce 0xd9c3b185468197 0x17f4065433d8922) (w 0xdf42c785830b9e 0x20c421083710b6a 0x99411088430197 0x4641828119108e)))))) (q (q (q (q (q (w 0x20da15cc2b90d32 0x46420e45518262 0x115a15cc2b90b07 0x7e43d045cf8086) (w 0x109421b484983fa 0xdd41bd84529097 0x213e033819a909b 0x173a420c05f1081)) (q (w 0xb8c14545cf8082 0x214e212843490a3 0x215629980d7054d 0x156242bc15f109d) (w 0x216e17388598a7e 0xd6242ec4250b9d 0xdcc2aa485f80ce 0xc3a430c405083e))) (q (q (w 0x1d8c2a4486385ce 0x21961cb83588ec7 0xc5a433c095107d 0xe9c1ad4869806e) (w 0x21b6052828090d7 0xc9a437c05b0ee1 0x19c1ce83571082 0x21c61dd83f1065a)) (q (w 0x1612439c0bb1041 0x210404a81451072 0xd5c2d180e701d2 0x21c419685cd00ce) (w 0x994299887307e2 0x66a41cc3bb0c6e 0x3a40b38841804a 0x112c297805f0d6a)))) (q (q (q (w 0x18dc05d80bd10e2 0x17c22546b590de 0x1ad40ca80e704aa 0x18dc1be85b50b9a) (w 0xb4435d419590de 0x19fc0ca82e5061e 0x89c11081191072 0x46420e842107f6)) (q (w 0x1ad61ce835e832b 0x211241cc4950a8d 0xae40ca484583ba 0x15bc25a8572832b) (w 0x17c0cf42b98ad2 0x10443348718276 0x20040ce80e701d2 0x21ce05c85e09003))) (q (q (w 0x21d6153815f0339 0x99443880671001 0x2942a84801832a 0x107a2a8c0e9033e) (w 0x4a44344877872e 0x21e61fd83e890d3 0x21e22a8c18f0aa1 0x14d42b74879865a)) (q (w 0x21f62fc84ae90f7 0x155a2acc4050ab1 0x7240ea487f8a7e 0x20020e4c243047a) (w 0x3dc04748018232 0x5420883ad0212 0x23a07bc0d500ee 0xe4a440c07d075a))))) (q (q (q (q (w 0x1f41d684b7067e 0x57c15348838822 0x67433f850b0176 0xb8c3fd855101ce) (w 0xb3429580670a17 0x65408c8313062a 0x77c3bc45519002 0xa9c02f815f0332)) (q (w 0x14cc12c80d70a16 0x1af417582ed0cfe 0xc4c17182b30aa2 0x99408c8315059a) (w 0x6564008637032a 0x142e2df85f10929 0x32a2a8c5fd095d 0x1de620e8221044e))) (q (q (w 0x2dc0ff8727106d 0xc4c16682d90196 0x218a065c779062a 0x89c2da472785a2) (w 0xbb42cc47798442 0xc4a3fdc31305b2 0xc143fd480185da 0x18bc3768831067a)) (q (w 0x10741ff842106e2 0x32a182c1950d3a 0x1074317818f04ca 0x1a7434c86a50a4e) (w 0x1a92065c54f032a 0x65406586a7060a 0x3c00a85ea8197 0x10540cac6a10032)))) (q (q (q (w 0x32e08c80ca860b 0xbca3fdc8310b31 0x1da404942f38b86 0x2dc41b80f70062) (w 0x72407bc11d0a4e 0x14542b741c98a4e 0x1da61dd83f08b87 0xd5a431c85b0b31)) (q (w 0x1c40474885864a 0x222619583c6910f 0x1072005c00b0162 0xc7c1ab488b86e2) (w 0x223e00a8868911b 0x22461e3800f0655 0xfc2449c3010fdd 0xffc2df47bd8f7a))) (q (q (w 0x6440c4895880a 0x35c37948198d96 0x226624284d8912f 0x108244dc38b0add) (w 0xe9c20f43a38746 0x227e28c827e913b 0x228605d832d07e1 0xc6140803101f5)) (q (w 0x151a451c0b10631 0xb6418a48a58a72 0xf9e20883e6914f 0x622373c2eb0dcd) (w 0x22a62348463042e 0x9f2215c47f0855 0x86426347118e22 0x8f403d808e9157)))))))) (q (q (q (q (q (q (q (w 0x2dc3b2827c811f 0x21ae031886a915b 0x22be1aa8375083d 0x22c632c82a90cfd) (w 0x152c38c84bd10f5 0x21ee16682e10eca 0x79c02a879303a9 0xfc415384e1047a)) (q (w 0x20dc06b82ff01ee 0x96429580b710f6 0xeec1fd865d0c42 0x10741ca83a70c12) (w 0x79e06582a90842 0x96c13881f503a9 0x15743b2842b0a42 0x7d627684bd096a))) (q (q (w 0xd7c19285a30281 0x13d429c81df086a 0x9c62a3877b0a9a 0x10e4074851f101d) (w 0x1d941a6835103ea 0x12d4340842508a6 0x120c276849f097a 0xe74306824504e2)) (q (w 0x10841ca83a7072e 0x79c32886290d06 0x15c4295857304ca 0x22ba0f3c0cb1162) (w 0x197407b4793872e 0x3de06583a70c12 0x3da407c05d01cd 0x1974310852b10f6)))) (q (q (q (w 0x32c20e842107f6 0xfd43fd40f78552 0xc4c2a288490a02 0x14642b782e3061e) (w 0x124c1fd84250496 0xa0429a87508ff7 0xeec05b87fb0a42 0x10741cb839d04e2)) (q (w 0x189c29582650842 0x11cc0d6842b0d02 0x139c26f80f70ca2 0x15cc2b881e709ca) (w 0xc4a07bc0cb1162 0x1c42fd41e78862 0x200c048809300ee 0x1fee30b84df823a))) (q (q (w 0x21ee0918125051d 0x92c457c0b70501 0xfd44168501059a 0xdc42a787910a72) (w 0x1fec212841d0842 0x10841d38421067a 0x22ce1a880e69163 0xc4a458c8b10ae1)) (q (w 0x124421a48b59092 0x167c0a048b78642 0x6b445848b9804a 0x139427381b508e6) (w 0x3dc14282ad0ae6 0x1864303878e89cb 0x13b412082450476 0x7d4401831a8c0f))))) (q (q (q (q (w 0x18f430b806900d6 0x138425a847d0ff6 0xe5420e83fb0c0e 0x22ca0fac52b0842) (w 0x10942808453050e 0x181c24f81f50f42 0x1e44241853907ea 0x153c065826504e2)) (q (w 0xfec19e83950a56 0x10841d3841d06e2 0xa1415685710ae6 0x21b20fac4e501ee) (w 0x92c17c80e90dfe 0x1704145882900c2 0xc4c21881f90176 0x4742bf81f705d2))) (q (q (w 0xb3424a85ed0bde 0x14e42a3854b03ca 0xe5c1fd87910c2a 0x108420e839d074e) (w 0x13340fa86371062 0xab42b8854f0ae6 0x213207bc0f7050a 0x213420f41f5884a)) (q (w 0x10c62e585f0850f 0xa2a270c88b0841 0xa3a272c2e902d6 0x16c422585c102da) (w 0xdbc229478f8b6a 0xa1e14387fb86e6 0x72207bc11901ed 0xe9c304882d059a)))) (q (q (q (w 0x108420e8395073a 0x3dc32e862109c2 0x9c20e4c0cb0ae6 0xe541d386070906) (w 0xfec23984b5067a 0x137c03485fa84e3 0x181e30b82451006 0x4c421c835301d1)) (q (w 0x92c13e827b014a 0x1b5430384250a02 0x20b429c83f5059a 0xe9c19e83950f22) (w 0x12c2303c41d0842 0x9c430348298bee 0x1084295854f04ca 0x9c606584e1083a))) (q (q (w 0x1b542ef80690fb1 0x91408e854b059a 0x1e4440186150a72 0x10741ca839d074e) (w 0x153c13884e10842 0x11cc25a84ec84e3 0x8ae115831489c3 0x15cc07b82710391)) (q (w 0x132a07bc1190ae2 0x127c22a41c988e6 0x132e16b854884e3 0x14c1c483e50691) (w 0x181e08b889c87cb 0x135236ac2eb061d 0xfec1e947d9890a 0x1f5629887d4905b)))))) (q (q (q (q (q (w 0x107a3e2c0490f89 0xcc4229486d874a 0x1d4049488b8946 0x12640aa8442913b) (w 0x22ce21484429163 0x22ee06680d30bb5 0x1ee21f6c3bb07d9 0x161245ec29f02be)) (q (w 0xd7c34580bf0186 0x7441bf48bf8baa 0xdfe199835883a3 0x1f6a3cdc0630f35) (w 0x3641f648c18166 0x230e1fe841c87db 0x211616c88450629 0x231609181250515))) (q (q (w 0x38a463c0c507ad 0x86c08748c98232 0xadc41748cb8ad6 0x233620a8568905f) (w 0x10d2467c5370e01 0x9140dd48d18a8a 0x3541f848d380b2 0x235e03180e691ab)) (q (w 0x22ae2b288ab0ad1 0xa4246cc403119d 0xd041f848db82be 0x237e25086fc91bb) (w 0x1d32470c2eb0619 0xea426b474d85b2 0x7cc24d48e3846a 0x239611884d68937)))) (q (q (q (w 0x11da473c2d704d1 0x62423248e9831e 0x21d6171887491d7 0x15ba476c17d0379) (w 0xbfc1534205840a 0x23c6171830c91df 0x12c2479c533054d 0x14b43bf48f58406)) (q (w 0x23e60be82a291ef 0x23ee12c852504fd 0x23ba47ec5a702e5 0xaa413e48ef8a5a) (w 0xaa40a788fa91ff 0x1cbe39788ee9203 0x115c229815f093e 0x241616b830e9207))) (q (q (w 0x1fe2483c6e9051d 0x1d1c3b287f985f2 0x2426121823d03aa 0x1c0e1a280770e05) (w 0xa3c17280950e59 0xa7a396c28b09ca 0x14a4231490b8a62 0x119c2978348921b)) (q (w 0x14c439d490f88ca 0x12d4294846a8e77 0xbbc17885989223 0x115c101816e9227) (w 0x10a431c491588a6 0xef40588586922f 0x314374828c9233 0x18ae315826a8dd3))))) (q (q (q (q (w 0x6ea48dc2db0a95 0x24760358149047e 0x153248bc471122d 0xe44263491f83c2) (w 0x247c134421b8436 0x494473439185b6 0x1762090c6230242 0x48c3db46238166)) (q (w 0x1eac31d47b7824e 0x187c23884750c86 0x1eae09381231086 0x247e29380b90d21) (w 0x2c43ee870504f9 0xaa4293825901a2 0x36438547058a66 0x247c38285d90e17))) (q (q (w 0x1edc31785330a42 0xaa4239863b0856 0xecc242861f0c86 0x140431b8843103a) (w 0x49429b85270f56 0x10ae12c8127023e 0x7b40d18719053d 0x96431f811f04fe)) (q (w 0xa8a0d1c2a90a5a 0x2c42ec817b01a6 0x14b412c82a90346 0x18de293842b0c96) (w 0x187a2e8c5d10961 0x18de31b861f9086 0x18dc05c81a30c3d 0x68e215864b0a4e)))) (q (q (q (w 0x191a215c0d70545 0x2b431141a38346 0xaa412c82a302f6 0x53401581bc8c6f) (w 0x1c1606985d88057 0x68c14c802b8056 0x188a3d5c09d0552 0x2743d5829f00a2)) (q (w 0x188e15482590c6e 0x68c04e829b0055 0x1d92015c6230552 0x9ec14dc63f023e) (w 0xaa412c86230a06 0xa7410681b88c6f 0xaa40d1863702ea 0xbec14e41a38056))) (q (q (w 0x17623d5c1750c6f 0xa74165817b013e 0x51c3d581d505ea 0xac0d1803504ee) (w 0x18fc08f86230a1a 0x1c12015c2a904b2 0x5d417d829d019a 0x9f413f814d0536)) (q (w 0xac15482590a4e 0x27e0c187a88057 0x187a0d1c6f907a9 0x31443d402b8056) (w 0xa6e034870284ef 0xee2165c36b06a9 0xfec2b545d98b7a 0x9dc3134623893e))))))) (q (q (q (q (q (q (w 0x12643a342778056 0x14140a781790886 0x119430f846f0a2a 0x141428a80f708de) (w 0x47c25a856f0ad6 0x18bc209852b0c8e 0x2314171863304ee 0xac31385930c96)) (q (w 0x47c34c8642823f 0x48c138411f8c66 0x145c3de4271824e 0x14ac09382710ade) (w 0xb8c13b862f0826 0x48c14780bb118a 0x189c2c9864b024a 0x47c31d402b8056))) (q (q (w 0xe2c1a4402b8056 0xac090411f88ca 0x48624f84d28057 0x1072091c11f0c71) (w 0x100c2c141258806 0x27e298809e824f 0x9c61fd8395083d 0xc52015c02b0c8d)) (q (w 0x14a40e442778232 0xfb629983ec8393 0xa6a2c9c5330e15 0x149c005429b81aa) (w 0x187e29388ac8017 0xae2313c5310f61 0x143c23542b98a52 0xef4005446788ce)))) (q (q (q (w 0x11ae21287408017 0x9b2317c019111d 0x16c0cd4633827e 0x59c147463b82d2) (w 0xedc05f83d68c7f 0xa2a323c3330c87 0x1152325c2b3056a 0x1be60fe81fb0ec2)) (q (w 0x10f601b843d0655 0x1094381c33308a5 0x1c2e06280e48e0b 0x10323a0c0bf07a9) (w 0x10d23b0c5b30bc6 0x10d627d8321090e 0xa3a243c0b91145 0x5123d4c0c704aa))) (q (q (w 0x31448347b183b2 0x157c2ae85208f6f 0x157e260856e8abb 0x1cce24287330f5d) (w 0x14a4236847d0f3d 0x1ef6013835a8f3f 0x5400780190035 0xfd41dc481d8c32)) (q (w 0x210e12c88fe8773 0x8aa43dc2d90a95 0x12242cc422b822a 0xac21c843706d6) (w 0x14f420385548913 0x228e3728556911f 0xac20384090b31 0x1e9601587a4915b))))) (q (q (q (q (w 0x1fca316c02b0c59 0xac33347f38056 0x15d601585748ccf 0x15e2003c02b000d) (w 0xac2c245798056 0x15ee015857a8b0b 0x16d2225c02b0895 0xac1be45b58056)) (q (w 0x16c601585b086fb 0x16022bfc02b0afd 0xac0e245818056 0x1a2e015868a838b) (w 0x218a3fbc02b0fed 0xac2cc48638056 0x1de601587788b33 0x20fa16ec02b05b9))) (q (q (w 0xac433483f8056 0x170601585c090cf 0x22fa3c7c02b0f1d 0xac39648bf8056) (w 0x231601589128e5b 0x176a015c02b0c55 0x16a40b8462b815e 0x112c2da48ff8896)) (q (w 0x5f423884649227 0xe9c30d49218852 0x50c22585a09247 0x16c42d3816e924b) (w 0x24a6201855a924f 0x6400780150bfd 0x16141af492b8d5a 0x24be09c826c925b)))) (q (q (q (w 0x14ec29c84910b31 0x1d62498c54b0a9a 0x9449247598256 0x1112492c26904d6) (w 0xdc4269493382ae 0xf4a49ac4a70aaa 0x7141794937865e 0x5fc1a2846885e7)) (q (w 0xff42ea417f8a5e 0x7f425749398802 0x24ee38c856e895f 0x247a47cc53111f1) (w 0x314146491f8552 0x11b249fc24d127b 0x57c236494182fa 0x248629889209287))) (q (q (w 0x119217bc53105ed 0x4e40cf494588de 0x119402a8462928f 0x1c2a4a4c47f08fa) (w 0xd1446a494b80ce 0x140c289871091ab 0x25360b3828a8e23 0x25324a7c1670339)) (q (w 0x14ac2b2494d849a 0x128420d86cb07f6 0x254623e84811056 0x1eda4a9c48d0b31) (w 0x14ac406495582ce 0x159a4abc47d0902 0xcb423349598a52 0x25763cb865c92b7)))))) (q (q (q (q (q (w 0x14c4232815f02fa 0x15da4afc47f08fa 0x11b42bbc2a7065a 0x13fc46349618a62) (w 0x25960628963851e 0x14824b3c0c707a9 0x11fc24083b30a4e 0x62410f895e92d3)) (q (w 0x252623281cf1292 0xb0e029804f0585 0x11f424083fb0efd 0x13408e810e8eff) (w 0xc0c0c4841700a2 0x119c48685310a5e 0xd8c0e9847d08c6 0x73c0e5824708fe))) (q (q (w 0x73c08e82c2809b 0x100c06286e68587 0x243e161890e92bf 0xf24395841702be) (w 0x1ab423f836308fa 0x1b2c02681cb048e 0x23aa395c1cf0d06 0x1cac350852f068a)) (q (w 0x13423f81cf08fa 0x1342988948809b 0x1e5a026c47d08fe 0x134294846502be) (w 0x197410f847f08fa 0x32c4a38670809b 0x19c35686b7043e 0x924026846f0cba)))) (q (q (q (w 0x1cae1e481cf0396 0x1b2c20380bf1259 0xf4c1eb83710642 0x1d4c01d805311de) (w 0xd2412c896910be 0x4e42368671065a 0x21c40ce819f02be 0x11fc1b1847d00ce)) (q (w 0x1a84298865d043e 0x13423786b70e56 0x1cae0e781cb0492 0x9a4475c2d70d91) (w 0x25ae12681391293 0xf4c1fd85650585 0x1204196845d0692 0xb0e350836308fa))) (q (q (w 0x238436588f112b1 0x139c10f847d0902 0x924026872b0d06 0xb0a22ec1cf0396) (w 0x58402b8599076a 0x171419e839702be 0x21c038841b0516 0x3ec35086ad0496)) (q (w 0x41c20980311232 0x4141fd80ff0202 0x14a44ac856505c6 0x149c123847d0902) (w 0x1b2405b82d105b2 0x25ac338845d059a 0x11bc35b872b0d06 0x72c124804d09ce))))) (q (q (q (q (w 0x1ab2018c65d039e 0x21e189804d8232 0x1a0c01886cb05d6 0x812018c21f0e56) (w 0x87c23e84810a52 0x1b2207fc6ad0232 0x1b1c1d284d9090a 0x87c23884730d6e)) (q (w 0x1a0a080c6ad0062 0x404232817d0e26 0x1b2c20186a10a5e 0x11fc23e811901fe) (w 0x3fe3568031043e 0x11cc36383a50835 0x40607f86ad0062 0x73c35b86ff0885))) (q (q (w 0x41623f847b03a6 0x41e23f847d05ed 0x18641b1890f08cd 0x1a0c17583130236) (w 0x11f408086cb020e 0xc4356821f08fe 0x91e3b6828a840b 0x1b2c175820502be)) (q (w 0xc4083868301fe 0x46418940ff8202 0x15bc102c2e30203 0x120435680ff0a52) (w 0x231a07fc21f08fa 0xb0e06282499016 0xb8c33888eb0619 0x23e417bc29d04b2)))) (q (q (q (w 0x1a0a22ec031043e 0x6cc1ec845d018a 0xf9419683fb0062 0xd14350805501fe) (w 0x1b2c17586fa88bb 0x41c23286830a52 0x1541a286a108ba 0xfec018847f08fa)) (q (w 0x160222ec32d01fe 0x5c424485a503be 0x129c25484f50a7a 0x216c2ad87010082) (w 0xbac12386e711c2 0xfec0c7844d043e 0x1b1c23886b701fe 0x1b2a244c03108e6))) (q (q (w 0x1b9e07f84890826 0x1b2a37dc41301fd 0xfec37d86ff8e52 0x11fc232815f01fe) (w 0x1b9e373852f08fa 0x41c0d982f70c4d 0xf8c373868302fa 0xf9422e834907b6)) (q (w 0x3fc018821f06c6 0x11f42988940820f 0x122436542f788fe 0x11f40e584670f3e) (w 0x1a0c23f81d30c82 0x1bfa0e5c03105ee 0x72c0af81a5121a 0x11fc23e82f70d06))))))))) (q (q (q (q (q (q (q (q (w 0x41c07f83fb0062 0x153c1b184168063 0x1b1c122861881ff 0x156c35684a10236) (w 0x14cc34182eb0626 0x1afc10f83fb01fe 0x237c36440ff8062 0x46c30c82450d8e)) (q (w 0x41e01886bf0d5a 0x7943fd84e50b31 0x13e427a853d06d2 0x1b8c3f084d710fe) (w 0xc435f821f0942 0x45430c41cb85d6 0x72c363824503a7 0xbac0e5c8e10626))) (q (q (w 0x13d438142f7843e 0x91436384a10dc6 0xd8e01886bf0c32 0xd8c10f81150625) (w 0xbdc34185330d42 0x1284199879886c7 0xaa1f1c0310d7e 0x1714137801d03c2)) (q (w 0xaa403b80ed0ce2 0x37414e810f0216 0x1f841f180bb0186 0x45430c82450d8e) (w 0xc435f821f0226 0x87c18a82e305da 0x9f43b9829c8217 0xc1c47586710552)))) (q (q (q (w 0xd8c171810b059a 0xbdc34185330d42 0x3fe07f85130a06 0x29413e81a90501) (w 0xb3418380c501c6 0x6a602683148217 0x14b4341821f0216 0x1b2c29586a10a26)) (q (w 0x87c043850301fe 0xfdc498854086c7 0xf5c1ea85010672 0xa3c0b6857b076e) (w 0x7160e285b1084a 0x71406482890e59 0x9ac172813d027e 0x139410f830d04d2))) (q (q (w 0x23ac01886bf049a 0x110c0988948838b 0x19c412681c50d6e 0x14b4350868306c6) (w 0x140c07f86cb0a56 0x110a07fc47f08f6 0x1fec1aa41c58a46 0xba42cc43638662)) (q (w 0xbac40686ca87c7 0x87c47581a888bb 0x15060a685c48913 0xa7a0d4c21f0351) (w 0x1494082462784b2 0x149c33841058d6e 0x25a405d87c28c83 0x1afc15482590546))))) (q (q (q (q (w 0xb0a373c6a10062 0xc435f810b0666 0x16c445c80e28217 0x31414682e5060e) (w 0x1ab237dc18f03be 0x1b2c2b783fb083e 0x120417182eb060e 0x92c49e441f88fa)) (q (w 0x190437386830216 0x122433886a10352 0x1fec41446ff81fe 0x107c0f284cf0b02) (w 0x1bfc21b82e505d6 0x92c27287030df6 0x190437386830216 0x109407f86a10352))) (q (q (w 0x1afc2448671020a 0xb8c22e41058062 0x10da085c47d0902 0x21a0d4c1df03ca) (w 0x6f2043c21f0216 0xaa412c85930a82 0xaa412c82a301a2 0x19c407f80870d06)) (q (w 0x10aa043c1050912 0x1a40e941bd84b2 0x1f0413c80ad0b8a 0x42c1868313059a) (w 0x6c40d581bd0d06 0x12243388105010e 0x1b2a043c21f01fe 0x3fe08582eb0a56)))) (q (q (q (w 0x1fca082c0d70539 0x1c8a085c24f04a2 0x1fda0d5c1671076 0x3a40b48095004a) (w 0x253c0ce819f01ce 0x19c20d8c11900ce 0x6c20dec25911d6 0x1974356821f0792)) (q (w 0x6c601886bf010e 0x1ab40d881270d41 0xb8c05d82a68363 0xc5418980e7037a) (w 0x14b410f811900ce 0x21c32e81b10d96 0x1a0c0b387968363 0x1afc32e821f0362))) (q (q (w 0x21e04386ad0062 0x6c619d80c90f75 0xfec35089550d05 0x159c2b5852b0a5a) (w 0x87c102847d0902 0x1d2a0dec0310d7e 0xfec35086830666 0x159c2b5852b0a5a)) (q (w 0xc435f847d0902 0x25441fe86a083a7 0x122c16885990836 0x136425286c903ca) (w 0x1b1c1d2882b0946 0xc4c08d8619048a 0x87c0e982e3061a 0x6f432e80310d7e)))))) (q (q (q (q (q (w 0x6f42738572837b 0x167c2d841bd810e 0xca422441d38282 0x6f60de86ac840b) (w 0xb8c17581050d05 0x6f417b86ca820b 0x1afc19681aa85ef 0x19740de86cb0062)) (q (w 0x140c289827a8357 0x92c284827a883f 0x19c4098841f07e2 0x1c8c4a68199059a) (w 0xbac10f81ab11c2 0x19740b381bd0d96 0x6ae01886bf05ee 0x59c0d583fb048d))) (q (q (w 0xc435f82f70cba 0x6ae0de86cb05d6 0x1972123c1670521 0x6ac05d82470396) (w 0xbac01886bf043e 0xab20d5c1bd0d96 0x21c14281ab0366 0x14941dd85208357)) (q (w 0x1b2416b867104b2 0xc423f848108ee 0x21c0d586830a66 0xaba0e5c21f061a) (w 0x35c153824784b2 0x1b2c0e582e3020a 0x6ac3418533037a 0x6f408386ca8357)))) (q (q (q (w 0x6ac0d981050626 0x6f43658087043e 0x1b2c09386ac810f 0x21e04386a1037a) (w 0x3fc29082590d05 0x23ac33883130a4e 0xeec3568119062a 0x87c23f84810a56)) (q (w 0x15bc428868281ff 0x57c23e84810efe 0x110a082c3fb010e 0x62c083c1a50342) (w 0x13f429181050a5a 0x1e9c3dc84570d6e 0x57c23f847b039e 0xc435f8333010e))) (q (q (w 0x11fc23d8106820b 0x4143504107810e 0x148c08340ff81fe 0xe9c08d8420820b) (w 0x1b1c1228619020f 0x41435b87a10942 0x1afc356808702be 0x257407f86cb0062)) (q (w 0xc6043815f043e 0x12c4043c37d0bf9 0x416133831481ff 0x237a0c5c5370a91) (w 0x112c2d441a185d6 0xacc2cc41a5922a 0x6f6027834a8357 0x1f1a0e5c4030e95))))) (q (q (q (q (w 0x93c13441cf80ce 0x1014255855485ef 0x3de07b86a0883f 0xcdc215c02710cd) (w 0xe54210445d86b6 0x11ec23e84ed0913 0x128e08c86c70062 0x109442382871261)) (q (w 0x7ec36384750d6e 0x46416b8315061e 0x133e08c8420894b 0xc9a284c2e312ad) (w 0xd5c2a0c5850b9a 0x142435083330186 0x3a404a84cf073a 0x19c216878101ce))) (q (q (w 0xc3c252865d08ee 0x1296226811905ae 0x12c42fb88c30b65 0x3dc3dc87050406) (w 0x109445b82870a4e 0x46436384750d6e 0x3de33885710a9e 0x1176033845d10bd)) (q (w 0xdf429c85f31071 0xb8c18982210b32 0x211441883fb0ade 0x11f4240852b083a) (w 0x1dfc4b486d28903 0x314341852d04b2 0xe741cb84810d42 0x10b407380e908ba)))) (q (q (q (w 0x3dc32e847700ce 0x113425184a50ce2 0x138207bc5710232 0x464018847b0912) (w 0x24341ca81ce88bb 0x11fc23d847d09da 0x93c17941cf8062 0x7e41448269044e)) (q (w 0x1e0c09c8315061e 0x120603380e705ae 0x25840af8589107d 0x1a0c12c82ff0efe) (w 0x19c406580c50186 0x73c23786b70902 0x19c07380e9012a 0x1afc294845d0cba))) (q (q (w 0x4642b8854f01ee 0x3de363847f08fa 0x244a0e7c85d0895 0x101c1e9445d908e) (w 0xeaa23fc333076a 0x3dc35644818bba 0x1fcc3bc819c81ef 0x98406687148913)) (q (w 0xcec3f244a3877a 0x108435644a582d2 0x3dc277804d072a 0x1b1c018847b08fa) (w 0x1361ce84208063 0x18402e85790b75 0xc436440f7846e 0x11ee173887e8063))))))) (q (q (q (q (q (q (w 0x213a23ec09701c5 0x19c1ad44e182ce 0x16c40b2857a8a13 0x159e11884d882cb) (w 0x162605f80c30b09 0x134a2c9c4a90b61 0x24122e2c4d703ba 0x30c40745dd8232)) (q (w 0xfc01e89628c33 0x16042d24641818a 0x19c624585468cbb 0x1662341c65d02e1) (w 0x1a6401846a18ce2 0x15cc2b540318d5a 0x1a863a686a08d5b 0x1ade17682e70b69))) (q (q (w 0x116235fc53f0dc5 0x13d422a46c782be 0x1b2e250879d0d93 0x6c2371c0c90af5) (w 0x81c22a41b182da 0x64413446e783fe 0x646126830d0e6e 0x1bee0af8131036d)) (q (w 0x4d62df81350b69 0x1bfe02d80c301c9 0x1c061bd837109ad 0xf5a38ac029033d) (w 0x1ca62c485850676 0x1522395c3770de9 0x14c4362472d8926 0x67c0fc81728e97)))) (q (q (q (w 0x1140cd47738336 0x1dfe061805b07ae 0x155a3d3c53b0a91 0x46441047bb85d6) (w 0x66c3d8819c8f83 0x1f1e22882908f63 0xa8c298852d0d89 0x95e22582569017)) (q (w 0x4f616a813d04dd 0x662396c2d90e59 0xb443d34145828a 0x203e47e85b0901b) (w 0x1c7a38ac0230e29 0x11a2365c6cb0fbe 0x7c420471f830e 0x7c012819e8fbf))) (q (q (w 0x21062d287729077 0x211e09982d504dd 0xde2428c2ef10b1 0xde609c824d0266) (w 0x243202bc07700ad 0x216623784b50852 0xa9a213c5bf084d 0x88c2d848b98a5a)) (q (w 0xb4c17b42238452 0x10a425a89448453 0x11bc22042f78a52 0x2016063880491d7) (w 0x19dc33782f70ce5 0x10a447548f18cda 0x75601881d491d7 0x1d9239cc0310e71))))) (q (q (q (q (w 0xc438c47658062 0x1fc601887f08e33 0x3a0dfc031037d 0xc400a400f8062) (w 0x660188018802b 0x187a448c0311121 0xc4484461f8062 0x18be018862e91fb)) (q (w 0x1d62484c0311275 0xcd41eb40318062 0x3c30040c98192 0x243e069829c8eb3) (w 0x1402498c2e90b69 0x23143b0493b812e 0x25062398910927b 0x1d624a2c32d07ad))) (q (q (w 0x110a3acc019002a 0x252623a814b0932 0x253600780190bb5 0x1c1a4a8c30103a9) (w 0x1c242b747078a06 0xe24aac51904b6 0xb5c2a6495780e2 0x258627c826892bb)) (q (w 0x25a616782d50b69 0x9fa4b5c9610a95 0x43a4b6c12d0252 0x14a417c856b0436) (w 0x232a4b7c7f103aa 0xc042af48cb8602 0x232c4b7455f8a52 0x25be168830e9197)))) (q (q (q (w 0x50a4b8c0ef03a9 0xbd40ea49738b3a 0x109448a42f585f6 0x25de48b86c492eb) (w 0xc424bcc5a512e9 0x98430043119092 0x25f620a892a92f7 0x23e24a6c0151299)) (q (w 0x89418948f984b2 0x7fc0b8497f85d2 0x26063d4880502e3 0x243a4c1c17d1215) (w 0x34c2ff498582f6 0x76418a4987819a 0x262e35b86fc9313 0x15f617a857d03a9))) (q (q (w 0x50a4c6c4a909a9 0x263e136826b03be 0x11a24c8c0bb11dd 0x12e4232411f823e) (w 0x7543a387f88973 0x206e034881a8ff3 0x26324c9c57b1271 0x8fc40d498d906a)) (q (w 0x254e24589529037 0x265626c837309a9 0x15ba4cbc2e10501 0x45446b4999898a) (w 0x1fc644987f09337 0x224e281850f088d 0xa3a1f1c2e507c5 0x34c2f0499d82be)))))) (q (q (q (q (q (w 0x11c4476499f819a 0x1c9608a872491db 0x244a4d0c2fb054d 0xb94498416d82da) (w 0x97c25c81d49263 0x14c417a82a70a3a 0x26961d383589347 0x1e624d3c30b09b1)) (q (w 0xde219dc0c30676 0x2ec3654379826e 0x85c14e46cb87aa 0x1efe3df81d49353) (w 0x1192028c05108d1 0x60c3df49ab8982 0x26aa3dfc531054e 0xc629481d50062))) (q (q (w 0x1d5a3dfc2f50f7d 0xbe44a84757847a 0x254617a810e85f3 0x25a2459c46f1165) (w 0x16c07349ab8896 0x26860c189a080b7 0x27a4d6c55309ad 0x4cc13449af8982)) (q (w 0x268629889a09363 0x23e248fc259123d 0x14b448448f98552 0x1fe63b287f89213) (w 0x255239cc96d0e71 0x5ac37c49558a26 0x25b600289808df3 0x255240dc11d1035)))) (q (q (q (w 0x18c0744955825a 0xa9a4d9c1151303 0x15f24dac50d0a32 0x12ca2bec2f50fae) (w 0x4dc13647d7810e 0x10541808998936f 0x8b4112837c9333 0x1d76183875c9373)) (q (w 0x26ee287851d0541 0x127c15382e30ab5 0x2ec23484670a3a 0x14c439a83d5065a) (w 0x34c2f247358806 0x193425a87cc937b 0xc23e6c12b025e 0x242c4dfc51d04be))) (q (q (w 0x9b24e0c17d0e32 0x4fc01549c384a2 0x180209ec13d04de 0xb3c3bc49c5819a) (w 0x4b409582a2938f 0x272e0c181d49393 0x43a4e6c2211001 0xe0c04849cf80fa)) (q (w 0x7521c1c07d021e 0x14c4091420d841a 0x5441f7412382fa 0x1b7c2bb49d18852) (w 0x1554171849f08ce 0x100c39a84f70db2 0xc9438645778a62 0x9aa09fc13f0c66))))) (q (q (q (q (w 0x256c1614633849e 0x236c06288a3093e 0xc1c329470d818a 0x314126828d01c6) (w 0x236e1db88fe8e6b 0x236a4adc0af0c01 0x1ba448383d505e2 0x262413746e9818a)) (q (w 0x1141ec48db85aa 0x25164a286389313 0xd9400a8019062d 0x46418743658652) (w 0x1a2c1bb887c93a7 0x21021bbc3d90346 0x171c19348418af2 0x27561b3835690fb))) (q (q (w 0x1b6202dc0c300b5 0xddc0d183d5040e 0x241c4c486e886ef 0x4140cf46d9818a) (w 0x10d419785d4820b 0xf541ec868b076a 0x1a2e126899c886b 0xcac019802f0115)) (q (w 0x11b40d384628dd3 0xf52286c50d0a2a 0x26262038907876a 0x136426b848f0b25) (w 0x88e2ea8223073e 0x1542247c3b712cd 0x93431f455186fa 0x11b41c483488b27)))) (q (q (q (w 0x18fe009812b025e 0x43a4b3c4fb07a5 0xe0e03d8383082e 0x1d4a20bc0631349) (w 0xc9421c49d7863e 0x190422549d98276 0x188e311879893b7 0x25960b3833312c9)) (q (w 0x130c0c2834308d9 0x1de43bf844a830b 0x13fc1278251004e 0x4e434a860f04de) (w 0x130e10185988687 0x7524eec3330ea5 0x13dc36549df847a 0x81c17946cb8f3a))) (q (q (w 0xc3c11689308f3b 0x17c2c449e1862a 0x279602f878093c7 0x11e226ac7e309a9) (w 0x4c422484450852 0x13640cf831f0906 0x136611980650fa2 0x1a223bac15f0ee9)) (q (w 0x31c37147d192ee 0x16cc1018828818f 0x11b2371c7050f72 0x29c2c247b98a2a) (w 0xf2c22947e38152 0x23d422b43cb89f6 0x3344de43cb8796 0x25de17a89849053)))))))) (q (q (q (q (q (q (q (w 0x261619982eb0585 0xa9a4dec5890b99 0x18444249e781a6 0x27a60138356910b) (w 0x6923a0c3b70e81 0x17920d2c3330c8e 0xa2422c497792ee 0x1841ab49eb8f32)) (q (w 0x1d842f185790646 0xf641da837b081a 0x3140d888c70f32 0x1c32191c6470666) (w 0x61c4f345e385d6 0xaa429886268e1b 0x564102462782fa 0x8dc2bf85b8840b))) (q (q (w 0x27b6219819e93cf 0xe9411888150f45 0x11841c584c6902b 0x145c4da83f1042e) (w 0x131e29685690ad6 0x1fd24f7c2a90371 0x12dc3f649f18232 0x27ce054857a8fdb)) (q (w 0x132a0b2c16102c9 0xdac24a49f58906 0x1fec1b8896693ef 0x27e612181d492cf) (w 0x2a40b285c1051d 0xd624fdc24d014e 0xc0a450c0e71142 0x4bc29043038432)))) (q (q (q (w 0x15415349fd825a 0x1e0c0fc819e93ff 0x155a3c1c13900ce 0x127c3e54a018d92) (w 0x4ac4e547cb865a 0x11b24e5c42908da 0xcfc4864a038a36 0x34418b490d897e)) (q (w 0x12144924a0581b2 0x7c0714a07891a 0x20c42d8401f81ce 0x15417b4a09908a) (w 0xb6c4d84a0b90b2 0xf401f84569363 0x244a01fc85d01ce 0x7c0738253007a))) (q (q (w 0x201c0f3828d0522 0x39c43380e8807b 0xfc21c832506a6 0x15c42794a0d884a) (w 0x13661d484d8941f 0x284629d853912a5 0x11123cac1150f29 0x9ac09884f913ea)) (q (w 0x11a24fac2d704de 0xc32509c12b025e 0x4c08f4a1585ae 0x102a08fc12f0256) (w 0xbac45146ef8dde 0x285e11887d89147 0x4be09781290389 0x71629a852b13f9))))) (q (q (q (q (w 0x4a409680b704fd 0x286619783d893fb 0x21fa50dc8af0c49 0x27f4312487f85de) (w 0xb3416b8a1a943b 0x23ba50dc129025a 0x14c431e4a1f81ae 0x342ed82ad13ba)) (q (w 0x18d231ec013002e 0x35c2be4a218d32 0xd8434c892a9447 0x14d42a54a259442) (w 0x28a61fd86f4944f 0x3ea515c5370ef9 0xff420d40fb80ea 0x13dc1eb4a2d874a))) (q (q (w 0x39c21580e8945f 0x111c237849a9463 0xca40ac8205106e 0xb1a480c4291202) (w 0x1bd248cc919077a 0x15e2519c701094e 0x1b9c1884579814e 0x24fc41f4311884a)) (q (w 0x7640e94a35900a 0xc3c15d8667032e 0x10940018311062a 0x159c25887a0832f) (w 0x167419e81410326 0x16642a285370bfa 0xc16e837d0afe 0x1b9c45a4003856e)))) (q (q (q (w 0x151421b4141884a 0x6a40a082dd0006 0x14041fb8197056e 0x39c07180a7012e) (w 0x1e1c34a4003884a 0x18402e81a4812f 0x65e19f87ec8327 0x25aa0d2c43d078d)) (q (w 0x74e36881a985ae 0xaee04983870111 0xf62188c2311429 0x3542f243878802) (w 0x93447343f7819e 0x20641a083ec887b 0x1a241e280af0bca 0x29433b80350dee))) (q (q (w 0x1b3a01ac0b70262 0xdc1fb43c590da 0x148c01a83bb078e 0xfb62b884e8806f) (w 0x13a61c5838f07d1 0x15161aa88790835 0x1b3c1f684e90c5d 0xc7c2a28395074a)) (q (w 0xf1c01b81a5087e 0x1acc29180350776 0x198a01bc3c3006b 0x103c20d41a59022) (w 0xdf42cc85e9073a 0x66c40881f903b6 0x257433b43ed80ce 0xdb41f68663029e)))))) (q (q (q (q (q (w 0x153429c853b1032 0x4c424186d10a8e 0x39a1f6c6b30792 0x27ca207c05d0082) (w 0x103c48a86f7014e 0x12c42fe85f90b56 0xcb422b84530406 0x10741fd884d07e2)) (q (w 0x63c0a786770232 0x10fe26683bb0262 0xa8c17a8155055d 0x57c0b3868911e6) (w 0x10fc33180670336 0x143c28e84230d8a 0x19341f6844111d6 0x1acc01b85230262))) (q (q (w 0xfb634c86ce806f 0x1aca01bc6b3006e 0x1d14367443f8232 0x1a24270866308ea) (w 0x4c429785330d8a 0x13a621f80370d66 0x39c01380950a81 0x19c3fa863b06ae)) (q (w 0x11d41f88663065a 0x10741ce86cf07f6 0xeec09884210e8a 0x10fc01b86b3085a) (w 0x19c450454189d2 0x198c1d283fb0a8b 0x11bc23886cf078a 0xf142a086c4878b)))) (q (q (q (w 0xeec01b843f09d2 0x164c33140378d66 0x5640a886890cee 0xfde05d83f701ae) (w 0xda274c0d11045 0x1a2c23443f787ee 0x53c23887d10cee 0xdc1ef83e10176)) (q (w 0xfdc3628429006a 0x14602888a88a83 0xeec02881190789 0x150406b84290d66) (w 0xf841ef83f70d8a 0x19da01ac035006e 0x146098803783a6 0x198c02883c90195))) (q (q (w 0x74e38d86c480a3 0x146359803500a1 0x3fa0e9c1d30d79 0x109422b85110406) (w 0x9a416b86d081ff 0xfde1a98420878b 0x3a407380950fed 0x109401f832507ee)) (q (w 0x46435e86c503a6 0xd3438788a08a83 0x23e401b45ab869e 0x1acc08c80e70176) (w 0xf24142854107ee 0x14435981190262 0x13a447c4037806a 0xdc21c44e9829a))))) (q (q (q (q (w 0x13a433b83c509fa 0xf2409882850a82 0xd402886bd0d66 0x18744418818806f) (w 0x108434c83a70d9e 0xc52028c6b30232 0x39a1e2c1e503ba 0xfde22580bd07ee)) (q (w 0x1c24b83b910d9 0xc3c403896f105e 0xfdc2f885b51262 0xfc1908325078a) (w 0x74c21281411096 0x4c408c80510d8a 0xd435e86b30792 0x1dc2003c0370d12))) (q (q (w 0x1b942a5403580ba 0x2044073830b0612 0x314368813100ce 0x19da01bc0070d4e) (w 0x1dec4ae86bd029e 0x20fc38540518262 0x20141488045069e 0x25b21a7c0c50586)) (q (w 0xd422585a50c8e 0xba418389310b02 0x5c21a7c325069e 0xa3c06482e90cba) (w 0x113427e84fb051a 0x32635e81d30872 0x14e4372832f07c5 0xd3c3b3854b07ae)))) (q (q (q (w 0x1af424984910192 0x3140988265029e 0xdc33180511062 0x19dc00386a70da2) (w 0xde09886d1087a 0x1904385896d0155 0x163c2d281710002 0xb9414789310b02)) (q (w 0x146062828d05d2 0xaa432680b112ed 0x3243a888428193 0x13e436886770a4e) (w 0x6a433b8147029a 0x32636881310cc6 0x74e16b83431021 0x28c21a1c7870da1))) (q (q (w 0xd0c408830b00ce 0x32421c877f03a6 0x1c35386d10262 0x13fc27e80370d12) (w 0x17b4418857e8193 0x74e06486d1092a 0x74c1b583690a11 0x74e40982310442)) (q (w 0x74c1a1c2271021 0x6a433b41d38262 0x1af40e98663029e 0x32636881310192) (w 0x16c42d680bf08f9 0x198c40982210616 0x19dc29380b71086 0x132c16682d905a2))))))) (q (q (q (q (q (q (w 0x1b4427c80c90a92 0xdc34480070d4e 0x69609881a48193 0x53430f88290f55) (w 0x19340d281a98552 0x324473867704b2 0xdc34486d10262 0x5cc51889dc834b)) (q (w 0x1694033819b081e 0x210c33182210b02 0x1a2416682d10616 0x19dc05b8527006e) (w 0x1b4409880c911ce 0x6940ee80070d4e 0x28340c9837e82e7 0x189c35e86c5084a))) (q (q (w 0xdc3448663029e 0x4c406488e70cee 0x74e00386a70da2 0x28c415389dd0e95) (w 0x39c0af840f0176 0x9640e980670336 0x4c406488e70cee 0x1a2400386a70da2)) (q (w 0xc3c17181d3806e 0x19340d4417382e6 0x10fc0b941a984b2 0x1b4c3df86c482e7) (w 0xc2c2a4853509ee 0xfec0e982590c9a 0xdc344864d0afa 0x4c406488e70cee)))) (q (q (q (w 0x5cc00386a70da2 0x198c117861d023a 0x1dec35e4007834a 0x74e0988159034b) (w 0x69609881550349 0x20a40d282f5000d 0xdc344864d03a6 0x4c406488e70cee)) (q (w 0x1532003c1730da2 0x5cc3688007059a 0x32447386770352 0xdc34486d10262) (w 0xde1b38326800f 0x16d2064c4f511a1 0x11b20b9c9cd112a 0x22040f741218242))) (q (q (w 0x3640688600834b 0x6f61c681bc8353 0x65a0e9c25302c9 0x120c39e41978a5e) (w 0x1d6419f83e683df 0x16aa117c52f0776 0x14bc03387a30232 0x19cc1dd864f0eb6)) (q (w 0x104c264434f8cd6 0x11a42318179071e 0x11c4214852f07b6 0xee619f875886ff) (w 0x33c1dd852f07e2 0x5fc4e8860106fe 0xd3c2388429045e 0x11bc0cb875882ff))))) (q (q (q (q (w 0xd94220417f82fe 0x1f7c12a883e845f 0x3943328167051e 0xfa431280bb140a) (w 0xc7c1ab832d066e 0x14cc1f8434f80ce 0x1742bd436581ae 0x13fc4ce437f80c2)) (q (w 0x2164505834887b7 0xa342d2817087c7 0x133c3354171851e 0x19921fbc39507cf) (w 0x262a21fc0c505fe 0x10443ac447d8942 0x125e06786008927 0x288a0cbc46f032d))) (q (q (w 0xe5c20d44e9823a 0x2642ec441b880a 0x46436a409987ea 0x98406882a28a83) (w 0x2d44ad45ab8a66 0x125e06a84968bb3 0x283a079c0f3077d 0xefe2a7824508ea)) (q (w 0x122c1ff81fb0355 0x1a343e4882b11be 0x120c0f283bf0ce6 0x182c33a86ed0e7a) (w 0xd3c435841b0c9e 0xc7c0bf83290cde 0x10720d5c66b07ee 0x193c158811902e6)))) (q (q (q (w 0x83c121824503aa 0xcc08e86e90126 0x21ac195860b005e 0x794248831f0c4a) (w 0x1bb43be873d0ce6 0x6ac33a866d0a6e 0xce249866b07ee 0xa3414882530985)) (q (w 0x233c1ff88c50dfa 0x35c33288cf080a 0x1cf405d81e50922 0xfac33a866d0dda) (w 0xcc1e385030a46 0xce24983bb0cd6 0x3541f483410eb1 0xce01985d90926))) (q (q (w 0x176430081490071 0x35c38b881b00ea 0xc0a01cc62509d2 0x424087839301de) (w 0x47429983e107ba 0x164045417380fa 0x2ec24b80e500e2 0x23c4fc408b823a)) (q (w 0xd043008071110e 0x4241f880ed01de 0x189403e81730116 0x474019854f0776) (w 0xe9433983950eb2 0x19ac1f383a70c16 0x11cc48e89a28117 0x1f4300834b02fa)))))) (q (q (q (q (q (w 0xc4a047c62500ee 0xf42a080ef83b6 0x235a0d5c11905d6 0x6ac33241e5822e) (w 0xeec05d83df06ca 0x1d62107c0330cd6 0xe2158c10f00fa 0xb8c40386650786)) (q (w 0x164410864f0562 0x7c073805d107e 0x83c0f2860b0232 0x47404580330cd6) (w 0xe633581e50c16 0x21ac1ac80431461 0x1c742ea4303874e 0x474158839705c6))) (q (q (w 0x10c05583590b16 0xac604a80df0002 0xcb41f881730eb1 0x28c41ad8357072a) (w 0x134181860b0562 0x83c01c80df01ba 0x19ac2a783bb0116 0x160c33540338066)) (q (w 0xce01983fb0073 0x2422045c1db0079 0x35446e41738e12 0x1f9437d8438841f) (w 0x11cc336866f084a 0xd4c158c64f08ea 0xc0e073882100b2 0xd5c02c80670561)))) (q (q (q (w 0xcae2bd8a088563 0x19b4337885d0282 0x19921a0c47508e6 0xd2e05d85c10de2) (w 0x2824452822113d9 0x11dc22f834b0baa 0x12221a5c64f0cda 0x5fc01b866f0b96)) (q (w 0xd04327834b085a 0xd4c0748095004e 0xe7419683030562 0x21142738421072e) (w 0x19cc33a88310232 0x5fe01986770d32 0x2ec07383510605 0xeec273817f07e2))) (q (q (w 0x108401986770a56 0x5fe34c86730232 0x1322158c4a11401 0xfc48943038432) (w 0x15e21a0c4251092 0xdbc4b3434b8152 0xafc0f4820c869f 0x1d3427c89b083d3)) (q (w 0x860108780841b 0x1b7c23383e5054d 0xafe298847302fa 0x10cc4fb8431006d) (w 0x226a1b7c02903c2 0x161a1dfc3490712 0xf0e12c827d052a 0x27c10cc219054d))))) (q (q (q (q (w 0xd221eec5310306 0x1194153838b01a2 0x148416280110c62 0x14c42148259077a) (w 0x2c41e140118a4a 0x148416382c10022 0x9642148531077a 0x2b414040118a4a)) (q (w 0x55422181f30583 0x964214818303aa 0xb1600880170a4a 0x158c22184990605) (w 0xa8c29081d504ea 0x27405083dd054e 0x4400b852504b2 0xb1423286310716))) (q (q (w 0xa0204ec5310852 0x14940aa844303e6 0x75406683dc8143 0x5c008809d0142) (w 0x22c2008c2590852 0x541a4409d8a4a 0x213c2ed41f3896e 0x61c0af813102b2)) (q (w 0x111c1f7831684eb 0xa8c48b82748547 0x440f98469030e 0x14c408f84290a4a) (w 0xc640ac82a283e7 0x10a42328463030e 0x14c408f80110a4a 0xb1651285e684eb)))) (q (q (q (w 0xb1e29282a302b2 0x55405083c1088d 0x15b42b187190a42 0x18c402983dd054e) (w 0x96421482c7030e 0x14c408f80110a4a 0x28613a81f304ea 0x176c18c88570f9d)) (q (w 0xb1c098814f02b2 0x10a405080110546 0x27bc2ed41f38a4a 0x1374196831f0ea6) (w 0x4bc509844708ca 0x4a40958a210c8a 0x10a400881f3001a 0x1c7a008c5250a62))) (q (q (w 0x2840088531068a 0x288432240118852 0x7ce0aa89968143 0xf5a13ac49b0891) (w 0x17342d78589076a 0xdc1cf83990b8e 0x1d4c408885f0052 0x9cc13a42a38462)) (q (w 0x33418c42738a4a 0x55417a82a700a6 0x9ca13ac25902b2 0x14c06683190652) (w 0x10a417d829f054e 0x28422f853104b2 0x2843b2801108de 0x139c01108de))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,255046176974984318073241255955),(3,17047003262),(5,125358822563987),(7,1687685),(8,1044962122512392373),(10,1687687),(12,1687699),(13,657604719426961424),(15,2147663877),(16,30240126795781),(21,18135842856281024290144260),(22,604183654732200676539210301577),(24,631419546256495266526410383522),(25,118209580621876),(26,3691249671),(27,1459221260285812740),(28,12080365620),(30,279253416419786774),(31,463926293533294599),(38,6510190624),(40,30830818381368439580491816),(43,7305658333200229924999),(45,47831507533831),(67,201764276387884),(69,2287671014957112360982),(71,40047030025672179629648509251907346484),(75,563005482785480745),(76,3505268729207736336405),(78,8892375604550803300525),(79,8781695141208258961583),(80,1966243),(99,1787976884513071108),(100,563017580164972605),(101,1026920227353051177),(119,34088954470432),(121,968376736168444051),(123,277313379838514095941117673481),(125,6936754982421592703121),(127,311994743623349224523654709292),(128,6510067760),(130,1955571067137462280200),(131,794641),(133,31131795439656287464644612),(143,1108013067185864867),(144,609136323133309965395194380368),(145,70126220951341721758015622),(146,69825498636320),(147,8523620439),(151,129757943210147),(154,250091091644622525645348741157),(158,3726512548007116963846),(159,55528894136325),(160,56631627210784),(161,10773348923201055662084),(162,722987208006830026910370938884),(173,810742502202318980),(174,1026915284316102788),(178,17531453724441157293981700),(182,255033179546521786635035754500),(183,10846928735012546469894),(184,118478493705750165850341382),(185,631424986791600399434116333730),(191,636371608313000757261652205620),(194,9076838540037728886919),(196,819750800968704134),(197,69827377856572),(198,1035923583082487942),(200,279256165937225769),(201,3800470679780029956105),(202,14362984534),(203,1085494519158989007),(208,572025879736934455),(209,572017632124526614),(210,5152328798668263857952305454391436),(212,7932924209393097015348),(213,69825498374166),(216,56630687752199),(222,15436669071),(223,77077913371508819166044296),(226,9408938474112543907963),(228,9408924972110828724393),(229,572010484829044791),(231,14942326625993236824068),(232,38387453479846891496267846),(233,16624611785777595736539140),(234,102266259734690),(242,6509740049),(243,279253416621113366),(244,105016045478050),(246,9002839869819446468756),(247,15905841277),(249,9003042531802678141076),(250,56631627604047),(256,30239925592079),(258,9003074083391570092165),(262,563012079385419817),(263,9076798001593970188423),(268,74357756274223527499186326),(269,131957436235919),(273,119688342123799251673104425),(276,68723436593188),(277,4026900497),(279,9003074085041039229134),(291,101717107957928),(292,391851654649405462),(299,17531416866987303042596868),(312,122609573044256),(313,8523427195782572728501),(314,609135717674208432355775127714),(315,6510051376),(316,846777897163456660),(321,101167217877125),(323,463924644199129120),(331,9113538349759926034565),(333,1040449722765156487),(334,855785096552431766),(337,508961739313299497),(338,9076653869361651949718),(344,572019281995743270),(348,1148555359436914878),(349,7637744768020833730696),(351,72846562322414615743881385),(352,9002857884217955877011),(353,47833453936695),(354,131951194325124),(356,563017031214342189),(357,59928753053766),(366,4575067281746565644332),(377,4648863265240792809516),(378,105015642783906),(379,1148550411634647206),(380,140200551743650),(385,1144046262788145343),(386,140202699571286),(392,563012079989465129),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(401,567510184340676663),(405,4611893201603640999940),(413,60480052453383),(414,68726255394893),(416,255046175609776619139333505028),(417,3020234788),(419,126458200178887),(420,117661570228358),(421,216057591799814),(423,56630687965263),(431,224306412503116),(432,932334193106534532),(433,56631426146372),(434,999917328870719671),(439,504463087085592613),(443,38387527302855832113430532),(444,314454301432251563378183651334),(446,224854020571180),(447,26642366473),(449,5152261935094808904266996000104584),(451,436896997912920086),(456,68723033915437),(461,1837530776884428881),(464,4685972948162437439538),(465,53331481591825),(476,1040449724778709044),(479,77078245480472634096861318),(482,7315234848),(485,60814736668099663551592576886139109446),(493,91814791405590),(497,9408924972111030304974),(498,14966907031),(502,139654083887201),(503,1044961022799282309),(519,2617507847),(523,6510133265),(527,572024229798355023),(531,3763586205431351590988),(533,310776963134562310),(538,4169419075903608242180),(542,68723168157732),(543,9408699764082584485911),(546,1062977070777794724),(549,222652312633348),(558,309515537338333352333466976260),(563,1071984270166769830),(565,463926291520200745),(573,8523726907),(574,14905541237437054640172),(575,69825901322327),(576,33853465129440271045066768),(579,896315842521899142),(583,51682885427219),(589,16108069053),(590,15906668716),(593,1499283),(594,463926292795170823),(599,13503521126143398363185),(604,74357830281905344559308966),(611,633902377990552206066352316566),(613,68727664902197),(615,794704),(618,631424986976067842365536960560),(620,73753330465064441470066705),(623,569517405508739995734220275814),(624,56628540153892),(626,56628540227631),(644,5369266217),(645,33853944789827131569438764),(646,9261337508720391168169),(648,60480052568134),(672,69825498415159),(674,74357129229057795259965472),(680,33854018585804027250196524),(684,572024229395554366),(686,77682892848727232232439986),(687,1148555359436914863),(691,62129655382057),(693,1153061708313116862),(698,213856219611140),(699,70126220757660545743331415),(701,218254266122244),(702,67102135271651103980306577),(703,213858904293420),(704,216057927548972),(705,794718),(706,224851335888900),(708,224855966539780),(709,3252501),(711,3318037),(712,3350805),(713,463901001746030614),(714,3252503),(715,688378080897308045903734677522),(716,3320765255823988736044),(717,2875675),(719,3252517),(721,3350821),(723,3252519),(725,968375087236694163),(726,14646976032994075500562),(727,213861052039244),(728,217707194990636),(729,216060075294796),(730,222105241501740),(731,9408695262688423854230),(734,220458121805900),(735,222657145061452),(736,218256749289476),(737,9408947493957323702462),(738,62129789599789),(740,3252549),(741,3318085),(743,56631425687559),(744,14352134404479180718126),(745,3318097),(746,217709342736460),(747,3318111),(749,756685010740740136),(750,68725986803765),(751,1026900988382969956),(752,80273342496892),(753,1044962115666501687),(754,1143994578694602878),(757,963850593599782998),(762,819735405523927094),(765,1035908187637710950),(767,80273342496864),(768,810728206269186100),(769,73752924623199417563848764),(770,69218973049173059629457468),(771,6510329873),(775,454900949786730537),(780,5838733319),(783,828761849185288354),(785,633902376145341804362129260566),(787,1040435979809628329),(789,756686660008181800),(790,18135842856281025699545094),(793,32989308690452),(795,828762948495523990),(796,8560329705973257527465),(798,9113524830713498230852),(799,9076870067984973611171),(800,47832446869511),(801,5839044627),(803,6912925715),(805,33539064520742),(809,32989040254996),(819,250093509938992619872183500836),(824,68727664943181),(828,1035926876180766772),(833,30829748429675369062522886),(839,62126567981073),(840,73751264213560905203613829),(841,9408970012502665863330),(842,454896551270432809),(843,4361173682034490242070852326752391),(844,925793),(848,37783433377467387991244846),(854,1148549862348538046),(858,1837521980321570894),(859,222109872152620),(863,572019281995743291),(867,91816603738182),(868,67627347927078),(869,55617339782623201728381015),(873,56631157776466),(875,69827377741886),(876,38387158331941710465400836),(877,463909248217432086),(878,56631157776406),(879,1071984270166614182),(880,47832447057940),(881,311994743623349231121865490508),(885,34088551882774),(886,8523849788),(887,3542202753600629358668),(888,1148519072331514006),(889,1148519072331612310),(890,69827377872990),(891,30240126828564),(892,56628540219439),(894,69827377872958),(895,47831507435527),(896,62128782958640),(897,60480052543575),(898,60480052568151),(899,1112492474403037332),(901,47832446959624),(902,9076838520244908998791),(904,1112492474403037317),(905,69822679744544),(906,37936372719621),(908,1148522920622260386),(909,56631627382820),(910,69825498669118),(912,7932928714643804045462),(913,69822679760934),(914,7583793169),(915,69827377455136),(916,15089900570890291265540),(917,572025878461669447),(918,68727664844845),(919,631423777755100322561707524246),(920,32989040255012),(921,563012082606768164),(922,47832447229972),(923,34088551882790),(924,74357940746170613403664532),(925,75566866777478066511241399),(926,8523849836),(927,69822679785510),(928,6308945939),(929,8855464076159572877366),(930,7584096288),(931,1148555905367113890),(932,68723033899040),(934,68727664943149),(935,10133700616),(937,4698177577),(938,8389607477),(939,8892267488468502978696),(940,13825900596),(941,62128917102633),(942,553977392339886100),(943,8389042196),(944,4649011904371877331020),(945,563009333827764284),(946,103915996954786),(947,8389287996),(948,1108007568553853078),(949,11275468809),(950,69825297104947),(951,14966071328),(953,88859811120683203371794438),(954,105014568083478),(955,30240126844950),(956,222105241526313),(957,68726725320740),(958,68727664943205),(960,29139205685253),(961,55528894357545),(962,7674638263316085088398),(963,8389099571),(964,72845455256526777146785932),(965,55528894308390),(966,1148553160883421371),(967,255033179546539802133392408580),(968,4649007398023202455628),(969,53331616104480),(970,4026867729),(971,3221561382),(972,495452589698629654),(973,7583875089),(974,4649079440771954163756),(975,631419243840446821342454792354),(976,60480052568102),(978,38387490413869084560539692),(979,68726724984891),(980,47832447107091),(982,131398552305702),(983,563017031214735420),(984,88255274414892394825711620),(985,62126970511368),(986,8781474434586324025489),(987,51682885427238),(988,9261373541367915528358),(989,69827176546359),(990,43981874462725),(992,6509895702),(993,56630687973398),(994,9076843046387410083975),(995,4095641094161963606038),(997,609139043474784617235405987911),(998,1085495069048594558),(1001,62129655119889),(1002,8523224525002509566087),(1003,38085258954455229361668140),(1004,563012083211083824),(1005,8449437547608159715461),(1006,9076626847213997645974),(1007,22542538678277),(1008,572019282331623472),(1009,224853684822022),(1010,56631627399206),(1011,62128917159968),(1012,62870636653088117823225992),(1013,68723503702036),(1015,633902378211998707192077582498),(1016,77380661402831873436385442),(1017,31131979875570177766735876),(1018,2751725588),(1019,3173083187703512612868),(1020,1148517422460141730),(1021,56631426162767),(1022,4685972947612547407904),(1023,62126433837088),(1024,69822209974304),(1025,14429888659),(1027,4161200147),(1028,283757016315666464),(1029,55617340012335922936791142),(1030,8389492795),(1031,30829748465705265861550086),(1032,3221561380),(1033,11073355817),(1034,508962289739964424),(1035,69822679752751),(1038,13825605648),(1039,10182836927964131688452),(1040,2751725590),(1042,563012082607079492),(1043,572025879736918076),(1046,122601385640006),(1047,441397847553171511),(1048,1024059),(1049,9408965508355497582782),(1050,69827176046639),(1051,9002857884217284788372),(1052,110016861820450416188031020),(1053,26391030702085),(1054,968374535333118076),(1055,234198726703366148),(1056,252556090025577527100190015492),(1058,8388976672),(1059,29140078370836),(1061,59380540940324),(1062,56631426277455),(1064,69825297080375),(1065,59380540940356),(1066,968378385771675814),(1068,1148550411634647238),(1069,8523595835),(1070,56631627014151),(1071,5369282601),(1072,572024229395554336),(1073,38386863166017186210103340),(1074,53331616120840),(1075,234199826416320516),(1076,108312969494662),(1077,6510116881),(1078,62128917299232),(1079,30239321489415),(1080,55528558764037),(1081,815233455969321084),(1082,609121814252370929357655711752),(1083,53332622827552),(1085,8389607469),(1086,1747451636101980164),(1087,69826370822199),(1088,8892262985418631422092),(1090,6778568709),(1091,7674638256168252850309),(1092,9003038047446651535492),(1093,62129319985231),(1094,13221019656),(1095,69826371084375),(1096,9003038047446652010644),(1097,1112516666678870180),(1098,1824027674583752780),(1099,1148536114828992690),(1100,563012082606932016),(1102,7674638263316085088392),(1103,9261364504478491115668),(1104,74357129229057795259891720),(1105,69826370789398),(1106,8389492827),(1107,68722698330144),(1109,633902378359595187678180262094),(1110,38386900045993434027507756),(1111,1098981675319574692),(1113,9003096605238333579428),(1115,68726255534157),(1116,9408695262138332397718),(1117,824251100920053800),(1118,609123930094064865856539369559),(1119,3468393257657849970692),(1120,1031425481885761669),(1121,53332421566496),(1123,47834259308599),(1124,6509740052),(1125,633902377990552182424973082774),(1126,9445881521099733852350),(1127,69827377741879),(1129,72846340682231216505757705),(1130,9076838537839242788999),(1132,572025878663061559),(1133,29140078297108),(1136,69823015346224),(1137,7584202769),(1138,62129789599785),(1140,128108541542441),(1141,9003096605238333579460),(1142,69823915520293541906776200),(1143,1148518522240155798),(1144,54407786769205916978675764),(1145,7932955736241568268438),(1146,13503584177088541343783),(1147,1148555359906676919),(1149,8449437548707872800916),(1150,9408924944619749523601),(1151,30829305680793252013326340),(1152,73752998423679365599625349),(1153,5172623582532897940802930366758982),(1154,68723637919776),(1155,51683154124822),(1156,77078245444448234050519202),(1157,8523251547150365376678),(1158,9408884439714182652111),(1159,855785096552431751),(1160,9408924972660920205478),(1162,88859848212345678522023942),(1163,1040457421293019305),(1164,74357940935323996776480915),(1165,68727664451629),(1166,8560068465856640852101),(1167,100617462030469),(1168,1071983720276615337),(1169,79173159493713),(1170,247606143699950350403966746630),(1171,17531416839961858464342022),(1172,572017632325853246),(1173,1687648),(1174,3320765255821304053764),(1175,454892702778335252),(1176,222105577119788),(1177,8707908163811694452869),(1178,572024230469533775),(1179,51682885648463),(1180,1783478785128718412),(1181,549493036112060435),(1182,237713202851774116047855476780),(1183,47832917008437),(1184,9408924972108949561510),(1185,9076870067985174806567),(1186,574474002033251765351130742806),(1187,454892702644117512),(1188,9003096601389706879145),(1189,47832447131668),(1190,13825802280),(1191,463901001410486280),(1192,67102135271651103980306574),(1193,37783101318059662709833774),(1194,77077913330979720920457388),(1195,7231862348606625349765),(1196,9445881521099197178046),(1198,8389492789),(1199,69825498636343),(1200,67623992074276),(1201,391851654179504150),(1202,56630687752233),(1204,222105442885678),(1205,68723503702052),(1206,10847144930335655264275),(1207,68723637968928),(1208,95669055668379),(1209,14315123785353289572356),(1210,88859848225856477404135430),(1212,118478530806414892184436742),(1213,6752319077325906935860),(1214,17114587232),(1215,62126098341920),(1216,2147647505),(1217,8523251547150365376681),(1218,69825901289527),(1219,100615448461408),(1220,69825095983126),(1222,572024230469533743),(1223,88255274419400942389723140),(1224,1148518522240155671),(1225,29319956398883712532529156),(1226,62129655373872),(1228,1148555360443424943),(1229,180241),(1231,100615448461436),(1232,1040432131183337622),(1233,596757225156310956348273868950),(1234,53331011706888),(1235,508966136889974817),(1236,8818399452329718177942),(1237,2250741493062791380996),(1238,4685981953712290521136),(1239,9408884439714383716527),(1240,562979093835259945),(1241,163857),(1242,1130507972356915350),(1243,238718270792957957),(1244,224857711657009),(1245,1022421581367271574),(1246,178676478173188),(1247,631419546256301607894142754978),(1248,631419546256306113692793381026),(1249,29139474219027),(1250,6752319061932744146996),(1251,1819487788119498793),(1252,1107986675685154966),(1253,609138438938101360918879723692),(1254,69822142816288),(1255,8191286718314249896081),(1257,6510067772),(1258,44535388880904),(1259,13221019689),(1260,55531914207237),(1261,14942254543110095839236),(1262,56630687858729),(1263,8892168410377017901201),(1264,1819516375891632160),(1265,1842020079101992969),(1266,29139809861637),(1267,33852062992223840661471248),(1268,38484316323845),(1269,4058747614811174461495),(1272,6509895700),(1274,8560320682276428357652),(1275,13429734148748914237484),(1277,119988027666791615414214677),(1278,134152768102563),(1279,74356280566225577106915463),(1281,9076870067984168173734),(1283,2535581007850779731441294495596550),(1284,217711691284512),(1285,1148550411634647175),(1288,4612240023311276949550),(1291,563012083211083817),(1292,51682885623830),(1293,134151358357565),(1294,134152767954996),(1295,1148536114761842854),(1298,80273342496881),(1299,16845348924),(1300,122604070346862),(1301,69827377897573),(1302,62128917274711),(1303,67625804152854),(1305,572025879736737840),(1306,3210012722240338051076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2738436,get4 s2738436 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2738436 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149412c8275115d 0x4423780a108be 0x62139c2730a62 0x9cc06883f10822) (w 0xa0213ac5310776 0x14940ac82050936 0xe3c2b08302840b 0x61c1f8846d11e6)) (q (w 0x812163c53101b2 0x9d416242058172 0xeec29082c7040a 0x149412c84290a62) (w 0x816139801108de 0x7544e581830431 0x11bc05082590a62 0x24640f982730022))) (q (q (w 0x14c429280b104b2 0x1e7a0f9c0cd0852 0x14c438642198a86 0x23941d286b284eb) (w 0x1ac2163c6630d9e 0xb1c37e86a51252 0x11c41718015097e 0x61c236849f08de)) (q (w 0x81413984290a62 0x81612c82750022 0x2402139c4bf0029 0x149410282c50172) (w 0x460f9801108de 0x1f5205cc0b30589 0x2b405c41f381b2 0x195c47286ae8173)))) (q (q (q (w 0x8be291822e840b 0xa7213ac8a50b31 0x1bb2123c2a7048e 0xda42cc42c785ae) (w 0xc54187854d03f6 0x133a181c8451062 0x209433a438b86a2 0xc21c7c66d0ce6)) (q (w 0x482018c5150a86 0x108c1eb832d069a 0x48621d843709f6 0x286c1a6c5270c49) (w 0xd321e0c9d30bba 0x14421a6ca1b05ae 0x18d21e1c7e511ea 0xf7617186490782))) (q (q (w 0xa4400f80451469 0xf7e06282c30dc2 0x21a1f0c9530e79 0x15221f3c4af102e) (w 0xfa616c830d03ba 0xb2e39e83690595 0x27f21f5c7cd0141 0x98c07943f78a4e)) (q (w 0x86628a821881e7 0x15f2131c0a11195 0xcbc1c34405823a 0x106e05389c2870f) (w 0x64a0f3c2e903cd 0x63c26c419380ce 0x10ce19688588863 0x8aa21cc7190fdd))))) (q (q (q (q (w 0x14b421c422b85b2 0xf761ee87188873 0x119221dc58906bd 0x14a428a87470416) (w 0x15ac3ba846488bf 0x3c16244778a52 0x109e21385008913 0x10da249c5390a95)) (q (w 0x8b401e449783b2 0xa32261c2eb0e26 0x1caa15ac2b50566 0xdc437a44c986ea) (w 0x25240ea44d986e6 0x116226ec51d04be 0xd5a273c1ff040e 0x1a4201bc359006e))) (q (q (w 0x1b6a274c2590552 0x11440d1456182ce 0x704172803c8347 0x7061df879e807b) (w 0x1c822b1c505113d 0x844d5456d84b2 0x17e411884ae8af3 0x12be06085c111fe)) (q (w 0x17841a28a0307e1 0xfec24f84af003a 0x214423d855902be 0xb7440182b70c96) (w 0x14bc0ed82eb100e 0x15e433a80bb0d86 0x150435281ab0182 0x1c4c40b82eb100e)))) (q (q (q (w 0x10820d5c95f0232 0x1a841f342b78736 0x14dc37e82d10ab2 0x76c175871d102e) (w 0x4642a087130356 0x1de40b287968357 0x153416882748737 0x89c110836f0cea)) (q (w 0x19c3cb804d0336 0xfc4196875b0ea6 0x133c20e83fb06e2 0x464299815f0776) (w 0x2ec0c782af0de2 0xe6a13ac0330cee 0x9d433280c10896 0x1d4c3fa8027012a))) (q (q (w 0x10741fd83f1065a 0x2ec08c88451062 0xcc33b852b0776 0x38c4f180e884eb) (w 0xf9e11388a68737 0xade20e83fd056d 0x1bfa257c7e50cd9 0x13ec1e545798156)) (q (w 0x199429a88f68797 0x8c1b580c70a8e 0x16cc1ce835906aa 0x10041fd85f70bf2) (w 0x31e201867707fa 0x57c1578949095d 0x14643a389b50de6 0xbfc47b85050a2a)))))) (q (q (q (q (q (w 0xfec31288c70cca 0xccc33984030cee 0xd563e180bb03ee 0xa9c327852309b9) (w 0x1c140af81630cda 0x7dc1aa849f08b2 0x14b419986730c4a 0xaba1aac4030cee)) (q (w 0xa9c378852309ba 0x1164382815f0cda 0x2ec312849f097a 0x199429682ff0f86) (w 0x100c33b8333118e 0x12c436389b486d7 0xd541b580c711ee 0x1f0c33280bb05fe))) (q (q (w 0xccc33a8673118e 0x100c33b840107f6 0xdfc1ce8358818f 0xf2c2fb85f90b66) (w 0x100c20083fd018e 0x31e2c186470666 0x16cc1bf89d506b1 0xd5625885f70bf2)) (q (w 0x14e41038135086d 0x1e9c3d7830d09ea 0xcf411887d906e6 0x67209ac4850ace) (w 0x1df410180c906a6 0xb4416c88a50b32 0x159c1b9833d026a 0x8c433a84850fb2)))) (q (q (q (w 0x14e421d83d48193 0x162440f413589ee 0xc8419e835a861b 0xd4e1978864867b) (w 0x1404452842f0ee5 0x95c45f81350b52 0xcf406480c70896 0x4d6033866b06a6)) (q (w 0x4ec21189430335 0xf3c09a425793b2 0x1f0405f80c507a2 0x19c196833504ae) (w 0x19bc2948673096a 0x326064866b018e 0xed42ea83970cd5 0x24e4335413587a6))) (q (q (w 0xc840338359026a 0x15e42bd41358ea6 0x190c44281350b16 0x95e12189de826b) (w 0x62a190c6190b09 0x148c4594335878a 0xdae093867686a7 0x19aa1b9c0750f11)) (q (w 0xcc334436b86d6 0x1bb21b5c67706d6 0x1b5c20e83cb860e 0x1bc41b543cf8806) (w 0xbc49943d382fa 0x23b411f81eb00da 0x14c4e0814b0372 0xbe0be891708e2))))) (q (q (q (q (w 0x1ac036c99b0c15 0x1b20f5c3d30176 0x2ec0be81b7047e 0x7ac4e2406d87a6) (w 0x1b61e9806d008e 0x19d20f5c0471389 0x4863348121090a 0x4842d580d91449)) (q (w 0x6fc33980bb0a62 0x1b4098814903d6 0xf4c017866d02fa 0x15ba017c62506d6) (w 0x7543cf84c107ca 0x260c28c851d04be 0x14c4312802f0e32 0xbe1e9817d06d6))) (q (q (w 0x2152036c0cd11dd 0xdac3128719137e 0xacc17940cd82fa 0x238c3928313040e) (w 0x24743058235022a 0xdac2a780cd03ae 0xbca066c28502fa 0xc4c10382b303c6)) (q (w 0x4544718725010a 0x2161d48063046a 0x52617f84130e5d 0x52428f845b07e1) (w 0x5f4298841311de 0x35c33980cd06d6 0xa6c4bd88ee819b 0x21430580cd0352)))) (q (q (q (w 0x5f41b5854f0ce6 0xafc2b740cd850a 0x3341dc89408293 0x48a066c17d06d6) (w 0x10a4490847104e6 0x1fa20d4c36b019a 0x13c26981bb072a 0x48c31c849f0f8a)) (q (w 0x5f4298851d0dbe 0x4c4090404f847e 0x1f1445c81bb087e 0x14c4091863900a6) (w 0x182c027823f0cd2 0x19b4242854f010a 0x33433a82850352 0x1802090c36b02fa))) (q (q (w 0x4c40dd806900da 0x13c0908423086e 0x19d4242891d047e 0x214305817d019a) (w 0xdac2a781a90cda 0xfec15c404f850a 0x19cc1c78325086a 0x108c4a2406d8cda)) (q (w 0xa9c05d806d09f6 0x13c0188719137e 0x33433485310c4a 0x19cc0d4836b02fa) (w 0x13e27a877c8063 0x14c10e807f0691 0x1fe10c874708b6 0x2ec03f804f00d9))))))) (q (q (q (q (q (q (w 0x19d43348531054e 0x214305817d019a 0x153c0d4866d0ce6 0xbc01881b3050a) (w 0x13e1b586250e32 0x75403c84c10439 0x146428e825f0382 0x14c43128719009e)) (q (w 0x214305817d019a 0xa141b5854f0ce6 0x13e01780310366 0x2562036c4bf0eb1) (w 0x1e61b5806d0ae6 0x1d41c0838d0119 0x26d428680530692 0x6d4027806d00f2))) (q (q (w 0x21430580310366 0x5f406686730a9e 0xbfc142836b005e 0xbfc0a4402f86d6) (w 0xbc0e484b50a2a 0x322017c36b0a62 0x19a433a81351062 0xbc327836b0063)) (q (w 0xecc416856e809f 0x1d1c39d40798a2e 0x275c475407f83aa 0xcb403c807f0932) (w 0x12d42378859013e 0x193c1b585310c4a 0x148c01786690852 0x11b203cc04f0cda)))) (q (q (q (w 0x1e5c196815f00da 0x10a41b585310546 0x19cc118804f0cda 0xbc334864f00f2) (w 0x46413a8820809f 0x193c33a806d8cd6 0x131a017c02f009e 0x11842b7404f81ae)) (q (w 0xbfc017407987e2 0x49c334402f86d6 0x216335807f8066 0x43a046c3030841) (w 0x193c251811d011e 0x35c1b2867500da 0xfec042867705fe 0x182c34c8673083a))) (q (q (w 0x19ac08c8669020e 0x23c34c80c6811f 0x23e017866f0cd6 0xc4c0fc81fd08b1) (w 0x14b4481409f89ce 0x23dc0af87ac818f 0x1b4c33b83fb11de 0xccc3e180bb00fe)) (q (w 0x147c28b802f0cde 0x23c1dd86690766 0xba42bf402f8cd6 0xcb442c867880ff) (w 0x1b40188676811f 0x31433240318c9e 0x23c2064c669005e 0x3242b083d707b6))))) (q (q (q (q (w 0x19a4018866d011e 0x193c33284cd00da 0x19ca018c677005e 0xc633580310d32) (w 0xc401988d90cd1 0x19d4017866b0cca 0x10040628a188063 0xce335802f0cca)) (q (w 0x7c2c2838b0c85 0x1ad406280e70c82 0x199433588c30066 0x133c3358119005e) (w 0x22740ea40338cd6 0x13bc0bf84ec80db 0x229424187590976 0x19cc30582450f22))) (q (q (w 0xc434c839d074e 0xaac1fd80850cee 0xe42678371072a 0x19ac01986690cea) (w 0x269c2a4402f805e 0x66a018c39f0916 0x2c4439403381be 0x21605e878e8073)) (q (w 0x88a047c0c51041 0x1f7c41f40b18af6 0x10a4237809c8193 0x1664112850a813b) (w 0x48612a81d2819b 0x3041bc80330ded 0x1cdc2c982ef017a 0x1be4104403382ce)))) (q (q (q (w 0xbc410084ad02d6 0x4d601085c08247 0x5b20a4c7b90add 0x934375828f03fe) (w 0x124023829c82db 0x5fe0f0826e8093 0x24920c5c2db0316 0xeba0d4c26b014e)) (q (w 0x13e426541b3870a 0x2a40538320836b 0x70609c877a837f 0x9aa0e4c2d906f9) (w 0x6fc1cd41b5836a 0x74e1cd82b6837f 0x2102065c0cb005d 0xcfc23341e3881e))) (q (q (w 0xb5c30741eb896e 0x82612e82c08403 0x25ba10cc3fd120d 0x484148422385ca) (w 0xb5c0c84121851a 0x8d63ef844a8323 0x97603d83010219 0x9743fc876501f5)) (q (w 0x592076c0ad01da 0x72c1f540fb90e2 0xcb418c85ff0bd6 0x1e5c16880fa84bb) (w 0x6400a848881f7 0x9d616b865284e7 0x252a14dc15f1221 0xa3c0b085b113f6)))))) (q (q (q (q (q (w 0x21f2151c24d018a 0x26c415142bf8b5e 0x27ec2d842a3849a 0xb0612689b10ca6) (w 0x269203fc2e500fd 0x2532177c6090ed6 0x10544e74303882a 0x141428b83c68643)) (q (w 0x18405480e486d7 0x102417883e086f3 0x223c37a86fd10fe 0x244443806e85e3) (w 0xcd619a86b68717 0x14c0488271021d 0xe2a025c0770096 0x12c1a48381071a))) (q (q (w 0x17743a482e3043e 0x9c055404b8232 0x162c1bf835701d2 0x176a03bc6431272) (w 0xcfc1a28803001e 0xe7420e80770caa 0xbc19681190842 0x1d5c12b806c80ef)) (q (w 0x18842ed806f01e6 0xcfc1a2800f023a 0x12c330406d872a 0x1b405a862a8097) (w 0x47403b804b068a 0x1a6432f832d05de 0x27da025c1190842 0x15ec45285f310ba)))) (q (q (q (w 0x2114504859906fa 0xe5c01380951062 0x3a4073804d074a 0x46404f835706b2) (w 0x17cc001849480db 0xdf41bf83f5114a 0x28241cb839d0b32 0x1a642108831108a)) (q (w 0x46404f80df0232 0x12c32d866100da 0x25d424a406f865a 0x169c2e088a50be6) (w 0xe5c1ce859906fa 0x108441888451412 0x27c03780e30d32 0x1b402e80610232))) (q (q (w 0xcb4025865b0cc2 0x1032025c119083a 0x2584265406d8926 0x2dc017406f85ae) (w 0x2de20987f080ef 0x2532079c40110ed 0x26b418942578822 0x132c0ec896084e3)) (q (w 0xbbe16a83c5062a 0xba170c2e1005d 0x51c017415382a6 0x9ee13d802e828f) (w 0xba13fc27f005d 0xa9401742838506 0x9f613e802e854b 0xba140c281005d))))) (q (q (q (q (w 0x2cc017427984f2 0x2b6056802e8167 0xba1a2c527005d 0x53401743498a4a) (w 0xaa6154802e829b 0xba12cc259005d 0xb7c017425b84b6 0x53e0a7802e85bf)) (q (w 0xba0aac155005d 0x994157415982b2 0xaae13282aa855f 0xba0adc26502b5) (w 0x1d9401742658e72 0xa5e14b802e86fb 0xba0f6c1ed005d 0x1f6c017438b8fba))) (q (q (w 0xe3e401802e871b 0xba016c02d005d 0x2c017439b906e 0xece30f802e8017) (w 0xba1dcc4df005d 0x23ec01743d39182 0xf9647e802e87b7 0xba1fac487005d)) (q (w 0x1c440174401923e 0x10be4aa802e881b 0xba21ac7f9005d 0x189c01744378e0e) (w 0xfde1fb802e8877 0xba008c011005d 0x15b401740b98172 0x116e2b1802e887f)))) (q (q (q (w 0xba230c4e9005d 0xe401742098412 0x27604e802e8073 0x67a017c0ed005d) (w 0x13241ac40ed8466 0x1f2c222446789b2 0x135c1ac850702be 0x67418f81310906)) (q (w 0x3b43e983a90862 0x133411980650f66 0x2a44db4065831e 0x150c12d852081db) (w 0x96c16f82808753 0x10c6295876885bf 0x125a0e4c2d10391 0x37420e446d83ba))) (q (q (w 0x122600880ca890f 0x25ca245c8950839 0x81c39b407f80fe 0x20c0ea44958406) (w 0x12ec20a83930f1a 0x14e02989fe892f 0x12be24c81550889 0x1edc0e581a30db1)) (q (w 0x68e0548403018a 0xe6a0e5c50f0b85 0xabc25bc37d02a6 0x141428c80b50de6) (w 0x61c15c87470bb6 0x91c25186210306 0x1602263c52d05fe 0x133425885f71062)))))))) (q (q (q (q (q (q (q (w 0x15ac29a85730e5a 0x504143849f0ade 0x131c32d84250f42 0x57c32b81190cc2) (w 0x153c29682ff048e 0x6a412585b6898f 0x6a615782d705de 0x75c11584050c11)) (q (w 0x20c417944058c42 0x9dc18781fb024a 0x132614286610232 0xf3e33083cf0cad) (w 0x3ca19ac335061d 0x10d2265c6570232 0xdf4267c28102aa 0x6041a2825900ee))) (q (q (w 0x176c12381a90cb2 0xbfc2518303098e 0x1624328801d0a5a 0x188405d80c3018a) (w 0xc0e2c186568353 0x197c15b81c90e65 0x134e32c81190cc2 0x3c2108395092d)) (q (w 0x464098815909a6 0x188421a81f70a5a 0x125e32b83cf0cc6 0x289c2b481730ae5) (w 0x73424b8281059a 0xfec3308621086a 0x198c18182ff0a5a 0x125e12c8345079e)))) (q (q (q (w 0xb840a9c1530501 0x9641a2849709a7 0x13760aa8280892f 0x13240c082cd099d) (w 0x101426382470cb2 0xcb424b88bb0bb6 0xd1412c883f0c86 0x7c1fd86610c42)) (q (w 0x39c02e80e3014a 0x198c17f852d0232 0x195c1e783030946 0x29c0fd832a848f) (w 0x194412385dd0e92 0x17400f80e30cc2 0x91e32b811901ce 0xbbc053878f0d05))) (q (q (w 0x79c01e824d0eee 0x21141998050807b 0xf441f82550c86 0x7c073805d048e) (w 0x195c08c866101c6 0x6a4026835e807b 0x132c18183fd007a 0x19841e786630232)) (q (w 0x1c4440403d8cae 0xffc20e405187ca 0xbb441a81008353 0x108443d83690b32) (w 0x14dc39381a90e7a 0x1f430442478232 0x10841ca83a70726 0x1a6432f84bb0096))))) (q (q (q (q (w 0x195412b86570232 0x91c331894d007a 0x19844a6836d0cae 0x181c1fd88a0807b) (w 0xbe429a84d48097 0x75c3a6848d045a 0x3be077830e848f 0x7e641a81f90d91)) (q (w 0xa0212ac4ad0df9 0x11f212bc12d0252 0x101c20485bf0e9a 0xc0e29b86cb0ce2) (w 0x1364255840903a1 0x2f4060857483a3 0x10e02187f6879f 0x2002182c3050add))) (q (q (w 0xd7c19a81c9106a 0x46c1d181a90b7e 0x147413e411b8a6e 0x53c01e43358a0e) (w 0x141428c827c829f 0x1f4c24286a887fb 0x258a032c23300ca 0x118c232832d02be)) (q (w 0xcb414d4233818a 0xb8c16182910537 0x12d406282330396 0x104449544058a52) (w 0x1eec1bd855088fb 0x12b627c876d092f 0x13163da84c5001d 0x24aa263c415001d)))) (q (q (q (w 0x44c30982ff0642 0x1aa2264c119022a 0x96414a83d3117a 0x261c17f86ab0a5a) (w 0x1ab214ac0d70d36 0xbfc26283e50422 0x10d41be81528423 0xa541a284c70422)) (q (w 0x261c059863504b2 0x45408c84c90c26 0x8463ce8a1682a7 0x7dc0ea8505096d) (w 0x127c3eb878d11ee 0x121450b880d132a 0x91c01e82310a9e 0x14449541f78a5a))) (q (q (w 0x1ac426381f70d5e 0x18d435489870166 0x44c08a81190c26 0xbfc21d8011089a) (w 0x184a0a9c4c902a6 0xac435741f78232 0x7cc34b86ab0486 0x1d408c86b30bfe)) (q (w 0x57c17182f50506 0xe3c4e4843f054a 0x44c12c853301ae 0x7ce08a81f702a6) (w 0x18d412c838b0765 0x82c0168088848f 0xd141d9840100f6 0xa0c03882f5053e)))))) (q (q (q (q (q (w 0x91c4c380b3071a 0x1bb2038c63504b2 0x91e4c38297059a 0xb414e820b0705) (w 0x103423082f506fa 0x964059838d0506 0x1241c1402d8a06 0x128c11e82fb0bfe)) (q (w 0x96418186af0766 0x91c01685310d56 0x1a6c35980710d62 0x7dc0f981190c6a) (w 0xb60898153022a 0x422024c35d0815 0x1ac2038c10d0526 0x1aac00886a9090a))) (q (q (w 0x1bba086c6af0942 0xbb41838493115a 0x123437e86f51466 0x11ec10283690d62) (w 0x1acc3578231021a 0xaa401e811902a6 0x28ac358410d805a 0x1aac00881f38d52)) (q (w 0x1abc118810d0fc2 0x54c35982a9007a 0x1b5a086c119005a 0x4640a986b30796) (w 0x25c2102c1190d62 0x1641b980710eae 0x24ac0cf83ad00fa 0xb34185839b0262)))) (q (q (q (w 0x1ac4376834500ee 0xf4089820507f6 0x18d408a81f70552 0x46401681530d66) (w 0x11ac065402d821a 0x436324831680e3 0x1d4c01e88d306ad 0x11a4435832d0036)) (q (w 0x21a418f831d058a 0x54e2ff83170256 0x11cc01e82010195 0xc7c162852f02a6) (w 0x17fc08685df0bd6 0x16ec24985b282a7 0x5041a68315046e 0x78418b8a250232))) (q (q (w 0xd8c42984910e36 0x17ec18f886b084a 0x17ec03885ff0bbe 0x17fc18f810d02a6) (w 0x6a443140718bbe 0x43629b840310c2 0x2ec31e82a70559 0x20841a28a1d05c6)) (q (w 0x4b408c82010782 0xc7c2f0818f0256 0x1c42ef85ff062e 0x31445c86288283) (w 0x54e095812d0176 0x17ec21283630dc5 0x39c02c81bb08e6 0x43432681530432))))) (q (q (q (q (w 0x87c0ee81fb0922 0xf0413b876305c6 0xb142f08119069a 0x4ac434831f144a) (w 0x1c42ff85df062e 0xfaa038c141007a 0xb14237835303de 0x436038831710d2)) (q (w 0x1534095c34d062d 0x71432641418906 0xa0416686ed0a96 0xc5c291812d10d2) (w 0x20e2096c3bb00e2 0x17cc1af85391236 0x4b405380a90b0a 0x17ac1988337073a))) (q (q (w 0xf44ee87530a12 0x17ec0a0812f08ea 0x289416280a5021a 0x1c421685ff063e) (w 0x4ac3f5412f862e 0x120c1a6854c8257 0x50629184750886 0x27742f580770259)) (q (w 0x17ec0958141007a 0xc7c18e82c5021a 0x4bc038831710d2 0x822038c3170c92) (w 0x4540fb410d868a 0x2de29580b68257 0x7e2017c017005d 0xb5c0da412d83fa)))) (q (q (q (w 0x1e62948078825f 0x742028c00d00a1 0x77406641418672 0xfe212803e819b) (w 0xf20a9c23f0079 0x51c01e419f8482 0x6a623a803c828f 0xf20dac4710079)) (q (w 0x91401e41c588e6 0x77611d803c83a3 0xf20f0c2390079 0x1a401e406b80d6) (w 0x5360a6803c80d3 0xf20fbc2a90079 0x69c01e41ad835a 0x5d60ba803c834f))) (q (q (w 0xf20bbc1770079 0x5f401e417982f2 0x52e0a5803c82fb 0xf20a8c1510079) (w 0x5ec01e41af835e 0x6e60dc803c82f7 0xf20dbc1b70079 0x63c0c4403d8376)) (q (w 0x6360c7818c8313 0x56a0aec18f02b9 0x63c156415b831e 0x7e60c784788377) (w 0xc3a0c7c18f055d 0x1792045c3130116 0x1dbc23e41fd8e7a 0xc6407380bb07e2))))))) (q (q (q (q (q (q (w 0x17fa100c0670636 0x6a429982010232 0x2dc0fe4201858a 0x112424184e30932) (w 0x8042fa84e10262 0x6a423785fb0a46 0x17841628071063a 0x81629184468403)) (q (w 0x1c418e84e10262 0x82e24185468413 0x104c2f281ef045d 0xc7410485f506ca) (w 0x8041b0831b0632 0x28a41b241ef8bc2 0x179424f82170312 0x2164297846908c6))) (q (q (w 0xc642f082c5063a 0x17ea104c2010636 0x111a0f7c20903de 0x1ba104c349029e) (w 0x8bc22384830262 0x8242f083610a46 0x7bc18e80710402 0x11040f8815a80df)) (q (w 0x5f4234415b888e 0x7c60d4820483df 0xd1403b83f3078d 0x8061e480710636) (w 0x4743ab42058252 0xe9c276881d035e 0x10840ee84bd072a 0x14ac1d4811903aa)))) (q (q (q (w 0x32c0a3849d0ae2 0xd1410285eb00de 0xd8418d831d058a 0x25aa0d7c5ff0252) (w 0x8162f082d70262 0x148c4b581310c05 0x6261098188845f 0x7ba109c1a90411)) (q (w 0xc6423141ef8a62 0xc7416284b507d6 0x10422e42398bca 0x1e2c3c189470452) (w 0x17ea114c0670272 0x99c237819b0fe6 0x8bc0ad82db05a6 0x29c11485df0a46))) (q (q (w 0xb1403387f51042 0x17844f2831d00e2 0xb140e2823882b7 0x1094143808c8477) (w 0x177c249823b0bf6 0x1794295820503e2 0x46416b815b058e 0x178418e8071058a)) (q (w 0x29c195415b8bfe 0x16c4f2862d047b 0x2a411e423f85ae 0x7ec08c82d7027a) (w 0x14a411d413d8bba 0x4f401f85fb047b 0x7ec11f81f10bbe 0x179410285dd05de))))) (q (q (q (q (w 0x178408c82c70e92 0x17fc18e8071058a 0x279a09ec15b0bd6 0x80c256415b906a) (w 0x7c6146829104a6 0x32c0dd83f700dd 0x8162ff83c9027a 0x26441f80030d05)) (q (w 0x38c0f3801f051e 0x144c12583f10176 0x13ca001c3fb0792 0x9f40a381ad093a) (w 0x95c18c80030502 0xdc41ca88451062 0x744026841d0842 0xd42ef81070036))) (q (q (w 0x464162831d0426 0x1c409e83450bfe 0x23200dc5e10776 0x41e21083710926) (w 0xb3403b82050035 0x4f4142841d020e 0x6e2ff81190bc2 0xd9418c834d020d)) (q (w 0x4641dd85e107f6 0x17fc08c841d0bfe 0xd40268002835b 0x1bc1b882810bbe) (w 0x108403b82050632 0xb3416882d9069a 0x107400d8107035e 0x178408c81ad0bea)))) (q (q (q (w 0xeec09e83450bfe 0x6e11e85e48007 0x14c40f7811f0631 0xb140e28003063a) (w 0x1bc2f185f480df 0x17ac16281c50036 0x2134371401b8006 0x231c1ec8553076a)) (q (w 0x1c0c19980c50492 0x1ca42fe406f884a 0xccc37183c3076a 0x163418641078c8e) (w 0x41c23f85bd06be 0x1bc0c983590ff6 0xccc32388b7110a 0x17ec212813d144a))) (q (q (w 0xc2f585e10036 0x217c3fd81068037 0x109419988b713b2 0x178451282390bf6) (w 0x177c00d80030bd6 0x1be2fa85e50a5a 0xdac18d863f11ed 0x12d41f98077078e)) (q (w 0xd1403882c511d2 0x177c00d8003027a 0x17d403785e50a5a 0x203c11a85b480df) (w 0x2fc4e687270e5a 0x17ac02d87f501ce 0x19c2f085370006 0x17d4016844d0036)))))) (q (q (q (q (q (w 0x2764496411f827a 0x1294323814108fe 0xcf408f85fb084a 0x17ac2f0806f00ce) (w 0x1be2ef801b0006 0x4f40dd83f70401 0xa1400d80030bd6 0x1eec39681f08037)) (q (w 0x1ba08fc53705d6 0x39a00dc5df0036 0xb402d87f50856 0x17ec4ee806f80ce) (w 0x4f400d82130022 0x17ac1628071063a 0x21640fe41ad8006 0x120c22381290632))) (q (q (w 0x25942fd88eb08de 0x6c10981ad0bea 0x4f400185eb068a 0x17841628071063a) (w 0x6e3d086ba8007 0x114199837911fd 0x5f40e2803c80e3 0x6b61a282808253)) (q (w 0x6be17f89b50571 0xa840c784890d61 0xf2429880790a32 0x6be0d7817d05fe) (w 0xbfc0d785170571 0x141405984d2835f 0x266421a41ef8a32 0x7c6059828308b6)))) (q (q (q (w 0x7f60cf81dd03a9 0x314463844f0eed 0x3c4001420189f6 0x3c60c1818703aa) (w 0x2d605a80af0005 0x21020c1c4850381 0x394128810b0082 0x19c09c892f027e)) (q (w 0xb5c04b410b8f16 0x81616682788383 0x55e19481570c09 0x10a40a8c15107dd) (w 0xd9c2404235836a 0x8f60a783da8473 0x8fe01480270ded 0xf52120c2d30c65))) (q (q (w 0xc9a122c3d706ea 0x19c449e42478b92 0x2844380893684af 0xb5c3b3895d0a96) (w 0x95617682548527 0x1600280a70055 0x12e214ac64706fd 0x111214bc1c502f2)) (q (w 0x41a14ec1a9029e 0x22dc4428359069e 0xa9621283330326 0x6400a800f0005) (w 0x34009813c802b 0x3b445f4019802e 0x4f636984ff076a 0xa9e0a5849906a5))))) (q (q (q (q (w 0x135c10f81b30121 0x110a0d9c49f0436 0x53413f414b8296 0x5ec06c843e8553) (w 0xbfc02740d983ee 0x26e41af404f8826 0x92c0a68280855b 0x35414680b90006)) (q (w 0x212157c38f0176 0x136c419408591b6 0x12bc28a80b705f2 0x6a42098209053a) (w 0x10740fa8598816f 0x13424982e500fe 0x139416b890505de 0x9d421e8025049a))) (q (q (w 0x1fc0e7816c83eb 0xbbc18782e51262 0x4220e7c43d05ae 0x2e407a808101aa) (w 0x4ba040c0a106fa 0x1f400a40b982fe 0x3d6101892681ab 0x13a084c13501c5)) (q (w 0x14ec3aa404f8ae6 0x7ec09ac2f3025f 0x4641778277061e 0x134419d417f85ae) (w 0xa762dc82368413 0x6de14c81e9036d 0x1d404982bb075d 0x287a0f4c1530127)))) (q (q (q (w 0x157a14cc17d0dbe 0xac629482970a2a 0x10a400882330cf9 0x169c4b6857a8577) (w 0x13449c886c85a7 0x71425a829885f7 0x1ec0f0821c8533 0x1ee26081790602)) (q (w 0x71c17e89a91211 0xc4c4e3830e83c3 0xc0e2e787f68603 0x1e210ac2150319) (w 0x35c28c86f10a3e 0xea40ea4079912e 0xd2417084dc861b 0xc5e01687fe85c3))) (q (q (w 0xdf4040845b0abd 0x37c2ce87b08103 0x51218cc7df079e 0x20ec10381ff142e) (w 0x74c16c85a30392 0x40408c8277056e 0x12342a641458462 0x1c0403641d385b2)) (q (w 0x17c41d870a80db 0x1b41838808840f 0xb941188165091e 0x1b60e989310bae) (w 0x1b43d489db0339 0x8c410381d31262 0x8c40e982070242 0xb6418b406d818a))))))))) (q (q (q (q (q (q (q (q (w 0xbfc3434121841a 0xbdc505818882cb 0xb9416b82c08313 0x46404741d385d2) (w 0x139404288c8841b 0x10c2042c119049a 0xb0619683510e9e 0x1e1207bc06301ed)) (q (w 0x1f41c282f902a6 0x28445585690aca 0x1a403582c4862f 0x4640fa86cc858b) (w 0x7d634c86850d82 0x9dc24980cd0a91 0x23240528281059a 0x116435c8289029e))) (q (q (w 0x146429a849f0a22 0xb8c17285690ad6 0x25bc4f340cd868a 0x33404f810101de) (w 0x10841d383970582 0x104c0fa86cd009a 0x46434c86c10d0a 0x12066c5730a56)) (q (w 0x1ac416b81cf05de 0x1aac357802112fe 0x6ca0fac0cd0cfa 0x184c4508059023a) (w 0xc6e357849f11c6 0x47418ec6930121 0x38c02c80a50502 0x1aa4144814f01ce)))) (q (q (q (w 0xe54160851108b2 0x86c47186130636 0x15a42b58519093e 0x2841dd852b05c6) (w 0x1aac35783450826 0x24c131431b8cfa 0x2ec1c7811d058a 0x1a3c045821f0c26)) (q (w 0x15cc0fa831b0626 0x33433e84130d5e 0x2a403f86ea8127 0x9d421e87af01ba) (w 0x152a03fc74d05ae 0x7a417c41f5860e 0xc74157421f8142 0x86c0d9810f072a))) (q (q (w 0xb140fa821f0ad6 0x14d4358807f005e 0x44c09583170a0a 0x1abc33e84130126) (w 0x15cc050852b019a 0x1407b404f809e 0xe5c3c988a10046 0x194c1678084800b)) (q (w 0x24c2011c1190042 0xc54398807f83b2 0x29c225896913a6 0x93401084e50046) (w 0x4643618687006a 0x29c01a844a810b 0x5fc13a80211262 0x46404285dd05de))))) (q (q (q (q (w 0xdcc3a340858a9e 0xeb403e821d0ade 0x54171815f0976 0x3740e886eb0eee) (w 0x2a40e781130256 0x19f43588275014e 0x14ac00c80850d56 0x11b40434019809e)) (q (w 0x1aec00d84250962 0x9dc0af81a707de 0x10d41668083043a 0x72c28c81ef035a) (w 0xb8c17482e50ade 0x7c41b680770a9e 0x3dc074401b829a 0x3bc189883f0df2))) (q (q (w 0xc00e801b100e 0x12ec3c681fd041e 0xeec295838f002a 0x6e08c8035099a) (w 0x1a1a00ec329016d 0x13c00c86c30036 0x53c0d4803c8037 0x211416080fe807b)) (q (w 0x109414388310842 0x27a2042c1190a9e 0x3a445088670582 0x21e1dd852b01ce) (w 0x1834049c11d00a1 0x19fc01f808700c6 0x541078003003a 0xeec2958681071e)))) (q (q (q (w 0x7404986148143 0x54107838f0006 0xd40438063010a 0x28426683bb0a56) (w 0xeb41dc401d8232 0x21c02c80630c2e 0x12ec3c681fd006a 0x6c050801d002a)) (q (w 0x64027852b0232 0x18c04986128037 0x83c1c780870006 0x7601a852b0776) (w 0x4ac01780510005 0x54107801d0226 0xeec295801b0cfa 0xa00cc04f0032))) (q (q (w 0x3600b800d0026 0x1baa009c1171301 0x52200bc90501ba 0x1bac3bb82e302be) (w 0x12fc19f83f10176 0x22200dc3bb0a56 0xec4035807302a6 0xbe406783930476)) (q (w 0x153c10780fd0206 0x14ac19f83f1097e 0x9cc25f86ad001a 0x6200ec04f0776) (w 0x6c00a4019801a 0x181c14e401b8d0e 0x7ec00287910b5e 0x177413b8493009a)))))) (q (q (q (q (q (w 0x153c1e482d70232 0x7426683bb0a56 0x1e340ea81d70036 0x7415884b50a56) (w 0x1dda002c00d0032 0x57c2d8801b8b82 0x5c0dc82e905ca 0x10f43298131004a)) (q (w 0x1433e86b105ae 0xaac0fe81d503ae 0x12d40e282b10f1a 0x3400e852b0032) (w 0x72c14b8746800b 0x5e00684b50572 0x6b428e890d0029 0x51c03b800d06fa))) (q (q (w 0x714158878d03aa 0x14ac0028019096a 0xc32002c00d003a 0xbdc214809d02f2) (w 0x54441e4019801a 0x5d40b981cb136a 0x340d481cd097a 0x15742118452809f)) (q (w 0x7542b7825f093e 0xf7421c804f0e8e 0x148c00e83bb0a56 0x12640a5404f801a) (w 0x1aec29181a9009e 0x1b0c0638423084a 0xd9419682ff003a 0x4d2027c3bb01ae)))) (q (q (q (w 0xc5418781fb05de 0xa142a7807385ae 0xd940de810f0226 0x13c06b82ff0776) (w 0x1400e8299000a 0x9fc0a6883c803b 0x9641a2803904ca 0xfc201cc0d903ee)) (q (w 0xd141dd826507ea 0x2cc154404f801a 0x36402780d10006 0x741a2825903ee) (w 0x642002c52b000a 0x4143fa401d83a6 0x24c4180404f80ce 0x21bc11380bd0896))) (q (q (w 0x3b408c804f1042 0x14027c687049a 0x17541148246810b 0x124c05383970ea6) (w 0x27942a282c1009a 0xb5c08c88210fea 0x22600283bb0a56 0xec10a4085810a)) (q (w 0x1bc408e810f035e 0x29c49181650fee 0x1fd44f285450176 0x14ac0c781191042) (w 0x141e482850776 0x632042c089010a 0x146402a81e100f2 0x35c1b288970de2))))) (q (q (q (q (w 0x7433e818f05fe 0x21435880050776 0x1440074055801a 0x83c00a4079823a) (w 0x1e609580790006 0xdc05585910b99 0x21c04a82c10002 0x4643fa85451042)) (q (w 0x10b403383bb0a56 0x15400283c90196 0x4740408278810b 0x253c09886ab00ee) (w 0x19411886131022 0x154033852b0d5e 0x1433e86b10376 0x21a032c00d010a))) (q (q (w 0x14033867d006a 0xe3c03c808500aa 0x19402a83bb0a56 0x1de41b7880c80cb) (w 0x1e5c0cd858f0462 0x402080ab0ea6 0x39c04380950582 0x14ac01687f50a8a)) (q (w 0x19435880670776 0x104c042800500aa 0x7fc3f9880e800b 0xc4c41d82b303be) (w 0x8c43ff87971022 0x5f448840558fea 0x1c9c08d815a80cb 0x47406a809080f3)))) (q (q (q (w 0x2041d680148103 0x1d742ad408183a2 0x10444a840858aaa 0x35c1d6807d06e6) (w 0x15a03ec00d023a 0x110a02bc06902f6 0x97c1504087836a 0x22600682f503aa)) (q (w 0xc9a048c0690005 0x8d400140938052 0x2861dd852f11aa 0xc9c04980a904d9) (w 0x2ae00681d48127 0xdf205bc00d0e8d 0x341d940bd801a 0x33600682f4818f))) (q (q (w 0x268a067c00d0869 0x3417c40d5801a 0x3fe006845e81fb 0x7f2081c00d036d) (w 0x340784105801a 0x58c096819c801b 0x43e1ff859881e3 0x21a09ac4bf04e5)) (q (w 0xefa043c4290a46 0x119436f80530a2a 0x5f417f89110293 0x546194836a8297) (w 0x224a06ac17d01a9 0x34c0014153863e 0x58e035808081a7 0xa0b9c06b0121))))))) (q (q (q (q (q (q (w 0x694275416382c6 0x71c121849900ea 0x5e6101845680eb 0x6a0bdc1a30e69) (w 0x6e01a85b10d06 0xfb434c82c70d99 0xcdc02e8358831b 0x68e34c86cc8323)) (q (w 0x63435982c70d61 0xca4133822e831b 0xec20780030336 0x279403383c90fee) (w 0x105a01dc7f5014e 0x103a0d2c1e507a2 0x29c0ff88ff0232 0x31449f828f0152))) (q (q (w 0x5fa0d3c24d0e6a 0x69c366818d0a9e 0x63400286990d46 0x10740538992835f) (w 0x27943fa804d00b6 0x1a6435181b38232 0x6be0c68005035e 0xda0dbc6990d45)) (q (w 0x1b8c2e482950f02 0x13407988c30baa 0x6dc08c86990666 0x6bc0c680050a9e) (w 0xd41a58170835f 0x1cc1268735018a 0x14358869b0a9e 0xe7c1da876080e7)))) (q (q (q (w 0xd6446383d90732 0x3843bb81ff00e2 0x1cd4062893f014e 0x25f409a856a80e3) (w 0x1c433e857305fe 0x1a6c357854f00e6 0x6bc355818d000a 0x29c062805480e3)) (q (w 0x1a6c3fa805b01ce 0x217a02ac00500ce 0xa4a039c32f0732 0x8c4188879703fe) (w 0x14358869b00e2 0x1c60d786af031a 0x222c1da867106bd 0x80446387e3145e))) (q (q (w 0xccc01a80c50dc2 0x20341048a06826b 0x27c18782f3049e 0x4d416b874905de) (w 0xccc32386b10a9e 0x4d635780050d36 0x222c1da82c904ad 0x80446386dd145e)) (q (w 0x5c619980c5127e 0x6de19986230db9 0xd1c00780570005 0xbfc0db80bb0642) (w 0x4d408985730946 0xccc3cd8613089a 0x1ac403881710cfa 0x1abc0c680050d36))))) (q (q (q (q (w 0xed415f4057835e 0x27d2089c3790f86 0x1aa41cf811301ba 0x60c039885f063e) (w 0x15c02a81f913ba 0x1ac4038844d0666 0x140d786af0d36 0x1840154055831a)) (q (w 0xa7a015c0e900ba 0x5a422c405782ea 0x26f401b4071866e 0x44e09f884080e7) (w 0xa8a039c0df00e5 0x61c48740df825e 0x166427386fc826b 0x11fc165818b0f4a))) (q (q (w 0x4fe12083330282 0x12e08b83a70095 0x45e34381ab0d61 0x5a636280050d3d) (w 0x5c635280050da1 0x60e33d80050d11 0xd5a08bc11702e1 0x52021c0e70086)) (q (w 0x1b0c0e2817d03d6 0x45e352811700aa 0x15da0c5c1970029 0x1b0c0bd868702fa) (w 0x15436181c50d62 0x14c1df417b822e 0x119436f851502ca 0x69c343817d00ca)))) (q (q (q (w 0x7143688529096a 0x5ec35883c90d86 0x78a029c055022e 0x106c3c5806713ca) (w 0x59608c81178272 0x1a94361818b00a9 0x636027805282f7 0x1aec0c6828502c9)) (q (w 0x59602986b102f6 0x93406280ed06ed 0x2bc00680a281db 0x126405d83bd04c2) (w 0xfbc1a983770006 0x61c0cd8131026e 0x10a4237857702be 0x362018067099a))) (q (q (w 0x44a051c37906ed 0x45c05180c301ba 0x1a1c00686bb0272 0x1334201874101da) (w 0x15435886c300ce 0x1aea006c16500a6 0x208408b80730866 0xa1408c87f513ca)) (q (w 0x1b0c0298055009e 0x1ac40b2800d0da2 0x6e010801a801b 0x12a010c2c70019) (w 0xba400d404b80c6 0x9dc0ec85dd05ca 0x6e08c82d7087a 0x12c09481730c39)))))) (q (q (q (q (q (w 0x1c06a84a3033e 0x71400283bb01ae 0xbfc0a4404f8a62 0x13c35384b500ca) (w 0x6c0c1853102fa 0x1aca027c169038a 0x13c029c69b000a 0x1af44dd803a809f)) (q (w 0x208408b82e30946 0xb5c359811913a6 0x740c180d7000a 0x2ec190403b809e) (w 0x1a7441083e3023a 0xbfc34d80970232 0x5a401d86a70c22 0x60c16b8795031e))) (q (q (w 0x3402a804f003a 0x10a4448403b8042 0x29420a85070a36 0x71439a84050466) (w 0x232027c4b50a52 0x19608c88c301e6 0x1aca046c2d70d56 0x5fa032c2d700ca)) (q (w 0x52c33e401b8036 0x14a425a801b009e 0xfcc04681c500ca 0xf24010800d00aa) (w 0x2dc1df401b8076 0x216423789af02ae 0x70409a86a90006 0x19f417f84a30a52)))) (q (q (q (w 0xb5c02a83f30d66 0x29404681b3031e 0xf2400d80df0ebe 0x3600680210076) (w 0x1e8402685ef1071 0x125406e85c10d92 0x2a43c7816d02d6 0xe44097824d014e)) (q (w 0x124042401b849a 0xd5c19884510756 0x4241bf823f06b6 0x16c43c785d30bae) (w 0x77c16789690046 0x1bdc329873f100e 0x26cc126812305d6 0x1e841d081008043))) (q (q (w 0x16ec4c78237084a 0x16c42c089270b3e 0x4b417681008047 0x94404d80228077) (w 0x26cc01587f7059e 0x17446d80e30042 0xec08c80e900c2 0x3402a84cd0d62)) (q (w 0x150401a89aa8043 0xec08c80a70152 0xd042e583268047 0xb9c35b804d0086) (w 0x2a413b89d301ee 0x8c01d8119014e 0xcdc01f80368057 0x16c42e5844b06fe))))) (q (q (q (q (w 0xac16789690093 0xec08c80a70152 0x11541a887fc8057 0xd2c2d2816f122a) (w 0xc0c073404f80ba 0x76413484fd009e 0xac16a80ef04ee 0x46405380a90046)) (q (w 0xcdc01b40238076 0xd04015c5cb0896 0xbb417386b701ee 0x16d201dc30f062a) (w 0x4b440040498092 0x1ac2027c2cf0092 0x133400680210046 0x169c4ba402180aa))) (q (q (w 0x95439380488047 0x8616380208093 0x274a032c75f02e2 0x25a4398827700fe) (w 0x1ac408c80350896 0x5fa03fc24d09ca 0x1940b880530036 0x3402a84cd0042)) (q (w 0x100c24386dc8037 0x4fc09386b08043 0xee027803a80cb 0x212c27f80730f85) (w 0xf1418a81d904d2 0x2a4323803b05aa 0x102411c403b8666 0x38436e835706b2)))) (q (q (q (w 0x8401d811501ba 0xccc266847f00ca 0x10942d0898e8043 0x1840c9844b09fa) (w 0x1b8407180e90186 0x17401b403b8c8e 0x16742d085750b96 0x1f0c02080f4809f)) (q (w 0x13f427f870308ae 0x106199814304da 0x194c1bc81df02d9 0x90432380c50dee) (w 0x1c0c07a845680cb 0x9bc13682db09fa 0x403083570052 0x2e2000c2410666))) (q (q (w 0x4027804105b6 0xccc1208065054a 0x46401d40018c8e 0x8426680010d62) (w 0xed442683548003 0x231c36e879909ce 0xccc062893f0402 0x5e41aa40298c8e)) (q (w 0x1e6427d83b506f6 0x191c19986dd0f86 0x1cc1a589788077 0x2a4014803b0186) (w 0xccc26680210002 0x600680550036 0x2142ab853d0815 0xc2c2eb879708a2)))))))) (q (q (q (q (q (q (w 0xcc43168969060e 0x3c442387f5066e 0x173a00dc9f100ce 0x86316826b09fa) (w 0xc2c2e58715006d 0x1fd400d875312d2 0xcc07880210216 0x6e03380e5108e)) (q (w 0x1fd400d811900a5 0xaa00dc001001a 0x19c3f985b50f16 0x3aa010c0a70152) (w 0x12ac1fc840b0b36 0x14fc23d89d3057a 0xb3c127885b05ce 0xae09983428053))) (q (q (w 0x19c07880290042 0x7403f4029814e 0x1fcc110819c803b 0x29c05480670042) (w 0x171c1cb85d08043 0x1fdc049819100e2 0x464410804d0086 0x93c34a805300ce)) (q (w 0x7401081c3059e 0xa405380a9099a 0x3402a801b0056 0x4540df401b8002) (w 0x11fc201835f0902 0x27741b3813d099a 0x76199885f069e 0x1fd420c875f0d61)))) (q (q (q (w 0xd3c4ee8367027a 0x1ca010c33310be 0xec01080a9020e 0x217c1a78367003a) (w 0x400d833313ba 0x602a84cd001a 0x3635e80050d39 0x6e35180050d9d)) (q (w 0xa9c1c480fd002d 0x5e294885907c6 0x3dc43f84511119 0x205c16e87230426) (w 0x3bc403824b0a3a 0xc3c16681ad0e26 0x5c417584cd0232 0x1b0c03b8001029e))) (q (q (w 0x7600086a50316 0x2ac00a81850d85 0x56412d84e10006 0x10dc19a813102aa) (w 0xb341c7827904fa 0x1fd40dd80a5061e 0xd2414282eb003a 0x40b886a50232)) (q (w 0x8603e8014803b 0x1a1c299804b0c36 0x7635283bb003a 0x15040d586bf05b9) (w 0xe2014c00105d6 0x89401486870a66 0x21b41388231045a 0x5c400e86cd074a))))) (q (q (q (q (w 0x7600081190d4a 0x8641aa402b824e 0xb0c17489eb0c8e 0xce06283870666) (w 0x8d400c83bd04b9 0x216429483490352 0x101200cc0011416 0xf8c42c838908de)) (q (w 0x741e480330d86 0xde266802b0da2 0x96437983d3133d 0x1bc3a940398002) (w 0x1b0c199803903ee 0x7401b86870022 0x68c000802b0da2 0x114058401d8d62))) (q (q (w 0x201c14884a7056a 0x228c47089890586 0x8c410380c505d6 0x39c01380728057) (w 0x19c4ee87f50666 0x5dc034803c804f 0x109a01bc00103ba 0xf84129828d079a)) (q (w 0x21a01cc4070a6e 0xee000814f0936 0x14d407f820b09d9 0x14a425a8381077e) (w 0xf8c42c8a0b0312 0xf6000846f013a 0xfa408d896f02b5 0x14dc17581010232)))) (q (q (q (w 0x12c0a9886a8083 0xca403589568087 0x1d405580370006 0x1dc1c782df023a) (w 0x40d4814f0692 0x107c020801c806f 0x1ef2022c01d0a6e 0x18c4d98049072a)) (q (w 0x414309812b09e2 0x127c03b82df006e 0xbac3dd83e9100e 0x153c0a783490ae2) (w 0x6a4226801d0a6e 0x11602286af0002 0x11434d841f0081 0x6ac020c01d0a6e))) (q (q (w 0x1aac0c586ae808b 0x1a6a022c041008a 0x10602080450356 0xfa42ac80790201) (w 0x11629b82eb0232 0x62c0028571006d 0x10c30e80410036 0x6a402983bb000a)) (q (w 0x40a780410036 0x79421580128087 0x242009c00110d6 0x4740408051005e) (w 0x65420a80130c22 0x10c3538119006a 0x4020801b00a6 0x1060d081aa805f)))))) (q (q (q (q (w 0x11f40504043803a 0x684355803b021a 0x133400e814f0086 0x10434d403b8002) (w 0xee017801d0076 0xbc01d869900a5 0x26142f186aa805f 0x7446c86af0352)) (q (w 0x17416985d48077 0x13407980e7003e 0x31410c80330232 0x126017803b0087) (w 0x1abc00c83230d55 0xf2401d80490d66 0x7244f04019805e 0xedc12282b70b7e))) (q (q (w 0x39c00f8641107e 0x464464897f0fce 0xee00080c50432 0x10a40da84bf08ed) (w 0xbc01d801c8093 0xc401c404f8032 0xbac46784c30952 0x31429b898505e2)) (q (w 0x25f402486aa8063 0xdb401886b30646 0x74062842d002a 0x13c01784cd0ae6) (w 0x119c2a840198032 0xa240b486fd12de 0x39c18c816702c2 0x41f380670fea)))) (q (q (q (w 0x1c9c24b88ce805f 0x812018c537139a 0xa2417b830f000e 0x39c052831902be) (w 0xf9c01880670fea 0x74216802f089a 0x113401740398002 0xbac18782d90062)) (q (w 0x7421680390036 0xc2c3c3828a805f 0x19c0b3894f0612 0x1a6a018c1190d56) (w 0x46400e80310316 0xbe01781190d5e 0xb3403b881304f1 0x40178231062a))) (q (q (w 0x238403b82048063 0x2044098800100a6 0xbc11880310232 0xbe00c82850376) (w 0x1aaa015c02b00d9 0x12d415d403192ca 0x423786b30a52 0x464018846f0bc6)) (w 0x23c08c86af011e 0xbc04781190056 0xcc019003a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53),(1,9798992004),(2,2089175),(3,17047003262),(5,125358822285364),(6,125352782102614),(7,1687685),(8,127008962437172),(9,6509699078),(10,206),(11,9408924972111030304808),(12,1876023),(13,131949851967574),(14,1876092),(15,2147663877),(16,132505581052049),(17,119989688080933178652819462),(19,463925743039356960),(20,38387970074254844163899436),(21,4612194977967677825065),(22,12281348129),(25,4649083966364431605815),(26,3691249671),(27,633902075796026827051755511848),(29,563012082338553911),(30,631422266339602925634769100841),(31,56631627087879),(32,572025879736885303),(33,4649083963065225371688),(34,4686036006254808588328),(37,1108003719926784017),(38,6510190624),(41,8456503382),(43,74355948497810652570968104),(45,47831507533831),(52,79723788034088),(55,824206565195546665),(59,1220660),(61,1148544910317723688),(64,132500883046440),(68,9076626847213527859350),(69,34088551710742),(76,3505268729207736336405),(79,56629546836000),(86,10000425012),(89,10000310324),(90,1220742),(94,12685000756),(99,101167016558644),(100,1918646052142645919750),(101,1026874047126208553),(102,12819292332),(103,140199410892852),(105,100615448576132),(108,968374534258720808),(121,53332153065504),(123,33851730937318615227187209),(125,309515537449040839474745253906),(126,17114325164),(128,6510067760),(129,472950223541218124266982146088),(135,314466089934844941142948429868),(141,572025878662987793),(143,38388006963242143821783062),(144,824227458869207081),(146,69825498636320),(147,8523620439),(149,1179681),(160,572025879065714767),(162,4612194978517433614377),(163,95118829191208),(166,90718635196456),(168,1130529415048102021),(173,314473646348316744244521140240),(174,1026915284114505769),(177,1085447784277000232),(180,126452293746774),(183,10846928735012546469894),(184,8456732758),(185,80274080735272),(186,100617059360808),(190,127005875298344),(193,100064014549046),(197,132506655170775),(210,53332690001937),(213,69825834262583),(214,846774597487591476),(216,56630687752199),(221,12416630825),(226,132506789404712),(243,30239724142614),(244,8855216366086781993000),(246,9002839868169843277876),(249,125352849317984),(251,101717106917416),(262,53332152868905),(264,2555893129225812748660907943755817),(273,68723436609568),(277,8388976657),(286,8449437548705657290792),(290,47834259382294),(292,391851654649405462),(300,12282388532),(306,74357940746170611323273268),(312,4685981953712290398240),(315,6510051376),(316,846777896022474804),(317,9002857885867223318580),(318,9002857885867223187508),(319,9002839868169239298100),(320,9002857882567748780084),(321,101166680678452),(323,463924644199129120),(333,9408924972660919164967),(338,38085775508339036284182582),(342,4169369527510876241969),(346,33539064520726),(361,119989651124386389173518340),(366,4575067281746565644332),(368,1031422182813761588),(377,4648863265240792809516),(381,1783487581355958304),(386,77078245480485829243027542),(401,567510184340676663),(413,60480052453383),(418,2007092),(426,311994743918447590107106361362),(453,9076626847213594787892),(455,14429610036),(465,53331481591825),(494,140200551833772),(495,47832917008416),(496,38388006967739144835907630),(499,68722496970784),(510,1130506872912248884),(514,77077913376038259933241399),(535,77077913330979720786182196),(539,1112492474402766900),(549,222652312633348),(563,69827377618952),(581,1824027674583597088),(593,1499283),(680,33854018585804027250196524),(709,3252501),(714,3252503),(715,688378080897308045903734677522),(716,3320765255823988736044),(726,14646976032994075500562),(728,217707194990636),(730,222105241501740),(735,222657145061452),(738,62129789599789),(771,6510329873),(795,828762948495523990),(800,47832446869511),(803,6912925715),(819,250093509938992619872183500836),(844,925793),(859,222109872152620),(886,8523849788),(894,69827377872958),(909,56631627382820),(915,69827377455136),(918,68727664844845),(929,8855464076159572877366),(930,7584096288),(937,4698177577),(971,3221561382),(987,51682885427238),(995,4095641094161963606038),(1017,31131979875570177766735876),(1018,2751725588),(1023,62126433837088),(1027,4161200147),(1029,55617340012335922936791142),(1030,8389492795),(1031,30829748465705265861550086),(1034,508962289739964424),(1035,69822679752751),(1040,2751725590),(1043,572025879736918076),(1047,441397847553171511),(1048,1024059),(1053,26391030702085),(1055,234198726703366148),(1064,69825297080375),(1072,572024229395554336),(1078,62128917299232),(1080,55528558764037),(1082,609121814252370929357655711752),(1090,6778568709),(1092,9003038047446651535492),(1100,563012082606932016),(1105,69826370789398),(1121,53332421566496),(1124,6509740052),(1126,9445881521099733852350),(1127,69827377741879),(1143,1148518522240155798),(1157,8523251547150365376678),(1178,572024230469533775),(1181,549493036112060435),(1219,100615448461408),(1220,69825095983126),(1222,572024230469533743),(1224,1148518522240155671),(1229,180241),(1232,1040432131183337622),(1254,69822142816288),(1260,55531914207237),(1301,69827377897573),(1302,62128917274711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2738436 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xda017c0010191 0x1d1434240318316 0x218408d860d0062 0x153c33e85710232) (w 0x640c1867b0a6e 0xcec0b74031803a 0x16fc1aa85a908b2 0xccc323809f1186)) (q (w 0xf2434280170d02 0x4640928689009a 0x541b686990cfa 0x5e00c80310cfa) (w 0x2734393810f0839 0x119c08c804d07ce 0x19f400b818300ce 0x1a02018c019003a))) (q (q (w 0x10b408c803d004e 0x1a1201bc01d0792 0x49c3448037028a 0x19f4018801d002e) (w 0x8f200bc0010032 0xc600081f700ee 0x2542c585950b2d 0x273439380e70b62)) (q (w 0x19c01687f507ce 0xc400e80378002 0x84025861c8073 0x861dd80050a66) (w 0x85c00181510609 0x14b406788ef0302 0x33401086a707e6 0x96417080530946)))) (q (q (q (w 0xb407380bb00ee 0x5c01880670072 0x1fca010c0010032 0x1e5c41d82d1012a) (w 0x4843fa87ff01ce 0x5a400d802d0462 0x740338021006e 0x6400b80310022)) (q (w 0xf4420e40198002 0xb4073806f0ea6 0x9c355800100ce 0x10b40088001005a) (w 0x400b80310032 0x5e11585988023 0x9ea00cc05f01d1 0x413f401d8002))) (q (q (w 0x9e00082828043 0xa02018c00104f9 0x413c40398002 0x1260008076807b) (w 0x2ca027c0010159 0x41a240518002 0x176000825880ab 0x2f202fc00104c9)) (q (w 0x40f640618002 0x196000838a80c7 0x16b2035c001071d 0x4005406d8002) (w 0x1be00082dc8017 0x32a038c001107d 0x406340738002 0x1de000842e80eb))))) (q (q (q (q (w 0x10da03cc001019d 0x41fe407d8002 0x216000814c80ff 0x7da016c0010059) (w 0x40a340878002 0x23e00081ac811b 0x512048c00101b1 0x1a404040018002)) (q (w 0x214404c882e80d3 0x3a40268425050e 0x1aec07b81ab00de 0x201c40b81db008a) (w 0x4640398101061e 0x1ada022c01105d6 0x46c0ad83130916 0x134393872d10c2))) (q (q (w 0x19fc343806f8a6e 0x4408c8073008a 0x13424585b4808b 0x3a4012871a8127) (w 0x10944ec80f7064a 0x16d41bd844b0aa2 0x1ac439388cf0dfa 0x22c40b81db0182)) (q (w 0xbac4038313061e 0x58a012c0110d52 0x1ae035806980d2 0x1ac376830b01f5) (w 0x4ac35885370e5a 0x1abc1758807004a 0x114354867d0d36 0x1c9c04940258022)))) (q (q (q (w 0xb34024803c808b 0x224171830f011a 0x1cc04380650542 0x14cc016805d01ae) (w 0x214010403d8022 0x92028c05500a2 0x1bc352403d807a 0xb401e869d00e6)) (q (w 0x17a01ec011004a 0x144001804f01a2 0x15402e80870122 0xdc35840038a66) (w 0xa1401e869b0006 0x1040144025804a 0xa402286868053 0x21b4138822d044a))) (q (q (w 0x7cc0128119074a 0x21d2014c011004a 0x174189806701ae 0x8c401680030a66) (w 0xe01280290006 0xc34e8a2b0d49 0x18da001c011004a 0x1d4012c08702ea)) (q (w 0xde09380028053 0x222201ec06302b9 0x4435d40418a3e 0x13e01b86b0808b) (w 0x228c12487c7023d 0xdc35480c505d6 0xa202fc0110006 0x1740438051130e)))))) (q (q (q (q (q (w 0xed43334029806e 0x1b409d88710a02 0x24ec07140638896 0x50403180bf076e) (w 0x16c42da805b084a 0x1aa429b872d139a 0xdc33e802d0e4e 0x2082031c0110006)) (q (w 0xbc00c4065817e 0x18c40780650896 0xa44e6805b0b6a 0x17c33e802d0e4e) (w 0x13c29b86a90e5a 0x660088003006e 0x3144c482b507c1 0x12144c68827126a))) (q (q (w 0xdc35480190006 0x17e008804f0a6e 0x4c40cc805b101d 0x18c090880d005a) (w 0x174014808f0462 0x124166805f0cfa 0x14dc0018827131a 0x1aa40278019090a)) (q (w 0x92001c011006e 0x14403a84a301a6 0x8200cc08700ba 0x5a012c011007a) (w 0xedc30a82450746 0x16432080710102 0x79c0738223003e 0x31408c88c31192)))) (q (q (q (w 0xc8c0018011001a 0x5e0018011001a 0x5c35c803b0645 0x4433f800d008a) (w 0xc0b8400d8006 0x221403888c8802f 0x31419983230c8e 0x3400b86870362)) (q (w 0x1ac00d40178006 0xc00286990c3a 0x20434c801a8053 0xfcc308800b02e6) (w 0x46401f80130052 0x14c0088003001a 0xec019401b8006 0xce00183230006))) (q (q (w 0xa94199802305f5 0xc0198119007e 0x3400b80330cfa 0xbf402b400d8036) (w 0x5e296808700ba 0x1d2006c0190019 0x5e00b808700ba 0x14bc029804b0051)) (q (w 0x1a9c1dd800d0d8a 0xec02140198006 0x1b44359801b8006 0x6600186890032) (w 0x1ec04081e900f1 0x1844011c11d02e6 0x46400580350026 0x340b4869b07e6))))) (q (q (q (q (w 0x19ec0018011000a 0x1aaa009c019000a 0xf62014c6c30036 0x10141fd87b70536) (w 0x1712019c0c5038a 0x17e42d883a50966 0x6c17282d30d9a 0x3cc1ef81e7003e)) (q (w 0xc0628119006a 0x2c01186128037 0x6400283f31336 0xa4019801b0022) (w 0x4c0628019001a 0x18340d286068037 0x441f9800b00d2 0x226200fc0050cfa))) (q (q (w 0x3cc02683a5055a 0x203433e8119145a 0x4c00f86850e86 0x6c00c86870cfe) (w 0x5c36240138022 0xb3404740178006 0x38c1878007014a 0x242c17180bb005a)) (q (w 0x21c02e817d1016 0xc009800d002e 0x40c02380b48033 0x154046801d0042) (w 0x202c485801907ba 0x174006801702fa 0x360018013010e 0x1acc009c20d00e5)))) (q (q (q (w 0x4400680030d12 0x1b144d08060802f 0x29405d82a50072 0x15407480e70da2) (w 0x19c02e82850d7a 0x340018073005a 0x1c35980170022 0x10401240078006)) (q (w 0x5e006801100aa 0xc404180f90221 0x105407e807700f2 0x24007802701b6) (w 0x2c02a8049002e 0x141f981bb0022 0xba002c007001a 0x39c04a807300b6))) (q (q (w 0x4400687f500ce 0x2441886b08013 0xe4166830f05e6 0x66c11382210262) (w 0x2ec477815f0f2e 0x1543fa80a501ce 0x1741428067000e 0xc0068005005a)) (q (w 0x1400986ae800b 0x2642003c011001a 0x1b3c00480e702be 0x464033868500ba) (w 0x3400286af000e 0x1f446640058006 0xb8c052801500fe 0x3140718573059a))))))) (q (q (q (w 0x1cc08c82770202 0x440dd8231099a 0xac3584007801a 0xc006800700a6) (w 0x1a1c0008182800f 0xc00680070cfa 0x1cc00086d0800f 0x1acc008800d0006)) (q (w 0x4403980528013 0x1aa2005c003001a 0xa1400081210422 0x1ffc11883130566) (w 0xc006800b005a 0xc00440018022 0x19c40a80048007 0x2602286b1001a))) (w 0x240018001000d 0xa 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  intro h12 h14 h15 h28 h32 h33 h36 h44 h52 h53 h58 h59 h60 h64 h76 h78 h79 h96 h100 h106 h110 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u109 := (R u110 (R u106 (R u78 Z2362 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2368 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2373 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2374 78) 106) 110)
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
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2738436 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1141 21),Z2387,Z3866⟩,⟨(R u79 Z343 79),Z1339,(R u101 (R u85 Z2746 85) 101),Z4058⟩,⟨(R u79 Z766 79),(R u79 Z1599 79),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u79 Z766 79)⟩,⟨Z979,(R u101 Z1985 101),Z3325,Z979⟩⟩,⟨⟨(R u1 Z38 1),(R u32 Z1187 32),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3982⟩,⟨(R u65 Z441 65),Z1390,Z2811,Z4128⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1724 36),(R u121 Z2945 121),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1016,Z2025,Z3495,Z1016⟩⟩,⟨⟨(R u1 Z102 1),Z1221,Z2588,Z4008⟩,⟨(R u12 Z520 12),(R u85 Z1482 85),Z2850,Z4150⟩,⟨Z904,Z1809,(R Z3129 u53 53),Z904⟩,⟨(R u21 Z1046 21),(R u106 Z2152 106),Z3598,(R u21 Z1046 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u121 Z1277 121),Z2639,(R Z4032 u126 126)⟩,⟨(R u12 Z576 12),(R u78 Z1543 78),Z2894,(R u12 Z576 12)⟩,⟨Z941,(R u101 Z1894 101),Z3251,Z941⟩,⟨(R u21 Z1083 21),Z2206,Z3703,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1154 u151 151),Z2399,Z3900⟩,⟨Z400,Z1358,Z2766,Z4064⟩,⟨(R u79 Z772 79),(R u32 Z1614 32),(R u121 Z2933 121),(R u79 Z772 79)⟩,⟨Z983,(R u101 Z1995 101),Z3412,Z983⟩⟩,⟨⟨(R u1 Z45 1),Z1195,(R u121 Z2516 121),Z3986⟩,⟨(R u12 Z473 12),Z1422,Z2815,(R Z4133 u112 112)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u106 Z1758 106),(R u121 Z3036 121),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1026,(R u36 Z2030 36),Z3505,Z1026⟩⟩,⟨⟨(R u65 Z117 65),(R Z1230 u96 96),Z2592,(R Z4014 u126 126)⟩,⟨Z532,(R u85 Z1493 85),Z2856,(R Z4159 u126 126)⟩,⟨Z921,(R Z1813 u100 100),(R (R (R Z3180 u58 58) u64 64) u190 190),Z921⟩,⟨(R u85 Z1062 85),Z2170,Z3635,(R u85 Z1062 85)⟩⟩,⟨⟨Z173,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2644,Z4040⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u32 Z1558 32),Z2906,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z946,(R u37 Z1908 37),Z3260,Z946⟩,⟨(R u85 Z1104 85),Z2218,Z3757,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1159 85),(R u79 Z2426 79),Z3908⟩,⟨Z404,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2770,Z4090⟩,⟨(R u79 Z776 79),(R (R (R u32 Z1630 32) u64 64) u160 160),(R u121 Z2937 121),(R u79 Z776 79)⟩,⟨Z990,(R u101 Z2000 101),Z3420,Z990⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1200 32),Z2551,Z3998⟩,⟨(R u106 Z495 106),Z1447,(R Z2830 u53 53),(R (R Z4139 u112 112) u126 126)⟩,⟨Z883,(R u36 Z1771 36),(R u121 Z3040 121),Z883⟩,⟨Z1032,(R (R (R Z2063 u100 100) u102 102) u112 112),Z3521,Z1032⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1245 57),Z2613,Z4018⟩,⟨Z554,(R u32 Z1504 32),Z2863,(R Z4167 u126 126)⟩,⟨Z925,(R u36 Z1825 36),Z3226,Z925⟩,⟨(R u85 Z1069 85),Z2188,Z3661,(R u85 Z1069 85)⟩⟩,⟨⟨(R u78 Z284 78),Z1316,Z2677,Z4045⟩,⟨(R u78 Z650 78),Z1571,Z2910,(R u78 Z650 78)⟩,⟨Z959,(R u37 Z1960 37),(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126),Z959⟩,⟨(R u85 Z1109 85),Z2222,Z3816,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1170 85),Z2444,Z3913⟩,⟨(R u1 Z415 1),Z1384,Z2792,Z4102⟩,⟨(R u32 (R u12 Z796 12) 32),(R u101 (R u65 Z1698 65) 101),(R u121 Z2941 121),(R u32 (R u12 Z796 12) 32)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u36 Z2017 36),Z3428,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z87,Z1214,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4002⟩,⟨(R u106 Z505 106),(R u21 Z1458 21),Z2839,Z4144⟩,⟨Z898,Z1782,(R u57 Z3111 57),Z898⟩,⟨Z1037,(R (R Z2086 u33 33) u42 42),Z3545,Z1037⟩⟩,⟨⟨Z141,(R u121 Z1265 121),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4026⟩,⟨Z558,(R u32 Z1515 32),(R (R (R Z2885 u52 52) u64 64) u184 184),Z558⟩,⟨Z929,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R (R Z3234 u59 59) u64 64) u191 191),Z929⟩,⟨(R u21 Z1077 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3668,(R u21 Z1077 21)⟩⟩,⟨⟨Z332,Z1335,(R (R Z2698 u100 100) u124 124),Z4052⟩,⟨(R u110 (R u78 Z707 78) 110),(R u79 Z1595 79),(R u57 Z2925 57),(R u110 (R u78 Z707 78) 110)⟩,⟨Z969,(R u37 Z1971 37),Z3319,Z969⟩,⟨(R u21 Z1130 21),(R u37 Z2291 37),Z3821,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1142 21),Z2388,Z3868⟩,⟨(R u79 Z346 79),Z1340,Z2753,Z4060⟩,⟨(R u79 Z767 79),(R Z1601 u96 96),(R u121 Z2930 121),(R u79 Z767 79)⟩,⟨Z980,(R u101 Z1986 101),Z3326,Z980⟩⟩,⟨⟨(R u1 Z39 1),Z1189,Z2488,Z3983⟩,⟨Z455,Z1391,Z2812,Z4129⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1725 36),(R u121 (R u106 Z2980 106) 121),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1019,Z2026,Z3496,Z1019⟩⟩,⟨⟨(R u1 Z103 1),Z1224,Z2589,Z4009⟩,⟨(R u12 Z521 12),(R u85 Z1487 85),Z2851,(R Z4152 u126 126)⟩,⟨Z906,Z1810,(R u121 Z3144 121),Z906⟩,⟨(R u21 Z1050 21),(R u110 (R u106 Z2154 106) 110),Z3610,(R u21 Z1050 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u121 Z1280 121),Z2641,Z4033⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1553,Z2896,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z943,(R u101 Z1896 101),Z3252,Z943⟩,⟨(R u21 Z1084 21),Z2207,Z3752,(R u21 Z1084 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1156 85),(R Z2404 u15 15),Z3901⟩,⟨Z401,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2767,Z4084⟩,⟨(R u79 Z773 79),(R u32 Z1620 32),(R u121 Z2934 121),(R u79 Z773 79)⟩,⟨Z984,(R u101 Z1996 101),Z3415,Z984⟩⟩,⟨⟨(R u65 Z63 65),(R u32 Z1196 32),Z2537,Z3990⟩,⟨(R (R Z484 u14 14) u42 42),(R (R (R Z1443 u76 76) u96 96) u124 124),Z2823,(R Z4134 u112 112)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1761 u100 100) u102 102),(R u121 Z3037 121),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1027,Z2035,Z3506,Z1027⟩⟩,⟨⟨(R u65 Z118 65),Z1235,Z2593,Z4015⟩,⟨(R Z538 u15 15),Z1496,Z2858,Z4161⟩,⟨Z922,(R Z1814 u100 100),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),Z922⟩,⟨(R u85 Z1064 85),Z2181,Z3639,(R u85 Z1064 85)⟩⟩,⟨⟨Z179,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2645,(R Z4041 u112 112)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u32 Z1560 32),Z2907,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z954,(R u37 Z1911 37),Z3261,Z954⟩,⟨(R u85 Z1106 85),Z2219,Z3773,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1166 85),(R u79 Z2427 79),(R Z3909 u112 112)⟩,⟨Z405,Z1373,Z2771,Z4094⟩,⟨Z777,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u121 Z2938 121),Z777⟩,⟨Z992,Z2009,Z3422,Z992⟩⟩,⟨⟨(R u65 Z68 65),Z1201,Z2560,(R Z3999 u112 112)⟩,⟨(R u78 Z502 78),(R u21 Z1449 21),(R Z2832 u53 53),(R Z4140 u112 112)⟩,⟨Z894,(R u36 Z1773 36),(R u121 Z3041 121),Z894⟩,⟨Z1033,Z2064,Z3522,Z1033⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1248 57),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4021⟩,⟨(R u79 Z555 79),Z1507,(R (R (R Z2880 u52 52) u64 64) u184 184),(R u79 Z555 79)⟩,⟨Z926,(R u36 Z1831 36),Z3231,Z926⟩,⟨(R u85 Z1073 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3663,(R u85 Z1073 85)⟩⟩,⟨⟨Z285,Z1325,Z2680,Z4046⟩,⟨(R u79 Z656 79),(R Z1579 u15 15),Z2911,(R u79 Z656 79)⟩,⟨Z962,(R u37 Z1961 37),(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),Z962⟩,⟨(R u85 Z1111 85),(R (R (R (R Z2274 u76 76) u100 100) u112 112) u124 124),Z3817,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1171 85),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),(R Z3916 u126 126)⟩,⟨(R u1 Z421 1),Z1387,(R (R Z2803 u102 102) u126 126),(R Z4124 u112 112)⟩,⟨(R u32 Z797 32),(R u101 (R u65 Z1703 65) 101),(R u121 Z2942 121),(R u32 Z797 32)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2019,Z3443,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z88,Z1215,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4003⟩,⟨Z512,(R u21 Z1462 21),Z2840,(R Z4146 u126 126)⟩,⟨Z899,Z1785,(R u57 Z3112 57),Z899⟩,⟨Z1038,(R u121 (R u106 Z2093 106) 121),Z3546,Z1038⟩⟩,⟨⟨(R u12 Z149 12),(R u121 Z1268 121),Z2626,Z4027⟩,⟨(R Z562 u76 76),Z1518,Z2887,(R Z562 u76 76)⟩,⟨Z930,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R (R Z3236 u59 59) u64 64) u191 191),Z930⟩,⟨(R u21 Z1078 21),Z2201,Z3670,(R u21 Z1078 21)⟩⟩,⟨⟨(R u79 Z334 79),Z1336,(R u101 (R u85 Z2736 85) 101),Z4055⟩,⟨(R u78 Z718 78),(R u79 Z1596 79),(R u57 Z2926 57),(R u78 Z718 78)⟩,⟨Z970,(R u37 Z1972 37),Z3321,Z970⟩,⟨(R u21 Z1131 21),Z2382,Z3823,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1143 21),Z2390,Z3870⟩,⟨(R Z379 u136 136),Z1341,Z2764,Z4061⟩,⟨(R u79 Z769 79),(R u32 Z1608 32),(R u121 Z2931 121),(R u79 Z769 79)⟩,⟨Z981,(R u101 Z1987 101),Z3327,Z981⟩⟩,⟨⟨(R u1 Z43 1),(R u32 Z1191 32),(R u57 Z2490 57),Z3984⟩,⟨Z459,Z1392,Z2813,(R Z4131 u126 126)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1728 36),(R u121 Z2981 121),(R u21 (R u1 Z847 1) 21)⟩,⟨Z1022,(R u36 Z2028 36),Z3500,Z1022⟩⟩,⟨⟨(R u1 Z104 1),Z1227,Z2590,Z4010⟩,⟨(R u12 Z522 12),(R u85 Z1488 85),Z2852,Z4153⟩,⟨Z908,Z1811,Z3167,Z908⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u110 (R u106 Z2156 106) 110),Z3613,(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨(R u36 Z160 36),Z1288,Z2642,Z4034⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u32 Z1554 32),Z2902,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z944,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u109 109),Z3258,Z944⟩,⟨(R u21 Z1085 21),Z2214,Z3755,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1157 85),(R Z2406 u15 15),Z3902⟩,⟨Z402,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2768,(R Z4086 u112 112)⟩,⟨(R u79 Z774 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u121 Z2935 121),(R u79 Z774 79)⟩,⟨Z985,(R u101 Z1997 101),Z3417,Z985⟩⟩,⟨⟨(R u65 Z64 65),(R u32 Z1197 32),Z2541,Z3992⟩,⟨(R u78 Z491 78),(R (R (R Z1445 u76 76) u96 96) u124 124),Z2824,(R Z4136 u112 112)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,(R u121 Z3038 121),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1030,Z2047,Z3517,Z1030⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1239 57),Z2594,Z4016⟩,⟨(R u79 Z550 79),Z1500,Z2859,(R Z4163 u126 126)⟩,⟨Z923,(R u36 Z1819 36),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z923⟩,⟨(R u85 Z1066 85),Z2183,Z3641,(R u85 Z1066 85)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2646,Z4042⟩,⟨(R u79 (R u78 Z645 78) 79),(R u32 Z1562 32),Z2908,(R u79 (R u78 Z645 78) 79)⟩,⟨Z956,Z1958,Z3262,Z956⟩,⟨(R u85 Z1107 85),Z2220,Z3810,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1167 85),(R u79 Z2428 79),Z3910⟩,⟨(R u1 Z408 1),Z1375,(R Z2776 u53 53),Z4096⟩,⟨(R u32 (R u12 Z794 12) 32),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u121 Z2939 121),(R u32 (R u12 Z794 12) 32)⟩,⟨Z995,Z2011,Z3425,Z995⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1202 32),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z4000 u112 112)⟩,⟨(R u106 (R u78 Z503 78) 106),(R u21 Z1452 21),Z2837,Z4141⟩,⟨Z896,(R u36 Z1774 36),Z3105,Z896⟩,⟨Z1035,(R u57 Z2076 57),Z3524,Z1035⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1251 57),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4024⟩,⟨(R u79 Z556 79),(R u32 Z1511 32),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u79 Z556 79)⟩,⟨Z927,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R Z3232 u59 59) u64 64) u191 191),Z927⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3665,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u78 Z287 78),Z1328,Z2686,(R Z4048 u126 126)⟩,⟨(R u78 Z703 78),(R u79 Z1591 79),(R u57 Z2923 57),(R u78 Z703 78)⟩,⟨Z967,(R u37 Z1969 37),Z3317,Z967⟩,⟨Z1128,(R u37 Z2287 37),Z3818,Z1128⟩⟩⟩,⟨⟨⟨Z35,Z1180,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3917⟩,⟨(R u65 Z434 65),Z1388,(R (R Z2804 u102 102) u126 126),Z4125⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 (R u65 Z1704 65) 101),(R u121 Z2943 121),(R u79 (R u78 Z805 78) 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u36 Z2022 36),Z3488,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z91 1),Z1218,Z2583,Z4004⟩,⟨(R u12 Z515 12),(R Z1470 u157 157),Z2841,Z4147⟩,⟨Z901,(R Z1791 u33 33),(R u57 Z3117 57),Z901⟩,⟨Z1039,(R u121 (R u106 Z2100 106) 121),Z3557,Z1039⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u121 Z1271 121),Z2628,Z4029⟩,⟨(R u12 Z566 12),(R Z1525 u14 14),Z2889,(R u12 Z566 12)⟩,⟨Z932,(R u37 Z1875 37),Z3239,Z932⟩,⟨(R u21 Z1080 21),Z2204,Z3689,(R u21 Z1080 21)⟩⟩,⟨⟨(R u79 Z335 79),Z1337,(R u101 (R u85 Z2742 85) 101),(R Z4056 u112 112)⟩,⟨(R u79 Z756 79),Z1597,(R u57 Z2927 57),(R u79 Z756 79)⟩,⟨Z971,(R u37 Z1974 37),Z3322,Z971⟩,⟨(R u21 Z1133 21),Z2383,Z3825,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u21 Z1144 21),Z2394,Z3899⟩,⟨Z391,Z1355,Z2765,(R Z4063 u126 126)⟩,⟨(R u79 Z770 79),(R u32 Z1609 32),(R u121 Z2932 121),(R u79 Z770 79)⟩,⟨Z982,(R u101 Z1988 101),Z3328,Z982⟩⟩,⟨⟨(R u1 Z44 1),(R u32 Z1193 32),(R (R Z2511 u33 33) u53 53),Z3985⟩,⟨(R u12 Z462 12),Z1393,Z2814,Z4132⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1737 u33 33) u42 42),(R u121 (R u106 Z2982 106) 121),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1024,(R u36 Z2029 36),Z3501,Z1024⟩⟩,⟨⟨(R u65 Z116 65),(R Z1229 u96 96),Z2591,(R Z4013 u126 126)⟩,⟨Z528,(R u85 Z1490 85),Z2855,Z4155⟩,⟨Z920,(R Z1812 u100 100),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z920⟩,⟨(R u85 Z1060 85),(R u106 Z2167 106),Z3632,(R u85 Z1060 85)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1305,Z2643,Z4037⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u32 Z1557 32),Z2903,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z945,(R u37 Z1906 37),Z3259,Z945⟩,⟨(R u85 Z1103 85),Z2217,Z3756,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1158 85),(R Z2408 u15 15),Z3905⟩,⟨Z403,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2769,Z4088⟩,⟨(R u79 Z775 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u121 Z2936 121),(R u79 Z775 79)⟩,⟨Z989,(R u101 Z1998 101),Z3418,Z989⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1199 32),Z2548,Z3997⟩,⟨(R u106 (R u78 Z492 78) 106),(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z2829 u53 53),(R Z4137 u112 112)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1770 36),(R u121 Z3039 121),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1031,(R (R (R Z2058 u100 100) u102 102) u112 112),Z3519,Z1031⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1242 57),Z2610,Z4017⟩,⟨(R u79 Z551 79),(R u32 Z1501 32),Z2862,Z4164⟩,⟨Z924,(R u36 Z1822 36),Z3211,Z924⟩,⟨(R u85 Z1068 85),Z2185,Z3649,(R u85 Z1068 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2674,Z4043⟩,⟨(R u79 (R u78 Z647 78) 79),Z1566,Z2909,(R u79 (R u78 Z647 78) 79)⟩,⟨Z957,(R u37 Z1959 37),Z3263,Z957⟩,⟨(R u85 Z1108 85),Z2221,Z3813,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1168 85),(R (R Z2429 u109 109) u112 112),Z3911⟩,⟨(R u1 Z414 1),Z1377,(R Z2777 u53 53),(R Z4100 u126 126)⟩,⟨(R u12 Z795 12),(R u101 (R u65 Z1692 65) 101),(R u121 Z2940 121),(R u12 Z795 12)⟩,⟨Z1001,(R u36 Z2016 36),Z3427,Z1001⟩⟩,⟨⟨(R u65 Z71 65),Z1205,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4001⟩,⟨(R u106 (R u78 Z504 78) 106),(R u21 Z1456 21),Z2838,Z4143⟩,⟨Z897,(R u36 Z1775 36),(R u57 Z3106 57),Z897⟩,⟨Z1036,(R u57 Z2080 57),Z3525,Z1036⟩⟩,⟨⟨Z139,Z1256,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4025 u112 112)⟩,⟨(R u79 Z557 79),(R u32 Z1513 32),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u79 Z557 79)⟩,⟨Z928,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R (R Z3233 u59 59) u64 64) u191 191),Z928⟩,⟨Z1076,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3666,Z1076⟩⟩,⟨⟨(R u79 Z331 79),Z1331,(R (R Z2697 u100 100) u124 124),Z4049⟩,⟨(R u110 (R u78 Z706 78) 110),Z1592,(R u57 Z2924 57),(R u110 (R u78 Z706 78) 110)⟩,⟨Z968,(R u37 Z1970 37),Z3318,Z968⟩,⟨Z1129,(R u37 Z2290 37),Z3820,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1182,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3981⟩,⟨(R u65 Z437 65),Z1389,Z2806,Z4126⟩,⟨Z830,Z1712,(R u121 Z2944 121),Z830⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u36 Z2023 36),Z3491,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z92 1),Z1220,Z2586,Z4006⟩,⟨(R u12 Z516 12),(R u85 Z1475 85),Z2849,Z4149⟩,⟨Z903,Z1808,(R u57 Z3118 57),Z903⟩,⟨Z1040,(R u121 Z2106 121),Z3560,Z1040⟩⟩,⟨⟨(R u12 Z155 12),(R u121 Z1274 121),Z2630,Z4030⟩,⟨(R u12 Z567 12),(R u78 Z1532 78),Z2890,(R u12 Z567 12)⟩,⟨Z936,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3242,Z936⟩,⟨(R u21 Z1081 21),Z2205,Z3694,(R u21 Z1081 21)⟩⟩,⟨⟨Z336,Z1338,(R u101 (R u85 Z2745 85) 101),Z4057⟩,⟨(R u79 Z760 79),(R u79 Z1598 79),(R u57 Z2928 57),(R u79 Z760 79)⟩,⟨Z972,(R Z1983 u167 167),Z3323,Z972⟩,⟨(R u21 Z1140 21),Z2385,Z3854,(R u21 Z1140 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
