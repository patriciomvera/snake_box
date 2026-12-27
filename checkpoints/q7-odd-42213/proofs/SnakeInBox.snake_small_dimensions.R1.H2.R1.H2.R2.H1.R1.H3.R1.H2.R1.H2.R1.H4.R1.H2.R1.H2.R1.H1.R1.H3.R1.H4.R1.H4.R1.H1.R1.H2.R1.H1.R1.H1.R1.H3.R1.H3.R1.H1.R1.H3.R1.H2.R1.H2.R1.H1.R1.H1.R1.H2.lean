import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 1433763) (lf 15101206735) (lf 1153061708850118846)) (node (lf 112711552868493) (lf 92484965266054652776169490) (lf 1567305453124927564) (lf 3342663)) (node (lf 14497022100) (lf 16980091067) (lf 61029808365607) (lf 14228414548)) (node (lf 125906229436549) (lf 127007486173319) (lf 1153052362330144976) (lf 16913186902))) (node (node (lf 873787397950718084) (lf 15906250925) (lf 14430134419) (lf 3350935)) (node (lf 792713258540826760) (lf 99517816152213) (lf 16980353237) (lf 3277151)) (node (lf 14832328853) (lf 17114325179) (lf 9076870067985174806694) (lf 100066832859176)) (node (lf 88859811120685952352403462) (lf 1695949) (lf 2023603) (lf 17047715966))) (node (node (lf 13221798021) (lf 4058562945784431820814) (lf 1761367) (lf 3326235)) (node (lf 1220629) (lf 105015777091751) (lf 53332689952801) (lf 3285391)) (node (lf 6509830161) (lf 1630403) (lf 15906676909) (lf 126455917625396)) (node (lf 26940786663461) (lf 6241755149) (lf 8523833435) (lf 26940786663461))) (node (node (lf 1122313) (lf 3288670225) (lf 15101272279) (lf 3162411)) (node (lf 14295670933) (lf 8254906427) (lf 1876069) (lf 117657408552976)) (node (lf 55528088969221) (lf 125908377182341) (lf 16040911055) (lf 15302418532)) (node (lf 128104984289445) (lf 4058707078566841466894) (lf 1153060609606779068) (lf 128104984289445)))) (node (node (node (lf 286727) (lf 1925307) (lf 15101206673) (lf 17249067233)) (node (lf 918828891648401540) (lf 12550856883) (lf 15101305051) (lf 3260747)) (node (lf 155035032051730) (lf 16980091053) (lf 60480052543526) (lf 15033720928)) (node (lf 8412526040113556504708) (lf 5436399685) (lf 1153052362061512880) (lf 15772418144))) (node (node (lf 4630585349) (lf 12684992653) (lf 51132995625029) (lf 3227925)) (node (lf 936845489248239752) (lf 846777897163571348) (lf 69825498701915) (lf 3162467)) (node (lf 14832279693) (lf 17114325167) (lf 15638241449) (lf 123156577386536)) (node (lf 100616656707719) (lf 1695939) (lf 1859795) (lf 100616656707719))) (node (node (lf 2617319431) (lf 12819226791) (lf 51682885648406) (lf 3277089)) (node (lf 1243039678052057092) (lf 1107986675685277862) (lf 53332622835744) (lf 3187075)) (node (lf 319523) (lf 5704884293) (lf 139104127590605) (lf 13087719478)) (node (lf 26391030841380) (lf 14832738501) (lf 17114833147) (lf 26391030841380))) (node (node (lf 2751602697) (lf 11879702673) (lf 6376104027) (lf 3309867)) (node (lf 117110136283269) (lf 12819325107) (lf 59380406698020) (lf 15771762704)) (node (lf 88253503491431971867082756) (lf 1026937276495052932) (lf 16040714415) (lf 17047249022)) (node (lf 6789194545579406164104) (lf 16040714439) (lf 69827243663455) (lf 6789194545579406164104)))) (node (node (node (lf 1204357) (lf 4094042157) (lf 6107603027) (lf 3187075)) (node (lf 13892722831) (lf 33538661834789) (lf 123709890928845) (lf 3293521)) (node (lf 1532059) (lf 8523341883) (lf 131407277777095) (lf 15436374118)) (node (lf 56628003282983) (lf 5369282628) (lf 1007667) (lf 15772450916))) (node (node (lf 9463472261) (lf 3288719399) (lf 50583239802900) (lf 3227927)) (node (lf 5570207763) (lf 1499191) (lf 69825364451415) (lf 3178861)) (node (lf 120958896783508) (lf 4228259873) (lf 1925347) (lf 16912810024)) (node (lf 127005875364007) (lf 1053962173398220994) (lf 17114783975) (lf 127005875364007))) (node (node (lf 4765048839) (lf 16040583343) (lf 1108004270019068102) (lf 3309861)) (node (lf 12147925139) (lf 12416639157) (lf 140752589652176) (lf 3342715)) (node (lf 1368227) (lf 5704818693) (lf 69826438291535) (lf 125356540198966)) (node (lf 97318121824421) (lf 8707854109071898083468) (lf 17114816699) (lf 97318121824421))) (node (node (lf 11342520455) (lf 11879653521) (lf 8255168603) (lf 3309875)) (node (lf 1252047976952643590) (lf 16845856923) (lf 128108474179749) (lf 11275624488)) (node (lf 95119098552453) (lf 5302181895) (lf 16040960209) (lf 126458065109076)) (node (lf 8560118009301034123400) (lf 1712209) (lf 69827176546366) (lf 8560118009301034123400)))) (node (node (node (lf 1335431) (lf 7315365933) (lf 14430150867) (lf 3260675)) (node (lf 927837190414786694) (lf 32988906012692) (lf 15101305037) (lf 3277149)) (node (lf 12550627475) (lf 69823216705591) (lf 9076870068535266394278) (lf 2064547)) (node (lf 56628540203047) (lf 647245) (lf 67076786634802) (lf 16913317990))) (node (node (lf 11074117765) (lf 3154436111) (lf 990910679573217428) (lf 3162395)) (node (lf 3025491222364862709779) (lf 34088551858214) (lf 12913288357382577635406) (lf 3342701)) (node (lf 1261710) (lf 34088887386144) (lf 200118431940652) (lf 116560312827956)) (node (lf 8486322024707362447522) (lf 7315529805) (lf 16577781943) (lf 8486322024707362447522))) (node (node (lf 11208351879) (lf 3288719401) (lf 135254427492550) (lf 3227943)) (node (lf 1482901) (lf 4228358203) (lf 6913040483) (lf 98965710602256)) (node (lf 29140078370853) (lf 11953940565911115702276) (lf 1648386740300070958) (lf 139650191573046)) (node (lf 128104984289447) (lf 7449747535) (lf 141304224522429) (lf 128104984289447))) (node (node (lf 756683911430455428) (lf 3959857203) (lf 1126020867820241050) (lf 3227973)) (node (lf 14564139157) (lf 4094074925) (lf 1044961022799544484) (lf 12215148598)) (node (lf 125905424130181) (lf 56630687883271) (lf 17248919761) (lf 123159664394326)) (node (lf 1342104577880981538) (lf 6510223437) (lf 1153061709118619886) (lf 1342104577880981538))))) (node (node (node (node (lf 155653) (lf 1532079) (lf 14027448465) (lf 1148555360443678910)) (node (lf 11610988677) (lf 12282405043) (lf 1567303803656110156) (lf 3162443)) (node (lf 118759605043336) (lf 12685058221) (lf 56631493189671) (lf 14362001443)) (node (lf 6641602578041397330052) (lf 127008023044231) (lf 1153052362330144944) (lf 139652339056726))) (node (node (lf 1089541) (lf 12684992677) (lf 14698569875) (lf 3211529)) (node (lf 936828446616682632) (lf 103916265447589) (lf 16980353229) (lf 3293535)) (node (lf 12684845197) (lf 12819292335) (lf 15638257893) (lf 13087604776)) (node (lf 100617059377319) (lf 1679555) (lf 2056419) (lf 100617059377319))) (node (node (lf 7231862348606289805445) (lf 11879702695) (lf 52232641470487) (lf 3178785)) (node (lf 46732801122323) (lf 855785096552530086) (lf 53332555735073) (lf 3309935)) (node (lf 158336117121040) (lf 1728707) (lf 16980484301) (lf 15772057652)) (node (lf 22542605918217) (lf 14027432133) (lf 8523833403) (lf 22542605918217))) (node (node (lf 1140924423) (lf 11215841098488869093392) (lf 15101272277) (lf 3195179)) (node (lf 12147925125) (lf 4501284810151336230938) (lf 59930162520101) (lf 123154966773776)) (node (lf 29140078338053) (lf 1026937276964839618) (lf 16040911023) (lf 15436636262)) (node (lf 101716705222793) (lf 14027448519) (lf 1139548160517701820) (lf 101716705222793)))) (node (node (node (lf 286739) (lf 1053944579064430754) (lf 1008921229322190992) (lf 17249050849)) (node (lf 1171471) (lf 12282388627) (lf 139103053766869) (lf 3293515)) (node (lf 155037179535378) (lf 1135011022429913260) (lf 56631426072614) (lf 15301640227)) (node (lf 1368103) (lf 4765294601) (lf 1153051262549885104) (lf 16913268832))) (node (node (lf 2483200005) (lf 15906349229) (lf 51132995624981) (lf 3326229)) (node (lf 1204243) (lf 828761849185206420) (lf 53332690001999) (lf 3228003)) (node (lf 14832607373) (lf 1144019321196298414) (lf 128108541542568) (lf 125355600674856)) (node (lf 127005875314855) (lf 1925327) (lf 1859763) (lf 127005875314855))) (node (node (lf 4764803079) (lf 11745419407) (lf 47834259308566) (lf 3178789)) (node (lf 1220755) (lf 1107989974287311014) (lf 53332488618016) (lf 3219847)) (node (lf 417827) (lf 6778626117) (lf 139104127590573) (lf 116560447045686)) (node (lf 22542538801160) (lf 15906480325) (lf 16980599003) (lf 22542538801160))) (node (node (lf 9740061023700435124228) (lf 97318390276241) (lf 6241869907) (lf 3326251)) (node (lf 47832446984211) (lf 12819325083) (lf 55531914428452) (lf 16912613392)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 140203773452495) (lf 117661971955796)) (node (lf 8560118009301034123428) (lf 13893165199) (lf 69827243532351) (lf 8560118009301034123428)))) (node (node (node (lf 1335429) (lf 7315267629) (lf 5704933395) (lf 3195139)) (node (lf 11745222791) (lf 29140480991253) (lf 139103322218709) (lf 3178845)) (node (lf 1794203) (lf 4228309039) (lf 128108608413863) (lf 1925155)) (node (lf 30239321546759) (lf 4698177544) (lf 811091) (lf 16913301604))) (node (node (lf 10000343173) (lf 4228259887) (lf 46734747664404) (lf 3277079)) (node (lf 1812127763) (lf 34638307680295) (lf 69825364418639) (lf 3244397)) (node (lf 120958896734348) (lf 4094042145) (lf 2056427) (lf 139649252048936)) (node (lf 127005338427527) (lf 1679437) (lf 17114783959) (lf 127005338427527))) (node (node (lf 9597689991) (lf 16040452239) (lf 118761685926086) (lf 3326245)) (node (lf 14295408787) (lf 12416639145) (lf 140752589619408) (lf 9663963152)) (node (lf 1466531) (lf 6778560517) (lf 69826438291503) (lf 126456051843126)) (node (lf 128104447402149) (lf 1695823) (lf 16846119099) (lf 128104447402149))) (node (node (lf 9731907717) (lf 797232803100295312) (lf 4501428942933745877018) (lf 3178813)) (node (lf 1252047979033059334) (lf 9224227824150620029082) (lf 130307497435301) (lf 12080021539)) (node (lf 125905692598437) (lf 6912925767) (lf 17248936169) (lf 15772319828)) (node (lf 8560118009301034107016) (lf 6510223439) (lf 69827176415294) (lf 8560118009301034107016)))) (node (node (node (lf 1597575) (lf 3984766962290204639244) (lf 14698586323) (lf 3293443)) (node (lf 2951695242168969052168) (lf 29140413874196) (lf 16980386013) (lf 3293533)) (node (lf 14698373275) (lf 69823216672815) (lf 8781695141208057757862) (lf 17046683683)) (node (lf 56628540137479) (lf 745549) (lf 2056439) (lf 139653412798566))) (node (node (lf 13221601413) (lf 7449468967) (lf 972894631594852500) (lf 3244315)) (node (lf 14161191059) (lf 34088551858198) (lf 1843297) (lf 3211631)) (node (lf 1556634) (lf 4161142816) (lf 200118431744044) (lf 117659824472116)) (node (lf 8486285992611741450374) (lf 6241755205) (lf 16577650871) (lf 8486285992611741450374))) (node (node (lf 13355835527) (lf 3288719377) (lf 135254360342726) (lf 3260711)) (node (lf 1745045) (lf 4094124083) (lf 1594330349893869602) (lf 100065222246416)) (node (lf 55528357437477) (lf 125908377247941) (lf 1648378493358686254) (lf 14228676692)) (node (lf 101716168335497) (lf 6375989319) (lf 139104127525053) (lf 101716168335497))) (node (node (lf 9731940485) (lf 3557187603) (lf 1810525) (lf 3211591)) (node (lf 14564139145) (lf 1423171021246464044) (lf 1062975421309026468) (lf 1597475)) (node (lf 99517413499013) (lf 12027736550504854511622) (lf 15906513073) (lf 125358687682646)) (node (lf 1433773) (lf 53331750395921) (lf 9445881521099734106302) (lf 1433773))))) (node (node (node (node (lf 286725) (lf 1925295) (lf 15101206733) (lf 17249067261)) (node (lf 13758472325) (lf 12550840499) (lf 123709890978005) (lf 3195211)) (node (lf 14497022088) (lf 139100905971885) (lf 61029808136231) (lf 14362632278)) (node (lf 8412526040113757855906) (lf 963883583311200390) (lf 1071986469257216176) (lf 125359358771296))) (node (node (lf 1409359877) (lf 11611185293) (lf 8043744303020015894674) (lf 3178773)) (node (lf 936845489248256140) (lf 101716973625493) (lf 9298167940976811344076) (lf 3318163)) (node (lf 14832328845) (lf 140200551833775) (lf 128108608659625) (lf 116559507521576)) (node (lf 96218610196615) (lf 1794253) (lf 2056403) (lf 96218610196615))) (node (node (lf 1105927) (lf 12819243183) (lf 52232641372183) (lf 3211553)) (node (lf 46732801122309) (lf 9076653869361651925158) (lf 53332622934096) (lf 3342703)) (node (lf 1335331) (lf 1859779) (lf 16980484269) (lf 16912908340)) (node (lf 26940786663433) (lf 14832771277) (lf 8255135803) (lf 26940786663433))) (node (node (lf 2751537159) (lf 97318524493969) (lf 123159866687700) (lf 3244331)) (node (lf 14295408773) (lf 12819341499) (lf 55531981545509) (lf 125353990062096)) (node (lf 55528894341157) (lf 954875284410613892) (lf 17114718415) (lf 1925315)) (node (lf 128105521225897) (lf 16040730831) (lf 1153060608667254972) (lf 128105521225897)))) (node (node (node (lf 1161947396767268868) (lf 1417261) (lf 1728595) (lf 141304291885280)) (node (lf 9731956871) (lf 12550824083) (lf 14832853205) (lf 3342667)) (node (lf 155037179789339) (lf 1564735) (lf 60480052314150) (lf 15302156388)) (node (lf 30239724216359) (lf 5436399625) (lf 1007715) (lf 139653010145376))) (node (node (lf 4630683653) (lf 15906218125) (lf 51132995510293) (lf 3162391)) (node (lf 1543675923) (lf 846776247694688404) (lf 69825498701911) (lf 3309923)) (node (lf 103364428988556) (lf 4228358193) (lf 1941739) (lf 126455112319016)) (node (lf 127004935774343) (lf 1794243) (lf 1728691) (lf 127004935774343))) (node (node (lf 2617434119) (lf 16040452263) (lf 51682885550102) (lf 3195173)) (node (lf 12147925139) (lf 1107989974220161190) (lf 123709823844560) (lf 3277179)) (node (lf 811043) (lf 5167947781) (lf 130307497500845) (lf 117659958689846)) (node (lf 26391030841352) (lf 13758931085) (lf 16980598971) (lf 26391030841352))) (node (node (lf 9731907719) (lf 11879686313) (lf 8255152219) (lf 3178801)) (node (lf 47832446984199) (lf 16845889723) (lf 486444291670442020) (lf 139647641436176)) (node (lf 88255274414894044026257412) (lf 5839118407) (lf 140203773452463) (lf 123159530176596)) (node (lf 8560081976655523119240) (lf 16040714383) (lf 69826438225983) (lf 8560081976655523119240)))) (node (node (node (lf 1597573) (lf 4094009381) (lf 6107619411) (lf 3227907)) (node (lf 13892706439) (lf 33538661720085) (lf 15101305045) (lf 3195229)) (node (lf 12550627475) (lf 8523341879) (lf 131407143297191) (lf 1925283)) (node (lf 56628540153895) (lf 5369282568) (lf 811059) (lf 139653278580836))) (node (node (lf 11074084997) (lf 7449485359) (lf 50583239688212) (lf 3293463)) (node (lf 3422740499) (lf 30239992635415) (lf 12913153249393756520526) (lf 3260781)) (node (lf 12819062927) (lf 4161241136) (lf 1941613) (lf 100067638165556)) (node (lf 127005875298439) (lf 5436448837) (lf 17114783927) (lf 127005875298439))) (node (node (lf 11208302727) (lf 8781505959783715618958) (lf 135254427492562) (lf 3162407)) (node (lf 117110136283283) (lf 12416622761) (lf 1153045214430691536) (lf 10939924496)) (node (lf 1859747) (lf 55531042086981) (lf 69826438094895) (lf 15772074038)) (node (lf 101716705222823) (lf 5436465223) (lf 141304224768189) (lf 101716705222823))) (node (node (lf 11342520453) (lf 1466419) (lf 14832853147) (lf 3326269)) (node (lf 12416360585) (lf 1548349) (lf 1062977070778040516) (lf 12080930868)) (node (lf 99517145063557) (lf 5839052807) (lf 17248936145) (lf 16913170516)) (node (lf 385069) (lf 5436465169) (lf 69826371108926) (lf 385069)))) (node (node (node (lf 1335443) (lf 11879686309) (lf 14295916691) (lf 3318163)) (node (lf 114910844559503) (lf 32988905898004) (lf 139103053717709) (lf 3342685)) (node (lf 10403094669) (lf 12819325111) (lf 9076843046387410583718) (lf 17046986878)) (node (lf 88858040197222780681601030) (lf 745551) (lf 2023651) (lf 2064619))) (node (node (lf 11074183301) (lf 4228243471) (lf 990909030104334484) (lf 3277083)) (node (lf 14161240211) (lf 30239925518358) (lf 53332690051153) (lf 3244399)) (node (lf 12751945870) (lf 4026925088) (lf 16980484325) (lf 123157382692916)) (node (lf 8486322024707295297670) (lf 7315497029) (lf 1144050110474928310) (lf 8486322024707295297670))) (node (node (lf 13356032135) (lf 3288703017) (lf 123709622509781) (lf 3309863)) (node (lf 12147925125) (lf 8254890043) (lf 15504023779) (lf 13087408144)) (node (lf 29139809902597) (lf 117111747289221) (lf 1648386740299874350) (lf 14362894422)) (node (lf 101716705222821) (lf 7449731143) (lf 1153060609606910172) (lf 101716705222821))) (node (node (lf 11611021453) (lf 3959873587) (lf 53332555817045) (lf 3227975)) (node (lf 12349243528) (lf 12685107381) (lf 1062977070777794724) (lf 1597603)) (node (lf 125906229502117) (lf 127008023109831) (lf 17248886993) (lf 126458199326806)) (node (lf 1532077) (lf 6510223377) (lf 1153061709118619838) (lf 1532077))))) (node (node (node (node (lf 155655) (lf 1532067) (lf 14027432081) (lf 141304359002337)) (node (lf 13758734477) (lf 12148170899) (lf 139103322218715) (lf 3244363)) (node (lf 118759605043336) (lf 16980091061) (lf 60480052543558) (lf 15033172003)) (node (lf 8412490009117514285188) (lf 1035941177349128326) (lf 1153052362329948336) (lf 126458870415456))) (node (node (lf 2483101701) (lf 15906218149) (lf 1744981) (lf 3195157)) (node (lf 936845489248256136) (lf 846777897163571364) (lf 53332690034775) (lf 3342687)) (node (lf 14832607387) (lf 17114325175) (lf 15638257833) (lf 117659019165736)) (node (lf 127005338443943) (lf 1925325) (lf 2056371) (lf 127005338443943))) (node (node (lf 1543577607) (lf 16040468655) (lf 51682885648454) (lf 3244321)) (node (lf 1243022085866012676) (lf 1107989974287311026) (lf 53332622934048) (lf 3252619)) (node (lf 303139) (lf 1613893) (lf 15906480301) (lf 139650057355316)) (node (lf 26940786647049) (lf 15906513101) (lf 1702429936633724986) (lf 26940786647049))) (node (node (lf 2751537157) (lf 11879702697) (lf 1794139) (lf 3260715)) (node (lf 14295670933) (lf 12685107355) (lf 59380406698052) (lf 126453501706256)) (node (lf 55528894275589) (lf 1026932878448541828) (lf 17114718383) (lf 2064579)) (node (lf 128105521160329) (lf 14027448463) (lf 2089087) (lf 128105521160329)))) (node (node (node (lf 1106053) (lf 3288703013) (lf 5839167571) (lf 3162371)) (node (lf 11745239183) (lf 1482805) (lf 16980353243) (lf 3211601)) (node (lf 1269907) (lf 4228341815) (lf 135805726957799) (lf 15435874339)) (node (lf 25841275035655) (lf 5436383241) (lf 1007699) (lf 126459138850916))) (node (node (lf 4630814725) (lf 1433647) (lf 50583239802948) (lf 3211543)) (node (lf 3422724115) (lf 846777897163456660) (lf 69825498701903) (lf 3342691)) (node (lf 120956615032972) (lf 4228358177) (lf 1958123) (lf 15771959336)) (node (lf 100617059360903) (lf 1925339) (lf 1126035161941164210) (lf 100617059360903))) (node (node (lf 4764917767) (lf 12819226767) (lf 135804250415303) (lf 3227941)) (node (lf 14295408787) (lf 101717107974313) (lf 140752589652184) (lf 3309947)) (node (lf 1351843) (lf 6778691653) (lf 1957999) (lf 123157516910646)) (node (lf 26391030824968) (lf 15906611405) (lf 17114816731) (lf 26391030824968))) (node (node (lf 92918464454791) (lf 11879686289) (lf 6376087635) (lf 3211569)) (node (lf 1252030384766599174) (lf 12550824091) (lf 59380406452260) (lf 11274616867)) (node (lf 99517413531813) (lf 6912860231) (lf 9372022478413690945710) (lf 125358553464916)) (node (lf 8560118005452542083208) (lf 1071971074416623758) (lf 69827176546398) (lf 8560118005452542083208)))) (node (node (node (lf 1204359) (lf 7315234853) (lf 5839151123) (lf 3252619)) (node (lf 13892968591) (lf 32988906012708) (lf 139103322218701) (lf 3244381)) (node (lf 14698111123) (lf 8523341871) (lf 9076870068535266394310) (lf 2064419)) (node (lf 56627600613383) (lf 5369266184) (lf 679987) (lf 15772467302))) (node (node (lf 13221568645) (lf 4228243495) (lf 121510599237829) (lf 3326231)) (node (lf 5570224147) (lf 34638307581975) (lf 12913288357932669026382) (lf 3309933)) (node (lf 12751945870) (lf 4161241120) (lf 200118431940684) (lf 13087703092)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 16577781975) (lf 6715398561535624495238))) (node (node (lf 13355786375) (lf 1450033) (lf 1108004270019068102) (lf 3211559)) (node (lf 1220741) (lf 101717040857256) (lf 1859683) (lf 92368640737296)) (node (lf 1351717) (lf 55531042021381) (lf 1648386740300070990) (lf 16912924726)) (node (lf 97318121824393) (lf 6376005711) (lf 141304224653501) (lf 97318121824393))) (node (node (lf 11342585993) (lf 3691421747) (lf 14698569883) (lf 3350935)) (node (lf 14563844233) (lf 4094124085) (lf 1062977070778040484) (lf 12214255651)) (node (lf 125906229469349) (lf 6912794631) (lf 17248919785) (lf 139652204838996)) (node (lf 483373) (lf 53331750412305) (lf 572024230268092478) (lf 483373)))) (node (node (node (lf 1597587) (lf 12685025453) (lf 14698602707) (lf 3326211)) (node (lf 114908697043081) (lf 101716973740197) (lf 14832804045) (lf 3211615)) (node (lf 12684845205) (lf 140200551866551) (lf 9076870068535266164902) (lf 98967321215016)) (node (lf 88859811084653856798556166) (lf 181425459019852) (lf 2023635) (lf 17047576702))) (node (node (lf 13221666949) (lf 7449600047) (lf 990910679573102740) (lf 3293467)) (node (lf 945853788618653843) (lf 34088551759894) (lf 53332690051105) (lf 3260783)) (node (lf 1556622) (lf 1614019) (lf 15906676941) (lf 125356405981236)) (node (lf 1384489) (lf 7315628109) (lf 2056315) (lf 1384489))) (node (node (lf 891803995215036551) (lf 3288702993) (lf 14564384981) (lf 3326247)) (node (lf 14295408773) (lf 4228341787) (lf 8634112179769926238370) (lf 116557896908816)) (node (lf 55528894308389) (lf 125907840311429) (lf 17114718439) (lf 15033983072)) (node (lf 97318121808009) (lf 7449862223) (lf 1153060609606910140) (lf 97318121808009))) (node (node (lf 13758505101) (lf 3691405331) (lf 53332555767885) (lf 3260743)) (node (lf 14496727176) (lf 139100906021045) (lf 1892455) (lf 14227767331)) (node (lf 125905692565637) (lf 118211393151111) (lf 17248886961) (lf 15772336214)) (node (lf 1925293) (lf 12396644407632502292496) (lf 1153061709118554302) (lf 1925293))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2a3d1c373088d 0xb1a161c2c30b42 0x103c22442cb8506 0x88c112812c8f4b) (w 0x1ea62c785f28f4f 0x2223d5c245027d 0xdcc22647ad879a 0xc6c0c682b88f5f)) (q (w 0x192c332816b03f2 0x183c30a86110c2e 0x94c04c47b1801a 0x16842d585188f67) (w 0x167c2d285f88f6b 0x1ee62c882ba8f6f 0x165c22447bb8be6 0x1efe2d284388f7b))) (q (q (w 0x9dc15d47c18bba 0x1f162e485dc8f87 0x1f1e146828b0655 0x11523e4c40f0861) (w 0x34409647cb8b66 0x167c22c47cd821e 0x1b0432d445388a6 0x1d1429e873e88b3)) (q (w 0x1dd429e876e8cb7 0x1f462cd85dc8f9f 0x10e23e9c4d90a0d 0x14f43e247d581c2) (w 0x1ccc398872b0faf 0x1f6e36586848fb3 0x1ca235ac6c10d69 0x17823eec72508c6)))) (q (q (q (w 0xca410547df8b92 0x1f8e19382c28fc3 0xb1a3f2c59309d5 0x13d23f3c5b5064e) (w 0x9dc14d47e98a7a 0x1fb62c785ee8fd7 0x82a3f7c5c90bbd 0x53c0b781770f22)) (q (w 0x1fce18a85f28fe3 0x1f7a3fac1ad00bd 0x18bc07747f78c0e 0x1fee2d082a88ff3) (w 0x3f23fec62f01e1 0x8e415c47ff81b2 0xc3419d4239847a 0x200e29a85e29003))) (q (q (w 0x201639a80e10e95 0x18d2403c53d0bc9 0x169c2ef461d8c3a 0x19a4352868a8c6b) (w 0xb22404c1f9073e 0xa1c154480b8352 0xaba407c0d5101b 0x1884335481182de)) (q (w 0x106421c466b83f2 0x20562da82c69027 0xb1a40bc1a90585 0x165427548198516) (w 0x207618385e09037 0x207e39382d50e75 0x1ce2318c6c70c61 0x10e2410c0d901b6))))) (q (q (q (q (w 0xb4c39a48238942 0xb4439048258e3e 0x18da412c82505aa 0x209e07786378c42) (w 0x1792414c21d0415 0xcea415c4a30a86 0x43c05f482d862a 0x34c418c28b105f)) (q (w 0x20d618382a89067 0x20d241bc1a30585 0x20ee07388398506 0x13aa18fc31f0415) (w 0x5440f7483d89b2 0x14d42f2483f829e 0x210e2e085f29083 0xb22422c53d0b01))) (q (q (w 0xb22423c59f0b5a 0x165c219484984ea 0x19a633481f89097 0x207223ac475099d) (w 0xfa42b7484d8936 0x108c08b8478909f 0x21463d48448822f 0x1be4429c5bb0591)) (q (w 0x180a42ac15102a6 0xc5415c48578b4a 0x216e2e985ae90b3 0x1aea42ec5970531) (w 0x156c42fc39f0fb6 0x21642c887f290c3 0x17242fc4863895a 0x219e363861490cb)))) (q (q (q (w 0x82a434c00d0cca 0x1a1a435c2ff060a 0x219e1cf800d10ce 0x111a436c277052d) (w 0x504265486f895a 0x44c247847890e3 0x178c17a833890e7 0x21d62a484f68673)) (q (w 0x82a43bc2770571 0xcaa43cc3010612 0x21ee09f813905d6 0x2fa30fc6210c3d) (w 0x164c2734621850e 0x88c105487d885e 0xb2c15582a9063a 0xa242d7487f8506))) (q (q (w 0x10bc1a384f49103 0x2036068880c9107 0x82a442c15f0391 0x103c22348878512) (w 0x222e18a88769113 0x13aa446c1570535 0x8842c0488f82be 0x174410548918b12)) (q (w 0x225612b833c9127 0x132a44bc34f085d 0x1854006489987e2 0x165c21846158c2e) (w 0x44409d46178536 0x216e20f885a9137 0x1b1244ec34f0e7d 0xd3c3a8489f8cd6)))))) (q (q (q (q (q (w 0x6c444382c69143 0x30421a488782a2 0xa2417685ae9147 0x6c40a8820b110e) (w 0x229e0d3820a914b 0x7e2454c30d0be1 0xff4265486990d2 0x22b62c882989157)) (q (w 0xae2332c66503f1 0x163427348af8b2a 0x1a1e343839e9163 0xc0e18182fd0415) (w 0x11e2459c34f0721 0x22de2e788b58226 0xaa245cc84b0535 0x1ec09948bb8446))) (q (q (w 0x22fe2a584f6917b 0x10ba460c5910be5 0x183c00648c388fe 0x14cc449460f8c22) (w 0x224e2e786028c23 0x17ea462c1130761 0xc4444f48c78b92 0x17bc2f9823f0ab6)) (q (w 0x23261b084f8913f 0x72a465c3270c05 0x43c09848cd82be 0x234603e80a4919f) (w 0x29231cc6c90c71 0x12b439948d384de 0x107441948d58e4e 0x235e19086029067)))) (q (q (q (w 0x29a46cc0730145 0x44c09848db80ee 0x237e087813691bb 0x1152470c0610729) (w 0xbbc2d748e38832 0x18407e42ef85e2 0xe7c3ed869e85e3 0x1ec46c44b98972)) (q (w 0xc2e173830a8fb7 0x2622e8c5d111ad 0x98419e48d78496 0x236e13888da91b3) (w 0x4fc09d83eb1189 0xf2c27b48c58682 0xd1c21f48e589f2 0x23a61f184cc91cf))) (q (q (w 0xa6c475c59509d1 0x16241e3858291db 0x141c2c685f691df 0x112c2c985068bef) (w 0x23ce04780a691e3 0x82a47ac07d0265 0xd1c27d48f78ada 0x23ee26c850891f3)) (q (w 0x7f41428187054d 0x23f602e82c883fb 0x202247fc2250265 0x142a480c5510aa6) (w 0x137428c49038b26 0x23f412481ba920b 0x241e22b82c9058e 0x10ba484c54f0a19))))) (q (q (q (q (w 0x14d42ef490b8712 0x243e44e8432921b 0x241a488c40109a5 0x144c164490790aa) (w 0xcc080491388ae 0x3641574915820a 0x24660478254922f 0x136448dc3730a15)) (q (w 0x247e481844a923b 0xbca490c36b0a15 0x117447149238222 0x249e1a384ea924b) (w 0xce0198035055d 0x111a494c1110261 0x24b61b9892b9206 0x112a497c53d0bbd))) (q (q (w 0x914414493186e6 0x24ce02b851c9053 0xa9a49ac0e10875 0xd1c1cb49378b56) (w 0x24ee2d582aa9273 0x24d249ec5b70a41 0x187c00649358832 0x148c2db851c8c3f)) (q (w 0x88427d493f89ba 0x250603483968443 0xc7a4a1c08f027d 0x604155431f864a) (w 0x17ec12682c4928b 0x251e2da85c9064a 0xa0c16582490591 0x166c2e6820b1293)))) (q (q (q (w 0x25362dc82ca9297 0x4fa45dc8bb0555 0x253e19182c30496 0x142a4a8c31f0595) (w 0x16fc2f1495389b2 0x21fe4a4887e92ab 0xe4a4a8c5b512a1 0x251c435495786e6)) (q (w 0x16405049598506 0xac442a495b80aa 0x2576249843890ab 0x145a4afc3470085) (w 0xdc21d496189ba 0x17f42b3861092c7 0xa0c3f349658c02 0x17443f0896492cf))) (q (q (w 0x13ea3f0c5b10abe 0x25ae2ee89698b46 0x184410583210bf9 0x17fc2cd860092db) (w 0x18061a787928bff 0x25be01c8225030d 0x1eb23d9c3ed0f65 0x16446b47ad8076)) (q (w 0x25be0a7896e91af 0x15ba0dcc1510371 0xd041c3456f8a5e 0x137e1a284de870f) (w 0xd8a1c2c3410709 0xd0c2124363867e 0xd9619f8364884b 0xda21b3c33f06cd))))))) (q (q (q (q (q (q (w 0x5440db4369867e 0x6f60a881bc836f 0x61a0ddc1510375 0x53c0c14187829e) (w 0x6260a781888307 0x213a0c2c14f0309 0xb444b3484f8a5e 0x24d622f893492cf)) (q (w 0x672414c14f1051 0x5240d0419d8292 0x67e0a4819e8343 0x5a2140c14b0501) (w 0x51c0b54169828e 0x5b60a3816c82d7 0x7f2443c5b9110d 0x16dc48941fd840e))) (q (q (w 0x22962dc88a49227 0x1ec2483c2b1120d 0x186c00647b1828e 0x184e309800c8c37) (w 0x7e2006c6190019 0x198c0fc46198cc2 0x7e633381f88cc3 0xe7a140c6710501)) (q (w 0x1a141cf46638d06 0x19c6344839e8ccf 0xe7a341c68b073d 0x1aac26d439f8d1a) (w 0x1a2635784da8d0b 0x136a345c6ad09b5 0x1b342e344db8d52 0x1aa636885c68d1b)))) (q (q (q (w 0x18b22e3c6cf0b8d 0x1b2432a462d8d92 0x186636486188cab 0x136a331c6c90cc5) (w 0x1b2c31344db8d92 0x1936365864c8c4f 0x184a34ac6cb0d29 0x1b2c33046138d96)) (q (w 0x199e36586668cc3 0x193a314c6c70c51 0x1b1c32c464f8d8e 0x19e636386788cb3) (w 0x1a1233ec6c70cf9 0x1b0435f46858d8e 0x19fe360867e8d57 0x7e2006c6c10019))) (q (q (w 0x1b0433841f98d82 0x18fe352863e8ce3 0x1a6a348c6a50d21 0x1a94351469b8d4a) (w 0x186e352861a8d47 0x194a341c6a50d05 0x19dc32046538cee 0x197e33b865e8c83)) (q (w 0x19d2315c6770c55 0x1d9401046758cee 0xea61d480208cef 0x821a1c3430041) (w 0x1bec010433f867e 0xd061a080208d4b 0x821a2c3450041 0xeb401043a38746))))) (q (q (q (q (w 0x1ab63918020875b 0x82357c7610041 0x1d9c01046bf8eb6 0x1b1e3b480208d83) (w 0x82364c75d0041 0x1d8c01046cb8e92 0x1b3e3af80208d9b 0x82368c7370041)) (q (w 0x7c1d840218dba 0x1b7637e83b0803f 0xec200ac0150761 0x1c5436e401b8036) (w 0x19de38a86768763 0x1a9226fc15509bd 0x5541a24145828a 0x1a260a68688868b))) (q (q (w 0x136a345c14d0d15 0x53434244db829a 0x1a9637886ac8d0b 0x1afa356c70d0d5d) (w 0x1c6436046af8e02 0x1b0638e86c68d7f 0x1b2a363c7050d91 0x1c4436646c98df2)) (q (w 0x1b3638486ce8d97 0x82367c6f50da1 0x221c16140218daa 0x1b562dd89068da3) (w 0x23b236ec5950535 0x57c27746fb82be 0x1c8e40d82968dfb 0x9e4434473782be)))) (q (q (q (w 0xa640ae874984f6 0xd40c3475b853a 0x14723aec2ab1176 0x1d860d5875f8b72) (w 0xa623b1c22b0bc1 0xc7c40a476584ee 0x1da61b987408ecf 0x113420b83750c29)) (q (w 0xd3c3ca48878892 0x211c0d4834291db 0x1f5420e833e920f 0xd1c2734971887e) (w 0x25d60d5851892e7 0x17924bbc15f052d 0xd1c21e49798942 0x14842a785f092f7))) (q (q (w 0x2824bec5a30b7e 0xa9a4bfc245049e 0x7f60fe8285007a 0x219a4c0c96f0265) (w 0x13aa433c4130822 0x3042c982af02ae 0xa624c1c435085e 0x65c43449859096)) (q (w 0x17242fe49878322 0x186433982fa9313 0xa140fe82a88ce7 0x262e254884283fb) (w 0x115a059c0b30215 0x65447d498d8b4a 0x26461428922931f 0x7224c9c54f0bf1)))))) (q (q (q (q (q (w 0x21ca4cac149028e 0x2fa439c5cb083e 0x43c14389978842 0x11f41cf499981a2) (w 0x267613f82ba9337 0x10ba4cfc10b05c5 0x12a426349a188fa 0x16cc4c449a388fa)) (q (w 0x269e23d8840934b 0x17824d4c5970575 0x23409f49ab8b9a 0x198c3498482935b) (w 0x178a4d8c469135f 0x65428549b38942 0x26de25087d4936b 0xae24dcc3cf0bc1))) (q (q (w 0x64c15e49bb8b22 0x5400d86c0937b 0x11ec21849bf8f3e 0x1f405049c18bc6) (w 0x23435f49c3811a 0x271e0608438938b 0xf344e4c03b06cd 0x272e0738133087a)) (q (w 0x180a4e6c27d0b31 0x16b44e549cf8b66 0x25be099896f055a 0x272e11982350be1) (w 0x274611982350be9 0x14ea4e9c5bb08ad 0xee44eac6630d62 0x276610989d493af)))) (q (q (q (w 0x8cc11889bb1395 0x276e01684ee9377 0x24624eec2130a75 0x181443249198646) (w 0x2786193898893bf 0x142a4f1c6051349 0x16cc22d49e58b2a 0x27a611982b893cf)) (q (w 0x27ae0a4814b10b1 0x27b60a481470395 0x13a24f7c04f0a15 0xd5443349f189b2) (w 0x141a4f9c431086a 0x27ba4fac3db07be 0x16cc2fe49ef809a 0x13aa4fbc5c9064e))) (q (q (w 0xc3415c49f9805a 0x16262af858893f7 0x276a4fec4d909cd 0xefc27749db82c2) (w 0x16ec16649ff8776 0x280e1ee83949403 0x281615685a70bc1 0x281e4ee866b0d71)) (q (w 0xc44504c5c30be5 0x28361df84e69417 0x2812507c4d913dd 0xf642f74a11860e) (w 0xe52509c4af0992 0x10419f4a1587e6 0x286601581ca942f 0x5400f801b0d59))))) (q (q (q (q (w 0x28762af86029437 0x17ca50fc3f30991 0x53c50b4a21861a 0x288e0ab84ee942f) (w 0x28961da83b910f9 0x17c2513c6bd0ab5 0x15944324a298b86 0x28b62a287ee9457)) (q (w 0xf240214a2f860a 0x28ce09280a49463 0x23400d84030272 0x24420180a4946b) (w 0x22a62a788a8946f 0x100c2b0837d07dd 0x18143ef4a398122 0x28f60c582cc9477))) (q (q (w 0x10f251fc6c50ab5 0x974334497392e6 0xc5c19d4a4184b2 0x158c0d885189487) (w 0x291e1838a3a948b 0x1e02524c605145d 0x6c3634a4b8942 0x29363bf801f002a)) (q (w 0x180a527c0e712dd 0xc7c2fe4a518b46 0x294e2e48605145e 0x178a52aca0b1011) (w 0xf742854a578b9a 0x29660ca84d9131e 0x1ea252dc40d085d 0x1ec0524a5d861a)))) (q (q (q (w 0x10ec1e4836694bf 0x17342ef4a618872 0x2194128896c94c7 0x177a517ca2f134a) (w 0x2996105886b0a8a 0x2592533c01506cd 0x248422d49658652 0x12bc25486829243)) (q (w 0x12bc254868694d3 0x268620889a094d7 0x26fe3cf801f137d 0xfee23f83fb0995) (w 0x1e7a536c3fd0991 0xa9a537c5330bf2 0x29ba538c153029e 0x16a428e4a6f8a5e))) (q (q (w 0x9a40524a7388b6 0x1eee18a87ba94eb 0x72226fc53109bd 0x128c0994a77832a) (w 0x243617a890c94f3 0x4ca53dc4210685 0x12743e24a7d80fe 0x23c0524a7f8a86)) (q (w 0xca42fd4a8184d2 0xf6c2644a838ace 0x1b2a542c3f30722 0x29c054808d00f6) (w 0x99c1054a879332 0x2a262c285d104da 0x1322545c3cb06cd 0x157c5444a8d93ea)))))))) (q (q (q (q (q (q (q (w 0xc4c0cc82b89513 0x2a460cd82bc951f 0x2a4e1ec83d50a0d 0x149c5444a8d951a) (w 0x2a5635d855c9513 0x2a5e293855f0b09 0x144628883e9070d 0x2a66006863301dd)) (q (w 0xaa254dc0ed033d 0x4a40514a9d81b2 0x2a862da88c6953f 0x1772551c60b0bb9) (w 0x43c3524aa58a7a 0x2aa61b9872c954f 0xe1a555c34f0725 0x118422a4aad80ae))) (q (q (w 0x24ce02a8932955f 0x41a558c53509cd 0x1b43524ab380e6 0x2ade4238456956b) (w 0x61a55cc06d0209 0x13e2278c04109e2 0x1ecc3014abb9276 0x2afe45d8186957b)) (q (w 0x2af2560c07d0151 0x62c4954abd8b4e 0x13da495c30d0586 0x1a92561c54102fa) (w 0x13da562c0cb01ae 0x1cc07e4ac789ba 0x106422b4ac981ae 0x14d41f885869597)))) (q (q (q (w 0x2b3e10b89d4959b 0x10d2568c34f09d5 0x129c2634ad3869e 0x11a4237843095ab) (w 0x5240a582b888df 0xaa41438a1695af 0x166256cc43d055e 0x159c2ff4adb84ee)) (q (w 0x2b7e129813e95bb 0x1342570c4630fa9 0x2b963058ae38812 0xaba573c097027d) (w 0x17e2574c2d502ee 0x2732575c5b10abe 0x117c3e549cd85ba 0x16c45444aed8832))) (q (q (w 0x2bbe0e885189513 0xe4a578c5650bfd 0x16dc22b4af380c2 0x2bde279843c95eb) (w 0x213257cc5bf0b31 0xc407f4afb8b92 0x2a0a57ec0d70266 0x1dc07e4aff8b92)) (q (w 0x2c0e2b185849603 0x114a582c2610675 0x14f427b4b0786fe 0x2c2e1b284f89613) (w 0x117c586c0db1045 0xfc42624b0f8832 0x166c2d284549623 0x2c5620e84389627))))) (q (q (q (q (w 0x161a531c53d14c5 0x137427c4b17848a 0x2c6e18a83349633 0xaea58ec4990999) (w 0x2c8613b8b1f862a 0x2a2591c41f08a9 0x201a592c40700fe 0xc1c4974b27860e)) (q (w 0xf942c14b298b92 0x181457f43e58b16 0x28ba596c5b31657 0x15a42c14a2f8c0a) (w 0x2cc60db8518965f 0x204e070845f1025 0x2232599c28b0591 0x20043014b358182))) (q (q (w 0x2ce619382cc966f 0xcf259dc30d0669 0xfc42684b3d8282 0x2d063058806967f) (w 0x172429e86050bb9 0x2d1611d855c9687 0xaaa5a3c1ab0591 0x15c55b4b4981c2)) (q (w 0xcd255bc5bb00aa 0x238a5a5c30d04ae 0x11ec2f148e38b76 0x2d3e14182aa969b) (w 0x2d460bb80cd0555 0x2d4e2da854f118d 0x4fa5aac6590341 0x1a4432e4b5780b6)))) (q (q (q (w 0x16d459c4b5987fe 0x2d6e16782a89673 0x2d761678177169d 0x6c00a801f0d5d) (w 0xc844c84b5f8ee6 0x82c30883031323 0x29ea5b0c26f04d2 0x16dc22984550706)) (q (w 0xe0c04687f494f7 0x32c06b86ae8feb 0xc3c056886896c7 0x2d9615c8a8f057a) (w 0x2d9e0bb8285054d 0x21e42b182670b05 0x103c2254b698bca 0x2db62d8851696d7))) (q (q (w 0x146428d85b70709 0xefc234839e96df 0x22062dc888096e3 0x2dce2af85b10a3d) (w 0x2dd618c831b1011 0x6725bbc0410305 0x2de6283850b0476 0x295a5bdc4dd0ec1)) (q (w 0x187a5bec20b10f2 0x17f25bfc0c3018a 0xc7c5504b818c0e 0x2e0e172820a9543) (w 0x2e162f085dd0456 0x10ea3a4c7490531 0x11940804b87819e 0x2e2e1c484c49713)))))) (q (q (q (q (q (w 0xbc54c4b8d888e 0xa6414e827704f6 0x11842294a99885a 0x2e462a684fa971f) (w 0x5aa5bdc52516f5 0x186c32780ed137a 0x1aa25c9c6690cca 0x1442254b9588e2)) (q (w 0x171a5cbc0ed057a 0x1dc3774b998d06 0x103c4984b9b8da6 0x5340a4891a973b) (w 0x1b5648986d49237 0x244e0a6814715a1 0x20ee38b82cf1075 0x2e7e0bb8307054d))) (q (q (w 0x2e7c5d0c9130e15 0x1bfc16787170506 0xc8c161483b9076 0x6c44824b9f8346) (w 0x103c5a6842e9747 0x2e9e20480a6974b 0x5240e580610ffd 0xb4441d86ef028e)) (q (w 0x2ea648d870e9077 0xaaa5d5c7ed0891 0x1844f64bad8b5a 0x6c00f8144975f) (w 0x10242694bb1802a 0x2ed60be88be9767 0x2b5c41d83150ded 0x26925dbc83b0dee)))) (q (q (q (w 0x16c44634bb9861a 0x2ea65d48bbb8abe 0x1c6c4d2891b0e05 0x20ec37b8ad7061a) (w 0x2eec1868ad69237 0x1bdc38d891b0e1e 0x20ec37b89eb1076 0x246e17a85e29077)) (q (w 0x20ea3fac06f0fe9 0x2edc38d483b8c0a 0x153c2ff483b9076 0x2ef61e58364976f) (w 0x180c5dfc5a508b5 0x107408786209783 0x20ee41d87169787 0x72a5e2c2d51601))) (q (q (w 0x217c2ae4bc780c2 0x2f261f4838490bf 0x1c407e4bcb8a32 0x2f3e0e586ee979b) (w 0x2e863058aa51741 0x2e82420c2f51081 0x16642df87170936 0x2e86207814d0296)) (q (w 0x2f4621384411711 0x2ebe3778baf01f9 0x11045e9c46501fd 0x51c0a48bc7084e) (w 0x2ea25e3c6ef1742 0x222c186871b0c0a 0xb4c37b8ba995ae 0x1c5c0a48bd1178e))))) (q (q (q (q (w 0x2e8641d86f31742 0x1bcc0a3814b0535 0x2e840608bc79076 0xbd425085e09743) (w 0x2f562d2843c97a3 0x2fa473c0c111cd 0x23ca08cc41d0232 0x2f6603b8bd784ca)) (q (w 0x1bcc38b81491751 0x13b43854ba99076 0x179440383470a6a 0x2f442d284a1087a) (w 0x1bfc17a814d028e 0xa6c06087171742 0x1bcc0a3814b052e 0x30408044ed9076))) (q (q (w 0x13b4305871697b7 0x2f7e2e0859897bb 0x2f860a6814b082a 0x2f8e19780ef10a1) (w 0x12b400580090992 0x2f9e1db848297cb 0x2f945f38be3098d 0x181438d84ad17c2)) (q (w 0x1894315862d0d3a 0x1c1c5e382970192 0x52c5d484ed17ba 0x51c0058009000a) (w 0x20ec3798ba10e2e 0xf542c7886e800b 0x16e45d140099426 0x13b614489228017)))) (q (q (q (w 0x269a389c7131761 0xb4c5e749a785ea 0x52407f810100c2 0x1bdc0a38bc70182) (w 0x2e8256bcad71743 0xc344f1871b062a 0x2b5e002870315ae 0x128c5d0c04106c9)) (q (w 0x168c2f284f709ea 0x14f414b82f5125e 0x117c37f89130e16 0x1c0c0a3814b15ae) (w 0x2e8e41d86f3000a 0x2ea62a184050b15 0x27ac43b8bb90e35 0x1bcc00287030292))) (q (q (w 0x1c0c2dd86f71076 0x248438749eb800a 0x1c2c49785230b4a 0x52414b891305ea) (w 0x1bcc0a681470296 0x1bfc4f58ba31076 0x2b5c002870308be 0x1841cb470f8e2e)) (q (w 0x10ac57c85e29243 0x5360a6814b08f6 0x21cc048807f0e25 0x132c1f880a70152) (w 0x1a412b83330da6 0x3ec37789ed0392 0x216437b870705a6 0xa5c17a814d0292))))))) (q (q (q (q (q (q (w 0x1c2c29e814b028e 0x20ec3798bc71226 0x1c3c23086050e36 0x14381845f0dfe) (w 0x1b4c5808bae8e27 0x2e6a369c4cb07fa 0xccc0a080fd132a 0x30438387130da6)) (q (w 0x51c14b82f5029a 0x244c385853d0296 0x118441d86f3178e 0x14381845f0dfe) (w 0x3043f5414d8e2e 0x51421084548da7 0xb4c0818ab700ea 0x52442c86f70b76))) (q (q (w 0x53400287030296 0x51c0a5829b0182 0x1c5a002c83b0de6 0x1438d870f0c0a) (w 0x1840a680fe800b 0x1bbc14d80c113da 0x20ec379814b000a 0x18145dd4005828e)) (q (w 0x5162dd8aca8207 0x2ca20a3c5bb1015 0xb545a841498c0a 0x5361698bcc8297) (w 0x294a377c0e112e1 0x166c4be46f38b6a 0x1bfe2dd845a8def 0x2da2381c5b11439)))) (q (q (q (w 0x167428f47078a4e 0xa1c0a5451b8a36 0x147e1db8a248297 0x1faa385c5b3145d) (w 0x266c217470f82be 0xfcc032886716fe 0x3141c8839307f2 0x11fc1cf4713800a)) (q (w 0x1364447471788fa 0x202e24d8b268e37 0x179450285a515ed 0x39c18384a10bc2) (w 0x10f40208a8a9077 0x207450285e50b4a 0x244e25080e7060e 0x1cdc44b89a70df9))) (q (q (w 0x2b44f7886892e3 0xa6c14b823305b2 0x9dc43b82bd0392 0xa5a434c005032a) (w 0x9dc43481c90422 0x9414d4869832a 0x6540e5827710d2 0x1662434c15f09b2)) (q (w 0x59c14d497d8d12 0x266e3038864932b 0xaf24d3c60915c5 0x123c40e49eb832a) (w 0xf245d049ed8b96 0x10cc5bf8716943b 0x2782512c005112e 0xb6c15c49e18b6a))))) (q (q (q (q (w 0x22bc28442db85b2 0x28be11a8233115f 0x1364529c3730a0d 0xe44206897a956f) (w 0x1e4450d4acb888e 0x17242da85ae9437 0x151418285e495af 0x2b8e2308bb2860b)) (q (w 0x1e8257bc0490339 0x2be63a2875712ce 0x7ba54ec2d51539 0x12da594c0710352) (w 0x132a5a8c6670d3e 0x107c22d4b6988f6 0x9fc15e4b9b8b66 0x18940634ba381d6))) (q (q (w 0x2e225d7c0050c1e 0xf5c1ca4bb185aa 0x5b25d9c36d1112 0x192c0b64bbb841e) (w 0x2ace06e8ab2978f 0x2d225e7c0cd0201 0x146a55fc0e1157e 0x14bc47b4bdd8ada)) (q (w 0x14ea47bc5b10a42 0x164c27584e7042e 0x5400f802097c3 0x2eba5f1c6e90036) (w 0x178a5f2c0eb01da 0x12642684be98936 0xa0c5ad4beb880a 0x93c1148b8296b7)))) (q (q (q (w 0x4ec09c812f0262 0xae402680f09707 0x15c2294bed8576 0x170425885ee97df) (w 0x2fce3dc85f097e3 0x1425884b31011 0x2fde30389e097eb 0x131a5fcc5a90879)) (q (w 0x227a5fdc4c9076e 0x14480489f800a 0x1d6e002875a9203 0x183a4c3c005130d) (w 0x14006460f800a 0x184e0028612801b 0x187a433c00510cd 0x1430a461f800a))) (q (q (w 0x186e002861a8c2b 0x19aa334c0050cd1 0x14332466b800a 0x186600286188ccb) (w 0x7e2330c0050cc1 0x1444341f9800a 0x27ce00289f2910f 0x202252ac00514a9)) (q (w 0x145204809800a 0x19ce00286729483 0x2d92503c005140d 0x145ba4b65800a) (w 0x2a660028a9896eb 0x2dfa3a4c0050e91 0x145c94b7f800a 0x186c32e819e800b)))))) (q (q (q (q (q (w 0x2ff616987569727 0x2ffe5f386710d31 0x142a600c61b0cd1 0x185435e4c0386ee) (w 0x21bc1ee83750ab6 0x1ed41644c058f46 0x1dec0af8726980f 0x302e1fe86ea9813)) (q (w 0x1942606c56f0b09 0x672607c16b0c36 0x2e62608c6650cb2 0x2e662cc89f308da) (w 0x1b32609c4ad0be9 0x1e2400f80150036 0x305e30f839e982b 0xcdc19e830f1481))) (q (q (w 0xfcc1b683909833 0x30760ca891c9837 0x108460fc5bb08a9 0x308e0af829a9843) (w 0x4ca612c5a70bb9 0x229a613c22d0456 0x30a628d88a782a2 0x3fa615c2d11291)) (q (w 0xac6074c2d97de 0x13ba617c2970532 0x30c61a78433052a 0x30ce259836d088d) (w 0xdcc1ba8b7f0d11 0x1fe630987f8986b 0x2eba61bc165052d 0x129c3434c39815a)))) (q (q (q (w 0x8d42ad4c3b8956 0x3741688944987b 0xf3c1e384cc928b 0x26fc2d98a6e879f) (w 0xd2460b4c3f802a 0x2d1e2dc8b469883 0x1792074c0e90879 0x6ac2904c438936)) (q (w 0x14b429985de988b 0x2f6e5ed87c8988f 0xe9c27a8ba109ed 0x1e72624c5310a5a) (w 0x312e296847b0bca 0x1e42626c0570709 0x16e44ba4c4f89fa 0x70c36980fc92eb))) (q (q (w 0x1462369c06110ee 0x57c0e74c518a46 0x14bc0f08aee98a7 0x17428b41e18a62) (w 0x14c42978aef8a32 0x6d447e852098ab 0x148262bc5310a5e 0x316e0db8c59870a)) (q (w 0xae25cecb9d0ee5 0x6540e64c5d832a 0x317613b8c5c98bf 0x23e2630cc470f39) (w 0x14b40e7839702ae 0x129409948f98a62 0x318e1628754894b 0x16ba632c52f0bfd))))) (q (q (q (q (w 0x14c429984190b76 0x31a62d885fa98cf 0x1e72635c36b0a35 0xfc1b24c6d9366) (w 0x31c60af874298df 0x31ce27b8b7709e9 0x31d6298852d03fe 0x166263bc0c30ee5)) (q (w 0x35c07e4c798d0a 0x206640c867698f7 0x19da63ec0eb0891 0x4fa63fc0cd01ba) (w 0x178c3ce4c8180b2 0xd3c3c84c8388f6 0x14cc20685ae990b 0x182c3ce4c878a62))) (q (q (w 0x14b4644c4090b02 0x7fc1398c8b8a5e 0x16c43d4c8d840a 0xd1c1a78c4e991f) (w 0xb441554c4f8a5a 0x30c06087430506 0xe7c433861f0866 0xe441fc89a107e6)) (q (w 0x55c22f8773189e 0x7340e4806500ce 0xeac1c24c9186d6 0x1cbc12b8c911927) (w 0x6dc0c58c8d0f12 0x14c428c820518aa 0x14cc4654c918a5e 0x2d5c64948cb8a5e)))) (q (q (q (w 0x16c42dc85b70656 0x324610282091922 0x16e41958c81036d 0x14bc28b851b16da) (w 0x324e10285310412 0x2dbe5b78205191d 0xeac29788630316 0x324c64687890a62)) (q (w 0x2cc2646c7550f3e 0x32343bf85b70706 0x324c29882050a5e 0x57c63a87909663) (w 0x414646c2d10e86 0x95c0e681c900c2 0x62c6498c910e5e 0x14c459885b90a32))) (q (q (w 0x32c1a04b318a5e 0x184647c0ff01ae 0x146462a818b039a 0x324c6488b310b62) (w 0x95c29887150a5e 0x314c3a14b318e5e 0x108414586d505a2 0x323c03080730682)) (q (w 0x9cc39782570e2a 0x8140ff85230f22 0x1e7236ac3831662 0x323e3a18715860e) (w 0x219c2178a251896 0x19403383f907e6 0x1dcc1a783930722 0x1b54230878908be))))))))) (q (q (q (q (q (q (q (q (w 0x1e442bf872f06d6 0x260a36acb310a46 0xcd41a782f51896 0xb1c5a4830d0ee6) (w 0x57c3a1828305a2 0x1e4412b81c902ae 0x14bc36a85210316 0x15fc29185b90a62)) (q (w 0x2afa36ac72f1662 0x1dcc55fc28305a2 0xe4c0af834f0e86 0x312e3c8872f039e) (w 0x112a648c2f518c1 0xa5c2cb827b0ff2 0xac455f87431922 0x11a41eb8c169927))) (q (q (w 0x112c1c880ad076e 0xd3c219842f088e 0x31c46494c95881e 0x19c64a8773157e) (w 0xe1400780451896 0x1cbc12b83ab06d6 0xaaa55fc77f0f22 0x1dcc1a784330182)) (q (w 0xa0c64382d11692 0x7240ab815f0e86 0x1b5455f85210316 0x95c298852f0b72) (w 0x148c3c8857f0e5e 0x2cec63446d59662 0x14bc2998b1b0f3e 0x1b543aa857f04ae)))) (q (q (q (w 0x117c22a46d59662 0x12b43bf8abf8832 0x312e256877f0b6e 0x2cc42bf8c910da9) (w 0x1b540f280fc8dab 0x2bb462a83849663 0x312c3cf85b116da 0x1ba403b80db1662)) (q (w 0x14c41d5852f0282 0x16c459b4b318daa 0x95c2978533166f 0x1b52625c7891662) (w 0x20b43aa4c558a4e 0x3154416c5190356 0x1e7c256877f0b6e 0x14c42978b311896))) (q (q (w 0x2cc63c486d504ae 0x12b43bf85b71059 0x14c429786d504ae 0x20b459b879e905b) (w 0x20b629782570a66 0x21dc3a180d91789 0xc34193818b0eaa 0x14cc2d886030a32)) (q (w 0xe4259bc5310a5e 0x78428b836b189e 0x1e7c256877f0b6e 0x50426086e9166e) (w 0x1b54298852f105a 0x1b5459887730a4e 0x14cc2ee482d8f12 0x1fc427b4b318a5a))))) (q (q (q (q (w 0x14b410482050f22 0x14bc4ba47f18a62 0x2dbc28d49758a62 0x14bc62a89750756) (w 0xae259bc6d50a62 0x2cdc0c58b6f9182 0x1d54416879f062a 0x20b662a86d512ea)) (q (w 0x21dc17a89170e85 0xc340c581d5066a 0x16c430181e10a32 0x31544ba8755105a) (w 0x95c298852f0a66 0x2fa43ce41e18daa 0x2cde19a82f5105b 0x312e12b852d0a66))) (q (q (w 0xc543cf85b10c05 0x31562978533061a 0x312e62a8c4b03c1 0x2cda634c84708a9) (w 0x25d40f282c3061a 0x78462587550356 0x1b5412b852d0a66 0x79606d8b0083c3)) (q (w 0x1b5632b82150cc1 0x14c429785b91889 0x2cde17c8c3692eb 0x9c43744c119822) (w 0x20b4622c7890282 0xc5458d833b05ea 0x312e12b852d0a66 0xbd429685331059)))) (q (q (q (w 0x12b464184c6905b 0xbd44168789188a 0x16ec3bf852d0a66 0x312c3aa8257066a) (w 0x311616982c2905b 0x312c3aa882d061a 0x31c617a8a9c905b 0x3f2493c9270879)) (q (w 0xb545a480e103be 0x16840f08797173a 0x20b43cf85b30efe 0x77c15b891c83bf) (w 0x16d43aa85b30efe 0x1e5c3f8882d0f3e 0x31c419a41df83c2 0x77e2d0825703be))) (q (q (w 0x14b429982f518d9 0x1664238868c8fe3 0x66c30a84170892 0x7e433284d9057a) (w 0x3b415b8b648d1b 0xc3c0b281670d1a 0x95c19a82970532 0x7843cb8277151e)) (q (w 0xb406186148d1b 0x11ec5cb87c9085e 0x1e743b985e3081e 0xbe417b87f10cca) (w 0x14b4299868d05ea 0x7843cb8277151e 0x1e745d287728d1b 0xd1c14b82f50fe2)))))) (q (q (q (q (q (w 0x1e4427b84f502ae 0x77c3a182770d1a 0x16cc2da877f0eaa 0x14b4299882d0f3e) (w 0x9dc63141df8a62 0x55c0ee829704ea 0x14b419a830d09ee 0x31220eec2570a62)) (q (w 0x7760ef81dd0fe2 0x1a361b78a930721 0x7843cb84d913aa 0x10cc21a8411077e) (w 0x136427584e7052a 0x1dcc17c81e10f2e 0x1dcc1a7882d8fe2 0x7760ee87910fe2))) (q (q (w 0x2e7618a86030f3d 0x14bc2998c450eaa 0x95c0ee8335061a 0x3144ca41dd83be) (w 0x14bc2998602974b 0x95c59d81df18c7 0xb3c14182c49677 0x1e7c5a58b1b0eaa)) (q (w 0x1d0c0ef82571676 0x111415f41df83ba 0x2cee0158168858b 0xb5407e82a103dd) (w 0x7743a181df18e2 0xcc03886768543 0x31c414382a103c6 0x7743a181df05ea)))) (q (q (q (w 0x14cc1868b9c83bb 0x86427441df8a5e 0xb543ff41e3842a 0xc542d9879e8543) (w 0xbe433541df83be 0x11ec58844e985ee 0x13f44a987909623 0x2d2e29681570386)) (q (w 0x1e225cec15d052d 0x8140ff82731916 0x279442c4c6d83ba 0x43c09c4c71832a) (w 0x322e1a7871a990f 0x31d43f887910ee6 0x2804649c2830e86 0x95c19e833b061a))) (q (q (w 0x7843cb81dd0e5e 0xa5c0af8790992b 0x9d4141874318ea 0x1cbc186832f1402) (w 0x7846498796992f 0x31243c84c938e5e 0x1d0c3f887731916 0xcd464982c905a2)) (q (w 0x95c2dd8c95192e 0x7843cb81dd0e5e 0x325e30987fc992b 0x2164032806704fe) (w 0x65418a8c5f057e 0x1cbc2208c950eaa 0x95c0ee81e10f2e 0x32660ae81ce992b))))) (q (q (q (q (w 0x1fe416880670e86 0x1d5418682c30eaa 0x164c20b87a913de 0xdcc3d1844d18e2) (w 0x31b464a877f095a 0x1cbc0f0879704ae 0x32341614c6d83ba 0xa5c3a14c8d8e5e)) (q (w 0xb3416882751926 0x7741938c8d0586 0x3236636879f0b6a 0x13dc3bf891d0f21) (w 0x324e298852d0b66 0x142c30983730ff9 0xafc15c859504fe 0x1d540f08797061a))) (q (q (w 0x1940338c930c06 0x6540e481cd02ae 0x14bc2998c8d0eaa 0x7843cb872f04ae) (w 0x7760ee8c6d0f3e 0x1ff61bc80ed123d 0xcd248fc7f10669 0x31941868c6d9922)) (q (w 0x32c33b4c6584ae 0x324e0658b00991b 0x40264ac64f0cc9 0x32760708c9b88c6) (w 0x31b264fc49b0bb9 0x279415c4c6d84ae 0x165c22349e5832a 0x328e17a85de9943)))) (q (q (q (w 0x3fa431c19510c5 0x1fe2556c457155a 0x49c2ee4ca58186 0xc3409d879d0bbe) (w 0x14cc2bf8c91066a 0x49e0ee82570a5a 0xc5463882c516dd 0x75c0dd41dd832a)) (q (w 0x1740a241d780aa 0x115a0a2c1bb0372 0xe1c37f42c580ba 0xeac10282c5037a) (w 0x10642d981e1024e 0x27ec3aa41bd88be 0x14bc29988cb0c06 0x13da648c1270316))) (q (q (w 0x6e4653c1d903a2 0x1e442ca8c910b6a 0x14b4102891d0a16 0xdcc093818b0a62) (w 0x329a648c1e10f2e 0x329e09385310a5a 0x6f60de8c910efd 0x164c22385ed123d)) (q (w 0x95c1b9850b0a1a 0x6f43cf81270316 0x114248fc1e10f2e 0xeac2dd81a9070e) (w 0x49c22e81450832 0x1d52228c20503c2 0x11740a284511896 0x6f43cf8127040a))))))) (q (q (q (q (q (q (w 0x114648f877f03c2 0x183423d85ed0671 0x5042c084cb0992 0x9c4374840b07fa) (w 0x764653879111f6 0xeac1d3852f0a66 0x49c0c582570a5a 0x7843cb84510f12)) (q (w 0x5120dec1bd0f3e 0x247c3bf81bd08be 0x51609381e1040a 0x13f20dec66b0d89) (w 0x135219cc1d903a2 0x3fc54f84fd0afe 0x9cc0e4840902ae 0x1641b283390e5e))) (q (q (w 0x14b41d381ff001e 0x49c0eb818b04ae 0xce60a2820503c2 0x1e4419c8ca70375) (w 0xce60f08127040a 0x49c0eb81d50209 0x3222205c20503c2 0x138420582730a56)) (q (w 0x81429781ff0672 0x1e42139c1e10a5a 0xdcc3bf4339994e 0x9cc4a9840b88c2) (w 0x1e5c093818b0672 0x17b4636433983c2 0x103c5a584470afe 0x102c3bf83650a1a)))) (q (q (q (w 0x7340e4800f08c2 0x9cc19c872f0376 0x62c12b83a7040a 0x1dcc0f08797024e) (w 0x18246324273828a 0x9ce3c482730f3e 0x3c0ab836509f5 0x76439781bb0392)) (q (w 0x14c429683a7040a 0x784093818b04ae 0x7660a28c49028a 0xce60ec882d0f21) (w 0xe5c311814100d5 0xce41fc8613067a 0x28940b388670826 0x6fc1a7837709d6))) (q (q (w 0x13640a2877304ae 0x9cc4a988fb07ba 0x7843cb81d90f22 0x221439781270316) (w 0x1e44093818b04ae 0x320c569427383b2 0x14b429982af0182 0x7643c881450ee6)) (q (w 0x7440ea82730e86 0x9cc3a18715024e 0x75c16887fe828b 0x6e410281e1024e) (w 0x8141398743028a 0x27c2093c12703c2 0xc542fa414582be 0x7460ab829c8373))))) (q (q (q (q (w 0x7562968533193d 0xcd20ebc91514f5 0x16c1c341d985ea 0x9ce1a7843283c3) (w 0x10c219cc15709f5 0x102e1a4835110ce 0x17ba228c27d0571 0x111a22ec4af0aa2)) (q (w 0x1c561b984150962 0x73a416c61b1481 0x13aa47dc15b04ba 0x254a48ac16106ae) (w 0x132a48fc19706f2 0x2a7e1fc83970776 0xfe41a58a0d0995 0x9d4633877e9697))) (q (q (w 0x16643b987a30eaa 0x11b44d1846b0fe6 0x184c3374c49898e 0x312e1888a288cdf) (w 0x1852632c27f0b31 0x1e5a633c6650326 0xdac4ba4c6d832a 0xb3c16549758f2e)) (q (w 0x32260d582c2859f 0x12024e7c9cf0f3d 0x12cc648c6710d32 0x170c13c899e993f) (w 0x18f633888090c7a 0x232a4cfc3bb1921 0x11fc26548cb8b6a 0x2840928138994f)))) (q (q (q (w 0x14c429684fa9953 0xb7e16f810c9957 0xe42656c6610cad 0x16dc3cb4caf87b6) (w 0x32be1eb8cae9963 0x2492656ccad033d 0xc4433449258b76 0x235c09f4cb3862e)) (q (w 0x31fc5e281ba996b 0x4fc2dc8c8111ae 0xeac10282cb0586 0x283c5b548d785a2) (w 0x3b4013861496d7 0xafc5d181c9039a 0x1aec2ad8c3d0476 0x26265bc6870cce))) (q (q (w 0x8145e280fd00e2 0x21ec06c82d50756 0x47c5f44cb9840a 0x1e7430581d4823f) (w 0x56465941d58f12 0x9840348335039e 0x2fa613083348f13 0x10fa65dc3dd073d)) (q (w 0x20e43ce4cbd892a 0x3f265fc2d101b2 0x148c63f875d8eba 0x1e5c2dc851718ae) (w 0x1ea443787a306d6 0x14c429788d7061a 0xb440ea879f095a 0x43c33b4c578506)))))) (q (q (q (q (q (w 0x4ec3748023011a 0x1aec0a0861310f6 0xf7465b855b17f6 0x17d44c5818d10de) (w 0x3b40758b6f0f52 0xcac0ee87bb062a 0x8241028c570eaa 0x1cbc0ea879f095a)) (q (w 0x31fe3d487a298af 0x2d1c3cb88d7061a 0x12b462b82d50506 0x315c65c81d50f3e) (w 0x315e06c8bb091af 0x1e440c2895f0e6d 0x1ec054857d18ea 0x23433b80d700e6))) (q (q (w 0x50419786e9021e 0x1d0c0ea812703fe 0x268c404495f8e5e 0x7543f882f90ee6) (w 0x10543d1889e9973 0x9744048cc18b82 0x2fec1f98cb9067a 0x4fc09d895f0992)) (q (w 0x12b4505830d062e 0x235c3a1872f03aa 0xe2c275495f8f3e 0x62c3c888cd02be) (w 0x16e428b85210a46 0x1e8c2c6836b0f2e 0x14bc3d485f310de 0x32e60ea84ad0a62)))) (q (q (q (w 0x2cc2661c34f0e6d 0x161c1f884c508f6 0x14b42978cb912be 0x7543cf84ad024e) (w 0x1e7439788d70e86 0xfe41a6839692bf 0x21bc1ee8cb7180a 0x1ea42fa898b0da6)) (q (w 0x222c18a80eb031a 0x1d5416b81dd0f76 0x1e7c256872f12be 0x1b4e46b874303aa) (w 0x1e5a284c58d0a11 0x3114644818b125a 0x1e8c4ba495f85a6 0x257c18687a910de))) (q (q (w 0xa5a4afc1d5095a 0x198430982f902c6 0x8ec282819f0cae 0x3b43d485f510de) (w 0x1eec445831501d6 0x7542568a0b04ee 0x58c4af875482c7 0x1d0c3cf86d3037e)) (q (w 0x6545d1416391ae 0xe52369c797000a 0xdd43fc48d780d2 0xd4c13d8ca10f7a) (w 0x1ef60af8737052e 0x165c20b8b9d0ff1 0x1e8c3d7892d032e 0x25d6302879c92bf))))) (q (q (q (q (w 0x31ea465c8cb02c5 0xc1c6234b3180ea 0x1e743a181630c0a 0x31ee0768614973b) (w 0x2f6a644c30f0cc9 0x31543694bdb88ca 0x21da369c30f0626 0x1b4c62ac3350382)) (q (w 0xa5c0ae815f02b2 0x18142ef46d384ee 0x1b4c650c2f50f3a 0x58c29685330e5e) (w 0x1b4e5ce88cb0eaa 0x1ff265bc4650209 0x25d42ff4cb98336 0x98a662c52f061a))) (q (q (w 0x50407680eb0cde 0x21dc15d8231041e 0xac6628335066e 0x9dc0b18299052e) (w 0x6fc5ce88cb0eaa 0x14cc65081d50da6 0x19da0b1c1630a5a 0x154039866f9332)) (q (w 0x50406c80fd0dd2 0xb24186833703aa 0x16ec14182d10596 0x28f2369c1630efe) (w 0x232e14b81c904ea 0x30451ec07501f9 0xa2c0d482990cee 0xb4c16382c304ea)))) (q (q (q (w 0x1dcc22f8aac973b 0x261c50080c30b5a 0x1e5c2dd83ab0316 0x117c63b49878182) (w 0x18403280ff0c2a 0x117c4114aad8182 0x1e7438b87730832 0xcc426384c907e6)) (q (w 0x3044c38aad039a 0x19ac18681630efe 0x1d0c0ea8a0b0cca 0x300a4c3c3170da6) (w 0xa643ad8595032e 0x31d42918797130e 0x5740af81590f22 0xc5c39786d30e86))) (q (q (w 0x31241cf49878f3e 0x284c5fd866b113e 0x16442ca833104ba 0xc5c4c382971196) (w 0x1dfc2dd879f1416 0x1d0c0ea830d02c6 0x14cc301872f0da6 0x58c3bf85bb0a5e)) (q (w 0x1dfc2dd8b9d061a 0xc34369874302c6 0x2e762918c74930f 0x295465583f91271) (w 0x7542fa898b0aa2 0x71c3c88b9d0f2e 0x230414b815702be 0x16ec63181c78f3e)))))))) (q (q (q (q (q (q (q (w 0x96412e81630efe 0x1b4c3a18987066a 0xc9c0e349398e5e 0xcd412e82591272) (w 0x1cbc4c386d30e86 0x19dc13a8146838f 0x324c06080d70532 0xcdc0a086e91602)) (q (w 0xb4c0b1877f03aa 0x1d0c4c381c71273 0x285461e41c78da6 0x19ac29086c506d6) (w 0x282c2fa818b038a 0x16dc631879f16de 0x77c298852f09fe 0x9740ea81630efe))) (q (q (w 0x2dbc4e746d384b2 0x14cc3698797032a 0x58c3bf81df0a5e 0x16cc4ba8a6e8da7) (w 0xcd4369832b0bce 0x1dfc0ef8209040a 0x1b4e0e3875502c6 0xcd443b81c1052d)) (q (w 0x3431941c184ee 0x2b4015897597da 0x1f0c43b8297009a 0xa843a182770eca) (w 0xcdc0a086e900ee 0x58c3bf81df03aa 0x1d54369872f0543 0x148c3c841c7838e)))) (q (q (q (w 0x14641b58393069e 0x6543cb85b70a42 0x1dfc298852f0316 0x32141cb46d382c6) (w 0x1ba433b83fd0296 0x18403a807700e2 0x964339498783aa 0x273e397833b0422)) (q (w 0x1ec0998b110151 0xe0c4cc8a6f8cee 0x1a42db85210dd2 0x654369879700c2) (w 0x49c298852f0316 0x1cbc0ea81c705ea 0x58c3bf8cbf0eaa 0x19c64b4b1181b2))) (q (q (w 0x273c19981cd00ca 0xafc15c82db04fe 0x77c39781c71622 0x1dfc3a18cbf0eaa) (w 0x1b433749cf82c6 0x50407f86e9006e 0x24d4409847b098e 0x1dfc4e7877308be)) (q (w 0x1d0c06c81d502c6 0xd3c64189828cdf 0x14cc1b389350ee6 0x58c3bf852d074e) (w 0x2ba415781750f22 0xb540e382f501b2 0x2702337c7430cde 0x27062968533081a))))) (q (q (q (q (w 0x57c1a786dd111d 0x72412c8a06939f 0x11fc1b585210316 0x164c36e842f0e26) (w 0x322c44784ef0f2e 0x14c4297815f069e 0x262c480488f83aa 0x148c3cf87970bea)) (q (w 0x131419783f90c0a 0x311c2f1847b098e 0xbd4296853318ea 0x32c44474b1183aa) (w 0x1dfc58887911916 0xbdc17c828f02c6 0x71c3f887730f3a 0x2232447c72f0cde))) (q (q (w 0x51c0f4888d84ea 0x1c409382d30352 0x1854359853a828f 0x11fc2c9841309ce) (w 0xd3c56989950866 0x1fac0ab8cab0f22 0xd940a3875504ee 0x35c0658677008a)) (q (w 0x58c3bf83a70182 0x7543f8877305f2 0x20c621088309623 0xb4c51e814d0cee) (w 0x3141a88434947b 0x18bc098861308f6 0x2e7605580f1021e 0x21ec601c6050bf1)))) (q (q (q (w 0x1ba4046805f089e 0x81429785330282 0x8c4404444f83aa 0x2fec19d847d07e6) (w 0x311e0ea84c70992 0x1dc07f844f14dd 0x311c0a08b9d0dd2 0x21dc3e1818b009a)) (q (w 0x2c4451e875503be 0xbd40b1877f024e 0x1dcc3ce82f705f2 0x19bc0ea81c70fe2) (w 0x26643bf41c7911e 0xd1c655466f82c6 0x30e456984350f22 0xa7c15d82b9009a))) (q (q (w 0x1f9214fc74304ea 0x1e443f2c897069e 0xa7c15681570302 0x1d0c2f1847b0046) (w 0xae214fc5330a5a 0x116c13a838318da 0x1dfc29885330b5e 0x30e44ce47f182c6)) (q (w 0x27042178351175e 0x14b42f1847b081a 0xe2c217488f8a66 0x31c415c81cb0b2e) (w 0x1e7c3cb8157032a 0x16842d985b7055a 0x19dc022888f0fe2 0x178c23d866f053e)))))) (q (q (q (q (q (w 0x77c06c852d0a66 0x1e743a181630efe 0x1cbc3a18cbf0eaa 0xbc617886d2853f) (w 0x9fc03280671059 0xae40e581c904fa 0x77c157815705e2 0xa7c06c81630efe)) (q (w 0x1d0c65f8755191e 0x2ab44c2429f8e5e 0x1e44332834711f2 0x55c0af81590086) (w 0xcbc337c3311196 0x2a423d83f10996 0x1cc06b807b0266 0x81433b80990046))) (q (q (w 0xc5c18881270756 0x1e7c09f813b021e 0x1dfc2dd830d0c06 0x754297853302c6) (w 0x1fc62d6845a8da7 0x16ec6408b571402 0x2022416c1630efe 0x12fc23f833d04ba)) (q (w 0x132a447c1d5038e 0x2a41f8888f0cde 0x1cc06b807b05ea 0x19dc04c86d30046) (w 0x4ec09f810f105a 0x12a42578311062e 0x14cc18686030f3e 0x49c1d582050a5e)))) (q (q (q (w 0x1dfc2dd81d5038e 0x35c646466f82c6 0x6141b180428da7 0x2a42ef857d18ea) (w 0x14cc0ff807b00e6 0x19dc093852d074e 0x58c3bf86d31062 0x177e0a08b04830b)) (q (w 0x19dc03d81850949 0xebc1d386d31062 0x58c3bf81d50976 0x313c2be8c60830b) (w 0xb0402f836b0722 0x2841f8811d01fa 0x20b40c18139014e 0x614036800f011a))) (q (q (w 0xa3c213812703fe 0xa7c33785df0dd2 0x18f20c2c1d50e5e 0x10bc21883490186) (w 0x116c25484af081a 0x2a42be8387187e 0x20c433b807b00e6 0xebc1d583a70da6)) (q (w 0x16ec0ea81c7024e 0x32aa093c1630efe 0x49c007818306ca 0x330c3c88c750a46) (w 0xcd425f825d04b2 0x1ba40c282f5066e 0xe9c0ff866f0bbe 0x754213872f038e))))) (q (q (q (q (w 0x1482093c29f051e 0x1e5c36985b70706 0x21dc62e818b05e2 0x49c3aa82d703be) (w 0x14c4297829f051e 0x49e39781630efe 0x117c4718c710ea9 0x1e5c1b581630efe)) (q (w 0x114c22a85b70f3e 0x106422f87cb0e5e 0x58c3bf81270ee6 0x3644c380fc824f) (w 0x1b4a0c2c12705aa 0x2da20a3c0c1028e 0x1ba4099814107fa 0x3f403a80770112))) (q (q (w 0x71e0ea83a703fe 0x24e4186814d1031 0x3f40e3807505ea 0x1dfc2dd82d3028e) (w 0x13da0a3c12702c6 0x14c4296852902f2 0x164c14a84ea838f 0xd3c0eac89715a6)) (q (w 0x4cc23d81c70f22 0x300a0e3c2f500f6 0x71c04c887b0b66 0x81429785330cee) (w 0xbd45ce879d0756 0x77c3e18877009a 0x1d541508b110efe 0x6143a18127028e)))) (q (q (q (w 0xd3c0b541c782c6 0x2dc06184330fd6 0x18bc3258bed0006 0xcec11886610c32) (w 0x71c03880ff089e 0x1f0c43b879d0316 0x9dc17c82f71622 0x51c3aa82a103be)) (q (w 0x58c3bf81850e86 0xe1a093c127037e 0xcac5ab41478756 0x11543e585b7028e) (w 0x106422f88e308a6 0x82410281270ee6 0x1852093c1630efe 0x13c61c4147818a))) (q (q (w 0x103c3d2844702c7 0x940b081ce830b 0x3ac076861e838f 0x7fe305884c83bf) (w 0x8161aa8a0d085d 0x826305849b1421 0x2daa14fc46d0b31 0x16c443242a186f2)) (q (w 0xe7424042f18abe 0xe9e207827286f3 0xc9c1d5c6090bfd 0xebe3ab87a10abe) (w 0x28a2227c3270205 0x32cc25984a5987a 0x1992297c6650a5b 0x132a252c6bd094a))))))) (q (q (q (q (q (q (w 0xd5421745318a3e 0x187c38b839f0a67 0x6545d18c168c7b 0x73c11881a08cdf) (w 0x1440e546778396 0x178c2df85ee8da7 0x1cbe305880a8dd3 0x1d623a1c7950f1a)) (q (w 0x2ce23aac7510292 0x1d5c3d087738506 0x7340fa81a08eff 0x5b633b8bbb02da) (w 0x17c20fac5010b31 0x171c2cc4501862a 0x195c328816c8f23 0x72a3cbc6130c36))) (q (q (w 0x1e760ca8c5f1776 0x1e7e0e58bbb0399 0x1d1a40cc215039d 0x1cd43a2873d17ee) (w 0xa0630d8280905b 0x223e17c81650539 0x17cc2fa846d1975 0x2bea465c61b1966)) (q (w 0xca446348f98c0e 0x10c249cc5b10ada 0x5b24c3c433133e 0x198c343864b0cb2) (w 0x36416888389383 0x166415a879e941b 0x192c32f816c9423 0x270226dc4db0d12)))) (q (q (q (w 0x2d426d859908da 0x11b450844db8f2e 0x186c1cf86890ca2 0xdcc26d80eb0c3e) (w 0xeec207836d0716 0x181c3eb44db809e 0x1cf43a287470e7e 0x284630e80ee9383)) (q (w 0xd4426d4a3d8cba 0x136e20784470f4a 0x29be1a8836d182d 0x103c21884db0865) (w 0x187c46543a7874e 0x232e5aa866489b7 0x1662556ca0d0eb1 0x259c5564afb85ba))) (q (q (w 0x49c4a547558eaa 0x2c160da851c9297 0x166c2df8a21058d 0x281429a8a229443) (w 0x9450c4a238bca 0x9401581ce9433 0x9740de8c3c9623 0xf7411d81851622)) (q (w 0x77418a85f516de 0x2d56505840f088e 0x29025b4c2d10ead 0x2b45888a119422) (w 0x282c5aa87f9009e 0x111c02783a7015a 0x17a5aac7a5081e 0x21325b5c08d00da))))) (q (q (q (q (w 0x2e762e4874f0c0e 0x1d0c183860b1445 0x288e52387438f1a 0x2eee3c589a70dd5) (w 0x2c441308a230f42 0x10b423d80c1030a 0x30f619489429807 0x300e1d38b551805)) (q (w 0x1dfc61fca471559 0x311e02787f88eff 0x31263d2840f088e 0x10bc223802d02c5) (w 0x58e1d3840f0f4a 0x313e0ac82f90539 0xa740e7832d1181 0x3186014802f0536))) (q (q (w 0x136a631c0c51949 0x10cc62783bb18c2 0x290417c8b1a89b7 0x318630a861b0cca) (w 0x17cc1ee85c1073d 0xcb43358c6d8bea 0xf746484c7584b2 0x31de2f985f50b82)) (q (w 0xe2c1b981a10399 0x31dc18b86650cb2 0x210a63aca0b18ea 0x5643d88a6f0632) (w 0x9dc07587eb02be 0xeec3d28447009e 0x210e20784310866 0xd245378c3517bd)))) (q (q (q (w 0x2f7e061840f069e 0x282c445818d18c1 0x1e942078447009e 0x31865aa80c3018a) (w 0x1e5e016834f0f2d 0x1bec14e82190a75 0x5744214c8182be 0xdcc33b48438fd6)) (q (w 0xd3c4b84c838716 0x323618c8a08990b 0x1ec613b81590f61 0x1ec2647c54b09f5) (w 0x1845e947b182be 0x111c0278c749927 0x10c421983bb0f4a 0x312413d8299081e))) (q (q (w 0x136a63ac15d02b2 0x31d426dc29b04f6 0x10c43d28447009e 0x111c0278c63081e) (w 0x210a63ac7a5081e 0x31865aa8c7518c2 0x17ca63ac08d00bd 0x17d216cc5c305b2)) (q (w 0x27440e68cb30476 0x11f434188090716 0xa641b682d908fe 0x5740ac8c4904f6) (w 0x103c2188433088e 0x111c027843109b6 0x13c63187a5081e 0xb663d2840f088e)))))) (q (q (q (q (q (w 0x17d40c683dd0ab5 0x1b1418a8c5d10ee 0x2d5416c884316fe 0x1e942078447009e) (w 0x1f5c45042d998c2 0x13745b644db8eb2 0x1e52421c5230abe 0x2d563a8878517ee)) (q (w 0x3126027815d0ff1 0x311c0148a11039d 0x13c624829b04f2 0x1e9420784470866) (w 0x311e29e84fa9423 0x166426b834716aa 0x1e62624c40f08da 0x31243c58373075e))) (q (q (w 0x198a1d7c15f02ae 0xeec240869306da 0x1a2a1d7c3af1893 0x31861b683730d06) (w 0xdb463086830f21 0x9ec1d7829a9943 0x111c21884331422 0xebe16c83a7081e)) (q (w 0x1e12508c5b50599 0x55443c4ca58936 0x49c29e892f09f6 0x11ec60189c09957) (w 0xe2c3cb4c0385b2 0xe641bc479786e6 0x13c63183ae86f3 0x32c63d2840f088e)))) (q (q (q (w 0x19dc13083b716b1 0x940158b11072e 0xdcc3cb842f030a 0x1fe233bc40f06da) (w 0x111c0278b59815a 0xebc05686769977 0x1e942078447009e 0x197c0d043af9962)) (q (w 0x19de1b68373073e 0xeec537868b053d 0x1fac218843302be 0x32c61b9840f04ee) (w 0x21dc65fc1c3072d 0x1aa4240830f076e 0x57c61a859908da 0x10b434e8277081e))) (q (q (w 0x7240c686649987 0x63411c8240998b 0x17140028a410626 0x10bc2cc834914de) (w 0x155c6588cc3186a 0x186c207836d06e6 0x57c13b861f0d8a 0x6545b2455782b2)) (q (w 0x11b416e86a88b8b 0x330e2ed84fa9963 0x331e062815d0fd5 0x155e07580ed0aae) (w 0xbe417b8a411989 0x155c662c277052e 0x3b4663861b0c2a 0x70c43b455781d6))))) (q (q (q (q (w 0x1c343f0878e9993 0x1662665c1270f2a 0xe9a666c2b905c2 0x103c2238557030a) (w 0x333e16c83af0f4a 0x333c0168c03085d 0x1e942238557074e 0x300e20783af05b2)) (q (w 0x1adc348826107fd 0xdb41cb82130a76 0x10bc60189db13fe 0x94016802b1622) (w 0x111c2ab83a7199e 0xb6420783af0f4a 0xa4417b8ca0875f 0x73c262847d1532))) (q (q (w 0x13c1c583890692 0x1c5a148c40f088e 0x10bc2abc43316fe 0xdb43d2804f0522) (w 0x2a62148c40f088e 0x13c1c484c90666 0xdb4027840f0aae 0x155c5c5842e8aaf)) (q (w 0x2bec14c4557881e 0x3184537827b1942 0x2dfc2198691881e 0x103c23e847f0e2e) (w 0x155c1484afb86da 0xb6420787a5088e 0x2d0c3a24291875e 0x30622abc7470e7e)))) (q (q (q (w 0x1a0c261859905ba 0xdb41cb8ca118c2 0x62c2ab877f056a 0x9401581cb088e) (w 0xb6420787a5030a 0xebc23f847d08f6 0xb6614883a7085a 0x58e16c829102c5)) (q (w 0x186c30a8cc50ff1 0x1e942078447009e 0x103c13980c50186 0x1322148c16302be) (w 0xadc05982e30666 0x1ac431c86550342 0x27644ee8a0707aa 0x13641098231009e))) (q (w 0x276c0e585950b1a 0x9401581c7122a 0xebc23e847f030a 0x1e9414883a702c6) (w 0x59c40f088e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,16617114660564635238629881849370001412),(4,4685909891720273322016),(5,8781695141208258961583),(6,220453289377796),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(25,846777897163235461),(89,423389498102685737),(116,8117526774614708363397),(129,140204712976574),(139,137453719216275),(140,959369536913703059),(143,9335178530961348583573),(147,235),(162,486445391383273513),(163,14647097629632178044934),(164,140204712960181),(165,125906229469331),(166,100616656552071),(177,450411645622722601),(180,10773132750418941878276),(181,10773348923201055662084),(182,48855051561269917769169213553247305732),(193,810742502202318980),(194,3468379745757710950404),(195,1026915284316102788),(196,1026919682631049348),(206,10846928735012546469894),(207,10847144907794660253702),(208,10847144912193109417990),(219,819750800968704134),(220,69826371108919),(221,1035923583082487942),(222,201764276387884),(224,279256165937225769),(227,454889953395122181),(232,90713736257556),(234,3726656680788855595061),(235,1040450275608297634),(236,12684083248),(238,572013783363805225),(239,1842020080041517060),(240,126457663250575),(241,55531914371117),(242,117110337773713),(250,4501505510174120886311),(252,220455974060076),(254,8412562077158187901096),(255,139104999973045),(258,454917444139106381),(260,1139534412930908308),(272,8449626707038779580580),(284,30239925592079),(313,55531042127892),(320,17531416866987303042596868),(328,423386199433322537),(335,441403896880578610),(336,463926292795531271),(353,104465954168998),(354,9076770979996205637767),(357,1107989974287311029),(359,1107989974220185769),(365,33539064520742),(367,155037179830299),(375,1108009767241474203),(376,140754603188455),(385,1053946228801650850),(386,1153060607593193645),(389,1135011022027194523),(399,9408893424920318804130),(412,1062975421309026341),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(433,125358554316997),(434,116561924366468),(435,125358017388676),(436,125358554259588),(444,191321466445903),(450,117661570228358),(451,126457663250566),(463,224306412503116),(465,923326993851793540),(467,3468379745757711114260),(468,932334193106534532),(469,140203706294462),(470,986377388634980484),(472,119860593524899),(487,130307229155533),(498,1153051262549876912),(509,436895898266763281),(517,3394583758416468148230),(530,981902380739747986),(551,140204712976567),(552,34088820334630),(553,14497276102),(556,3285287),(558,572024229798355023),(567,52232909922324),(570,1153045214363582619),(594,980486898272281048092235907116),(604,4649007398023202455628),(621,633901772789592442882973278262),(623,15436906723),(628,224854221955118),(630,1126004373065261239),(632,1049447026616762533),(640,69827176546359),(644,67627347927078),(648,131407277514886),(653,1071984270166769830),(655,55531042119757),(662,8194999690371190086081226039762988),(663,67134046527551793558364946191515762732),(664,3726679202636424126496),(665,454914145604223053),(683,990890882524545076),(695,1144045712428351662),(708,9445881511203122577584),(738,255032272667680626076328968196),(739,1819523526945357882),(744,140204243271867),(751,53330475032593),(763,4685968447312394502206),(767,140754603065534),(768,138553766617157),(775,213856219611140),(776,1148555905367113890),(777,216055242866692),(778,218254266122244),(779,414377898519330836),(780,213858904293420),(781,222652312633348),(782,3318039),(783,224851335888900),(784,945855437886095507),(787,3219733),(788,3252501),(789,3350805),(790,3186967),(792,3252503),(794,1153060608666992819),(795,3350807),(798,2048763557540407333751741470523396),(799,3318043),(800,3350811),(806,3219749),(807,3252517),(809,3350821),(812,3252519),(813,130304208306228),(815,3350823),(816,216057927548972),(817,213861052039244),(818,217707194990636),(819,216060075294796),(820,222105241501740),(821,224854020571180),(823,2089311044680208033113542966165508),(824,220458121805900),(825,274751466596843564),(826,3350845),(827,222855504012169952133688647686),(828,3252549),(830,3252551),(831,3285319),(833,222657145061452),(834,218259904036963),(835,217709342736460),(836,224307217989731),(837,222108194734179),(838,56631426146372),(840,171518930103732588621915985760533811986438),(842,3219805),(845,3318109),(849,3318111),(850,756685010740740136),(852,1837537925454839866),(853,3285359),(854,1026900988382969956),(855,954843394345042004),(858,3285357),(863,138548264091780),(864,1143994578694602878),(867,963850593599782998),(868,819735405523927094),(869,1035908187637710950),(870,1008886589873487968),(871,810728206269186100),(872,8634116662475946909868),(873,319778115947659271),(874,1328595429071634469),(878,54429382639636),(884,76473265944723366846775390),(887,66498890031610684440100996),(889,9408979016952738914466),(891,9261305965378909757502),(893,486444288650321940),(894,486444289657053225),(895,118211594469559),(897,140204511649982),(899,633901773380122498155723169954),(901,9408979016954886398114),(903,454893802491289620),(905,29319587387436648978784277),(906,69825901322327),(907,1837521980522930254),(909,463926291520200745),(913,454900949786730532),(919,139103590686901),(923,454900949786730537),(929,628950012632446430281129001028),(932,18135842856281024290144260),(938,1139510219983585334),(941,18135842856281025699545094),(942,8412544059460740776084),(943,8560329705973257527462),(944,8560329705973257527465),(945,9445872513899875238061),(946,32989040254996),(947,77077654905422054654574754),(948,1035926876180766772),(953,140200014946470),(964,14905541201698899697681),(968,122106156801986368461291570),(971,14457078634785612051209858368500023302),(974,722988116472113698553806782468),(975,88255274414892394825711620),(977,56631157776466),(978,51682885672982),(979,95118830026900),(980,69825297276990),(981,11879702670),(982,108313439240333),(983,56631157776406),(984,2576009637333004807194080471728132),(985,131401304367238),(986,1071984270166614182),(987,140754603065555),(988,67624126308374),(989,69825297047574),(990,30528845325001400611414057),(991,1130524467246309524),(992,77380587570808037050065044),(993,34088551882774),(994,1153061709319864540),(995,1144019320726470803),(996,50583374045204),(997,140202229817554),(998,103366240919692),(999,130306355789908),(1000,1153060609405583580),(1001,60480052568134),(1002,990910679573217461),(1003,1153061709319807196),(1004,9445723850024745205800),(1005,114358941237381),(1006,977373484559269928),(1007,1153061709319733436),(1008,9445881512302633910434),(1009,140200082071718),(1010,55531511914532),(1011,140200082071730),(1012,1139538264443338948),(1013,30240126828564),(1014,69826371108947),(1015,1153061709319864508),(1016,135254360244403),(1017,69827176415287),(1018,1040449722765156487),(1019,1148557008301686972),(1020,243207025469734916),(1021,1112492474403037332),(1022,463918594066268167),(1023,12349513864),(1024,12818186272),(1025,1139548159443697773),(1026,819737051435286580),(1027,1153060608197492924),(1028,3320765255823988736044),(1029,1153060608197533877),(1030,103366442524819),(1031,959370087072440467),(1032,6936804533563641110676),(1033,120960709206197),(1034,1148522370933645490),(1035,855785096552456327),(1036,274745968568901640),(1037,55529901023268),(1038,1153060609606779061),(1039,963872030854643752),(1040,9999908916),(1041,1139529467276443796),(1042,101708449873960),(1043,1842001935952134150),(1044,1053947328648847525),(1045,140754468577468),(1046,810717208602132532),(1047,115460667506835),(1048,118209782120595),(1049,14295687315),(1050,1139511872942653588),(1051,855785096552505513),(1052,1139511873076895892),(1053,1153060608197435573),(1054,56631627382820),(1055,1044936279962443912),(1056,1153060607592603709),(1057,140203236565190),(1058,9445872507302470000848),(1059,116010826260646),(1060,1107986675685179443),(1061,46733808001044),(1062,1153060609606820021),(1063,1144045712428294318),(1064,572008835561537558),(1065,968375087236792486),(1066,118209849516195),(1067,1148553160883331262),(1068,69822679760934),(1069,9076816018191838306482),(1070,45633759518740),(1071,4649079455616703496238),(1072,4095636601008770613294),(1073,4685936918815998140457),(1074,1153061709319946478),(1075,3136320334185749331972),(1076,463926290647785513),(1077,9335106447525834768546),(1078,32989040255012),(1079,572010484829143110),(1080,53332488618001),(1081,16980336855),(1082,9335097462319832735908),(1083,34088551882790),(1084,1139539361270186146),(1085,139650191966350),(1086,486444291267928132),(1087,74357571811289139212730516),(1088,9224412492627606724791),(1089,71335183677961888196108370),(1090,454892702644117542),(1091,1787980734951243780),(1092,51682885673030),(1093,69822679785510),(1094,98417364082708),(1095,55528894341140),(1096,1153052362061512877),(1097,1148553160883396798),(1098,11878760480),(1099,55531511914578),(1100,114905475416096),(1101,1556667),(1102,1026919676791791668),(1103,4686022489958167199788),(1104,1026920776303419446),(1105,81919790981188),(1106,579425762190514891893446639783),(1107,8634116660276118233255),(1108,131404458352762),(1109,53332488224785),(1110,67623992074260),(1111,495452588020785190),(1112,67627213692996),(1113,55531042111558),(1114,137453719216338),(1115,140202498285778),(1116,382843355278901268),(1117,828761849185280148),(1118,990895282047819909),(1119,9335097462319832473764),(1120,69825297104947),(1121,436895898602676292),(1122,128656552288446),(1123,9445881522749001547966),(1124,8560320698775009263749),(1125,30829748465705265861550086),(1126,454892702174330888),(1127,120958896734355),(1128,936845491127328910),(1129,936843839980814476),(1130,9371909852130196578344),(1131,43985163067409),(1132,32988100558865),(1133,114360551874702),(1134,120960977436820),(1135,12751888526),(1136,9194569798),(1137,118761685950647),(1138,1044961022799618212),(1139,990910679572062229),(1140,1013430876934627527),(1141,59380406312996),(1142,1144039658134085701),(1143,1153052362061488304),(1144,495452589698629654),(1145,936845491261546632),(1146,990895283725566097),(1147,631419243840446821342454792354),(1148,140204712927413),(1149,55528357437448),(1150,9076694401758298259591),(1151,990895283725705364),(1152,38387490413869084560539692),(1153,56630419439654),(1154,9076870068535266418854),(1155,63777626210742465494925444),(1156,131398552305702),(1157,414377900465856583),(1158,1153060609605869629),(1159,8412525992279229759508),(1160,140752589619407),(1161,1153060608130326709),(1162,454917444138770437),(1163,103366442524836),(1164,8781474434586324025489),(1165,1139548160517701693),(1166,56631627538470),(1167,463926292795170823),(1168,9194569796),(1169,1126004373065261234),(1170,123709488275639),(1171,66498779337617297264885796),(1172,120958897053844),(1173,55617339674526364237086783),(1174,56631157776422),(1175,1153060609606852796),(1176,56630687973398),(1177,9076843046387410083975),(1178,118211795779765),(1179,1022420481855627428),(1180,1153061709319823535),(1181,1022418282630906004),(1182,8781690634858913120422),(1183,1040457422433992870),(1184,43985028849681),(1185,12752117905),(1186,1031424932129947781),(1187,77380661434325732129390767),(1188,1107986675685302447),(1189,76473819184913246393303202),(1190,1040435979876753589),(1191,12349530287),(1192,77077654905422054855901346),(1193,56631627399206),(1194,1139540462862303355),(1195,56630687858696),(1196,5192928284428055190603983178080418),(1197,792725353370058887),(1198,9335065929974743187604),(1199,31133308234808715198767145),(1200,9076870068535266418886),(1201,7969952822021810364549),(1202,9445881518895945580706),(1203,17114259637),(1204,1130533264211607716),(1205,77380587570812985120686244),(1206,77380661402828021924462754),(1207,68916889244796382031970452),(1208,633901768398830479985848262697),(1209,66498779337617297734672482),(1210,25994192765705135744663556),(1211,454896551270432809),(1212,1153060608667197628),(1213,990909030103941189),(1214,15053092659383337893938),(1215,860283745827127432),(1216,8412706192894945697940),(1217,56826302738913760392159300),(1218,382843355748802580),(1219,3542180232853445001236),(1220,1153061709319946430),(1221,69825498669118),(1222,1130538760897487046),(1223,495452590638030889),(1224,1148555356550946997),(1225,1153061709118619759),(1226,454892702778163205),(1227,968371786755506323),(1228,14429888659),(1229,1148557009711120609),(1230,34088551628819),(1231,432396697558696005),(1232,53332421550148),(1233,572010485097603104),(1234,1153061709319692478),(1235,140202833838225),(1236,45633893752854),(1237,1153060607593251003),(1238,12751872135),(1239,418884249006489676),(1240,427893097528672332),(1241,1139548160517644476),(1242,463924642386993193),(1243,1139529467276443829),(1244,9445872513899875115196),(1245,69822679752751),(1246,247725470047715335),(1247,1144034165945630846),(1248,8117378109641073623092),(1249,792728651904909447),(1250,1134987380178149508),(1251,990910679573217301),(1252,125358017388685),(1253,69827176046639),(1254,441397847553171511),(1255,454910295165706260),(1256,69825296998447),(1257,972895731106496695),(1258,490941842641748012),(1259,490941842843090988),(1261,486444287844851717),(1262,200118431744049),(1263,140204713099502),(1264,140754603188407),(1265,140204712845502),(1266,463909248687333417),(1267,140202162667718),(1268,247725470584791078),(1269,463901001544704022),(1270,140754468692149),(1271,56631425687559),(1272,59380540940324),(1273,30528771529027799841030148),(1274,56631426277455),(1275,1153061709319692471),(1276,454917440850272261),(1277,105007051849766),(1278,59380540940356),(1279,55531578957860),(1280,968378385771675814),(1281,61028264697864),(1282,77380587498732848476881044),(1283,4021732513529488326700),(1284,69825297104955),(1285,8523595835),(1286,16980041909),(1287,56631627014151),(1288,1148522370866495654),(1289,572024229395554336),(1290,53331616120840),(1291,108312969494662),(1292,22542538678277),(1293,1026940575633997924),(1294,121510263562405),(1295,53332622827552),(1296,9261094287950891442270),(1297,76472675473250632373895236),(1298,250093207523088300872695193606),(1299,1783486482179801134),(1300,69826370846779),(1301,1153061709319946447),(1302,1153061709319471277),(1303,463901001477644326),(1304,66800715437450194964250757),(1305,8154397726069541183630),(1306,70730314890233267107274887),(1307,113811265822860),(1308,127008023109777),(1309,140204712886460),(1310,1328591578431897606),(1311,1837529677708247086),(1312,222105241526313),(1313,69822209974304),(1314,9076843046387410460847),(1315,140204712886453),(1316,140204712566957),(1317,121510397911126),(1318,981902380337037398),(1319,8412706206640183353512),(1320,1148553160883462334),(1321,60480052543575),(1322,38386863166017186210103340),(1323,1139540462862303419),(1324,463926292258414633),(1325,116004651442244),(1326,105011884048467),(1327,936845489248256133),(1328,8412688192243149996164),(1329,1153060608197230779),(1330,633901773896631307477961785506),(1331,8634103167071704154309),(1332,1824027674583752780),(1333,1783495277937418316),(1334,53332622442513),(1335,222855504344233872805989597190),(1336,103366442524835),(1337,9076843046386672386214),(1338,936844939492442252),(1339,463901001410486308),(1340,1139523418284261516),(1341,1040450275608117380),(1342,990904630581035153),(1343,1153061709319676109),(1344,114360954527884),(1345,1153061709118619823),(1346,53331616104480),(1347,569517405508739995734220275814),(1348,77077728917604721153613986),(1349,130307430326404),(1350,463924644199129120),(1351,56628540227631),(1352,463901001544548359),(1353,56631426162767),(1354,1765480330611507246),(1355,9408902454111483855017),(1356,28110661563314022130049030),(1357,727939573918184966781059522583),(1358,103366241173673),(1359,53331481591816),(1360,633902378470239620021729198242),(1361,1139548160517742812),(1362,1153060609606852828),(1363,756689958543065128),(1364,1035920279111000104),(1365,55531042029576),(1366,1144053405720756278),(1367,135255031472338),(1368,130298906689604),(1369,972878686729674885),(1370,6198763614035793444904),(1371,60480052568151),(1372,118759605018759),(1373,70126147029240945290018964),(1374,77078097654299220142841990),(1375,16510542037),(1376,936845491127328904),(1377,1044961022799421613),(1378,92368977051688),(1379,1062977070912282788),(1380,12349218949),(1381,66498779058364432614293574),(1382,1153052358302605393),(1383,490941842641748005),(1384,55531914567716),(1385,55531511914516),(1386,436899747497435168),(1387,9408979012556504359090),(1388,544758000333941088814342766726),(1389,549493036112338997),(1390,140754602672303),(1391,16040575151),(1392,1013430876733325493),(1393,140752589611153),(1394,139103322210449),(1395,13893091503),(1396,1031427680908943508),(1397,140754603163879),(1398,17114521813),(1399,9076870068535266394247),(1400,140754602811582),(1401,9194487876),(1402,1040450275608510662),(1403,10846928735012546469897),(1404,138546921259060),(1405,2555831227387850161384702540685318),(1406,120960776110213),(1407,1153061709319946415),(1408,101166412365969),(1409,8707908164912011411631),(1410,74357498236005667501957255),(1411,118761685901447),(1412,1139538264443338916),(1413,70126147164364328817426564),(1414,139102718173394),(1415,16980304085),(1416,26391030702085),(1417,16846094551),(1418,990910679572709523),(1419,9445804952206936891567),(1420,1044962122512498852),(1421,69823015346224),(1422,123709555343565),(1423,69822679760918),(1424,69822679785494),(1425,135254628827351),(1426,112711754195080),(1427,1153060608197492917),(1428,8560118013149324804231),(1429,140204713099439),(1430,140204712845487),(1431,9445795942808591663279),(1432,12349415557),(1433,1107986675685179539),(1434,90719708946482),(1435,55528894382125),(1436,140200014921894),(1437,10773132750418941878293),(1438,53330340872209),(1439,140752589652049),(1440,1139536614907412668),(1441,140204712960220),(1442,1648386740299874343),(1443,1040432681274720425),(1444,959367887847833764),(1445,454917444944371744),(1446,1139548160517439581),(1447,828762948898160788),(1448,4649011904371877331020),(1449,9445881522745243000943),(1450,9335079391288017813558),(1451,13356220551),(1452,243207025671061508),(1453,846777347407683732),(1454,1031424932129874068),(1455,981901280825409620),(1456,9408893419422357930129),(1457,116558232862804),(1458,255032272667680624427061526532),(1459,8449455565305607004329),(1460,138550881722422),(1461,108862792409223),(1462,9408911461862038323398),(1463,572008833883758630),(1464,1837528577726980174),(1465,1148545463832068262),(1466,38386715538020300621275180),(1467,887308094182588581),(1468,88859848212345678522023942),(1469,1040457421293019305),(1470,76473266007791356970631330),(1471,1842018980395655174),(1472,9408979025753060155582),(1473,1053963269956649108),(1474,633901773896631326170330546338),(1475,972894631594852499),(1476,1008923978503749780),(1478,3579091739247999860805),(1479,15101255878),(1480,8449626711987856973988),(1481,30829305680793252013326340),(1482,1837537925454880826),(1483,391858251249369095),(1484,1405084437868432473283262590027107037763125252),(1485,140202431144134),(1486,9408978988365301678134),(1487,101167352111273),(1488,116561924366501),(1489,47832447107091),(1490,454910295165779973),(1491,1013406682913554568),(1492,9445872504003465158832),(1493,572017632124526614),(1494,950360688592978068),(1495,234198726703366148),(1496,8265105231902517043348),(1497,47834460708872),(1498,9335097462319832539309),(1499,140754602672239),(1500,1153061709319692351),(1501,1148556458209312784),(1502,130306356584580),(1503,138005219827910),(1504,9408947493956518199486),(1505,117110136275091),(1506,99517144924305),(1507,14315123789751604518916),(1508,131406002446470),(1509,609136625549358436973200851078),(1510,101166412365959),(1511,118759605313683),(1512,1153060609606721597),(1513,1008923978503454856),(1514,1130524467044843668),(1515,936844941103079560),(1516,114360954724497),(1517,67707742059747063718666325),(1518,9408884439712303276198),(1519,2576081446922891215255984782090246),(1520,1639365795270721604),(1521,981897982155816976),(1522,3209981195393813356548),(1523,1567303803656110161),(1524,34088887328785),(1525,17181712589),(1526,10256777048639016419346),(1527,118761685328007),(1528,69826371084375),(1529,572017629976780822),(1530,38386900045993434027507756),(1531,140204712927415),(1532,1022438075987951764),(1533,53332622811168),(1534,138550881624118),(1535,3431499767861364768844),(1536,2140029502323630850052),(1538,2576140871672403003661194046357508),(1539,74357719601440899483492518),(1540,8412679160296561352741),(1541,138548129570897),(1542,628944875140655635248625090734),(1543,30224768984008543076139012),(1544,2048666987335829961805140569939974),(1545,572017632325853246),(1546,1008926177124515936),(1547,3320765255821304053764),(1548,1819487238497837088),(1549,53332153065540),(1550,463926292795285545),(1551,118761685926071),(1552,118761685704851),(1553,454892702778335252),(1554,1153060608667254963),(1555,130306893258900),(1556,589330189420618157237992784041),(1557,135252212621487),(1558,118761685418119),(1559,247606143699950350403966746630),(1560,3984951630218375176245),(1561,69824827506767),(1562,30226798337552225449451541),(1563,454896551270432813),(1564,234199826416320516),(1565,1783478785128718412),(1566,17114194065),(1567,1139531664151527478),(1568,27203967239140392348729348),(1569,1153060608667295932),(1570,104465886945446),(1571,1139536614974324900),(1572,3542193746401441669189),(1573,8523726907),(1574,117661570228361),(1575,29140078370836),(1576,9076870067985376362662),(1577,454892702644117512),(1578,2287666511357753499685),(1579,1008923978503725225),(1580,609138438938087858917432672390),(1581,40878588655868442544141185239355818118),(1582,463904850171043881),(1583,463901001410486280),(1585,3136189716049103593478),(1586,549493036112338963),(1587,143617668984422448746939432964),(1588,9076770979994460938406),(1589,1071984270166507591),(1590,15053115172981817532478),(1591,116561924366485),(1592,572013782222954537),(1593,71335183677961894102401192),(1594,891803995416363143),(1595,38386936971016125895204926),(1596,14647264289761727758386),(1597,14647106637931078631428),(1598,423386199232012307),(1599,572013783833829438),(1600,13429684591007916957716),(1601,727935039856128656355845505030),(1602,77380586962747861326274601),(1603,1204366),(1604,1783460090746355756),(1605,463926292661051433),(1606,69825297080375),(1607,9335083949869669654692),(1608,432396697558696012),(1609,1008923978503454729),(1610,161082346160172),(1611,387322213545590788),(1612,238717171281231877),(1613,123709353820308),(1614,123709353820341),(1615,38386936975519726462230604),(1616,2555831225272008593607271031193650),(1617,1153060609606910013),(1618,1139536064882180192),(1619,436895898468458528),(1620,995392284404072584),(1621,77380587633863378293080228),(1622,30829748429675369062522886),(1623,6375989316),(1624,1837537925454864445),(1625,222109872152620),(1626,113262449713296),(1627,1008923978503749768),(1628,56630687752199),(1629,28412966863737468869582852),(1630,1013428677709955220),(1631,360325356336767013),(1632,4685896383120817111084),(1633,76473007717346079250292900),(1634,14906752667249883291684),(1635,382836208453361669),(1636,2287643992259299680265),(1637,9445759881020787441764),(1638,3615931166055800913958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cc21783570309 0x103c14883a702c6 0x11ec5a18b548167 0x1bac1f888d682c7) (w 0x61630489a709a2 0x11ec22281630f16 0xa461ba869082c7 0x11bc0b182d98896)) (q (w 0x103c21984310776 0xb7630289e082c7 0xebe5a183a78ea2 0x157c50880590375) (w 0x17f42ff85a70ace 0x235c37546398b6a 0x324c1ca4655811a 0x43c32a86bf01ae))) (q (q (w 0x1d5c193813b027e 0x11042138445075e 0xb6425e84bb08f6 0x10c41dd846f02c6) (w 0x25aa0b1c40f0866 0x182c0e8c2f503a2 0x201a32ac53d1682 0xce20e8c53d03a2)) (q (w 0x9ec2f1829b0b46 0x11ec54c80ef05ea 0x11c1ca4339868e 0xb6422283390d23) (w 0x1e3425e8c3b0c62 0x1e843ca853d0caa 0x11ec1dd834702c6 0x103c218843308de)))) (q (q (q (w 0xb6623d83ae82c7 0x159c2b888790bc9 0x32942da899b09a2 0x18143c2870d0ea2) (w 0xdd45374339824e 0x159c655477f8692 0x95c0ab83f10b0e 0x11c0e681cb072a)) (q (w 0x172422287f9009a 0xa4c641496b8a7a 0x11c430985990cae 0x112c3bf8c3506ea) (w 0x30c062840f12d6 0xce63028339068e 0x25ac4d3c77f0895 0x25ae1a3840f0c0a))) (q (q (w 0x276609f83ed0c05 0xce4253896b074d 0x31420782d9085e 0x18e409f42d98186) (w 0x302a19cc609064e 0x14c1ca86bf00e6 0x1dfc23280ff00c2 0x3043c58441084e)) (q (w 0x2dfc1ba8712874f 0xe9c31cc42f0e2e 0xc9c09d813f021e 0xce43c584ab094e) (w 0x30c20782d90eae 0x26fa16cc0b302c6 0x134455184010b96 0xe9e24d860b17d6))))) (q (q (q (q (w 0x13f428685230f35 0x72c12c81570aba 0x1b0c0268047039a 0x30ec341844b0c2a) (w 0x12ac20783490efe 0x18e43ca8347094e 0x14f41d3878d0956 0x30c16c87a10f2a)) (q (w 0x2cc2078163018a 0x12ac34d837882c7 0x27fc29d89d50d6e 0x10c437d846f189e) (w 0x1d3a16cc15f081e 0x12c369463993c2 0x103c3028c848da7 0x25ae02381ca8e27))) (q (q (w 0x2752508c4e10c01 0x1bf439b89ff05f2 0x12ac2538a11085e 0x1c4c3ab83390f16) (w 0xce6059815f081e 0x138430588ed12e1 0x112c026896a8e27 0x129c31e86d38da6)) (q (w 0x1e84389878d0956 0xb6406280c30672 0x2cc207816302be 0xa543c483fe82c7) (w 0x1dfc03286d3072a 0x1a0c3338b7f0d1e 0xce6061840f073e 0xcd419b82610285)))) (q (q (q (w 0x18f60ac82951966 0x2f8a19cc3490671 0x1b942008aa50b96 0x25043058ae509a2) (w 0x1c4e207842f08f6 0x109c3898c93072d 0x32441d983b70882 0x261c0608339085e)) (q (w 0x2cc25684b10966 0x14ba389c40f02c6 0x62c0e4825904ba 0x16e4291851d0c7a) (w 0x1e6432186c509ba 0x183c30f86150c36 0xe44032836b06e6 0x32441db84ad072e))) (q (q (w 0x1e4c3ab8339085e 0x261c06280c30e26 0x12cc25884ad081e 0x14ca19cc1630166) (w 0x30c30f839f13fe 0x57c16c86d3018a 0x58c25884b30672 0x32420b1c0b3081e)) (q (w 0x18e43c642d9897a 0x14be02687f88673 0xa6231cc0610399 0x9ec30f47139236) (w 0x112c075860e8f13 0xeec2408c490d26 0x25ae07580b89237 0xa444b8c0eb0895)))))) (q (q (q (q (q (w 0x246c2568c3b0c2a 0x10c4219846f0776 0x103c13b8b97198e 0xc3c66483948523) (w 0x12dc35483db07ae 0x166431e84710d4e 0x33140ac85c50d12 0x190c30a861b16fe)) (q (w 0x2e5c14880c30c1e 0x1716663840f04ee 0x1a242cc82e10d51 0x18f613b88770a1a) (w 0x65462e85ed0a19 0x6542f5897c8c87 0x2ca354c2bd0576 0x10ba2e2c1630b8a))) (q (q (w 0x12ac61d87170692 0x30c5bf86150b8a 0x2e5c66380b30522 0xa460b1840f04ee) (w 0x225c4ff84690901 0x2dfc34e815f081e 0x30ec38b85328903 0x2dfc30a84810956)) (q (w 0xa440af87eb0186 0x58c13b8cc7172e 0x112a0b1c0b3081e 0xa461ed83d70d22) (w 0x16c426e855f18a1 0xf6c077844a8903 0x2dfc006839f0c66 0x3606180c5081e)))) (q (q (q (w 0x14ce1ba80650725 0x5b22e2c1950a19 0x5b622589310716 0x1c743ac82d11295) (w 0x1a463eb8305154a 0x246e302860b0f19 0x20b457c8b550d22 0x182c39e469188f6)) (q (w 0x58c64f86909297 0x10cc1dd80b308de 0x112a348c40f0862 0xdd4032879f009a) (w 0x414886830ca2 0x29be1d78aac9423 0x103c218847b0aae 0x2cc34884ad15f2))) (q (q (w 0x53c4a8469182c6 0x2da41418b4f1176 0x49c3a287570f42 0x194432e816c92a3) (w 0x1e5c225416d815a 0x1e5e016840f0ff2 0x3044a887551059 0x1a0c0b687968eab)) (q (w 0x103c01683491422 0x1e5e4a086d882db 0x11ec2688ae507e2 0x103c4a5816d085e) (w 0x1d5425984b10e7a 0x25462d184f4905b 0x1d3a5aac59d09e9 0x202c3a74b8b8c16))))) (q (q (q (q (w 0x2e2a405ca0d0ea2 0x202e416880b141a 0x16e40b689570f31 0x3f40a7806110fe) (w 0x1d143ab8b69169e 0x1d5425884b31016 0x58c05981270182 0xb7439a47558d22)) (q (w 0x20b6256880b8e8e 0x5b625384ab02d9 0x5b4217847b14dd 0x2be441684ad081e) (w 0x2cc3488755095a 0x15b44cd416d82c6 0x2a9466546918b62 0x17242f085dd0456))) (q (q (w 0x148c27a47558c0a 0x1e6c26e853d105b 0x17143aa89578f2a 0x1d565a883db07be) (w 0x29024cec0eb1339 0xa40e7825d0a5a 0xe7c361861f005e 0x14b62598a110d06)) (q (w 0x1d5418a81dd133a 0xa40e54755868e 0x29be5d1861f005e 0xeec23d846f0ea9) (w 0x1d5620784310866 0x1e845a883db0309 0x1d5464f81858f16 0x10cc237847b0776)))) (q (q (q (w 0xe5a3aac40f0862 0x12c3cf4b4f804a 0x184c07681930896 0x126c4e04be38c9a) (w 0xd242964c038e7a 0x12c418a899d03ba 0x2cc0b6840f1806 0x148c28d452d82c6)) (q (w 0xafc5f9818b0a9e 0x300e18a836b088a 0x1d046018af301f9 0x10bc23d89c103ba) (w 0x103c39f82d70a5a 0x5b43aa80c10562 0x1f82296c0b302c6 0x1c243c386051492))) (q (q (w 0x1114498895711f2 0x1f860938347081e 0x153c2ca89fb0bfd 0x255e0ca85c50a16) (w 0x103c3f08be50895 0x1d5401681630166 0x14b4059816302da 0x11ec0608a228fc3)) (q (w 0x1f843aa840f085e 0x14b4059816302da 0x2c4412e86608a5b 0x6342ad8baf0d76) (w 0xafc5f9827d0326 0xcda3f0c3150576 0x7e433986490286 0x129434285990b86))))))) (q (q (q (q (q (q (w 0x96412e8261056a 0x940158b110396 0x26740ee87e117ca 0x1d5420784b3062a) (w 0x19260c58480894b 0xe2c307864b0f3e 0x1a163c987a106ea 0x1e4c34286491745)) (q (w 0x24c43cc46498f42 0x192620784450c92 0x55c342c52309f1 0x9f415a8a410392) (w 0x1e6434484dd0b32 0x18244ab479f8f26 0x1a7c25b84710f3e 0x3b45f1861f0c36))) (q (q (w 0x103c324844b015a 0x129429687a10f16 0x5b43aa802d068e 0x17e2324c0b302c6) (w 0x18242af879f0b7e 0x1e6430f861b0b62 0xa4422585c5015a 0xb432483db07be)) (q (w 0x1e2c3aa840f068e 0x5b4252852d0f42 0x2eea148c0b302c6 0x11a40c283b71282) (w 0x1e84148842f08f6 0x5b420784a50a5a 0x20b2148c0b302c6 0x1d0432d84a589ba)))) (q (q (q (w 0x49c105452d8e7e 0x192609386d08417 0x21fa368c1271149 0x49c43c4755824e) (w 0xc0e09383028f3f 0x20a2416c1271189 0x49c18f4829824e 0x21ae093886a863f)) (q (w 0x256243cc12712d9 0x49c3b3487f824e 0x5609380148ecf 0x7a00dc1270035) (w 0x49c379401f824e 0x1c2e093870a8de7 0x28d2452c12714c9 0x49c53348c5824e))) (q (q (w 0x25b60938a8892b3 0x2a824e0c1271709 0x49c38349fb824e 0x288e0938b608e0f) (w 0x2e0a51ac12716f9 0x49c6144a65824e 0x49e09388a694cf 0x3244453c3b70721)) (q (w 0xa460df82909513 0x3332550ca19175d 0xb45d74b6184fa 0x269a5bec1bf02c6) (w 0x5b42078b7d01da 0x6fc0598291094e 0x2df61b985c4934f 0x2e0e5d18a19018d))))) (q (q (q (q (w 0x112c18783491941 0x3ac5c2c0af133a 0x12b40b6840f134e 0x6fc0598291094e) (w 0xcec1598598934f 0xace4e68a410b8e 0x18ac3458c191706 0x12fc23f87170d06)) (q (w 0x58c20789a7085e 0xa4425684a70956 0x269e0df80b302da 0x1a2c60c82b314dd) (w 0x11fc38b86831422 0x269c2188433097e 0x12ac0b68163081e 0x6fc05984a7095a))) (q (q (w 0x29bc1cf42b38522 0x2a84218843308fe 0xacc0ca8ba30ffa 0x5b414884ab094e) (w 0x6fc0b180b3081e 0x3b41ba844a82db 0x24c405680c68523 0xace016839f0c56)) (q (w 0xaa23fec0150d9d 0x269e3a7828305a2 0x19a24e6cc790cc9 0x103c44b4a118626) (w 0x5b2550c16d14df 0x24543374bbb869e 0x136452c891f040a 0x202a337c16d081e)))) (q (q (q (w 0x2be4550847b187e 0x2cc256880b82c6 0x27744ed4be3837e 0x86417d41c7838e) (w 0x26740e1830f09de 0x2e0c0e380c7072e 0x1adc60c8bbb0866 0x1c5c341862b0cea)) (q (w 0x2a8425e84bf08fe 0x103c25584a717c6 0x6fc0b681630166 0x5400f86c8838f) (w 0x9a42b1891885f7 0x28343a7462b8362 0x202e0df880a8ceb 0x3644edc92101f9))) (q (q (w 0x11a464883550a3e 0x5b40b1874516d2 0x2cc2598aa1038e 0x8224eec80b037e) (w 0xd540ab84330182 0x1d72104cc9113fe 0x19d23aec2d10506 0x71c0b6840f0412)) (q (w 0x2cc2598aa108d2 0x1e5a104c9dd1016 0x32441aa851f15ca 0x2774104873d08f6) (w 0x2a84234880b0966 0x6fc0b680b302c6 0x7c35f4209838e 0xc3c0fc86a08ceb)))))) (q (q (q (q (q (w 0x2f9415d84b70626 0x5840ad84330b2a 0x32444ff8355040a 0x71c0b68163081e) (w 0x6fc05984690412 0x1e5c1cc81848f2f 0x2cc550847b08d2 0x6c3654185838e)) (q (w 0x291a3cbc015003e 0x202e39e878d08f6 0x16c4194871110d5 0x13442b8899b0bfe) (w 0x172430385dd0fee 0x364476874293bb 0x58c0e3880b13ba 0x2a8423d84690cde))) (q (q (w 0x5b42708209030a 0x266a3a1c1bf0166 0x1d1c3a085b10abe 0x11a4337880b0e86) (w 0x2cc0b181851542 0x61610481c7037e 0x32445f2802b13fd 0x2eec21784330fc2)) (q (w 0x12cc18a81dd133a 0x71c10481850962 0x6fc0b180b3081e 0x9dc5cb40b382da) (w 0x2aea0b6cb7f02c7 0x1ff20c2c1770a52 0x13da0e3c01f0036 0x14a40b982098a82)))) (q (q (q (w 0x54c0a782aa8cdf 0x5cc2a084fc8e87 0x169c2fe47e18a52 0x1ff62da83270fce) (w 0x202e1b2807503e5 0x1f9c5808abd027d 0x27762da814d064e 0x2a861cc839b096d)) (q (w 0x2aee00a801f0d49 0x2b72541ca8310f1 0x2b764358abd8652 0x292454185a10552) (w 0xca41054ae58b92 0x5bc59588789707 0x2cae15482af0b42 0x2de20b6c40f02d9))) (q (q (w 0xacc0cf4b7993de 0x1c4ce8ba30626 0x30ec3148659018e 0xace01684a70956) (w 0x1d125ddc07b0085 0x27743e4875702da 0x129c25583b5073e 0x10bc3e487310182)) (q (w 0xaca5f1c0b3081e 0xb5439842b382da 0xe7c1598bfc9807 0x1f2439884a70956) (w 0xd24059840f085e 0x306605987308567 0x12ec22084271761 0x3064614c7c90182))))) (q (q (q (q (w 0x50458086ea9833 0x1cc40608be30996 0x2f8e05987c91832 0x10ba601c0b31805) (w 0x1e845f1840f0566 0x3f40308bb28567 0x1e645f289309767 0x5dc49d84f90a4a)) (q (w 0x2cc39887570c02 0xb41a380c1051e 0x2f8e3e4840f085e 0x2f8a58cc5251631) (w 0x6c33a4be39806 0x83c19a4675802a 0x1a2a601c297185e 0x171c33285990332))) (q (q (w 0xadc60182f705f2 0x112c30084e10c7a 0x103c5a883db07be 0x2a8430d86150166) (w 0x67a2e3c6a704ee 0xaf418985038a06 0x143231ec4450576 0x9dc60182b70aba)) (q (w 0xbdc17c86689543 0x1a2c5478aa11833 0x18f4225860109c2 0x171c1ce84710b32) (w 0x9dc362861b0cba 0x1d14061816d02c6 0xb415980b30eae 0x103c5f18431085e)))) (q (q (q (w 0x171e4b387328567 0x10c40608bfd13b9 0xacc15887310f42 0x13f2159c0b3081e) (w 0x1e42345c5290a7a 0x2674225863d061e 0x31c5f28007015e 0xa3c05987210c7b)) (q (w 0x12ac34187c9005a 0x30ec32c8629094e 0x30a4207842f06aa 0x1ccc0a482b286ab) (w 0x1e461aa80b30e56 0x2a863a8830715d1 0xb41478be51709 0x1dfc20787c9085e))) (q (q (w 0xb41478be50896 0x2a843e4840f085e 0x1f2406083550f22 0x2bfa1aac2b3094e) (w 0x2ba4155886b0b42 0x1ca23c8c1770e86 0x2a86059873311f2 0x1e4449d85d709f5)) (q (w 0x1e4616a817715d2 0x1e143038add1655 0x1e4616a87430f22 0x134407e83f111c1) (w 0x14942eb879b06e6 0x24ec27c8cc309f6 0x1e343ca817715d2 0x30455082d50f22)))))))) (q (q (q (q (q (q (q (w 0x29bc218842f068e 0xd56159840f06aa 0x171c0d183231889 0x304154874310d6) (w 0xb4414180b30f92 0x1b221aac2b306aa 0x1b222e3c01d0026 0x444087820b0106)) (q (w 0x171e2e381330262 0x13d40a7859d1505 0x14f434585290fc2 0x1c841a787510c0a) (w 0x103c21783470166 0x5b431e47918b92 0x1a0c1cf86290cb2 0x129c255840f1876))) (q (q (w 0xb405983490c53 0x103c21888e1885e 0x1e7a3c8c2b30f22 0x181c550c7df157a) (w 0x1e143868ca515ff 0x29be3c882b314de 0x2a82595c52909e9 0x1ca4550c6070936)) (q (w 0x2a0a5c2c0b30de2 0x14f429487e116aa 0x2a0e38485c90c0a 0x1814541849b0fad) (w 0xacc3c88a6f170a 0x1e46207842f068e 0x103c21888e10eb1 0x14f41d348e18f22)))) (q (q (q (w 0x23843c688970f2a 0xe9e159840f0f22 0x27723c8c2d313b9 0x2386158871f104a) (w 0x1e7c00a807b14f1 0x2e2416986f10d4a 0x29be1f682530f66 0x11400d83b30019)) (q (w 0x109c087811314de 0xfb406082b10882 0xc9c09d813f0c06 0x129c25d85b50b92) (w 0x1f2406088e114df 0x123c60a48e18166 0x1e7c2a2882b0bca 0x1814384831f0aca))) (q (q (w 0x1e443944a83864a 0x1f245fb80c10166 0xe9c1aa82b311c2 0xb4c25d8b8886ab) (w 0x1d408786c08f23 0x126c0a680fd14ca 0x10c406087910f1a 0xd54399871d05a6)) (q (w 0x110421382b3074e 0x1cc2159c0b3081e 0xc3c5cc435598ae 0x181456e8a3a874f) (w 0x109c523835491c3 0x12ec23d80b30882 0x2e7457c43558566 0x2d3c31e4a4786aa))))) (q (q (q (q (w 0x1a8c31384590866 0xedc1dd869f0d42 0x2cc2078b51096e 0xd5452382b308d2) (w 0x189e5d8872888b3 0x18f600d80150d49 0x43c089860917d6 0x11ec05986f114ca)) (q (w 0xb545d9469f87a6 0x109c06c86270d3e 0xacc22c80b30882 0x5dc58c435586aa) (w 0xc7c181881088b3 0x259c1aa4325864a 0x16d419282ce86ab 0x99405042cf81b2))) (q (q (w 0x9fc1d3899c864b 0xd5c3a0861509b2 0x17242ab860515d6 0xe9e20784330e8a) (w 0x32c06b86cf008a 0x11fc343847b0182 0xacc1aa84ab08d2 0x109c03a8bd28c4f)) (q (w 0x189c059871f0882 0x1d0234fc3550e7a 0x10b4314802b107a 0x155c1d3860515d6) (w 0x11fc25586870b92 0x1143a280b308d2 0x2994087869f0d9e 0xacc37a862708f6)))) (q (q (q (w 0x1f7a1d3c3550e7a 0xe9a313c6070f3e 0xacc23d874515fe 0x1da21d3c3550dea) (w 0x7a2314c36b16f6 0x16ac44e81730442 0x1c416182c9063e 0x10cc36783470352)) (q (w 0x1bd406080cb01ae 0xb4c4ee82d30b6a 0x1cd4059871f081e 0x1b32110c355074e) (w 0x82a1aac0cb01ae 0x25aa1d3c26704da 0xbc30a899d05be 0x9dc0b6829b0866))) (q (q (w 0x5b6320840f02c6 0xa843028aeb0ea5 0x171a150c5c9075e 0x1d5a16fc6f90f3e) (w 0x277439842a18542 0x29bc2e3c73117fa 0x3045bf82a10166 0x1c5c23f868702da)) (q (w 0x11ec11084690956 0xbdc5cc469f8566 0x9ec3a9829909b2 0xd5c302861515d6) (w 0x1d5c2e48433075e 0x1a8e088820a875f 0x1e7c099813100fa 0x11ec20783ae8fbf)))))) (q (q (q (q (q (w 0x11fc343816d0d3e 0xacc23484ab0e2e 0x5b423d82a10442 0x12ac38b847f0d0e) (w 0xa8615984690442 0x205c14580d70d7d 0x2ff419387e70b8e 0xa8416e83af8e62)) (q (w 0x1c5c23f868702da 0xacc23482210956 0x181419c42a18166 0x171e15083398f16) (w 0xeec3538b7f0865 0x12de2348b51096e 0xde434e816d0d2d 0x103c0b18469096e))) (q (q (w 0xacc15085c70d2f 0x192c0b542a18442 0xe4402584b68b8f 0x136a25bccaf072e) (w 0x1d4a26dc75708f6 0xe441b986270d22 0x181c26883f109b6 0xa8423d86f90eae)) (q (w 0x2fdc1d744db8566 0xebe15080b309b6 0x2cc3988bf70e41 0x140e281859889b7) (w 0xa8425d86970565 0x82a110c221075e 0x1e6a150c323063a 0x1c465b43af96f6)))) (q (q (q (w 0x35c06586c10c4f 0x110421384bb0f22 0x2cc399875905a6 0x2ab43d046918442) (w 0xeec25b469f8442 0x103c2348b51076e 0x88434f87470d22 0x10b432a46a78566)) (q (w 0x11ec25b88ed068e 0x1a9c1eb86910f1a 0x8843d0869f0e8e 0x1d1a25bc40f0566) (w 0x1c5c61d816d18ae 0x109c25d84ab08fe 0x1ccc15984690882 0x5b625b82210166))) (q (q (w 0xc1c54e85a703fd 0x1e840b6878d03ff 0x195611080b30e66 0x5b432a86970e8d) (w 0x5b61598221096e 0x2e22110c34f15f5 0x2e3421742b38182 0x32c42cc44b7881e)) (q (w 0x2892272c61f09ca 0x103c57d836d0442 0xa644ca84e48443 0x1d12272c4330536) (w 0x1cc438c8757059e 0x283438f42cf904a 0x110462b46558e42 0x6a43f146918976))))) (q (q (q (q (w 0x2e2406b80cb0d9e 0x110421386910e6a 0x209416786550976 0x1cc462b8744859f) (w 0x181440e46918882 0x315a34bc5c90e3e 0x44c09c469f8976 0x14d438387408d4f)) (q (w 0xac27584ef09b2 0x1bd423d842d175e 0x155c30287d7121e 0x3ac2078447009e) (w 0x12ec34886970d3e 0x12dc23d80b3059e 0x109c220816d0f4a 0x694049805e859f))) (q (q (w 0x1a4661385e28aaf 0x1a5e223804f18c5 0x13c110469f881e 0xb3c20784470f4a) (w 0x2992167c16d096e 0x315c3944791821e 0xe5a3ebc441084e 0x3f40308609167e)) (q (w 0x200612b88008fc7 0x1d4038810f0d9d 0x204637a80fd14ca 0x22823ebc0b30fad) (w 0x13e240ec347030a 0x14f4395490f8a4a 0x2af443587ef112e 0x25ae37887310c0e)))) (q (q (q (w 0xdcc49d890f0f31 0x243e1a3860102ee 0x243c303874315c9 0x111c060896b05aa) (w 0x103c3eb8431085e 0x25ae0b682cf0166 0x13744eec769088d 0x22740b9854b09f6)) (q (w 0x1c7c207842f068e 0x16c443c87450166 0x181c2238abd0ed2 0x25ac37a873d0e8a) (w 0x25ae0b682cf081e 0x289637888e10e61 0x289416a890f0fc5 0x23e406c80b308f6))) (q (q (w 0xb3c20787d7088e 0x1d123ebc96b02da 0x1f5c37a873d15fe 0x1f5e167896b08f6) (w 0xd5219cc2cf0671 0x11042138b890c4e 0x76c5b987868c4f 0x119407f837303ce)) (q (w 0x1ca422084270182 0x25f20edc36b0166 0xbc1b9846d0c3e 0x10cc3f584e50efe) (w 0x3ac31381db0862 0x111c027833904ee 0x2cc20787290f4a 0x76e3eb82cf02da))))))) (q (q (q (q (q (q (w 0x79e3008b7b0f31 0x1cc2167c28b168d 0x160a19cc6f11542 0x309c293855f04da) (w 0x16c438c8abd10f2 0x18040b98b188c4f 0x189c23d842f068e 0x1c643048abd10f2)) (q (w 0x103c1b987990b62 0x19a418788768c4f 0x2bac38847e3833e 0x172430383731542) (w 0x30405983390c4e 0x5b40ed840f088e 0x189e00d8aba8673 0xbea26dc4db03b5))) (q (q (w 0x79c3ab42fb8036 0x2a6417a87f683cf 0xdac1b981e708f6 0x103c2198431009e) (w 0x5b43d2844709b6 0x1f5c207833903b6 0xbc17c8c0e83b7 0x3ac3f5829909ca)) (q (w 0x10c421981db04ee 0x1e94223804f0672 0x5b4059840f0fae 0xdcc1d788ec83b7) (w 0x7fc5d841e786d6 0x2cc3998441084e 0xce60ed87a10182 0xdcc47684590f35)))) (q (q (q (w 0x103c2198447068e 0x2cc0ed873302da 0x88425b43398672 0x1e942078447009e) (w 0x5b40ed83390e8e 0x1e7c494820a8443 0x2cdc3f1822f075f 0x1c1c2a2853d0f2a)) (q (w 0x9dc38e87330c16 0x1e343d0849b0f36 0x30405983730442 0x31430986570c36) (w 0x1e942078447009e 0xce43a380c302da 0x1d1c3d2869f03b6 0x8860b681db0672))) (q (q (w 0x136e5a385ab0ec1 0x13743f5815709f1 0x23b43cd87590a4a 0x10cc1a3837303ce) (w 0xce43a384470442 0x103c0b681db0e66 0xc6c281416d8166 0x76e15d82bd0bd6)) (q (w 0x1c845cb80eb0c29 0x79e154875504ea 0x9d41418b1f0e41 0x2cc398816d106a) (w 0x1bc43fd81e68443 0x253c0ef872083cf 0xe7c34381e710d6 0x1841c9834906a2))))) (q (q (q (q (w 0x1cc4110844501fa 0x12cc25886f1081e 0x77e06c80b302da 0x79e0cf865f147d) (w 0xafc282823b00a2 0x12cc207844b17e6 0x886059816d062a 0xd4421980250725)) (q (w 0x139624d87908673 0x10ba281c3511881 0x12c420785031512 0x3b40b684ad0966) (w 0xc544ce8221088a 0x2cc0b681df104a 0x1d542dc8aa883bf 0x1a7e37888250e42))) (q (q (w 0xf74282823b03cd 0x2cc18a85f516de 0x1e942078447009e 0x36434f47d782da) (w 0x103c0ef84470fae 0x20e43c941df8166 0x1f8e107833c8d3f 0x276a3fdc01d0f21)) (q (w 0x20d664883b705aa 0xdd422580470725 0x12b421688349073 0x77c0b684b30962) (w 0x20740c2869e91f3 0xd1c0ef82d5069e 0x61620788f9085e 0x1a7e4a7886b16b5)))) (q (q (q (w 0xb543a18b5d0c02 0x311240ec2d5103a 0x207421948f98542 0x3640ef840f030a) (w 0xce45f28432830b 0xc544ce840f0a06 0x88422280ed02da 0x12c425981850443)) (q (w 0x8fc2ad418582da 0xe6c5f88c6d103b 0x18dc21788350d56 0x1fe407783510c66) (w 0x111c1b9804f03be 0x103c61987a5015a 0x1c5a1cdc18502da 0x2b41cd84b7104e))) (q (q (w 0x6143d28447009e 0xe6e0b6840f1866 0x1d43648b5d0d59 0x2ac16a80fd179a) (w 0xd441a7804f0ff2 0x103c223839b0866 0x3640ef81850f4a 0x20420c2c1850fae)) (q (w 0x614059871f104a 0x10bc23d84330182 0x135c59541df881e 0x112c3a089ef0cb6) (w 0xa2c281877f168e 0x53403a86cf0156 0x12c420780c101fa 0xd3c44e83470966)))))) (q (q (q (q (q (w 0x1c7c0b68735104a 0xe6e0ef81850166 0xd241cd8c910f91 0x5b425684b30962) (w 0x18a444e439b83be 0x1cd41cd844703be 0x2cc0c2871f081e 0x12c42598220830b)) (q (w 0x6160b681850fae 0x30400683b713b5 0x61420788390866 0x77e169816d0962) (w 0x8860d381ad05bd 0x1c1c16fc5710a35 0x1be45c584d10a4e 0xdac3a982210e9e))) (q (q (w 0x318c22589310eae 0x103c41c84330182 0x77c256847b030a 0x77e207842f02da) (w 0x1342110c0c101f9 0x18f41cdc60b0802 0x20e400683b30e62 0x11ec3c88a650226)) (q (w 0x1ca4219842f0182 0x2cc20781df0de2 0x5b425884ad030a 0xa8444d820a801b) (w 0xeec2568c9083bf 0xede0b684b30962 0x182c35f44b7801a 0x4ea314c79109a2)))) (q (q (q (w 0x1afc3f0810f0542 0xd1c314849b0c02 0x1a2c386414d829a 0xd1c0a6814f0e32) (w 0x1841ca83f100ea 0x30406182210efe 0xd3c16981850f92 0x5b4258800d096e)) (q (w 0x5341db8bda829b 0x34220842705a6 0x1b240bc868a829b 0x12c428188a1008a) (w 0x30c00683470966 0x1f24060818509ca 0x12b43a78757096e 0x5360a686f902da))) (q (q (w 0xc8c150879f0d21 0x12de2d185ab059a 0xfc4272c60b09a1 0x1dfc2258047072a) (w 0x10c4061849b0a06 0x5343948731076e 0x12b425884b3001a 0x6140b680b3081e)) (q (w 0x53629384da801b 0x103c3d286970865 0x27321dbc00d030a 0x2a643fc82f904f6) (w 0x31dc62483170b82 0x282c02783bb081e 0x136e1b9834f06a2 0x2a94294853d12a1))))) (q (q (q (q (w 0x111c26d816c8c53 0x61400687a5081e 0x9ec0b5829a89b7 0x2a643fc865305f2) (w 0x61405984db0e2e 0xd443d2804f085a 0x111c0b68c33069e 0xede1db800d081e)) (q (w 0x1e9226dc2270415 0x103c218800d0d2e 0x5aa006c185076e 0xede14d8299042a) (w 0x16643448c31186d 0x17ac18c866116e2 0xaec32b865f046e 0x11141b981db057a))) (q (q (w 0x76e2598277081e 0x187c28188a7073d 0x76c225833901d6 0x3420781630166) (w 0x5b425984b1030a 0x2cc3eb800c8167 0x12c425985028167 0x30c0b1842f02da)) (q (w 0x3420780b30862 0x2f7c44441db830a 0x2cc217843103b6 0x5b4207816304ee) (w 0x1472006c00d030a 0x31340f840b39796 0x5b60b988be82c7 0x26420c2c5630a31)))) (q (q (q (w 0x22aa0edc20b0c22 0x1bc4e143398282 0x103e3058aa480df 0x18f629e852909ed) (w 0x82a345c307122d 0x22fc10546918a96 0x90c4358b67126e 0x1afa34bc1ef03e6)) (q (w 0x13da355c07500e2 0x1e4627c877f977a 0x1e9606c8303055d 0x1f262f8854f0a31) (w 0x1a5e0bb883f0d2d 0x13e427b803f1779 0x1f5e117820a807f 0xabc142816f0415))) (q (q (w 0x9ac03748118552 0x209e007818880df 0x20d618188f503b5 0x21e241cc49b099d) (w 0x1c41a2483f92ca 0x14a434b863d00ea 0x266a43cc1770296 0x612444c56b0b62)) (q (w 0x173445fc20b024e 0x125c0e348f58b46 0xe9c0b1490f890e 0x53414487b507d2) (w 0x146a0a6c1ab168e 0x15ac1c241638a9e 0x24a60178984922f 0x142a49bc8fd0681))))))))) (q (q (q (q (q (q (q (q (w 0xaf24a8c3930092 0xc8444d49658316 0x25f619182cc92d7 0x4ba26ac40509a9) (w 0x66c60049918226 0x58e1b581629387 0x82a4e6c5a302d9 0x5aa132c26b04ca)) (q (w 0x1934311426b992a 0x276e1f883908c9b 0x4ca508c30f1421 0xe9c5974a2585ea) (w 0xf92180c3010f3e 0x14f41808a63074e 0x46c10543018a52 0xa240c2820a8237))) (q (q (w 0x16e415082cd0b56 0x291e48085f687cb 0x18f2537c79f0bc1 0x1b540cf4a89829e) (w 0x2a6623f84308dab 0x111a3d8c15d0f61 0x16c1c246438c86 0x25061fe8940953b)) (q (w 0x1bea554c2f50539 0x60a37dc29d1082 0x14f40c448418446 0x49c2b685188313) (w 0x26fa093c5b10416 0x82a556c55f0ac2 0xc841054abb8a8a 0x23ce13488f295bb)))) (q (q (q (w 0x82a572c5b9180d 0x159c4fd44ed89da 0x13da57cc79f0612 0x178a10ecc73043a) (w 0x161257dc5cb091e 0x62c0b14aff8486 0x2c661908b8282c7 0x4fa595c18b0a35)) (q (w 0x148c5634b3f8542 0x8b6116812c958f 0x13224fdc56d13f5 0x186c60c43f787ee) (w 0x1a462e68690969f 0x178c2a582a109d9 0x152425185dc89db 0x2d563d8829696a3))) (q (q (w 0x17925adc2791011 0x1a463cf85e10d22 0xf424bec1b112f9 0x35c45e4b5d80fe) (w 0x25f62dc897c917b 0x2f605e84770849 0xbca212c5a712f9 0x2f61448881017a)) (q (w 0x3162179c0650399 0x11de04b809304a6 0x238a440c0db16c5 0xa0c4a24b6388be) (w 0x205e1698816928b 0x28aa594c2d31651 0x18245714a2b8c0e 0x2d9e3058ba895c7))))) (q (q (q (q (w 0x2912544c1551511 0x84c5034b718b72 0x29ce2db8a72940f 0x76a5b9c5bb18d1) (w 0xb5443c41db8606 0x2046538881090f3 0x1d52538c60515f1 0x92c23b47438e86)) (q (w 0x11de0cc8a2e8497 0x532510c5a71441 0xdd433b414d8a4e 0x12de2ce84b686eb) (w 0x2a2a33bc3071019 0x10f42798ad9001e 0xaa42d385e30b5a 0xc1c07382af0942))) (q (q (w 0x203641d891289e7 0x1fea0ebc46103ad 0x1e7c27647fb8196 0x12de0aa84b689db) (w 0xca441dc3211149 0x28be2e4870d1227 0x2aea56cc18b1259 0x1e7c2f085e50b9a)) (q (w 0x166c2d382cc9577 0x82c3cf8a2c95f3 0x2dee302896b157a 0x77e150894303bd) (w 0x172449c883b0205 0x26e43f7483b8c0a 0x1fbc0fe84da9373 0xb444a3887f054e)))) (q (q (q (w 0xa9e089813a83fb 0x7f226dc2031469 0x1cc07f41fd8506 0x126c4c08a0490ff) (w 0x21ea4a3c60b060e 0x14bc28647ab8f56 0x21ac408452f91e2 0x292418f81029023)) (q (w 0x22b619788ac9303 0x21bc5b781630be9 0xf0c1b24163895a 0x2e0e24384ce940b) (w 0x2e162ce85ab058d 0x1374563822318e5 0xb3418685f4971b 0x147428d85ab0a9e))) (q (q (w 0x12b42dc886f06d6 0x2e66169814c972f 0x162a5c2c2d31709 0x226619e82571132) (w 0x82a5ceca710f35 0x30ba4d5c86b1356 0x227a5d4c1f705ee 0x57c37d4bb191f6)) (q (w 0x2ece20e882e8df7 0x223c14e81670e91 0x2f2e02481a0977b 0x148c29e8b8d1681) (w 0x122c24e8626979b 0xf601e843e97a7 0x1d8e2e487630f89 0x1e32521c2591485)))))) (q (q (q (q (q (w 0x24409f4bdb8c0a 0x121c24b8b5e97bf 0x2f9611784ec97c7 0x82a12ac1b104a9) (w 0x20c3eb4c01848a 0x4c40998c190222 0x8e01180e50c36 0x16fc57c88a90a31)) (q (w 0xf942a285e30b46 0x5e446443e58b72 0x1ed416647d789ba 0x1ea42f7830d0a9e) (w 0x16e42568b970b1e 0xd141a087609153 0x2e5e60c8bbc8ec3 0x2ef618b832f1779))) (q (q (w 0xa62603c27b0171 0x34c4674c0f84f2 0xbe43f1829c919f 0x12b43d481628fc7) (w 0xaf4028844c82c7 0x2a6c4454c2981da 0x19c30a4a9b9642 0x29be2508a6e985f)) (q (w 0x166c2d185bf0f91 0x7b4626851a8f93 0x13441cd857b0ae2 0x209c1c245718a4e) (w 0x134416f839b0ae2 0x23ac14b42df8a4e 0x9840e7457182be 0x6c00f833e8af7)))) (q (q (q (w 0xd6e1b0835b0762 0x256400f83430879 0x209e1d8801b002a 0x22a2475c1b11575) (w 0x54447548a98356 0x22a629388a891d7 0x2eac44383dd144d 0x43c3574887889a)) (q (w 0x289e098813300f6 0x1ea2618c5ad12f9 0x221c5d58449047e 0x172c20d88b4910f) (w 0x56400248b58942 0x29ba002c27702be 0x29ba49cc5c91272 0x1724250876313f6))) (q (q (w 0x27ee538882a8ec7 0x71a49cc7091271 0x18145754bab893a 0x122c5d54c358b92) (w 0xec01b80a29757 0x5643324c3786ce 0x196454d4c3f852e 0x32ec4434a9b8cca)) (q (w 0x322443c4b1082a 0xa5a620c60f0c4a 0x31f2624cc410056 0x165c14b4c4d882e) (w 0x2d6420b844898a3 0x63443b4c579882 0xb4c1674c598636 0x33c06f86cc859f))))) (q (q (q (q (w 0x318e04680a298c3 0x17cc46085bf0e25 0x1aa411b866a8e27 0x3ac5d1899d189a) (w 0x9dc38787b1082e 0x1aa63f58765042a 0x1aa44dec0ed1379 0x107421e46a984ee)) (q (w 0x118c24984ce98d3 0x109455d4c778c16 0x30c410544258bc2 0x30c601d8083087a) (w 0x169460a83cd0879 0x15cc29089b30702 0x6d41f284b70aee 0x44c2128c310d9a))) (q (q (w 0x20cc09981310222 0x16e438482f501b6 0x1e1429a857087cb 0x25ea290caa50bba) (w 0x15c637d87370182 0x3e414c81b51091 0x21262dc80c118c2 0x221c61986d3182d)) (q (w 0x165c13d802d0696 0x57c4bb8737053a 0x8945c68132910f 0x14f4563852318e6) (w 0x2124443878509ba 0x1ca415884ff07ca 0x128422087091732 0x1cdc473829c9093)))) (q (q (q (w 0x239e394878502be 0x178c14e85a5138d 0x148c5638b8d02ae 0x12841f288e70a7a) (w 0x1c242208b991092 0x21263358a3e87cb 0x7b44d982250311 0x149c1d380710f92)) (q (w 0x1b8c1308b108313 0x1aa407e8c4100da 0x1b340c4872905ae 0x233c09980230222) (w 0xbd417b84a10262 0x267406d8709001a 0x62c59080ed062a 0x6261f2874f1116))) (q (q (w 0x9dc354cc490ec9 0x2674076818911cf 0x1d3c00683151642 0x62663b878d07ca) (w 0x6260c48c770e79 0x4c41cd811316bd 0x20ac3b786fb0182 0x3417a849b100e)) (q (w 0x125c5d043e58c16 0x148c5e68ac709ea 0x221c3e7876f09ba 0xac45cc872507ca) (w 0x1db438084ff0882 0x340c487770e72 0x1c942a282de92f7 0x182c1f288070bca))))))) (q (q (q (q (q (q (w 0x62c47382f50936 0x2c84445899d01da 0x11044bd874b062a 0x6243bb876d0e72) (w 0x9dc4bb42df801a 0x25ee13b89ea87cb 0x271e29e85231719 0x1b9a51fc593088d)) (q (w 0x164c4934b8d87fa 0xff446b4927881a 0x305e1908af091af 0x30c62e483291381) (w 0x9dc0a2890d12ed 0x18a42e5835a828b 0x259428e4629954a 0x15c42d28520921b))) (q (q (w 0x10f41a386fc8a43 0x17842f285a50a6a 0x30429082f50ae3 0x3040e845218df6) (w 0x16d443241d1887a 0xd4c27546fb8aca 0x153c55b496582c2 0x136420d89729893)) (q (w 0x40c5788787182a 0x29fc38480db1862 0x12843c287c50a6a 0x127460a49738f1a) (w 0x82a24ec6290916 0x17340b683a7165e 0x2cbe294853d0b46 0x4ba35ec6590d79)))) (q (q (q (w 0x18a24e4c43d1392 0x164c5294c73965e 0x118c2674c798f46 0x320e2cf843c98fb) (w 0xc0638483010939 0x275224ec56f0b0d 0x25dc4f8834b03c6 0x78e26c815f0e36)) (q (w 0x82c20085450b0d 0x30c41908be3074e 0xc863808abd0bfe 0x190a182c3051355) (w 0x190e0ca83731206 0x231a481c80d0e79 0x139c61883471906 0x1f124d5c5350bb6))) (q (q (w 0x1d9406089ab0942 0x2b723e2c6f105ea 0x2f4c4d5caf1157a 0x1f143f785e10a8a) (w 0x5143788ab70a9e 0x2eda0a2c5c909b2 0xdcc62e85c5061a 0x15720a2c1450e56)) (q (w 0x1e8c35d819113ea 0xb4309891d156e 0x25dc14e8597015e 0x27c429a87ef05ea) (w 0x179c0af891f0e36 0x2d4c55b40af89b2 0x2bc39087c5864e 0x1fbe4f08750815f))))) (q (q (q (q (w 0x25da057c145015e 0x2bac0a2c72d17a2 0x2bac3c74add8b92 0x2b762e4827715ba) (w 0x2b5c20d86fb0f2d 0x137c0a2875304ea 0x2f420a2ca7f0b92 0x1b4c30d44df8b92)) (q (w 0x9e413d802d1482 0x25dc39b829d0b2e 0x113c39046fb82be 0xc3426f83350df6) (w 0x2bc56e81450206 0x1e3c3b18750828b 0x2bc56e81450e1a 0x516406871e815f))) (q (q (w 0x512227c9130bfd 0x305c3cb44df983a 0x238455e848b114a 0x29fc2e487110e82) (w 0x137c3b1caeb0df7 0x122c47044df8b92 0x1cfc5178af11436 0x122e53f84df0e1a)) (q (w 0x113a26fc7c50e69 0x1be2227cc490b92 0x122c26f844f13c2 0x2bc2e48763015e) (w 0x1d440fe873e889f 0x2bc245844f0e1a 0x1e8c15b87a8815f 0x23540fec92d0f5e)))) (q (q (q (w 0x21a439484410e66 0x10542a881e2889f 0x122e3d18ab70b2e 0x12c41cf878903c5) (w 0xbd4250857083c7 0x1ccc38789770182 0x8ec42444df84ee 0x1ea42fa886f07ba)) (q (w 0x12b418a888b1416 0x9dc2278b3709be 0x9bc04e8b3e889f 0x95c0e780690dda) (w 0x153c29a85830b02 0x1d640af8ab713e2 0x304204ec7330e3a 0x1e8c2a98a0f0b2e))) (q (q (w 0x282c48e8ab70f5e 0x274256848b09bf 0x25da04ec4ff0a56 0x10944be82f504ea) (w 0x1e6c3ac84a11576 0x109604e87330e3a 0x2aec1258323027d 0x128447580db096e)) (q (w 0x1cb439084b78b72 0x227a295c4410de2 0x178449385bf1866 0xbd417c84a101b6) (w 0x14ac0af84ad110e 0x2bc227809d084a 0x1ca42508520813b 0x306414b409d813a)))))) (q (q (q (q (q (w 0x3bc3fc861d02ba 0x6440cb8597082e 0x190c49687af0f46 0x6f2212c72b095a) (w 0x239c619855b05f2 0x31344de87a90bea 0x282c13b8c59062a 0x6f425b8750837b)) (q (w 0x1e5425684250f1e 0x2743c2870d0e56 0x276057800d0882 0x163411d89651809) (w 0x31343d485f516de 0x1d1c25683150fe6 0x29520dec80d0e3e 0x29c03088fb1982))) (q (q (w 0x2aec1178269011e 0xfcc1fe847b0db2 0x13242638bfb07e2 0x250a227c4ad0dea) (w 0x128455d84b78646 0x1d1c22781410db2 0x113e39a86f50e3e 0x113a290c0e10eb9)) (q (w 0x2bc04e81bd101a 0x198403388fa815f 0x8ec2ad86bb0c26 0x1ea42fa8b6f1866) (w 0x1eec18a8c4d01da 0x15ea0deca0b183a 0x2bc481444f80d2 0x203439f40af813a)))) (q (q (q (w 0x157204ec09d015e 0x2be35d898f14b2 0x2382295cb1118ad 0xc645aa45718e1a) (w 0x15ee13b89bd189a 0xa5c4de8a090f61 0x15ee13b8c4d0af6 0xc34390818b15f1)) (q (w 0x1cb42f987f3125a 0x16fc22087d911aa 0x1e8c0e18c508b03 0x95c0534643925a) (w 0x190c260833d0122 0xe4c37683f100c2 0x1e6c1b989410722 0xfc412b85868c87))) (q (q (w 0x4fa3aec4c9067a 0xb3436d476387ce 0x1be23c4c24304d2 0x1e243488151059a) (w 0x1d740a087630b0e 0x17bc3f9830d0a9e 0x160432184ad0be6 0x271c0e8834706b6)) (q (w 0x30945a184e1051e 0x16fc2d2859b0a7a 0x201c17a8aa50b96 0x2d0c59387468b03) (w 0x5162c081448c87 0x1d8e1348ad91231 0x1d740a086d90d22 0x77439a85ef0a9e))))) (q (q (q (q (w 0x14f437a89c70e82 0x201c17a8aa50b7e 0x5142c08643095a 0x51604e84a1101a) (w 0x87c2c0c2690415 0x1a43718091014e 0xe441c983f100c2 0x7441a3835b06e6)) (q (w 0x1c2414789c70f0e 0x17342d281450e52 0x240c04e8aa50b96 0x201a0a2c4a1028a) (w 0x27604e81450942 0x1a0a0a2c57b0f79 0x2fec65980091982 0xcf412e83370992))) (q (q (w 0xb443aa41d1895a 0x3844d3457b81c2 0x59440d8b368c87 0x137c348c389113e) (w 0x170443787f30caa 0x13240048bff082a 0x1ccc0068bfb098e 0x12ec04e860511aa)) (q (w 0x1cc55a44df8882 0xcd418689428eab 0x6c20180a68ebb 0x44c352807f00da) (w 0x4c445e8133119e 0x13c620478981b6 0xa5c43780ad02ce 0x230442887a90e26)))) (q (q (q (w 0xc1c3ae871f0662 0x9a43c482f50bae 0x50436b87df011e 0x1ccc25086f1001a) (w 0x12ec04e860511aa 0x1cac26f80db0882 0x175e03680fc89bf 0x1b02004c0090991)) (q (w 0x30dc036843d083a 0x23c03f807b014e 0x36c3ef82691502 0x1c4e38e86ed0942) (w 0x22140e780490a55 0x1f7a3d8c15f1902 0x1bd439a84a1096e 0x12844b747bd8db2))) (q (q (w 0x20843de87c5860e 0x282c0de8a410f62 0x1ac40a083f10e26 0x198c34184c7098a) (w 0x181426f800d135e 0x209a3ecc4bb013a 0x1bb438984070806 0x12842648141101b)) (q (w 0xff4389481b81b6 0x119c40d885187e2 0x197c5e548878c0a 0x56c47d86c50392) (w 0x22963f9889f0ab6 0x72405a81610501 0x229426c85050b32 0x13c198832f028a)))))))) (q (q (q (q (q (q (w 0xc5c3f98449088e 0x1e8c1c68bb0828b 0x262c5f881450992 0x111c4438a0b0b82) (w 0x12ec04e87d9082a 0xc1c3a3414589be 0x206c1df8afb0dfa 0xfe41a58579098a)) (q (w 0x2fec0a086050e26 0x163426c889e8503 0xeec273857982b6 0x13ba3ecc3bf13fe) (w 0xee41da84e70af2 0x51414087d9098a 0x51625d809d09be 0xe9420d81131391))) (q (q (w 0xa0606d84a11036 0x1ec441043a587e6 0xe641b681bd1596 0x1a6434d86b51482) (w 0x34262847b0906 0x282c1ce839909be 0x12ec04e8605074a 0x1fb443741bd828a)) (q (w 0xe940de83d507b2 0x12ec04e8605028a 0x36c250880c828b 0x2a7c4d788aa837b) (w 0x22d40de814100d2 0x12ac256800d0c0a 0x12ec04e8145094e 0x9a4581414589be)))) (q (q (q (w 0xee620b844a874b 0x74417c8425113d 0x1fcc3a88a0d0e7e 0x2426389af08da) (w 0x1e5425684df001a 0x51425d809d0c0a 0x153c12a875083a3 0x2fc43f9878f061a)) (q (w 0x26bc23683731316 0x95625684c51596 0x1b41b38c690d59 0x2a043ed80a700fe) (w 0x1096047826901b6 0xfc4565836d04a9 0x1f7c134808f084a 0x340e881410dca))) (q (q (w 0x18143ca84ad0e1a 0x36c25084bb013a 0x1ec1b341d1828a 0x106c089843d025e) (w 0x1f7c21284031436 0x1c340a086e501b6 0x7441d98bfb0942 0x2743028795095a)) (q (w 0x16120a2c1450976 0x271c10e86e90a9e 0x74629e852309ba 0x1ea412ac81d0bdd) (w 0x36c21f43678b1e 0x164c5bc844c884b 0x272225c7a306e6 0x195226fc4bb0c0a))))) (q (q (q (q (w 0x1cb43f981d1051e 0x148c1d241d18e66 0x1bb43cd80db0fbe 0xcf21d2c53d0e3a) (w 0xe9444f825d1032 0x111c3d1838d03a2 0xfcc5ff841508da 0x2fec0a2800d07fa)) (q (w 0x13241f884c708f6 0x1b436041d189be 0x9a40478a5f014e 0xfc41fe86ed0fbe) (w 0x100c1d245798e3a 0x1a41c886ed06e6 0xecc54f83bb137e 0x1fec2bc84cb135e))) (q (q (w 0x235445a84a101b6 0x74425684ab094e 0x514006844109be 0xcc463f872c83a3) (w 0xbd4183875d138e 0x181413487330f12 0x23c0a284bb013a 0x1bc425080db0fbe)) (q (w 0x137e0e881410dae 0xa420b80650c1d 0x306c3498447072a 0x120e4d7848306da) (w 0x1f7c4a182490a35 0x1bb43cd85750afa 0x36c30283a50e3a 0x13b415089428cab)))) (q (q (q (w 0x271c16b87110dce 0x14f44d98309060e 0x55c15687bc8d27 0xcbc62b821b189e) (w 0x17cc3f9889f0662 0x1a4c2d385bf0baa 0x19c06d80fd0caa 0xe5c1b5837300c2)) (q (w 0xf041dd85330722 0x13142418399077e 0x137c0e88141001a 0x86e25d809d028a) (w 0x8bc2ad81b906e9 0x2b1c3888b8d0fbe 0x29040e681cf02ae 0xdcc1c683a51416))) (q (q (w 0xfe41f983f10a7a 0xe4a0dcc0db0d86 0x10f41a38533185e 0x6e4223840d082e) (w 0xfe4341868701b6 0x7440a0821b07e6 0x274302814509be 0x100c4df41b98976)) (q (w 0x86e1d286ed080e 0x2b1c3a98a0d0ed1 0x197c0d081c902ae 0x14ac2ad8c4f0d8a) (w 0x1fcc44f83170662 0x14f400685f30bde 0x112402787a3073a 0x86c2e08415088e)))))) (q (q (q (q (w 0x6e423384150f46 0x137c0e88141028a 0x128425d809d0c0a 0x2fe42be84f48343) (w 0xe440308347014e 0xdcc0478269072a 0x128406d821b0fbe 0x14f438e86ed116a)) (q (w 0x68426084ad0c0a 0x2740a281d10282 0xb443a141458976 0x105442f8a528343) (w 0x24b43d181990b26 0x1d44454878e8373 0x178417a86a883a3 0x30a438985c904d3))) (q (q (w 0xfc4626800d04ee 0x13241fe84c708f6 0xe3661a86fa86eb 0x1c743768bd90609) (w 0x6e41ba838d0e8e 0x2fec0a283f307fa 0x131c23d84c907e2 0xe7616a881086eb)) (q (w 0xdd430288510991 0x9dc006826886eb 0x30a462684a10b92 0xfc4389426984ee) (w 0x9a2140c1410502 0x9a61ba82810c0a 0x2b2c1fc83f30371 0x1284410838d06e6)))) (q (q (q (w 0x9a41ba800d0502 0x9a4302828084d3 0x17043f9426986ea 0x2a6a1bac00d135e) (w 0xc5417c85f50476 0xe3650588e71116 0xfc42ba8c6b1595 0x1e8c61981e6874b)) (q (w 0x17d43d480ed0476 0x6fc18a87bb16de 0x28f20f3c269028a 0x112c3d7804d082e) (w 0x2f9a134c92d0f46 0x112c20a86570d2a 0x1c445ce43c18f46 0xcdc18681030ea6))) (q (q (w 0x1c4c2e485e105ea 0x5140df800d0782 0x13241fe83f103ce 0x1b02241c4c708f6) (w 0x2c0404680df019e 0x1d6437682d311b6 0xfc41fe84830c0a 0x120e0f381450992)) (q (w 0x54c0a88b390df1 0x79c241828116f6 0x74434884468503 0x2ffc1e084150b82) (w 0x2426484c717f6 0x9837e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1764713253186938012756388855562244),(4,37886425921559209408052138093410951200),(5,8781695141208258961583),(6,712789),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(17,4462657532085593931245244517597190),(25,846777897163235461),(30,8117540287062857785477),(31,8560320698774942154901),(55,95119098388615),(78,9445872499604613038167),(87,118479379365666524575940649),(89,74357498236005668575559814),(94,5071174397523272421231499501068471),(116,8117526774614708363397),(129,140204712976574),(139,137453719216275),(140,959369536913703059),(141,986383987449807003),(143,9335178530961348583573),(147,631419546256495266526410383522),(162,1139527814988177495),(163,14647097629632178044934),(164,140204712960181),(165,125906229469331),(166,8523359633541422194850),(177,70126220505421030774784055),(180,10773132750418941878276),(181,10773348923201055662084),(182,9335097462319832473769),(193,810742502202318980),(194,9076843046387410395302),(195,1026915284316102788),(196,76776124638478873618284631),(206,10846928735012546469894),(207,10847144907794660253702),(208,135252212621460),(219,819750800968704134),(220,38084963770526202134626359),(221,1035923583082487942),(222,76776124624970825730080784),(224,279256165937225769),(227,981897982156111924),(232,564551739715944540302941544502),(234,3726656680788855595061),(235,1040455223410622626),(236,12684083248),(237,1148517422460141730),(238,572013783363805225),(239,100616857993361),(240,126457663250575),(241,172880558255041075104555483158537304064004),(242,117110337773713),(243,76472970765242960108511287),(250,4501505510174120886311),(252,220455974060076),(254,572013783833829431),(255,139103321890985),(258,454917444139106381),(260,1044961022799356068),(261,102266259734690),(269,5152358506206523412333478449823760),(270,71335183677961894102442152),(272,12349145109),(278,1067456477390913684),(284,30239925592079),(293,9076838540038198648975),(298,110621398517228527652814911),(306,837766848812695697),(308,463922444504580136),(309,30225285519868054475153412),(313,55531042127892),(320,76472970765258903228498007),(328,47834259185671),(335,441403896880578610),(336,105015642783906),(339,1794238),(345,1008923978503749653),(353,104465954168998),(354,9076770979996205637767),(357,1107989974287311029),(359,127005875314835),(364,3505300258253619970124),(365,33539064520742),(366,17114833079),(367,9372085527155850346583),(375,1108009767241474203),(376,140754603188455),(377,26391030841351),(381,981897982156128310),(384,77380587539285038480040032),(385,103915996954786),(386,9445872497403442348194),(389,1135011022027194523),(399,1148522920622260386),(400,633902378470239615075873005652),(402,6457121613859492298888),(412,6510313489),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(426,123155302629472),(429,1031444175731146949),(433,125358554316997),(434,116561924366468),(435,13503588675189469765710),(436,125358554259588),(442,38386863179532933029003319),(444,191321466445903),(450,117661570228358),(451,126457663250566),(454,21103563471624136574260021069619544070),(461,139103322210511),(462,9334867748498441519252),(463,224306412503116),(465,923326993851793540),(466,42706155455613266533751968173596065879),(467,102266461036706),(468,932334193106534532),(469,140203706294462),(470,986377388634980484),(471,9335043388884110295188),(472,119860593524899),(475,88255274419400942389723140),(476,47833453608979),(480,255044061281035537477307645992),(487,130307229155533),(498,454896551404675113),(507,436900846203306001),(509,436895898266763281),(517,3394583758416468148230),(519,1139548160047980764),(530,120960776315076),(549,10847149437785720930344),(551,2751758353),(552,34088820334630),(553,14497276102),(556,1040457421158785193),(558,572024229798355023),(567,52232909922324),(570,1153045214363582619),(571,56628540219439),(576,140203236565158),(581,38387195256958905714384937),(590,633902075611559374769184178350),(594,129757876101316),(603,12282355857),(604,4649007398023202455628),(618,1153045214430691533),(621,9335115471767922376866),(626,139103322210512),(628,224854221955118),(630,76473782494107423305220258),(632,1049447026616762533),(633,139102516609205),(640,69827176546359),(641,3320796782121629925382),(644,67627347927078),(648,131407277514886),(653,1071984270166769830),(655,55531042119757),(656,1026937825311236264),(662,882804489857040436),(663,33249260460533140584284164),(664,3726679202636424126496),(665,47833319546887),(683,891808944829300871),(695,1144045712428351662),(696,9408979013656687059044),(700,628950012632297810393914155089),(701,1108002618603905186),(704,837766849014022289),(708,9445881511203122577584),(738,495452588557656105),(739,14315123785353289572356),(744,140204243271867),(747,101165003055239),(751,53330475032593),(763,4685968447312394502206),(767,140754603065534),(768,138553766617157),(775,213856219611140),(776,1148555905367113890),(777,216055242866692),(778,218254266122244),(779,414377898519330836),(780,213858904293420),(781,222652312633348),(782,3318039),(783,224851335888900),(784,945855437886095507),(787,981897982156013608),(788,77380587539282839457087657),(789,127005875363985),(790,3186967),(792,3252503),(794,1153060608666992819),(795,3350807),(796,75319768064038),(798,1139536614974103716),(799,3318043),(800,3350811),(801,8265100715108749541430),(804,1040435979876753580),(806,2400521),(807,3252517),(809,3350821),(812,3252519),(813,130304208306228),(816,216057927548972),(817,213861052039244),(818,217707194990636),(819,216060075294796),(820,222105241501740),(821,224854020571180),(823,125909249401001),(824,220458121805900),(825,274751466596843564),(826,138553096519884),(827,139100570427539),(828,3252549),(830,3252551),(831,3285319),(833,222657145061452),(834,1040457423172173988),(835,217709342736460),(836,224307217989731),(837,139100570427556),(838,56631426146372),(843,76473118411300978417803400),(845,3318109),(847,76471347316702669369000084),(849,95669055668379),(850,756685010740740136),(851,1794190),(853,138549807693961),(854,1026900988382969956),(855,954843394345042004),(862,3006759),(863,138548264091780),(864,1143994578694602878),(867,963850593599782998),(868,819735405523927094),(869,1035908187637710950),(870,1008886589873487968),(871,810728206269186100),(872,69823804956923240656502951),(873,391858250309730311),(874,252558206272996199300352745478),(878,54429382639636),(884,76473265944723366846775390),(887,66498890031610684440100996),(889,1148557005482795170),(891,9261305965378909757502),(893,77380661434351022909472820),(894,486444289657053225),(895,118211594469559),(897,140204511649982),(899,77380587570814084632092834),(901,1148557007630278818),(903,454893802491289620),(906,69825901322327),(907,1837521980522930254),(909,463926291520200745),(913,454900949786730532),(919,139103590686901),(923,454900949786730537),(929,1107986675685302420),(932,18135842856281024290144260),(938,756685011478978600),(941,18135842856281025699545094),(943,8560329705973257527462),(944,574474000446768720772995268740),(945,71937838563611069886742615),(946,32989040254996),(947,9408668240540568223906),(953,140200014946470),(959,70126147164364328347664516),(968,8560320698774942154884),(971,1035947774888738918),(974,722988116472113698553806782468),(975,139100905914530),(977,56631157776466),(978,828761848916770978),(979,95118830026900),(980,69825297276990),(981,139650191990926),(982,108313439240333),(983,56631157776406),(985,131401304367238),(986,1071984270166614182),(987,140754603065555),(988,67624126308374),(989,69825297047574),(991,1130524467246309524),(992,77380587570808037050065044),(993,34088551882774),(994,9335079439122210029716),(995,1144019320726470803),(996,9261310487120478986302),(997,140202229817554),(998,103366240919692),(999,130306355789908),(1000,1153060609405583580),(1001,60480052568134),(1002,990910679573217461),(1003,8560329707623531487365),(1005,114358941237381),(1006,977373484559269928),(1007,9335043388883439091857),(1008,125907236135081),(1009,29140078297108),(1010,55531511914532),(1011,140200082071730),(1012,1139538264443338948),(1013,30240126828564),(1015,9445881522747792457782),(1016,135254360244403),(1017,69827176415287),(1018,1040449722765156487),(1019,1148557008301686972),(1020,243207025469734916),(1021,1802387),(1022,140754602623159),(1023,12349513864),(1024,12819243040),(1025,1139548159443697773),(1026,819737051435286580),(1027,1153060608197492924),(1028,3320765255823988736044),(1029,574468258824014915266424414372),(1031,959370087072440467),(1032,76471347307691621823561876),(1033,120960709206197),(1034,1148522370933645490),(1035,104465886945415),(1039,963872030854643752),(1040,9999908916),(1041,1139529467276443796),(1042,101708449873960),(1043,68916889267328125742186644),(1044,105015844151461),(1045,140754468577468),(1046,13691838654),(1047,115460667506835),(1048,118209782120595),(1049,14295687315),(1050,77077138383072243028754577),(1051,855785096552505513),(1052,140754468741336),(1053,1148557008704020642),(1054,56631627382820),(1055,1153061708849578146),(1056,851279296895164548),(1057,140203236565190),(1058,9445872507302470000848),(1059,116010826260646),(1060,4095636594410358423596),(1061,46733808001044),(1062,1153060609606820021),(1063,1144045712428294318),(1065,968375087236792486),(1066,118209849516195),(1067,1148553160883331262),(1068,69822679760934),(1069,9076816018191838306482),(1070,45633759518740),(1071,4649079455616703496238),(1072,4095636601008770613294),(1073,4685936918815998140457),(1074,1153061709319946478),(1075,3136320334185749331972),(1076,463926290647785513),(1077,1139514621721690274),(1078,32989040255012),(1079,572010484829143110),(1080,53332488618001),(1081,16980336855),(1082,9335097462319832735908),(1083,34088551882790),(1084,139103590326441),(1085,139650191966350),(1086,486444291267928132),(1087,118757189099653),(1088,10000318548),(1089,71335183677961888196108370),(1090,454892702644117542),(1092,1148557008704381135),(1093,69822679785510),(1094,98417364082708),(1095,55528894341140),(1096,1153052362061512877),(1097,1148553160883396798),(1098,11878760480),(1099,55531511914578),(1100,77379960363427504127967264),(1101,1556667),(1102,1026919676791791668),(1103,4686022489958167199788),(1104,1026920776303419446),(1105,81919790981188),(1107,51132458647620),(1108,8523220013702877814871),(1110,553977392339886100),(1111,495452588020785190),(1112,67627213692996),(1113,55531042111558),(1114,16980336853),(1115,140202498285778),(1116,382843355278901268),(1117,828761849185280148),(1118,120958896709765),(1119,609136625549358421578226147490),(1120,69825297104947),(1121,436895898602676292),(1122,8154442777460386963591),(1123,9445881522749001547966),(1124,8560320698775009263749),(1125,30829748465705265861550086),(1126,454892702174330888),(1127,120960574783635),(1128,936845491127328910),(1129,936843839980814476),(1131,53331011903505),(1132,32988100558865),(1133,114360551874702),(1134,120960977436820),(1135,12751888526),(1136,1148557007965823138),(1137,118761685950647),(1138,1044961022799618212),(1139,3099323250600973582342),(1140,1013430876934627527),(1142,1144039658134085701),(1143,1153052362061488304),(1144,495452589698629654),(1145,114360954527880),(1146,626473529050426283463456137378),(1147,631419243840446821342454792354),(1148,824253301151547554),(1149,55528357437448),(1150,9076694401758298259591),(1151,990895283725705364),(1152,38387490413869084560539692),(1154,9076870068535266418854),(1155,63777626210742465494925444),(1156,131398552305702),(1157,414377900465856583),(1158,609136625549358428167443202070),(1159,9335065932723052249140),(1160,140752589619407),(1162,454917444138770437),(1163,9408915964910768808070),(1165,141304223744096),(1166,56631627538470),(1167,463926292795170823),(1168,9194569796),(1169,1126004373065261234),(1170,123709488275639),(1172,3136216737647807332357),(1173,55617339674526364237086783),(1174,56631157776422),(1175,1153060609606852796),(1176,56630687973398),(1177,9076843046387410083975),(1178,118211795779765),(1179,609126650177158998776142250116),(1180,77380661434351573404393568),(1181,1022418282630906004),(1182,8781690634858913120422),(1183,1040457422433992870),(1184,53330877685777),(1186,125906363785349),(1187,9335079445719279796372),(1188,1107986675685302447),(1189,1157564204535513140),(1190,1040435979876753589),(1191,12349530287),(1192,463924642387099655),(1193,56631627399206),(1194,1139540462862303355),(1195,9445881440273816805417),(1196,1026940575633998021),(1197,792725353370058887),(1198,9335065929974743187604),(1199,31133308234808715198767145),(1200,9076870068535266418886),(1201,7969952822021810364549),(1202,55531914207237),(1203,17114259637),(1204,1130533264211607716),(1205,2089147),(1206,9408902454111483797666),(1208,391858252256043027),(1209,77380587534781438852317280),(1210,25994192765705135744663556),(1211,454896551270432809),(1212,1153060608667197628),(1213,463901001746030614),(1215,860283745827127432),(1216,9408979015303471472802),(1217,56826302738913760392159300),(1218,382843355748802580),(1219,3542180232853445001236),(1220,1153061709319946430),(1221,69825498669118),(1222,1130538760897487046),(1223,495452590638030889),(1224,120960977109132),(1225,1153061709118619759),(1226,454892702778163205),(1227,968371786755506323),(1228,14429888659),(1229,1148557009711120609),(1230,47832917008403),(1231,432396697558696005),(1232,53332421550148),(1233,572010485097603104),(1234,1153061709319692478),(1236,45633893752854),(1237,1153061706232332450),(1238,12751872135),(1239,418884249006489676),(1240,427893097528672332),(1241,1139548160517644476),(1242,463924642386993193),(1243,1139529467276443829),(1244,9445881522749269713084),(1245,69822679752751),(1246,391843407506776071),(1248,77380587633858430155210914),(1249,255033179546521786635035754500),(1250,1134987380178149508),(1251,9335092958717722132648),(1253,69827176046639),(1254,9335183032362221281449),(1255,454910295165706260),(1256,69825296998447),(1257,972895731106496695),(1258,490941842641748012),(1259,490941842843090988),(1260,1148555360443424958),(1261,14026326084),(1262,8486312973522206081076),(1263,140204713099502),(1264,140754603188407),(1265,140204712845502),(1266,463909248687333417),(1267,140202162667718),(1268,247725470584791078),(1269,463901001544704022),(1270,140754468692149),(1271,56631425687559),(1272,59380540940324),(1273,30528771529027799841030148),(1274,56631426277455),(1275,1153061709319692471),(1276,454917440850272261),(1277,9445881522746249633954),(1278,59380540940356),(1279,55531578957860),(1280,968378385771675814),(1281,61028264697864),(1282,116562259910788),(1283,490934144717955118),(1285,8523595835),(1286,16980041909),(1287,56631627014151),(1288,222105577119788),(1289,572024229395554336),(1290,53331616120840),(1291,108312969494662),(1292,22542538678277),(1293,1026940575633997924),(1294,121510263562405),(1295,53332622827552),(1296,1130504673821712478),(1297,1148517422661386385),(1298,120956212314173),(1299,66498742345049960996716628),(1300,69826370846779),(1301,1148557009711014095),(1302,1153061709319471277),(1304,66800715437450194964250757),(1305,8154397726069541183630),(1306,9335115471767049961634),(1307,113811265822860),(1308,127008023109777),(1309,140204712886460),(1311,54432134520902),(1312,222105241526313),(1313,69822142816288),(1314,9076843046387410460847),(1315,2576121063724932449367042206154796),(1316,140204712566957),(1317,121510397911126),(1318,981902380337037398),(1319,8412706206640183353512),(1320,1148553160883462334),(1322,38386863166017186210103340),(1323,1139540462862303419),(1324,463926292258414633),(1325,116004651442244),(1326,105011884048467),(1328,8412688192243149996164),(1329,1153060608197230779),(1330,120957151953044),(1331,71939646596761015184359593),(1332,1824027674583752780),(1333,1783495277937418316),(1334,53332622442513),(1335,9445872513898264248482),(1336,1148557005885464738),(1337,1044962121572991142),(1338,936844939492442252),(1339,463901001410486308),(1340,1139523418284261516),(1341,1040450275608117380),(1342,990904630581035153),(1343,1153061709319676109),(1344,114360954527884),(1345,77078356129417375983788128),(1346,53331616104480),(1347,569517405508739995734220275814),(1348,139103590228131),(1349,130307430326404),(1350,463924644199129120),(1351,56628540227631),(1352,463901001544548359),(1353,56631426162767),(1354,1765480330611507246),(1355,9408902454111483855017),(1356,436895898602676244),(1358,117661570228367),(1359,53331481591816),(1360,140204712927394),(1361,1139548160517742812),(1362,1153060609606852828),(1363,756689958543065128),(1364,103907405889556),(1365,55531042029576),(1366,1076487319165960318),(1367,135255031472338),(1368,130298906689604),(1369,972878686729674885),(1371,60480052568151),(1372,118759605018759),(1373,1153060607593136290),(1374,17181958319),(1375,16510542037),(1376,936845491127328904),(1377,1044961022799421613),(1378,92368977051688),(1379,129757876101284),(1380,12349218949),(1381,66498779058364432614293574),(1382,1153052358302605393),(1383,490941842641748005),(1384,55531914567716),(1385,55531511914516),(1386,436899747497435168),(1389,549493036112338997),(1391,16040575151),(1392,1013430876733325493),(1393,140202833797265),(1394,8781695141205239062694),(1395,13893091503),(1396,1031427680908943508),(1397,140754603163879),(1398,17114521813),(1399,9076870068535266394247),(1400,140754602811582),(1401,9194487876),(1402,1040450275608510662),(1403,10846928735012546469897),(1404,138001461469350),(1405,139104060399804),(1406,120960776110213),(1407,8781713156155114905767),(1408,101166412365969),(1410,74357498236005667501957255),(1411,118761685901447),(1412,1139538264443338916),(1413,70126147164364328817426564),(1414,139102718173394),(1415,16980304085),(1417,16846094551),(1418,990910679572709523),(1419,9445804952206936891567),(1420,140200551743650),(1421,69823015346224),(1422,123709555343565),(1423,69822679760918),(1424,69822679785494),(1425,135254628827351),(1426,112711754195080),(1428,1044935730206638215),(1429,1071984270166769703),(1430,140204712845487),(1431,77380587638366978658607266),(1432,12349415557),(1433,1107986675685179539),(1434,90719708946482),(1435,55528894382125),(1436,140200014921894),(1437,10773132750418941878293),(1438,53330340872209),(1439,100616857993358),(1440,1139536614907412668),(1441,140204712960220),(1442,1648386740299874343),(1443,1040432681274720425),(1444,959367887847833764),(1445,454917444944371744),(1446,1139548160517439581),(1447,2250741493062791380996),(1448,1153060609606852813),(1451,13356220551),(1452,243207025671061508),(1453,27203708975707367282163756),(1454,8707854109071898083473),(1455,981901280825409620),(1456,441397847418920998),(1457,14430150839),(1458,255032272667680624427061526532),(1459,1139538264174731440),(1460,138550881722422),(1461,108862792409223),(1462,9408911461862038323398),(1463,572008833883758630),(1464,1044962122311065775),(1465,972895729361543334),(1466,38386715538020300621275180),(1467,887308094182588581),(1470,495452589698506793),(1471,1842018980395655174),(1472,9408979025753060155582),(1473,1153060607929049304),(1474,124807321936041),(1475,972894631594852499),(1476,1008923978503749780),(1477,1157564204669730870),(1478,1035907085978312785),(1479,15101255878),(1480,8449626711987856973988),(1481,30829305680793252013326340),(1482,1837537925454880826),(1483,14905424104259827433478),(1484,1040449173949063330),(1485,140202431144134),(1487,101167352111273),(1488,116561924366501),(1489,47832447107091),(1490,454910295165779973),(1491,1013406682913554568),(1492,30225322444884697820577798),(1493,9335047913926496256052),(1494,950360688592978068),(1495,234198726703366148),(1497,117109934948499),(1498,9335097462319832539309),(1499,140754602672239),(1500,1153061709319692351),(1501,7231862348606625349765),(1502,38387121298823281423581190),(1503,138005219827910),(1504,9408947493956518199486),(1505,117110136275091),(1506,99517144924305),(1507,14315123789751604518916),(1508,131406002446470),(1510,76473081517835373604405416),(1511,118759605313683),(1514,1130524467044843668),(1515,936844941103079560),(1517,1157564207488548960),(1518,9408884439712303276198),(1519,13893091473),(1520,1639365795270721604),(1521,9335065932723455115348),(1522,76473782494107423305121839),(1524,34088887328785),(1525,17181712589),(1526,10256777048639016419346),(1527,118761685328007),(1528,69826371084375),(1529,572017629976780822),(1530,38386900045993434027507756),(1531,140204712927415),(1532,1022438075987951764),(1533,53332622811168),(1534,138550881624118),(1535,3431499767861364768844),(1536,860289795288826018),(1537,247606748421128088847904817158),(1539,3025504733163744821267),(1540,8412679160296561352741),(1541,138548129570897),(1542,628944875140655635248625090734),(1543,32989308690452),(1545,572017632325853246),(1546,1008926177124515936),(1548,222105442885678),(1549,53332153065540),(1550,463926292795285545),(1551,118761685926071),(1552,118761685704851),(1553,454892702778335252),(1554,1153060608667254963),(1555,130306893258900),(1556,423386197420032007),(1557,135252212621487),(1558,118761685418119),(1561,69824827506767),(1562,17114833127),(1564,234199826416320516),(1565,1783478785128718412),(1566,17114194065),(1567,119685870012375052243550249),(1568,378313914779222020),(1569,1153060608667295932),(1570,104465886945446),(1571,1139536614974324900),(1572,131398552559703),(1573,8523726907),(1574,51682885427219),(1575,29140078370836),(1577,454892702644117512),(1578,2287666511357753499685),(1580,571987392802971689),(1581,40878588655868442544141185239355818118),(1582,463904850171043881),(1583,463901001410486280),(1584,1008923424519667808),(1585,936828446482432135),(1586,549493036112338963),(1587,143617668984422448746939432964),(1590,15053115172981817532478),(1591,116561924366485),(1592,572013782222954537),(1593,633901773933502296321089151138),(1594,891803995416363143),(1595,16980386005),(1596,60480052510807),(1597,14647106637931078631428),(1598,140752589652181),(1599,572013783833829438),(1602,77380586962747861326274601),(1603,1204366),(1604,1783460090746355756),(1605,463926292661051433),(1606,69825297080375),(1607,9335083949869669654692),(1608,432396697558696012),(1611,387322213545590788),(1612,238717171281231877),(1613,123709353820308),(1614,123709353820341),(1617,1153060609606910013),(1619,436895898468458528),(1620,995392284404072584),(1622,30829748429675369062522886),(1623,6375989316),(1625,222109872152620),(1626,113262449713296),(1628,56630687752199),(1630,1013428677709955220),(1631,360325356336767013),(1635,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105432c845d0d0d 0x112e3d1844b0b1e 0x5942ca89f916b1 0x227c0278b37111e) (w 0x10542e08449088e 0x17cc4ea88b088bb 0x3bc0568bbd111e 0x1124223804f0712)) (q (w 0x18cc26286bb06ce 0x117433889af0cce 0x105c02387f881df 0x30cc226839506a6) (w 0x3bc1f9836d1836 0x240df844b03a2 0x5942c6889e8013 0xdcc0e889ff09ce))) (q (q (w 0x13141df83bb0722 0x26004839907f2 0x1cd436d88051789 0x3bc4548b8c81df) (w 0xff422588211602 0x6fc41284c917f6 0x3bc45486e683a3 0x9a40df88251602)) (q (w 0x240e881411042 0x5140df800d0502 0x36c3ef400983ce 0x2f5c048856e81df) (w 0x7462c2807711b6 0xdd423381b90435 0x2fec0068b4317fe 0x13241fe83f30012)))) (q (q (q (w 0xe320dcc4c708f6 0x9dc6148c4d03fa 0x15d4533879a83cf 0x2b2c314836b06e6) (w 0x80c5eb83f10806 0x36c03b87df03f6 0x2a242948b430dda 0x1ea44ee42698942)) (q (w 0x9a418a81e702c6 0x3429488790282 0x6e40048145037e 0x1cd40a687408373) (w 0x1e6a0f3c1bf104a 0x1612140c7591732 0x227c2a782f9112a 0x26bc236828117e2))) (q (q (w 0xf0423d81e71686 0x131c5fd83f107e6 0x6fc00684410992 0x2a2443c853d0a52) (w 0x112c1fc8aca83cf 0xe945eb437586e6 0x1dc3ef8707034e 0x36c25086db0ea6)) (q (w 0x53458086e6871b 0x36c1ba838d05a6 0x14a40df84410942 0x5041348a890a7a) (w 0x6e4004814503ce 0x6e62508b428013 0x31ea0e8c27103a1 0x22d441341e781d6))))) (q (q (q (q (w 0x1d9418680c115e2 0x29fc51d82f5066e 0x2cac15e42698c0a 0xdac2228527155a) (w 0xd2c26c83910f36 0x132c4d783b31696 0x15e425684a70956 0x1e5406d87fb116a)) (q (w 0x12b40a2800d04d2 0x9a6250800904ee 0xaf4189830f1959 0x3841ce43758f86) (w 0x2adc2b8873e871b 0xc342ff854f0df6 0x2bac51d82f5066e 0x2a521cec6050b92))) (q (q (w 0x2adc48e86670476 0x1c341c6873e874b 0xfe455e86fb074a 0x2bac1ce847b0996) (w 0x13ca1c6c5c90c0a 0xf063a3839d85aa 0x12ac2568145071a 0x9a61348009094e)) (q (w 0x24bc23d82f51131 0x17245a18605071b 0x2ab428d444b8a7a 0xdcc15e879b0316) (w 0xeec1c8836b088a 0x12ac26589af0766 0x15e2226c4ad094e 0x22d422684a10ff6)))) (q (q (q (w 0x34294844b01b6 0x9a400484ad028a 0xa41ac444d84ee 0x1d1a22ec3950722) (w 0x113429488790896 0x24256814504d2 0x2af437c8a6e84d3 0x11362e4860513c2)) (q (w 0x3be37c80ef0db5 0x2d2a226c2690899 0x110414083a509b2 0x51422687950e3a) (w 0x2425384ab095a 0x14a4225448384d2 0x117433c8c3a8897 0x132c1c883bb08bb))) (q (q (w 0xff40e886ec89bf 0xa041b984df07e2 0x34294853d029a 0x1d64169871d09c2) (w 0x120c2268441095a 0x536004814504d2 0xee20e8c71114dd 0xd2c61d861503ce)) (q (w 0xdcc65c839106a6 0xa0620b897084d3 0xee61b98cb91882 0x1ac31182810c25) (w 0xdac222890c8503 0x1ac32683b6888b 0xe441ca80290772 0x1ae13b83731972)))))) (q (q (q (q (q (w 0x18145758abd03a1 0xa414041d18b92 0xdcc65c8391072a 0x6fc0a081d10053) (w 0x240a684c1028a 0x50445a81bc83a3 0x2425681d1029a 0x128445a821a837b)) (q (w 0x6f4270814100d6 0x13040a281bf001a 0x2425681d1029a 0x12b40a281d10782) (w 0x30f4077406b8012 0x50425082dd0db6 0x1bb2077c06b029a 0x1d64169814103ca))) (q (q (w 0x24256814501de 0x26ba004c06b029a 0x1432035c4a70956 0xe345a140ef86d6) (w 0x13d20a2c5c90a7a 0xeba0a6c3c70786 0x2aa20dec0db0942 0x168c5fc85e30182)) (q (w 0x74627a84fd02ae 0x1d3c1b98c711235 0x243c3809d0e52 0x12cc0f141e598ee) (w 0xef448f848b06a6 0x78e38d815f13e2 0x1e8c3d784170ff1 0x23405586cc8437)))) (q (q (q (w 0xc342f6813f0a5e 0x71448485848503 0x86c140833504ae 0xfc403380690dc6) (w 0xd8429983910726 0x14f40e88373068e 0x71600481e30f0a 0xa8410582e70275)) (q (w 0x2a40538229011e 0x74603080690dc6 0x86e1b987090726 0xffc1ac82611931) (w 0x199c343868f0cf2 0x86c0e88395076a 0x340e2857f0afa 0x12cc1b981e30e12))) (q (q (w 0xac417a895f0962 0x30520e2c0091236 0x23c048820b0102 0x1a437180a9014e) (w 0x872040c70900c2 0xe4c1f880810afe 0x36c21e83470722 0x168c2d285cd0b96)) (q (w 0x1e1429e81c50bc6 0x246c1b9872903c6 0x1284004809d0e7a 0x13c44ed85848103) (w 0x10f4121824d068e 0xa842ec886b0586 0x22ec154853d0b3e 0x3845a485210af6))))) (q (q (q (q (w 0x274141870905a2 0x1e1c04083730012 0x20663b81e50012 0x22da0e2c0c11845) (w 0x110c2cc41d18836 0x136455b8c7f0bd2 0xc54590827703c7 0x30942cd82c883cb)) (q (w 0x23e419185451382 0x1c2448e818b188a 0x1d3c250800905a6 0x24c20f2c00903ca) (w 0xad40f1421b9352 0xc540f1c91d0436 0x62c47c874f0437 0xb5440881fb123a))) (q (q (w 0x1c240f2873d01c2 0x243c289730012 0x2410d891a83cb 0x27f44eb83908437) (w 0xb8c003810a843b 0x30643208279033a 0x1a0c1cf89010cba 0x12c42f4821d0696)) (q (w 0x23e4186820d18fe 0x8ec2a8818b188a 0x6fc1b98ab7123a 0x246c10d874f0e12) (w 0x876004878503ca 0x87439e80e10d3d 0x1c2410d874f05a6 0x20400481e50f0a)))) (q (q (q (w 0x186c0f38a9083cb 0x79e1878a110cca 0x103a0f2cc7703c9 0x86e544849318e6) (w 0x794004891b0602 0x181c63e421d8102 0xadc28642298926 0xa2408c424d91e2)) (q (w 0x5b427a820b142e 0x2e1441b8c610c7a 0x1d3c1698119902e 0x24384830d062a) (w 0x222140c53d0a52 0x2540b683f111b6 0x30542d186cd0722 0x8c09983b3069a))) (q (q (w 0x12843fd88b51366 0xbe460c8bf50c36 0x26746018ba905ea 0x9dc54780db1972) (w 0xdcc38484e1037e 0xa0463f853d0a52 0x1c2408c40238012 0x226169853d0a52)) (q (w 0x5cc1a38af303e5 0xc7415083a70fc2 0x8c3a782d30112 0x241b987090a52) (w 0x8e10e81e50102 0x1092044c60b0435 0x13341f88391068e 0x8c231849306e6))))))) (q (q (q (q (q (q (w 0x8c43c873c8047 0x224004808103ca 0x1e1a011c08103ca 0x8e011800918ee) (w 0x2060048bdb0139 0x179c00482df0045 0x22407087c48113 0x179c16f40818102)) (q (w 0x1e3448d89388113 0x8c04480230012 0x2041ce80898012 0x46618b83348103) (w 0x2e02040cc770101 0x31020f2c5c90b62 0x2524435421b815a 0x1d3c32185b905a2))) (q (q (w 0x6cc366421d8e12 0xebc0c087c9119e 0xc545da84f71366 0x137448d85230a7a) (w 0x8c040821d0e12 0x2740448009060e 0x22604480e70942 0x80c00487090379)) (q (w 0x243848189024e 0x20426e852502da 0x1c4366409d8046 0x27416a814b0d2e) (w 0x2404485250fae 0x13ea044c0230102 0x8a40c4409d86c2 0x103a004c0230012)))) (q (q (q (w 0x8e2498ae10b4a 0x2204ec1810139 0x2604080890046 0x8e13186190cd9) (w 0x29b2040c62b0fbd 0xc5439040898282 0x24cc37741278e66 0x1f542d4859f006e)) (q (w 0x198417b82968313 0x67c5c9865702ce 0x267415d80ed166e 0x23620cfc27710ee) (w 0x6f617a81b38282 0x116a10ec56112c1 0x21742184229870e 0xa0601381c884c7))) (q (q (w 0x28fa15ac18d18cd 0x6da173ca9307ae 0xc0628c851700ba 0x2bac3b788690ee1) (w 0x31243b8434d881e 0x103c57583210ede 0x1dac25d834d0fba 0x172c5c1846308c2)) (q (w 0x238439c4321890e 0x2e0c23187010642 0x213416f4321890e 0x103c3b781e30ee2) (w 0x12ec1908777062a 0x2e0c23184610ed6 0x21aa0f1c5cb090e 0xc8616885e1129e))))) (q (q (q (q (w 0x2704115811b0275 0x178438085cb0bba 0x1a436f411b8b96 0xb4c09f87dd011e) (w 0xe5408d894f0646 0xc8416f877106e6 0x1d2c5fb84d107e2 0x1184380876b03c6)) (q (w 0x121c25d85cb08c6 0x944195411b9706 0x54c0aa85ae83c7 0x1ce4006873a8643) (w 0x2400686ae869b 0x4c00c870506a7 0xd3c4fe4359803a 0xe7628485f0871b))) (q (q (w 0xed6526800d16bd 0xe1a1dcc5b31335 0x26321dec3e30036 0xf1e2ee83c18b36) (w 0x2db20e8c48d03a1 0x12021ffc56b06fa 0x23d2212c84300ba 0x17c436044438a4e)) (q (w 0x162a226c54f0abe 0x120e2938a970c1a 0x122e3a6800d0e95 0x6c4324825115c9) (w 0x264c47844b183f6 0xe841e18c0c8967 0x2ca403a876089bf 0xb3c16981ab03de)))) (q (q (q (w 0x34004876c859f 0x5440aa851c8a37 0x1cec004834c8a43 0x2b445b186ae8a57) (w 0xd1428c844d0b1a 0x5442dc82cd061a 0x2d84330452f82a6 0x27c410981c88a67)) (q (w 0x54449e455b82b6 0x14f4563456b82aa 0xad42c689648adf 0x2cdc2268a29015a) (w 0xc544458b210fd6 0x57c29786c904ee 0x153c00c8013003a 0x5440aa85b70a32))) (q (q (w 0x2b440e18aaa8a5f 0x163420c88590e02 0x1f2422683210b22 0x64009801d062a) (w 0x16dc28e836b0a32 0x21522b8c15502a2 0x1bd42b886c905a2 0x1ab438e86a50a5e)) (q (w 0x53c1a986c70ade 0x14be00c8013003a 0xc822b8c2d310a9 0x32bc16c43218832) (w 0xd3c44b82050722 0x16342c783210e02 0x17d43e4844d08e2 0x14bc2b886c9062a)))))) (q (q (q (q (q (w 0x53c38e856f0d5a 0x14642a7851d06d6 0x1c641a986c70b6e 0x55400c801d0026) (w 0x16dc28c855f02a2 0x54438c83530d8e 0x7400c801302aa 0x54400c80b285b3)) (q (w 0x125426640b382aa 0xb6616c8710889b 0x11c620a8469088d 0x1c62297c3bb114d) (w 0x15ee382857986a6 0x175600e80190026 0x17663578b0f0e31 0x188e00c801d0026))) (q (q (w 0x1b0430185c90e31 0xc3416686c9062a 0x1c442db815102a6 0x7400c80130baa) (w 0x22cc27d870c8c53 0x18ae26683f1140a 0x16dc36089df0e31 0x4c00e80190e22)) (q (w 0x84452a463d8baa 0x12f419b833b1486 0x1a945f088970986 0x147c34185270d6e) (w 0x1ab41a7839107e6 0x4c00e898b0a46 0xf3c31546438032 0x118459183b1092e)))) (q (q (q (w 0x4c38c86430e12 0xdac2db8155029e 0x188c31e842706fa 0xb642ea87110ad6) (w 0xb34364456b8c52 0x2fca2eac30d062a 0xecc3334623862a 0xfb41bd83b10cf6)) (q (w 0xcac3dc813f009e 0x7410382010d92 0x2a62314c0190026 0x19ec340866716fe) (w 0x24fc386462b86f6 0x18ac0258051119a 0x15c416886a50d9e 0x116c20f862910aa))) (q (q (w 0x163c25787010c86 0x17c42fa898b0642 0x1c2422081510dee 0x1c44287871d171e) (w 0x15ac2a782d90a22 0xc8600c8013003a 0x4c0a9801d0ba9 0x1c7419081510032)) (q (w 0x15ac16c87110a1e 0x15ec388856b0abe 0xb6600c8013003a 0x64009801d0af1) (w 0x4c2ec86c68643 0x1c62287c019003a 0x53c0a982ad060e 0x36437a45118dea))))) (q (q (q (q (w 0x181449745118a22 0x53c623456b8b92 0xd9438c857982aa 0xb64645870d084e) (w 0x1b1c2b886a50a1e 0x15ee00e80190026 0x840528135025d 0x261412b82610182)) (q (w 0x64009801d066a 0x3e409940a5861a 0x29417a85e30782 0xd1c1e183cd0792) (w 0xe1c38c85790a92 0x322c386857b0742 0xb3442a85710d4a 0x13fc0a881530b76))) (q (q (w 0x4c00e86c705b2 0x1c32052c50f0032 0x222c43486c11686 0x65400c801d0026) (w 0x29436487190946 0xb6400e80190026 0x7400c80130d4a 0xf262518a3a82a7)) (q (w 0x9dc06180c512e9 0xbd41e487188ae3 0xae40cd85710eca 0x1b2413b850f05b2) (w 0x294103832b061a 0x7419082010a22 0x291a103c0190026 0xc545348c6d1316)))) (q (q (q (w 0x1814305871d0e12 0x306433583b31056 0xbd417b82f90e32 0x9dc54787650af3) (w 0x7400c80130d92 0x66c50782bc8af7 0x1994327861502d6 0x21dc0cd85708bab)) (q (w 0x83c2ea830f0bb3 0x15e44368153037e 0x2a3c2bd80c3018a 0x1b2428782d904ee) (w 0x4c1908511014a 0x7b2314c01d0032 0x264294827100ee 0x175459b813f0e1a))) (q (q (w 0x21b43148335061e 0x15ec06180c50af2 0x54c0df8207151e 0x8040a8814f0742) (w 0x1b2413b850f05b2 0x640098321014a 0x2f020a8c511003a 0x54e2d983eb07da)) (q (w 0x641d883871735 0x54e0a9813e8403 0xc3418a86c10402 0x80600c8013003a) (w 0x80428785d90ec9 0x144405286c902a2 0xb6427f83210d8e 0x81e00c8013003a)))))))) (q (q (q (q (q (q (q (w 0x114a1d8c8730761 0x118424d83b111d2 0x15e62098bec87db 0x1c620a3c0c3028d) (w 0xc8436381510762 0xec600c8013003a 0x15c400189f3076d 0x317443b819b17da)) (q (w 0x19943278c190c3a 0xec41e9866b0e2e 0xb643648277151e 0x29438c83ed0e12) (w 0x144410382f705f2 0xc8428786c702a2 0x80400c8013003a 0x144405286c902a2))) (q (q (w 0xb6427f83210d8e 0x6600c8013003a 0x8a2052c4130861 0x17f42ff85a50aca) (w 0xf8c1c341518b66 0x5540a788e48403 0x81e18c8a2882ab 0x2e3a114c3c5099d)) (q (w 0xd0422d42d98682 0x88c47f43218686 0x32f21d8cc2709f6 0x3140b543ed88c6) (w 0xbdc13c82970532 0x33406e86c684f3 0x1cc03686c68a1f 0x1c403a86c68a23)))) (q (q (q (w 0x118c24a84ce8af7 0xdf410e45d58c12 0xf6020803c843b 0x1e822ecc53f09e9) (w 0x36c3bb4629961a 0xfa61f484528c57 0x1e82248c49109a9 0x3f231ec7830012)) (q (w 0x118c07f464385a6 0xc2c099464981b6 0x36c1f6430b825e 0x107406a843887db) (w 0x162630485888c9b 0x3fa32ac8210871 0x123c0e3465781ae 0x197e048887a8cb3))) (q (q (w 0x244448784d5038d 0x16a4441466d9706 0xfac0f0467188b6 0xf3401b80a883c3) (w 0x71a1b1c36306d2 0xdac5cd4679880e 0x1a4614680be8d1f 0x129210ec5b70439)) (q (w 0x118c1a646938a7e 0x100c36c469588c2 0x11ec1f884cb0282 0x1a5c24d873c8d2f) (w 0xe1232cc3c50cb2 0x1d1234bc843084a 0xc5439a46598cb2 0x1a7e0ca8b6e8d33))))) (q (q (q (q (w 0x1d14336c6950cd9 0x1aa64f78a908d2b 0xb8a35ac1410675 0x2440e342e384fa) (w 0x1bde2d989de8ddf 0x20ac0e3848f1575 0x1bdc12886f50f3e 0x71e302852b13c6)) (q (w 0x1bda37dcbe10865 0x44441445658aca 0x230a383c139027e 0x148c10e47118692) (w 0x170c18b866a843b 0xe441ee85f50bde 0x14ec25783f30d72 0x3c44f546b993aa))) (q (q (w 0x18bc39a837b02d2 0x184c37f86810ca2 0x12c1b5861f0c36 0x10d41cb83910056) (w 0x147c2cb840d0826 0x1ae41cc820508fe 0x110456884e7042e 0x17ca102c9a10a56)) (q (w 0xe4425e825584aa 0x1aec063800706f6 0x1a1c33386250cfa 0xf741c843998cc6) (w 0x1ae625783f30bde 0x4012837b0725 0x1ae434383990cfa 0x1364388889704e6)))) (q (q (q (w 0x2684102858d0b26 0x1cfc2958441113a 0xe660368c62840b 0x106422f8bab0ca9) (w 0x195629582050e72 0x195439e894b0d29 0x19540e387468cab 0xe5c025837a8cab)) (q (w 0xfcc26246958722 0x19642674713895e 0xe0c57a44cf89a6 0x1c762dd8b328e37) (w 0x1b3a06fc0df12c5 0xe4c06f8347170e 0x10642298bef06d6 0x3fa06fc06108be))) (q (q (w 0x117c06f84271042 0x85610a84ee81bf 0x1bc2ab86a30271 0x12344c84557811a) (w 0x32cc4e8833a8d47 0x846108833a8ebb 0x21923b0c60514fd 0x17242fe89c104a2)) (q (w 0x1e263d683ec8ed3 0x30023d7c3150bbd 0x14940b647b185d6 0xf341b2416d89ba) (w 0xf5417343cd8076 0xb9410f8c0085cf 0x1dd40068780843f 0x2c12882cc87ab)))))) (q (q (q (q (q (w 0x1d7a005c5b90362 0x108400b84dd1792 0xb9416082a884a3 0xa8c3c842c18506) (w 0x4426e80bd129a 0x46210841d0b4a 0x4416082510a31 0x4626e85b90176)) (q (w 0x3544a682a5007d 0x16bc17782ed0c42 0xa0c26e85b90022 0x8ac06882ac8023) (w 0x6c4105817d09ee 0x4400e828309ba 0x82c15282088177 0x74141800b0592))) (q (q (w 0x16e426e80bb0022 0x13dc11582ac8177 0x2c10540bd82fa 0x7400880bb017a) (w 0x1b1a005c28309ba 0x1dda008c6af001a 0x2ee3c1801d801a 0x13740be803f0179)) (q (w 0xb4447e403f8506 0x13742dc81b50ebe 0x251400580110506 0xd6c2ec801a8023) (w 0xb3417685af0836 0x82c1418515070a 0x2cc26e8b711586 0x2f62b085b90022)))) (q (q (q (w 0x6041a182d10da1 0xcfa06ac1b509ba 0x354104c4f91192 0x2c05e851d036a) (w 0x4405984dd1586 0x60410440bd8b72 0x146428b81b50682 0x44059800b09ba)) (q (w 0x24d2008c0bd0b72 0x440058209142e 0x2c12059c01909ba 0x5205ec5b90706) (w 0x35619f835f0ac2 0x35427c81810641 0x6c401f820b10b6 0x16e428e85170a42))) (q (q (w 0x2f4059800b0506 0x82a06ac4dd0022 0xd7c00a885b148a 0xfc1a0818109f2) (w 0x2cc00582830b72 0x3541be84dd017a 0x554585400b8022 0x2cc0058013029e)) (q (w 0x2e26e8011017a 0x460c0835f09f5 0x2a009c17d1721 0x34393400b8a46) (w 0x323a059c725007f 0xd6c27a40d582fa 0x5561a7887c829f 0x15ba104c2891051))))) (q (q (q (q (w 0x94629e84a5143a 0x1f4a160c59110b1 0x2e3a166c953168a 0x14ac3a242e586fa) (w 0xe162498be285df 0x2cba290c6051459 0x166c22145618032 0xf2e1e584de8887)) (q (w 0x137e3c18b1b0e99 0x17660b9880b0fc1 0x1342368c7ad0615 0x90c18044d18912) (w 0x2baa3afc5850a32 0x14623c8c6090b9e 0x16c42d186110486 0x11640bb877e8487))) (q (q (w 0x274c364445989ba 0x1dba3bfc3410686 0x1ee63bd87ad801a 0x10a3dec3f9194d) (w 0xf0c18581330446 0x27a40e44223878a 0x1f160698b148787 0x6040bb8a050ebd)) (q (w 0x129456384dd0b6e 0x8a4269475f8a46 0x1f562048a748453 0x1f5e00680090ee1) (w 0xf8c5c747d98efa 0x126c43984cd0f2e 0x2c4c08f47978fb2 0x80402d8139185a)))) (q (q (q (w 0x1f6458e83cf171e 0x11843ec411f8f2e 0x19bc105411f823e 0x1c923cbc5ab0512) (w 0x14323eec7310012 0x19d23f6c237047e 0x4ec578849108ea 0x1e0223ac4630c12)) (q (w 0x1dd45ab800d08a6 0x3fc06b80db0d7e 0x7a2248c13b021e 0x24c02c820b04da) (w 0x3e414d86bf02ae 0x1aac38c80c101ae 0x11ec1b483d08ff3 0x132c33785470aea))) (q (q (w 0x302c0a085fd0c06 0x116c3c585a50b52 0x1bac57685b3171e 0x132403584ca86d3) (w 0x19243c58c0b0282 0xda43c0800d0eea 0x1bac10583b3010e 0x2d5c04a80930036)) (q (w 0x4fc38c800f011a 0xda609d82a70222 0x13244b682690f31 0xf9c3758c0b0282) (w 0x309c3c989590122 0x10c21b836106ba 0x1dd438c808302e2 0xc2a134c78b001a))))))) (q (q (q (q (q (q (w 0x25c33a8085093e 0x1dd432482690416 0x124409f8719001a 0x2ff416a82a70222) (w 0x43c07e83690d7e 0x11ec43842698276 0x23c18586eb1816 0x99405443d183f6)) (q (w 0x21411183d10132 0x54c23086750f16 0xda435f82690f02 0x1244087813f0e32) (w 0xb54153813b0222 0x9941b1426981fa 0xd74111835f0132 0x5c4021800f0742))) (q (q (w 0x289204cc20b0106 0x132c19b822388f6 0x2443758c0b0282 0x82c04180990cea) (w 0x11841ea40998e32 0x2643c5826588c6 0x4fc13487a1062a 0x3fc5fe8111054e)) (q (w 0x43c35580fd05aa 0xf443c540998276 0x19d4042830b0932 0x4fc04c81fb012e) (w 0x1aac07e82d5054e 0x1272042c13b021e 0x151c1d3860d0906 0xcda04bc7190416)))) (q (q (q (w 0xc5404b83c5144a 0x21c5fe82690f42 0x82c15380950036 0x50408887190126) (w 0x3f407f82650f16 0x1afc04686eb0d56 0x4fc09d810f010a 0x1aac3fc8490810b)) (q (w 0x1d5c13b8111027e 0x43c06b86bf102e 0x21406c87450276 0x21e3008396810b) (w 0x24e089848908f1 0x3f204bc2e11729 0x6f4375409981ba 0x1cc404c80730066))) (q (q (w 0x2843e689c48067 0x44421186208133 0x23410586750d7e 0x36438c808f0122) (w 0x19d20dec07f00fa 0x29c20182698d4e 0x26604c807f037a 0x1c64091812b14c9)) (q (w 0xc2c4bf813e8617 0x36438c8303011e 0x100c20382688617 0x5ec51842698146) (w 0x444089820b0cea 0x1f3409681330d7e 0x2120bdc7190606 0x87c09d435d826a))))) (q (q (q (q (w 0x4bc38c83c50152 0x342b8412f825a 0xc343e18877009a 0x19d43518775010a) (w 0x4b417a8765025e 0x5ec3a282d706ba 0x234048808f01fa 0xc3409d40858562)) (q (w 0xc0c3a2886d18aa 0x1cc4087812d05ea 0x21403980770d7e 0x216046808f0e32) (w 0x4b606e80cd0d7d 0x17f2097ca8f03cd 0x2a7c035417b8b9e 0x302c0a084c90996))) (q (q (w 0x2f0c35f406b8dd6 0x184213806b00da 0x1cc03686be83cf 0xc5423a87a086bb) (w 0x5f41564363861a 0xd7424a864c86d3 0xe86070826501fe 0x293c2d683690f11)) (q (w 0xbd424a84390266 0xe843758261066a 0xb543988b6906c6 0x2b82132c26501c2) (w 0x1e2a1b1c41b090a 0x32743c5426584ca 0xf6c4d8426584ca 0x13241ca84cb153e)))) (q (q (q (w 0xd743758c0b0282 0x109c07f80611786 0x9a21b4c26501c2 0x13c40b14085810a) (w 0x2c6421e87a10b7a 0x4e409f82ad024a 0x1ec03e81bd0616 0x1c642ef86eb010a)) (q (w 0x2da407d82d101c2 0x1cc4132845f0f02 0x16842cf836905aa 0x19c12e8c5e84d3) (w 0x157435d86130cc2 0x9344968ba307be 0xe861b981951972 0xc3c3d085b10f32))) (q (q (w 0x1e0413483150626 0xb543988b6908be 0xc541d0426986d2 0x1baa1d0c30f0626) (w 0xd2c33a89410122 0x5840e4434b8766 0x1124626861b056e 0xa4620a84a70522)) (q (w 0x12ac1f9836d07c1 0x1e4c1a582911012 0x15642af83010a46 0x1e6404587a10e62) (w 0xc3c189866b0d8a 0x83450885cf0b46 0xc343cc87030c22 0x22e38c83150f42)))))) (q (q (q (q (q (w 0x234048855f18b5 0x92c04582610dd6 0xe843cc87030b46 0xc3418a813f0f42) (w 0x31d2045c7310f02 0x1afc053824907c6 0x43c3d8820b0cea 0x4e409f82eb0226)) (q (w 0x1fc03d807d037a 0x22c2ef86eb010a 0xb44070871904d2 0x99422f8b6901f6) (w 0x22e1b482d50e62 0x1ae375806900d5 0xcc0f3c1e701f9 0x22c22f878101c2))) (q (q (w 0x79a019c36904ca 0x1e0413280e11662 0xcc045836908be 0x12b44958c7e8067) (w 0x33449b408b86e6 0xd72066c28301ba 0x2f3c35540e19332 0x21a083c2d5020e)) (q (w 0x1dc3558c0b0296 0x3f4019877500c2 0x41c230878b05aa 0xcc3ba800d0f02) (w 0x102c21a408781b2 0x1bac6058870820f 0x41c06080fd06ba 0x11400b87a10e26)))) (q (q (q (w 0x4120f3c0330eea 0x79c3c5846117de 0xcc3ba800d0f02 0xdbc49f879883cf) (w 0x99614188528497 0x194c33e879d06f5 0xd4412587170d0e 0x25041ca8601069e)) (q (w 0x1e0423e847f1816 0x1e2a125c6eb001a 0x9943ab824b171e 0x1841ae805700aa) (w 0x1cc414781e70ffe 0x1e040228017010e 0x79e0198775001a 0x1e2c3cc846114f5))) (q (q (w 0x1a413085df18be 0xc2c04c424b8e32 0xd74168808d0f56 0x3c18a824b0dd6) (w 0x343c080870e62 0x2da400b80330eea 0x42007c7a103ce 0x18455587930a7e)) (q (w 0x3742d4867501fe 0x29ec1be84551646 0xdac63887990b6e 0x343c0871908a6) (w 0xcc3ba80870e62 0x1ec04240178f42 0x1bac4cc86bf06ba 0x5c230878b0f5e))))) (q (q (q (q (w 0x3c096800d0f02 0xcc3ba80870e62 0x16ec3a140178f42 0x4b400b875716d2) (w 0x1dd40068781001e 0x259c3ab400f8066 0x6f458c813e802f 0x1c64042807b00fa)) (q (w 0x177c042c6eb001e 0x1cc4007801701b2 0x177c37580e1010e 0x21c398800d0f02) (w 0xe4204cc0330eea 0xfe41a486750d1e 0x37600687810766 0x23404781b70901))) (q (q (w 0x171403487990dd6 0xf7c1eb8601072a 0xac43988caf07b6 0x4fc043800f002e) (w 0x26418680330eea 0x1a404240e18f16 0x216043873100c2 0x180c009825303b5)) (q (w 0xdac22d85a50b52 0x1c6404283950027 0x4fc00780170b66 0xcc3ba800d0f02) (w 0x215a0dec099061a 0x544338845b0ae6 0x6dc240853f070e 0x6f4605808d011e)))) (q (q (q (w 0x19d406c83470c02 0x119c208847d1342 0x4fc06e80e10972 0x1e042d985e702a6) (w 0x3c00b82b1001a 0xc340198775010e 0x317a06ec78b0132 0x1e4c24087990662)) (q (w 0x1cc42638897010a 0x23c04681b7025a 0x264186813f1816 0xac404380330eea) (w 0x20d2070c00f002e 0x1e4a0a8c71908f6 0xdac1c38aab0902 0x384042840d08b6))) (q (q (w 0x23c09681b702a2 0xac42d98c0b011a 0x4fc0a98087002e 0x1e040078099061a) (w 0x3860198775001a 0xe541a380130c01 0xa9c0428675072e 0x54c09f80e101b2)) (q (w 0x343c085b30e32 0xcc3ba800f002e 0x1e2c06e8099061a 0x118421087ca8027) (w 0xfa430485f8802f 0x16cc23087cb0b4a 0x343c0800f0026 0x1e4a042c0330eea))))))))) (q (q (q (q (q (q (q (q (w 0xd7403c8aab0022 0x21c07f8c2d00c2 0xdac3e585a9002e 0x21433a83cf08a6) (w 0x118400785b31646 0xcc3ba800d0f02 0xa9427d40118026 0x15c3c983470ffe)) (q (w 0x30409682730866 0x16a420684530022 0x21433a83cf0f96 0x118400785b31646) (w 0xcc3ba800d0f02 0x12043cc400f8026 0x219a008c18b032a 0xd3c21a8273077e))) (q (q (w 0x2dd431b8bec8027 0x165c2088413073e 0xce4a9873e802f 0x2852042c6f503ad) (w 0x9bc2c0408786da 0x37603e88d28133 0x1952070cc4b1011 0x14ac172890f179a)) (q (w 0x4b639e8745037e 0x2a14106886101c1 0x14b42b7834716ee 0x13fc52187bd1346) (w 0x3862708739037e 0x10405e80cb0d9d 0x15bc12885230102 0x14ac27f86f50a5a)))) (q (q (q (w 0x50436c84dd09c2 0x1d1c39c820501c2 0xbba096c745025a 0x4b6096815181be) (w 0x149c10284b10f2d 0x37c39c87470dea 0xac4412852b168e 0x6f63a2812d0e3e)) (q (w 0x4b415888250109 0x21617781bd0e7a 0xc9c04281030e89 0x15940e34085810a) (w 0x6f63a38745025b 0xe341c8860d1599 0x179c39f889d040a 0xf2c2ec41c78e7a))) (q (q (w 0xe9c0e385290fc2 0x1d0437a831d0542 0x179c427836b084e 0x71e04282d3173e) (w 0x31140c587970065 0x1bd41b581c7058e 0xd342dd80850e82 0xce1698b9f084e)) (q (w 0x1bfc2108b31120d 0xd3437a82d30066 0x8143a24033884e 0x77c0d986d8838f) (w 0x13b42f181fb05ea 0x1bd423d87450cb6 0x23436741e789c2 0x196427d88d102fe))))) (q (q (q (q (w 0x77c13783b10a82 0x10c436c83470182 0x71c0f38339085e 0x169420685a90842) (w 0x2820f3c1bd0dea 0x28dc1c3806d00b6 0x16e0ef807d04de 0xdac02d88d70db1)) (q (w 0xcc38f81e708b6 0x16ec04286f50e7a 0xce213834d037a 0x1184267860b0e89) (w 0xce213834d0066 0x1ce202dc0d710fd 0x1432019c03302a2 0x1fb419d8231046a))) (q (q (w 0x6f650c8c38810b 0x24120f3c3130c31 0x153c3a085b70a46 0x2164280818b032a) (w 0xcc39a85970b1e 0x65413f885883f7 0xd44312852d018e 0x10c42178663068e)) (q (w 0x81427081fb0e22 0x1c4c18a898b0e72 0xb6a0fdc0330e6a 0x9743a08673032a) (w 0x290c19d833701c2 0xcc39a8745062a 0x1d044e385e281c3 0x12fc3f9869f0b7e)))) (q (q (q (w 0x7ec29e847b01c2 0x1cd439c8315040a 0x1c7c3a2834d0066 0x384096874681c3) (w 0x38639e834d0e8a 0xb8a096c5970af1 0x3820fdc5c30632 0x18b409640e182a2)) (q (w 0x2c6a0a8c5390d62 0x11040a882130432 0xcc39a81c709c2 0x54639e80df0e72) (w 0x1c4433186b10a6d 0x1ce40e384e102a2 0x1cf406f898b0e26 0x2b44f7850282a3))) (q (q (w 0x66c13f8502838f 0x135c0e382bf0576 0xd1c294852d09ea 0x10c4217873f0cb6) (w 0x3840198735112e 0x9443341c78e72 0x84e1c8839307f2 0xdac282893f0e81)) (q (w 0x554109873f0316 0x17c40268503020e 0x163c20982b90576 0x1c4c39c81c70b2e) (w 0x1cd439e80df1316 0x1a620a8c1510066 0x16120a8c1510066 0x136c45f41c78a7e)))))) (q (q (q (q (q (w 0x84e2db84dd02da 0xcc2f381e315bd 0x100c33c424b8406 0xb6c00b81f484a7) (w 0x19a42e1820704fa 0x97c19b84af14d2 0x1b640a080890d6a 0x92c2c2887304a6)) (q (w 0x11fc220822f04ce 0x1d040198735062a 0x1ce439e87450426 0x3840a8847b01be) (w 0x27342f140178dea 0x1bd400b879f146a 0x5443a2847b01c2 0x1cf439c8745040a))) (q (q (w 0x14f4102401781be 0x14a410240338e8a 0x1ce43a28033002e 0xbbc06f873d01c2) (w 0xce22082ee802f 0x2a4053807f0ddd 0x2a6129827100ee 0x3842b2844b0ca9)) (q (w 0xcc39d80170e8e 0x2b0206fc7450e7a 0xa9c45b8b190cb2 0x1dc13880a9083e) (w 0x1cec06f81410db2 0x38400b87470066 0x19b200bc6f50e7a 0x5e3a280170c16)))) (q (q (q (w 0x195a019c9c7100d 0x75c53d82d700ea 0x37e2d28aae8153 0xf0a070c60b1089) (w 0x40c3be4151831a 0x65416085f083af 0xe0c47b4205862a 0x13742918ac28427)) (q (w 0x17ac33580968497 0x243d6409785c2 0x6862cf81a084a7 0x3fc080807705ad) (w 0x15c04f83ee84cb 0x17c1f180a6813f 0x237202fc245013e 0x2c6409e409f891a))) (q (q (w 0xa340958922827b 0x82c35685d3022e 0x244047808d1436 0x1ec03f807d0e1a) (w 0x92402f4117827e 0x2c64150820b03c6 0x80c43d405f8e1a 0x1c3458c82a100be)) (q (w 0x17c3538a1a80bf 0x17e03e811700fe 0x1ec02f8c870d59 0x2fc094847880bf) (w 0x1ab421182ed05d2 0x23409a8a1b0416 0x45c02f8091011e 0x1c3403e807f00f6))))) (q (q (q (q (w 0x66423b824080bf 0x2fe18d82390aa6 0x1f0c15e82371385 0x343b8411784ee) (w 0x149c16741298efa 0x66628d87788257 0x8b20f1c2530ef5 0x80e3d384f70456)) (q (w 0x5b422182511549 0x123c2518b5e82db 0x16c03683428457 0x8c40cf422d81fe) (w 0x3b4015861a846f 0xa5c14c8b371422 0x9dc43b82bd1746 0x90602685708473))) (q (q (w 0xc54590888b0536 0x90415c426984ee 0x29ca120c2770576 0x5a146c88b0316) (w 0x8c419a42919306 0xb061a78724854b 0x1f12167c9b10991 0xc3c0f342db892a)) (q (w 0x36c22f810083cf 0xb8e439862685c3 0x802172cb830c4d 0x1f446880a100ae) (w 0x1aec12a420183c2 0xba61f984bd0cce 0x5a175c00d0fb9 0x125c26a40e781ce)))) (q (q (q (w 0x17ea176c9110c4e 0x287a177c567162e 0x36400b43018956 0xa1e143801681b3) (w 0x8cc3f18b5b0531 0x5ea119c337067a 0x2a043cf430b864e 0x13445af882b00fe)) (q (w 0x1c04204860b0736 0x5bc00b43198936 0xaae155801682df 0x5a165c2cb002d) (w 0xab400b42a98552 0xabe1578016855b 0x5a071c0e3002d 0xb5400b40d181a2))) (q (q (w 0x5d60ba801685ab 0x5a168c2d1002d 0xa1400b42838506 0xbf617e8016850b) (w 0x5a17fc2ff002d 0x5f400b417782ee 0x6060c0801682fb 0x60a16bc28f05ad)) (q (w 0xa8c00b4183851e 0xc1e18380168547 0x5a1a5c743002d 0x22ec00b43038606) (w 0xda64358016869b 0x5a1b7c93b002d 0x266400b437b936e 0xe863798016870f))))))) (q (q (q (q (q (q (w 0x5a1d3ca49002d 0x2a1c00b43c38e16 0xf3e57480168797 0x5a0a4c149002d) (w 0x204c00b43d18c42 0x52e0a5801687af 0x5a1f0ca23002d 0x27b400b43e78e5e)) (q (w 0x102e559801687d3 0x5a074c0e9002d 0x283400b441b9856 0x10f63b980168847) (w 0x5a0edc1db002d 0x1e9400b41ff83fe 0x112634580168887 0x5a225c879002d))) (q (q (w 0x251c00b447589e6 0x120e33b801688f3 0x5a242c83b002d 0xa3c4e344899302) (w 0xb7e14782de8923 0x5a04ec09d002d 0x62400b4305860a 0x12763ff80168313)) (q (w 0x5a258c28f1081 0xa3c36844cf901e 0x116622c801689a3 0x5a06ac0d5002d) (w 0xd8c00b400b8016 0xce147803286c7 0x5a26ac75f002d 0x2eb400b400f801e)))) (q (q (q (w 0x336066801689b7 0x2a2278c50f002d 0x68400b40a9851e 0x99614782648343) (w 0x265200bc24b002d 0xa72125c3571096 0x2eea147c0c51252 0x2844152435781ae)) (q (w 0x43c1d142a58472 0xa1417e82ac89e7 0xad4179861a85fb 0xb2e16882ca8a1f) (w 0x1dda28dc0190efd 0x796186831503ca 0x14ae07182d5055d 0x14b62d985cf0bf1))) (q (q (w 0x2a229bc41f0125 0x1aa464b40a988c2 0x14e62cb8413057a 0x40408280cb0a21) (w 0x35c06583a28ab3 0x15d60ca888a8ae7 0x1e022bccaa10f05 0x29822c0c2f51886)) (q (w 0x79c2e3459f883a 0x314120886d0b7b 0x231c10f85828b87 0x160e0ab82aa843f) (w 0x171e18380d90551 0x8fe11d823f10ed 0x1b1c2e9c2871765 0x113c37045d981ce))))) (q (q (q (q (w 0x604300c6c70bae 0x39c15784cf02ae 0x18360738100899f 0x6cc37085d70bb1) (w 0x60430684630ef2 0x176626782f501ce 0x4042318b3d0ef1 0x1b1c2eb86e104c2)) (q (w 0x3a42ed87808c1b 0xa1c3068361013a 0x17641b784db0556 0x27607384cf05ea) (w 0x1c9c0a5857b01f9 0xf3a04ec0e7013a 0xa1c30040e981b2 0xabc15481570302))) (q (q (w 0x11921b0c0d905ea 0x3a4393436f974e 0x1272074c2f506c2 0x160a0a5c14b0af6) (w 0x18428881cb050e 0x1b41b7436181fa 0xd84278808d1572 0x2f7c34b877d032a)) (q (w 0xc3418a86e10f06 0xcf419b825704c2 0x52c39380e9013a 0xf3e06c85d686df) (w 0x1f243c08251081d 0xcc429184810f06 0x62c0ca81cf0efa 0xa1c155836102ae)))) (q (q (q (w 0x3f45c480610a22 0x133e04e814b0e4e 0xdbc26783cf09e1 0x14c3d983aa86df) (w 0x1de4186849d027e 0x9840d9833509be 0x1c9c074836f0dc2 0x1272029c2b10296)) (q (w 0xc34161818b0c72 0x1f521b7c261066a 0x48c0c582c3049e 0xd8428883d10606) (w 0x3f45c481a10552 0x1b84141870501b2 0x1c9c029874d06de 0x14e04e80e90296))) (q (q (w 0xafc027827f01e1 0x18c40ca89e510b2 0x27618a86651092 0x2942074c4950f15) (w 0x77c36b41238b3a 0x93e3048af08297 0x1a921b0c04b0c3d 0xc9c16b8ac90bae)) (q (w 0x8fc2f8436f821e 0xf3e24f8a7c8757 0xbac3938b0f0e61 0x268c5fd890085d7) (w 0xbd417c832f0dd2 0xddc57988f287a3 0x10b40a38a350dae 0x8cc343820d04be)))))) (q (q (q (q (q (w 0x1c9437883d91202 0x9aa1ecc3f105d6 0x17bc2c88297041e 0x13245fd833d07b2) (w 0x1c9450589a3098e 0xc240ef426b85d6 0x133e39886f107b3 0x1f7c0dd80f90589)) (q (w 0x6bc5538136858b 0x288457c82c5011e 0x133c2f188bd0b4a 0xa3c13581410dae) (w 0x49c2dd842307a2 0x179c378830d062e 0x343938a0b0e62 0x9ae175872509fe))) (q (q (w 0x90436b84cf0e41 0xc1c19b82990282 0x23042df85e305ea 0x34398826b0be6) (w 0x37a135c2eb0e4a 0x1ca43058aa30fa2 0x1cc4393853d04d6 0x13841758725001a)) (q (w 0x1ccc5a1873081bf 0x14da06fc0df04d7 0x38c099428f8b9e 0x91c18242c580f6) (w 0x182c5b380e10066 0xb9426e8523029a 0x87423087310c16 0x1c94378800d0e4e)))) (q (q (q (w 0xce06f872d05d6 0xe645408ac50fbd 0xf340208365029a 0x15bc04484a50dae) (w 0xcc39487310a7a 0x148c17584dd0de2 0x21b2019c0df0e5a 0x1fec50b40df841e)) (q (w 0x3c2123c04501c3 0x10343118433015a 0xe0c05e845b0e42 0x110412387fb0d4a) (w 0x199c31783470b6e 0x15bc02083650766 0x1c94254853d09ea 0x12bc39884dd05d6))) (q (q (w 0x1cca020c54f0066 0x13da020c0410abe 0x137457784f501c2 0x1cc429e85b70082) (w 0x3862308c1e8083 0x1ca439884911681 0xd1c4ed42478082 0xdac0c084f9099a)) (q (w 0x91c230845314f6 0x137437880410e52 0xc3412040418a46 0xb962098c64848f) (w 0x762182c67b0d29 0x142429e85e30462 0xc5c2f887310b7e 0x766020872d0aa6))))) (q (q (q (q (w 0xcd41078297060d 0x178c38882f51012 0x17c42c885bf0b1e 0x52a1e8c2eb0e4a) (w 0x1ef4404820d04be 0xbac39286f10662 0x50426786d68923 0x124617a8491067a)) (q (w 0x2be437f818b01dd 0x49c24885e30b4a 0x179c62583d1061a 0xfe41c840ef8e5a) (w 0x83448081278692 0xdac0f0813f0542 0xcea1e8c5a50dfe 0xcda12fc14104be))) (q (q (w 0xef447942118422 0x4fc1958245164a 0x844260839500c2 0x49c404825f0dae) (w 0x179c22d836b03c2 0x12bc25482eb0e4a 0x1c9437883d10bda 0x16942cd84a905d6)) (q (w 0x7d442c42458e5a 0xd2a0fac27d025a 0x7d43908825019a 0x18c412281f704f2) (w 0x49c5348a6b0ca2 0x172c2e6845b06d6 0x1104378859b0b4a 0x17a417587250e5a)))) (q (q (q (w 0x90439040cd8bda 0x1b5c18384cf04c6 0xbd419b84bf0282 0x3bc2f680cd0bc6) (w 0x12a417587250882 0x76401984e1095e 0xbb2019c53d0082 0x103c2e5860b08c2)) (q (w 0x2802019c0330e52 0xcc39840418316 0x272c11885088067 0xfc019826a819b) (w 0x1cc2019c2eb0e4a 0x116a01fc0330936 0x1f0a077c5bb0842 0x1cc20ecc877009a))) (q (q (w 0x4841b741f58292 0x1b5c048813f0272 0x128c313847b0672 0x1ca401981f5091e) (w 0x52a0fac731007e 0xd0c1ca817f00c6 0x13ec02283770e42 0x10c41a381470482)) (q (w 0x116c2068421085e 0x874396853d0de2 0x128c313800d0e4e 0xcc23d8731091e) (w 0x51a0a5c2eb0e4a 0x55c36b861700c6 0x18409284fb0146 0xe441ca8139068e)))))))) (q (q (q (q (q (q (w 0x52c1b583e307d6 0x123c25186270a7a 0x1c94019847b0e62 0x4b456d406385d6) (w 0xdac1ca850b15ee 0x18c2d484d708b6 0x34393821d0e5a 0x1cc424784a30c4e)) (q (w 0x29ac3188a690cba 0x1c94019847b098a 0x1ca40fa873305d6 0x51c0834063807e) (w 0x1c842dd80628147 0xf4c53580a303b2 0x1cc424784a30c4e 0x11ec262800d0e4e))) (q (q (w 0x1ca417587250066 0x18e0fa8733007e 0x141437f88770e41 0x1c44093840d06d6) (w 0x13142f685e900c6 0x154c01f872908f6 0x87439681f50e66 0xcc24784a30c4e)) (q (w 0x1c9400687270e62 0x321c352406385d6 0x244022812d8fb6 0xbac3928a6b0146) (w 0x1b5c1fc83f107a6 0xdfc096414b87fa 0xff436b809107de 0x1c9c2a7806307e2)))) (q (q (q (w 0x123c2518627001a 0xfc39487310066 0x141a031c2eb0e4a 0x17bc2c6858f1216) (w 0x4b617587250296 0x18437f82d701f9 0x140c3888397081a 0x28c06080c314d6)) (q (w 0xf4c1b58377020e 0x12a424784a30c4e 0xbac392847b098a 0x29ac02480a28297) (w 0x52c09383950a1a 0x11ec031812d098a 0x1cb41e9803f0e52 0x123c2518627043a))) (q (q (w 0x3439387310066 0x7d439982eb0e4a 0x4943aa897e80c7 0x24409f813910f6) (w 0x11ec19c86d7070e 0x1ca4031800d0e4e 0x7d41758725007e 0xcc24784a30c4e)) (q (w 0x18c39884230e62 0xfe45182ac8067 0xc12031c36b1555 0x31412541258cce) (w 0x20fc3cf8520818b 0x20fa096c5b3165a 0x18142d986f10612 0x52c41582e28297))))) (q (q (q (q (w 0x52e39886050aca 0x192c1cb804b0c1d 0x27540b4851f024e 0x8640b4c02b0826) (w 0x21f438987e5112e 0x2cec27741f59342 0x11fc38b89d50ca6 0x163455885e283ef)) (q (w 0x86410a42458b7e 0x7dc35886fa842b 0x11fc12286b90cc6 0x85417a89a108f6) (w 0x7dc0fa843483ef 0x7de2c686b883eb 0x86627784eb13aa 0x164c35c89d509cd))) (q (q (w 0x86414a84330b1e 0x8540fa81d508fe 0xba434a41f59342 0xe34273867b0b1a) (w 0x86623f89d50cce 0xdc429d81470d65 0xfcc2c6839109ce 0x92e23f82190d72)) (q (w 0x3c439081fb022d 0x18bc37f810b0d2a 0x2dfc309863b0d02 0xe5c1b5804b028e) (w 0x2754206851f024e 0x92c43e8713112e 0x2614061872302ca 0x1cac4d08441018a)))) (q (q (q (w 0x42e17587250066 0x1c4c21a8169112d 0x1ae208bc9a110fa 0x45c23d8219048a) (w 0xba409241659342 0x163423f81258d72 0x26841c684e702aa 0x59610b816482d3)) (q (w 0x1f944ff858d0249 0x5a40b284eb107a 0x26840fa810b060e 0xcc39582c10882) (w 0x1ccc39882eb0e4a 0x2e0c17640338296 0x42e398860b08c2 0x10cc092c41113a9))) (q (q (w 0x166423689d48297 0x52c1498125085e 0x42c3944125842e 0xce17580b30066) (w 0x219a059c11b16bd 0x143c334410b87ea 0xd3c1f6876a8297 0x16944114165868e)) (q (w 0x1dac06d89b308c6 0x14d414c801305ea 0x118c30587c083f7 0xc3c12042198926) (w 0x8643b581470cca 0x14d40b381fb0182 0x5944fe883d0d1a 0x2cdc26c8a8f0d52)))))) (q (q (q (q (w 0x7ee0f181ff04ee 0x12602480511555 0x866382888b0af1 0x1245c983130481) (w 0x86606280c30432 0xdd212fc1d91959 0x98e13b8007015a 0x257420e857b01fd)) (q (w 0x30410c876b08c6 0x182c2c04219837e 0x9cc2c984e70a6a 0x86414c8c770ed6) (w 0x78c0ff827702ca 0x105c498416583f6 0x3102097c12f056e 0x4be65c812f133a))) (q (q (w 0x7640cf861b0549 0x4bc3ec826303ca 0x1d94436823902ce 0x340048277166e) (w 0xe6c41580b2825f 0x4bc17a849b0c16 0x78c0b2800d0012 0x1fda059c1bf03fe)) (q (w 0x11e2097c889070a 0x59e059816581b2 0x1f640b38aa105bd 0xcc00c84bb183a) (w 0x52a0b3c0b303c6 0x30c17b89ff140e 0x75406286fd02a2 0x30244e78b3707ca)))) (q (w 0x5941a7803304ee 0x2cc0f181670ed6 0x7943ec40b398ee 0x2413b87c313d6) (w 0x54605983e7001a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1764713253186938012756388855562244),(4,16980287575),(5,127008962437172),(6,712789),(7,2064436),(8,9408974510595741392935),(9,32946955209650384962371588),(10,119860593524869),(11,127008962355252),(12,163),(13,119860593524871),(14,139652204838999),(15,119860593524883),(16,657604719426961424),(17,2140043014223769698320),(20,3800421136335905292304),(25,1376296),(30,990910679572848773),(31,56826081301418733940015156),(32,968378385771675687),(36,55531041775623),(41,1031441974760751156),(45,14496702597),(47,125354057506916),(49,109408185655304),(53,9297807584828108472361),(55,95119098388615),(64,76473081477279883321311377),(66,56629546836000),(67,53332153065480),(68,6510329873),(69,6789226047682825166935),(73,137454054760658),(75,553994985197125676),(76,102266460979345),(78,2576140868347266573291372509757481),(79,120410818969748),(81,14647129172425581174790),(82,50583239294995),(84,8523409190179686334517),(87,118479379365666524575940649),(89,1139536065151549495),(93,139652339761278),(94,8560329705974398378119),(95,572013781216280623),(98,55531041890309),(102,572017632728195119),(104,10000425012),(106,9335083949869669654580),(108,1220660),(110,114360820310158),(111,270246217769164845),(112,123709488251063),(113,10000310324),(115,14295408692),(116,138553297903712),(119,118210789040275),(129,140204712976574),(131,414377900196921350),(133,25692736191160458147840004),(139,21103543196643684352528431451319107621),(140,69823015288879),(141,1153060607929049172),(143,139103657795686),(145,140203706310846),(146,269900550383091273430353748005),(147,53332018831430),(148,126458200227942),(149,1040432130579267746),(150,1153061709319692450),(151,9408979015306290102356),(158,1148512473852362894),(162,77380661434352123494801440),(163,1787975784867209222),(164,140204712960052),(165,143617669058218433890434039812),(166,1044961022799651021),(167,71335183677961896652873934),(168,76472860089276617302810646),(169,140202162643134),(170,59380406648917),(177,70126220505421030774784055),(180,38387379724401292010496068),(181,10773348923201055662084),(182,77380587548294986446741666),(183,95119098552372),(186,92919806599220),(187,125905424130100),(189,1153061708849963198),(190,125905692565556),(192,125905155432500),(193,774711505958502453),(194,9076843046387410395302),(195,1026915284316102788),(196,4706091022844227415662246226894900),(204,139103255052384),(206,10846928735012546469894),(207,252570296601175567708568535080),(208,116010758864948),(217,53330340814865),(219,819750800968704134),(220,140204712960213),(221,1035923583082487942),(222,1918646052142780162054),(224,279256165937225769),(226,671091873372586025),(227,8781695140107338227888),(232,17114554581),(234,3726656680788855595061),(235,9408979005958091751510),(236,34088551882759),(237,1148513574035144756),(238,572013783363805225),(239,100616857993361),(240,15436669071),(241,139103523487844),(242,76473081499813819141578807),(243,213859239911468),(250,626436046999854382362246225960),(251,572011585011834948),(252,220455974060076),(254,572013783833829431),(256,1035937327514755217),(257,8560320698772324827284),(258,572017632728244265),(259,69826370822199),(260,860288146155643045),(261,102266259734690),(264,4161118240),(265,5172586445541567549735895783719047),(266,55529901105197),(269,378315014492176388),(270,127008962699471),(271,5192928284428498133166724539195554),(272,12349145109),(273,81373256458301),(276,140752589619405),(277,1139532215988371540),(278,7969943788434276630673),(281,27203708975711215706963988),(283,2069055869756830250668593640701991),(287,61026586763311),(288,3173222820734921252885),(289,631425288912419899384035377314),(290,9335043396577402855492),(291,7047043592457938182165),(293,172880225866907539607812987146678655352853),(294,4058747614811174461495),(295,140202833731774),(296,1139537714687484116),(297,139103522553943),(298,13503588686185123004494),(303,2068959301668795535373010177687591),(305,30829637780736124196659219),(306,972877585003454517),(308,4685860351023115575332),(313,55531042127892),(316,88255274563521079140515880),(320,216195324652363781),(321,12282388532),(322,12550823988),(323,12013690932),(326,70126220901793326004887605),(327,140202833830103),(328,56826302378620841930293300),(335,441403896880578610),(336,105015642783906),(337,103916265316404),(339,1794238),(340,846777896961998900),(341,828760198978109492),(342,846774597487591476),(343,846777896022474804),(345,1008923978503749653),(346,17531453724441157293981700),(353,104465954168998),(354,990895281846394932),(357,135252682399796),(358,13503584172140067930182),(359,29319882598398821862572064),(360,12416639028),(362,12416524340),(363,101717040758837),(364,8302003196159423725700),(365,123709555384467),(366,17114833079),(367,9372085527150213128245),(368,14430150840),(370,549493036313665555),(371,56630687965263),(375,77380661420849021664755887),(376,140754603188455),(377,26391030841351),(381,981897982156128310),(382,102815344263220),(383,139100906020916),(384,53332153065504),(385,103915527094324),(387,16980090932),(389,1153061708849963191),(396,1139534415011127380),(399,1148522920622260386),(400,9076766447255224893572),(402,6457121613859492298888),(412,6510313489),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(421,1107986675685031988),(422,828760199582089268),(425,1139490979067232343),(426,123155302629472),(427,882795696649994373),(428,16980295843),(429,1031444175731146949),(430,138548264181897),(432,1842011281465352196),(433,123709756710964),(434,116561924366468),(435,13503588675189469765710),(436,1139514621251829812),(444,191321466445903),(445,1139529467276443700),(450,1139534415615606868),(451,14429610036),(454,59380540940373),(460,114358941220999),(461,139103322210511),(462,572017632728301606),(463,224306412503116),(464,1148557005482639412),(465,923326993851793540),(466,38084963802053049397657676),(467,140204712501300),(468,932334193106534532),(469,4686022467965317193775),(470,986377388634980484),(471,9335043388884110295188),(472,8449626720234194182292),(474,981902380739707084),(475,88255274419400942389723140),(476,1148557009174143191),(478,1035947775090065607),(480,138003206561990),(481,1148557007630123060),(483,77380587570808037050081478),(484,140204712763580),(485,569517405508717460693048934452),(486,14228693133),(487,959379433189441681),(490,16913187028),(491,120960709206068),(492,1139514621855809681),(496,1148515222631358516),(498,454896551404675113),(499,139103590686772),(500,140754468692020),(502,15101239492),(507,436900846203306001),(509,436895898266763281),(511,9408884439714182652111),(517,972878684313657396),(525,135252212572212),(529,16980041780),(530,140203236565127),(542,140200014823476),(545,828757999954968628),(546,4990047236500343779694526687797298),(548,139100570288180),(549,139103590228020),(550,123709555384528),(551,2751758353),(552,34088820334630),(553,14497276102),(556,70126220964851420188672052),(558,247617327813474943094565208134),(567,52232909922324),(568,51133398310982),(570,139102516609076),(571,56628540219439),(576,140203236565158),(577,139100570148916),(578,1148557008703864884),(580,9408979015303471317044),(581,117661972742198),(590,12349145140),(594,129757876101316),(600,851272699623800885),(601,633902378359595112352035946518),(603,12282355857),(604,4649007398023202455628),(616,76170444090417764734468149),(618,589330793846625478553500041268),(626,139103322210512),(628,224854221955118),(630,76473782494107423305220258),(633,923326994455773316),(640,69827176546359),(641,3320796782121629925382),(644,67627347927078),(648,963850594338021462),(653,7969961794035753451574),(655,55531042119757),(661,846769649685143604),(662,1153061708313092311),(663,6241755206),(664,3726679202636424126496),(665,118780577708301172588511270),(668,255045269948591727323793113092),(683,7305671850596181803143),(684,972895179605418070),(685,463926289976598566),(688,9445872514449094074537),(690,140204712845519),(693,140204712960188),(695,139103724937380),(696,25995041347460474903633926),(697,112710814703750),(698,572013781216305193),(704,9445795938960769990717),(708,9408884439714115485872),(719,8412688192238989238404),(734,30225470027841188217004036),(737,2028453911743811651628842403299349),(738,495452588557656105),(739,139100570402868),(744,140204243271867),(745,117107921674292),(746,17114603733),(747,101165003055239),(751,53330475032593),(763,4685968447312394502206),(767,140754603065534),(776,1148555905367113890),(777,216055242866692),(778,218254266122244),(779,414377898519330836),(780,213858904293420),(781,222652312633348),(782,3318039),(788,1144033066903814270),(789,139647976980564),(794,1153060608666992819),(795,3350807),(798,139652339769470),(799,3318043),(800,3350811),(801,100616656552072),(804,15101239432),(807,3252517),(809,3350821),(815,1144028117020819601),(816,216057927548972),(818,217707194990636),(819,216060075294796),(820,222105241501740),(821,224854020571180),(825,274751466596843564),(826,138553096519884),(830,3252551),(831,3285319),(833,222657145061452),(834,1040457423172173988),(835,217709342736460),(836,224307217989731),(838,56631426146372),(840,945858736420978835),(841,127008962617540),(842,12027736550504988786756),(843,1148544913942167758),(845,3318109),(849,120410818642060),(852,463924641380319239),(854,1026900988382969956),(855,954843394345042004),(860,572024229395554372),(862,3006759),(863,138548264091780),(864,1143994578694602878),(867,963850593599782998),(868,819735405523927094),(869,1035908187637710950),(870,1008886589873487968),(873,391858250309730311),(874,252558206272996199300352745478),(878,54429382639636),(891,140204713033943),(894,486444289657053225),(895,118211594469559),(897,140204511649982),(899,11879620750),(903,454893802491289620),(905,69825498677327),(906,69825901322327),(907,1837521980522930254),(909,1040450275608510599),(910,968375087236694163),(913,454900949786730532),(923,454900949786730537),(932,18135842856281024290144260),(941,18135842856281025699545094),(942,14905541220390194741280),(944,140204712829133),(945,71937838563611069886742615),(946,32989040254996),(947,9408668240540568223906),(948,9445881522749001400482),(959,65289927088805083517845558),(968,140203236532443),(975,139100905914530),(977,56631157776466),(980,69825297276990),(981,139650191990926),(983,572010482681323537),(986,1071984270166614182),(987,140754603065555),(988,125358688600164),(989,69825297047574),(990,53332018831392),(991,1130524467246309524),(993,34088551882774),(995,1144019320726470803),(996,9261310487120478986302),(999,130306355789908),(1000,1153060609405583580),(1001,60480052568134),(1003,139103656788055),(1004,139103657705574),(1007,9335043388883439091857),(1009,29140078297108),(1010,55531511914532),(1011,140200082071730),(1012,1139538264443338948),(1013,30240126828564),(1015,9445881522747792457782),(1016,135254360244403),(1017,69827176415287),(1018,1040449722765156487),(1021,1802387),(1022,140754602623159),(1024,12819243040),(1025,1139548159443697773),(1027,1153060608197492924),(1028,3320765255823988736044),(1034,1148522370933645490),(1039,963872030854643752),(1040,9999908916),(1045,140754468577468),(1046,13691838654),(1047,115460667506835),(1048,118209782120595),(1049,14295687315),(1052,140754468741336),(1054,56631627382820),(1057,140203236565190),(1059,116010826260646),(1060,4095636594410358423596),(1068,69822679760934),(1071,4649079455616703496238),(1072,4095636601008770613294),(1073,4685936918815998140457),(1076,463926290647785513),(1078,32989040255012),(1079,572010484829143110),(1081,16980336855),(1082,9335097462319832735908),(1083,34088551882790),(1085,139650191966350),(1087,118757189099653),(1088,10000318548),(1090,454892702644117542),(1093,69822679785510),(1094,98417364082708),(1096,1153052362061512877),(1097,1148553160883396798),(1099,55531511914578),(1101,1556667),(1103,4686022489958167199788),(1104,1026920776303419446),(1110,553977392339886100),(1111,495452588020785190),(1113,55531042111558),(1115,140202498285778),(1116,382843355278901268),(1120,69825297104947),(1122,8154442777460386963591),(1124,8560320698775009263749),(1125,30829748465705265861550086),(1127,120960574783635),(1135,12751888526),(1137,118761685950647),(1139,3099323250600973582342),(1140,1013430876934627527),(1142,1144039658134085701),(1143,1153052362061488304),(1145,114360954527880),(1149,55528357437448),(1152,38387490413869084560539692),(1160,140752589619407),(1162,454917444138770437),(1163,9408915964910768808070),(1165,141304223744096),(1166,56631627538470),(1168,9194569796),(1170,123709488275639),(1175,1153060609606852796),(1184,53330877685777),(1192,463924642387099655),(1194,1139540462862303355),(1195,9445881440273816805417),(1197,792725353370058887),(1204,1130533264211607716),(1205,2089147),(1211,454896551270432809),(1212,1153060608667197628),(1213,463901001746030614),(1215,860283745827127432),(1218,382843355748802580),(1219,3542180232853445001236),(1220,1153061709319946430),(1221,69825498669118),(1223,495452590638030889),(1227,968371786755506323),(1230,47832917008403),(1231,432396697558696005),(1232,53332421550148),(1233,572010485097603104),(1234,1153061709319692478),(1237,1153061706232332450),(1238,12751872135),(1239,418884249006489676),(1241,1139548160517644476),(1242,463924642386993193),(1244,9445881522749269713084),(1245,69822679752751),(1246,391843407506776071),(1253,69827176046639),(1255,454910295165706260),(1258,490941842641748012),(1260,1148555360443424958),(1263,140204713099502),(1265,140204712845502),(1266,463909248687333417),(1267,140202162667718),(1274,56631426277455),(1275,1153061709319692471),(1277,9445881522746249633954),(1278,59380540940356),(1279,55531578957860),(1280,968378385771675814),(1281,61028264697864),(1283,490934144717955118),(1285,8523595835),(1287,56631627014151),(1288,222105577119788),(1289,572024229395554336),(1292,22542538678277),(1296,1130504673821712478),(1299,66498742345049960996716628),(1301,1148557009711014095),(1305,8154397726069541183630),(1306,9335115471767049961634),(1307,113811265822860),(1308,127008023109777),(1309,140204712886460),(1312,222105241526313),(1313,69822142816288),(1317,121510397911126),(1318,981902380337037398),(1322,38386863166017186210103340),(1323,1139540462862303419),(1324,463926292258414633),(1325,116004651442244),(1326,105011884048467),(1328,8412688192243149996164),(1329,1153060608197230779),(1332,1824027674583752780),(1333,1783495277937418316),(1335,9445872513898264248482),(1336,1148557005885464738),(1339,463901001410486308),(1340,1139523418284261516),(1342,990904630581035153),(1345,77078356129417375983788128),(1346,53331616104480),(1349,130307430326404),(1350,463924644199129120),(1351,56628540227631),(1358,117661570228367),(1359,53331481591816),(1362,1153060609606852828),(1367,135255031472338),(1371,60480052568151),(1372,118759605018759),(1374,17181958319),(1375,16510542037),(1376,936845491127328904),(1379,129757876101284),(1380,12349218949),(1383,490941842641748005),(1384,55531914567716),(1385,55531511914516),(1386,436899747497435168),(1393,140202833797265),(1395,13893091503),(1397,140754603163879),(1398,17114521813),(1399,9076870068535266394247),(1400,140754602811582),(1404,138001461469350),(1405,139104060399804),(1406,120960776110213),(1407,8781713156155114905767),(1411,118761685901447),(1412,1139538264443338916),(1415,16980304085),(1420,140200551743650),(1421,69823015346224),(1423,69822679760918),(1424,69822679785494),(1425,135254628827351),(1426,112711754195080),(1434,90719708946482),(1435,55528894382125),(1436,140200014921894),(1439,100616857993358),(1440,1139536614907412668),(1441,140204712960220),(1445,454917444944371744),(1446,1139548160517439581),(1447,2250741493062791380996),(1448,1153060609606852813),(1454,8707854109071898083473),(1455,981901280825409620),(1458,255032272667680624427061526532),(1461,108862792409223),(1463,572008833883758630),(1464,1044962122311065775),(1465,972895729361543334),(1470,495452589698506793),(1471,1842018980395655174),(1473,1153060607929049304),(1477,1157564204669730870),(1479,15101255878),(1483,14905424104259827433478),(1488,116561924366501),(1489,47832447107091),(1490,454910295165779973),(1491,1013406682913554568),(1495,234198726703366148),(1499,140754602672239),(1500,1153061709319692351),(1503,138005219827910),(1504,9408947493956518199486),(1507,14315123789751604518916),(1514,1130524467044843668),(1515,936844941103079560),(1518,9408884439712303276198),(1519,13893091473),(1520,1639365795270721604),(1522,76473782494107423305121839),(1524,34088887328785),(1525,17181712589),(1526,10256777048639016419346),(1531,140204712927415),(1532,1022438075987951764),(1537,247606748421128088847904817158),(1539,3025504733163744821267),(1540,8412679160296561352741),(1541,138548129570897),(1543,32989308690452),(1545,572017632325853246),(1546,1008926177124515936),(1548,222105442885678),(1551,118761685926071),(1552,118761685704851),(1553,454892702778335252),(1554,1153060608667254963),(1555,130306893258900),(1558,118761685418119),(1562,17114833127),(1564,234199826416320516),(1565,1783478785128718412),(1567,119685870012375052243550249),(1568,378313914779222020),(1575,29140078370836),(1577,454892702644117512),(1580,571987392802971689),(1582,463904850171043881),(1583,463901001410486280),(1590,15053115172981817532478),(1591,116561924366485),(1592,572013782222954537),(1594,891803995416363143),(1595,16980386005),(1596,60480052510807),(1599,572013783833829438),(1602,77380586962747861326274601),(1604,1783460090746355756),(1605,463926292661051433),(1606,69825297080375),(1608,432396697558696012),(1611,387322213545590788),(1613,123709353820308),(1617,1153060609606910013),(1620,995392284404072584),(1622,30829748429675369062522886),(1625,222109872152620),(1626,113262449713296),(1628,56630687752199),(1631,360325356336767013),(1635,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x596004800d0631 0x5640ae82f70569 0xf9c0e781cd11ce 0x3b40b286df04c2) (w 0x24059815101d6 0x2df43ec40eb801a 0x161c2c5854f0a46 0x1f3c36f860b0812)) (q (w 0x2cc270825704c2 0x255a076c00d0012 0x1f64303815186e6 0x2418a81e50176) (w 0x191c0a14165801a 0x1a403380650c2a 0x5944ce833b01d6 0x1162075c4bb01da))) (q (q (w 0x3b616f81770a56 0x79419a82f5025e 0x3400484bb0a4a 0x24bc2b08384825f) (w 0x59617a860b1682 0x2cc0758033066a 0x181c2ff4167801a 0xc5412680bb0a9e)) (q (w 0xdcc0b381fb861a 0x24059812f0fb2 0x5b2097c0eb0066 0x59e00680090e02) (w 0x32e422582771805 0xccc27081670fb2 0xcc0978331133a 0x4be30580b301d6)))) (q (q (q (w 0xcdc30382f501d9 0x12ec29281e502ce 0x7ea076c00d0012 0x59419b41678012) (w 0x3b43ec837302ce 0x2cc0758033025e 0xc6c1d540eb801a 0x6bc1918a0081db)) (q (w 0xe440128360825f 0x12c5d74165872e 0x961cb8391004a 0x14720b3c10f132d) (w 0x1b820b6c519122e 0x5a20f2c6df001a 0x1dc32141fb869e 0x866047832483ff))) (q (q (w 0xe6c526840509c9 0x182c24d8aa50b96 0x2cc211874c8473 0x68c164426b8472) (w 0x1c8c3cf8c0905a6 0x16042f287d1184a 0xa4e24d877b0e0a 0x1f6401981570255)) (q (w 0x14d41c686fd09de 0x182c382826b0526 0x1dac1a780b30e9a 0x4ae11c877b18ee) (w 0xaa20f9c1f30065 0x5dc019426b8b56 0x34414382aa82ef 0xa964bf820a8527))))) (q (q (q (q (w 0xade3de84b9098d 0x23cc1f08ac103b5 0xaa62d382a883b7 0x1e12038c0710065) (w 0x326a160c74f07ca 0x7bc01942e381b6 0x8de11b887683df 0xba62fd880111dd)) (q (w 0x273c21581d50e6d 0xcc0eacc85069e 0xbb64e7803285d7 0xcf4188825d0cd5) (w 0xc1652184e9066e 0x76410dc02b0435 0x102c36343098f86 0xc6e211800e8633))) (q (q (w 0xe82192c08d026d 0x17244dc432b86b2 0x1d34004848a86b3 0x2024329827886c3) (w 0x9e623e847f0e2e 0x47408880990141 0x1b404685d70272 0x1fec16b8ac90d92)) (q (w 0xdfc63a40a18df2 0x1b409f82fb0492 0x4cc364808f00fe 0xc1c06c82c50fbe) (w 0x21cc37c87fb0142 0xb164b485e28143 0x1bc088811d0549 0x122c0508139027e)))) (q (q (q (w 0x23403686f901b6 0x2f5c03f83bc80df 0x2843fa85570432 0x1bc3ef806d10e6) (w 0x1f7a037c3610df2 0x1dc06b807b0432 0xd843fd80a10d92 0xbea037c6f900de)) (q (w 0x1bc050c4a3091e 0x9040ec81068433 0x97413e8618854b 0x73442c862504b2) (w 0x40c98065018e 0x6f415f4007800e 0x1b2c2db8320818f 0xa9400380c7032a))) (q (q (w 0xed400d8015003e 0x3438983150032 0x31e0468880800f 0x1fa20dec4a10455) (w 0x854125422b8a52 0xd3c3f287371342 0x856019815f05da 0x712175c2eb0d59)) (q (w 0x117c3bf843b04ee 0xd4c36382eb0d5e 0xcc356833f0686 0xbae00c833e838b) (w 0x1afa176c0130719 0x2436342fb961e 0x1b2217dc6bf05f6 0x15ac36082690dfe)))))) (q (q (q (q (q (w 0x14f427d81570962 0xd0417583450456 0x1abc00683b50686 0xe8c1d686bf05f6) (w 0x1b02115c0190752 0x1afc0e28605042a 0x6417d86af001a 0x15c20e2c22b0d5a)) (q (w 0xe5c02586c9062a 0x8428f812703fe 0x92c3898339024a 0x261427182170182) (w 0x268400681690e46 0x8ac356834f03ea 0xbec35781c5037e 0xa5421940218d7e))) (q (q (w 0x28442778be1066e 0x2a1434189d50d6e 0x2cdc1a789a10f7a 0x279c360412784ee) (w 0xed41a183410042 0xea41d183ad05f6 0xe3436540218032 0xf1c2db86ad0a6a)) (q (w 0x126c22b83c1154a 0x84366860b08c2 0xed435783430682 0xe8c35f83ad05f6) (w 0xc2a010c0190752 0x16843f841698b6a 0x7d60398356838b 0x5b2066c2350199)))) (q (q (q (w 0x1f1c417416d8b62 0x856302821e83ff 0xca002c15d0009 0x5c4019415d84da) (w 0x5be0b7803282e3 0xca10fc5290065 0x149c019422b8a4a 0x92e1388032846b)) (q (w 0xca133c2670065 0x1d4019407780ee 0x5d60ba803280eb 0xca136c2d30065) (w 0x69401941a38346 0x69e0d38032834b 0xca0d6c1ad0065 0x5cc01941ab8356))) (q (q (w 0x5e60bc803282e7 0xca0e9c1d30065 0xb5401941a98352 0x7ae0f5803284e3) (w 0xca0f4c1e90065 0x7b401941f183e2 0x6de0df81b68067 0x61a0ddc1bf0375)) (q (w 0x6fc0c14187837e 0x1e60df80788307 0x45a0dfc1bf05ad 0xb641da4117869e) (w 0x641d183a9075a 0x8421141ed85f6 0x1c08b42d38d7e 0x1e60a847b15a6))))) (q (q (q (q (w 0x85c00383070bc5 0x166c2db86cb107a 0x1b240fd85350642 0x30541e186c105a6) (w 0x34010834f03da 0xe8c1d483ad076a 0x1abc35686bf0032 0x9f404e400785f6)) (q (w 0xc5442c8b6f07b6 0xf0c3608c71040a 0x6540e4825d08ee 0xea41d683b5001a) (w 0x13ec0ab80190746 0x1abc25286cb043e 0xbac29e84f505f6 0x1c01086bf068a))) (q (q (w 0x82c2dd841a822f 0x16ec14185af0b9a 0x1c06a81170d92 0xd0c01082eb068a) (w 0xbec1d483ad076a 0x1e35f80190746 0x13e427a82270305 0xa41f881da8043)) (q (w 0x1b4c62040d580ee 0xa742cb827b005a 0x45e0af89770e6e 0x145a0dbc249036d) (w 0xd142af80190682 0x76e2d882350d82 0x1b02011c9cb0045 0x3ac0cc41db83b6)))) (q (q (q (w 0x1c7400341ed8882 0xb220fdc26d00ea 0x32d210bc5bb04da 0x89e59c832702a6) (w 0x1c0a13dc1a9000d 0x1612141c32715f2 0x89c1378547080e 0x1454289837d0cea)) (q (w 0x169c2e786110dfe 0xa0c0d887030b4a 0x82a0d8c719064e 0x1cda113c15d04ce) (w 0x57c1a787e50446 0x19411d88ca8447 0x192c001816a84df 0xbe430e861901e2))) (q (q (w 0xa6414d8c1905ee 0xae412082bb0336 0x18144fd428384ee 0x8961128182853b) (w 0x1a01cc0390305 0xac0b5418380e2 0x394069800685ab 0x3960d482c281a7)) (q (w 0x232208ac1150d21 0x5e611584dd02f2 0x89a16bc1e1027d 0x9b410b81f10512) (w 0x38c0ba82ae85b3 0x7ee0d581fa855f 0xb0c164820903e1 0xb0c0d1820a83e3))))))) (q (q (q (q (q (q (w 0x68e3b3831f0512 0x267454782371805 0x9dc0e081d9066a 0xb43f542098626) (w 0x2844228402d805e 0x1e2a017c25d1482 0xa2622082378332 0xf0a0f7c1f103dd)) (q (w 0x7c63c581990e12 0x17741b483c505dd 0xbae2e4854306b2 0x1e1c62e8a830e9d) (w 0x14b44d28aeb061a 0xb02177c5c90332 0x20ac14e8b5105ea 0x1c240f882ef182a))) (q (q (w 0x1e2c0cc85650b92 0x14b454189a483e3 0x1594384829d182a 0x1acc29d838c8583) (w 0x1db417a8765028e 0x30541d987611056 0x9dc3548b3710e6 0x13642b282c10e9e)) (q (w 0x1e2c0cc82f10f0e 0x159c3cf42c18f0a 0x14f42b5821f042a 0x7c42d987090582) (w 0x2b3a0f8c78b0332 0x13641c6883d0d1a 0x82c0b781f2842b 0x61202ac1a500aa)))) (q (q (q (w 0x22ba0d2c235034e 0x7c00342c1832a 0x121c00ac0150036 0x98462f401f892e) (w 0x2c26a42ef80d2 0x2fac33a400b8a7a 0xbc61ea84611222 0x157c2c488910485)) (q (w 0x5fc1af89688487 0x1540f5417f8a9a 0x7ae200801480ab 0xbee0b98541158d) (w 0x5ce2a5817309ed 0x1c4185c075000d 0xd2a18fc28b00e3 0x38c13d40d181a2))) (q (q (w 0x16d4068834b087a 0x9b43fe40d184e2 0x31434682ec81c7 0x9ee14184d9069e) (w 0xbb61208277151e 0xc860de8881144d 0x596061842d02c9 0xcfe18681d905d9)) (q (w 0x8521a0c0190785 0x1d4445083459342 0xd2e3a980a11686 0x278c1868ca3066d) (w 0x6413681a30a8a 0xd2a1a9c6050b92 0xd2e2b283530f7a 0xd3c5688a8d0249))))) (q (q (q (q (w 0x15ac3bd84d9071a 0xd843be87bd14e2 0x49600680190696 0x87c4d082150f25) (w 0x5c402181f3068e 0x1c400380d70106 0x57440a80e50516 0xc9c00c826d0346)) (q (w 0x4943ab87bd0f32 0xd0419583608087 0x49603b81048107 0x10e0218083001d) (w 0x27dc041c2190db5 0x5c630281410aca 0xd84370826d0249 0x4960a0817108ca))) (q (q (w 0x1bac10081c50fcd 0x6413681a302ba 0x504092875707aa 0x492021c00d0086) (w 0x2c9400a4125801a 0x181410f81448347 0x181400c812c828b 0x714093877a838b)) (q (w 0xd120e2c145001a 0x1df43bd87bd069e 0x340a281c50682 0xcf410785c2838b) (w 0x806006886d0eca 0xd44216816b0db9 0x86613c8a85151a 0x9e612580770345)))) (q (q (q (w 0x302c18682a702a6 0x193c10c84cb0506 0x80417c82f70cca 0xf543cc8127151e) (w 0x714007800d04ee 0x2ee414141c58086 0x80613b878f151e 0x1d9410ccbb90481)) (q (w 0xd16302856b05ea 0x184439824b0345 0x130c10a83970dce 0x68e1a7856508fe) (w 0x26840d1821915a5 0x18140a08201069e 0x520d1c00d068a 0x2d0c186848f15e2))) (q (q (w 0x806302877b0506 0x4c17681471911 0x13641c686a90d1a 0x8041a780c5166e) (w 0x2a3c1258077164a 0x340d1877d0dc2 0x10c13b81c50282 0x68e43982788027)) (q (w 0x1b8455c84830631 0x4c138834108ca 0x4e0e28141001a 0x54e0a982a70029) (w 0x92c03b8b25067e 0xf5400687990dd6 0x4c0e281410086 0x1d2a009c013001e)))))) (q (q (q (q (q (w 0xa7a021c17106a6 0x9dc4d7817188d6 0xbdc50389fc838b 0x1f4c19b833b0712) (w 0x1bdc4c4854f061a 0x2a345a581c50996 0x16cc0a2876f09b2 0x80613b8a8f0c0a)) (q (w 0x8040a081a30dbd 0x1dc41a085650086 0xc2c0f940438026 0x110c17e826700aa) (w 0x9c4149821f01b2 0x10c3ba405582ee 0x1af40ce40438026 0x94c48e82cd141e))) (q (q (w 0x179c0a28301010a 0x1dc36f408586e6 0x12cc0428141020a 0xdcc1b085b504da) (w 0x21630285c90ed6 0x2d2c1d281c515a9 0x514180825309b2 0x23419041778bce)) (q (w 0x23cc053879f0122 0xa4125807707e2 0x2140bb81410dbe 0x2b52042c76b0e02) (w 0x13645a583a508e2 0x179c0a2830104a6 0x35436f414586e6 0x3443a581450282)))) (q (q (q (w 0x1dd43b58701010a 0x4c3b8804308ca 0x1e2c30281f08027 0x1c407b88308087) (w 0x10c1a0800e810b 0x4c3b6800d0ef2 0x122c5fb83d48027 0x34608f87988087)) (q (w 0x279a06ac27100a5 0x28ac00f40f783c2 0xa3c178801f8ed2 0x4c2d980190c12) (w 0x47c09583d4823f 0x520a2c013001a 0x5de304824f02f6 0x520bdc3c3001d))) (q (q (w 0x8e4059419d8122 0x16cc304801e8167 0x1824071874a803f 0x1dac075877481c7) (w 0xc345db824c8347 0x47c0d180e283c3 0x2d0a009c013028a 0x52050c5650142)) (q (w 0x47e15380e397be 0x13dc1a385ab007d 0xa54218403f89fa 0xdf42d489e6828b) (w 0x7ec0f741a387fe 0x137405e81ab04da 0x6405441f18456 0x11841368b728153))))) (q (q (q (q (w 0x9445a141f38356 0x4ec0bf84f283f7 0x1c0c1538611002a 0x5fe3ab8877061a) (w 0x69410e84250032 0x6ac0c585b109ba 0x80600981fb0902 0x181429682e90029)) (q (w 0x1d5c09285c90aca 0x8d42af85b10e9e 0x1ed410b41258026 0x90456942198356) (w 0x107c45b830d08f6 0x92c5928015023e 0x50437581a300ee 0x1bdc3c9878b024e))) (q (q (w 0x8d42af8219024a 0x49610084410026 0x157c2d889df07a9 0x52092c1250026) (w 0x90c1ff8127880a 0x1e443048aeb0b46 0x14642d185f88347 0x8d42af85b10356)) (q (w 0x2cc1ea42018c12 0x640d1800d0167 0x68c00682010e9a 0x640098235024a) (w 0x74c10981da824b 0xabc135828502de 0x3642e384830892 0x4c13885e7060e)))) (q (q (q (w 0x2bba0d1c1250032 0x5bc0ed820b0ada 0x1124157826b050a 0xc1c06c85c70906) (w 0x68c13885b10bce 0x4940098019001e 0xbac296801482df 0x3c0d1c5650c0a)) (q (w 0x6424283d483a7 0x496009816f024a 0x32418481e70c49 0x5be13180c98056) (w 0x4c0edcc350ee9 0x65c1794125824a 0xdac5df85fc8403 0x16cc62e8957061a))) (q (q (w 0x86606180a48427 0x32fa121c1470e91 0x273a126c297085a 0x3fa111c2230182) (w 0xa040e642538a22 0x99e4d6800684c7 0x6ea0ebc1d707a9 0x180c59c856700b2)) (q (w 0x3dc2d985a50b5a 0x1d5c09f81b101ef 0x5a400a41b193c6 0x1724302829d13b2) (w 0x6c43a683d50b6a 0x3418681698032 0x340b441b1824a 0x5340e3426b824a)))))))) (q (q (q (q (q (q (q (w 0x13241ef85c4838f 0x10cc38b838f0716 0x90c2098219065e 0x19943358b65192e) (w 0x65402381c902b2 0xc4c1878c5f12f6 0x1e62023c277198e 0x14fc57f427993c6)) (q (w 0x148c00a814d02fe 0x4410e84250902 0x40c3c988930246 0x6402382790abe) (w 0x6c4158830d024a 0xad2081c5b30882 0x1c3c4428b370186 0x40c061c277198e))) (q (q (w 0x40e0d8830f024a 0xc3408189e3001d 0x2bc0f38bc68207 0x2be189830f0cc2) (w 0x2bc2ad81490ef5 0x6540e48027008e 0x340eb83d518be 0x6c4092830d0bce)) (q (w 0x443c940278206 0x9fc05682bc808f 0x1e2c4f18778815f 0x9e013830d001a) (w 0x17f42e78beb0029 0x40e12786090b66 0x5da0a6c30d004e 0x9c304830d17d6)))) (q (q (q (w 0x340a6874d0b6a 0x1dec11c83d4829b 0x153c2af8129131e 0x182418681030bfe) (w 0x9c006814d024a 0x40e0b48124804f 0x21dc1208c23008d 0x494006800f04ee)) (q (w 0x4a601389e3008f 0x2c920a6c06d000d 0xdac5e0417780e6 0x16cc16089e50a9e) (w 0x4a6094826a82ff 0x18142b581d50fdd 0x9c092833505ea 0x79e19387568363))) (q (q (w 0x2c640f381b1074d 0x140a094c1290032 0x7541e141b180ca 0x2bac2a782c10f1e) (w 0x172409280190dee 0x6da127c56b0c0a 0x11a0dbc481084a 0x9c19a82f5049e)) (q (w 0x55c15640478252 0x65415c81c904ea 0x1d3419381028253 0x30e17b80c28207) (w 0xe9c1f489ab0029 0x15ac415877b0186 0xcd417a80190c0a 0xf540068027024a))))) (q (q (q (q (w 0x9e00680470206 0x341ea84890e99 0x2843ab40478032 0x30e07b813e8143) (w 0x28407bc32704d5 0x1d4c64587508143 0x640bd812501ee 0x322c19540a18142)) (q (w 0xf54538856b0f72 0x122c3be81250032 0x1a07bc00d0142 0x4ec5648045021e) (w 0x278c33286eb0486 0x3174186830f065a 0x9c12e825904c2 0x49415881bf198e))) (q (q (w 0x1e64302812c8207 0xda2081c0190206 0x16cc2b581a30ace 0x64081800f025b) (w 0x9e4123870e8207 0x49400682130f1e 0x1e6443487928347 0x4940d186050487)) (q (w 0x40e00c810302f6 0xac40df82b30ec9 0x4942b5814905ea 0x1aec29c85328293) (w 0x263c26c855d122a 0x6540a4877b14b2 0x974081877d07aa 0x3dc01385e704b2)))) (q (q (q (w 0x5a207bc00d024a 0x3407b81fb03ce 0x7543724103824a 0x542a18587080e) (w 0x49430285650a5a 0x5262af802704ae 0x3dc0a481e704d5 0x40c092802704c2)) (q (w 0x157c2d8801903a6 0x18140ea414981ee 0x5241ea80470ef6 0x3407b81250206) (w 0x224c0e38014808f 0x148c26e81b7043a 0x16c40138257024a 0x11c15880f70abe))) (q (q (w 0x5262af86f68207 0xf94387832d0481 0x5243c9800f02d3 0x3407b80270206) (w 0x1212081c125008e 0xf540db87b902d2 0x9c00c810303ae 0xac400680f709fe)) (q (w 0x1d5a023c125008e 0x157c1dc87b701c2 0x10c02386090142 0x6400f4043808e) (w 0x84c007401f808e 0x10c304801f0f32 0x1baa00fc125008e 0x7c2af83b915c6)))))) (q (q (q (q (q (w 0x11c013812504c2 0x10c023800d0166 0xc9c0618124803f 0x99a013c01f0e96) (w 0xbbc36f809902ee 0x25ac09d8153021e 0x49400f8019061a 0xc0c01781288087)) (q (w 0x9fc07883290c3a 0xafc15c80d9009e 0x10c0bf887713ca 0x4940ca84410032) (w 0x9e00f8771004e 0x1d2c00f82dd0ee9 0x18140a84043803e 0x1dac09280430ee2))) (q (q (w 0x7c3ba801f004e 0x9c00f81da804f 0x9e1e98808803f 0x132a021caed003d) (w 0x6943084047859e 0x642af87030246 0x286587878a809f 0xdfc0d4884708b5)) (q (w 0x35c36040b38b76 0x33427440c38196 0x1f8c65983370676 0xb6438e8070819b) (w 0x27d2070c2350356 0x1a4c27a879b09ae 0xd1c4768543043e 0x21cc1e98a85002a)))) (q (q (q (w 0x132c23487a10972 0x3de3de80430882 0xadc04884670029 0x1dc1258b25014e) (w 0xff41f984bd0dda 0x10c22080f707e2 0x244439801481ef 0x1dc1258b25014e)) (q (w 0xfc41fe86ed0f42 0x10c3bb80f70992 0xedc2c8802281ef 0xd441a7833b04b6) (w 0x1a5465982f71832 0x59406687e30466 0x132c3de89a3073e 0x29ac534864f0cfa))) (q (q (w 0x8e25787bd0882 0x2b4c3f1816b0c2d 0x40e13680fc819b 0x1b6c479865f0105) (w 0xc5415241238eae 0x48e0818122824b 0x1dc03888310db5 0x33406081250246)) (q (w 0xff41f880430882 0x29ac05180010c9e 0x8c25e84af0f7a 0x1d7452a400181ee) (w 0xddc4a840238d06 0xa5c2c8859504aa 0xcf45bf842d041e 0x131c01182f90fc6))))) (q (q (q (q (w 0xfcc34186c3073e 0x8e3de89a30992 0x2202000c0f70002 0x2ce13681030166) (w 0x33630a80ad076d 0x27f4066800301e1 0x1994656864b0c66 0x26ec17b861903f2)) (q (w 0xc5419d8211066e 0x1d2c13b8b1f1116 0xefc00a804b0166 0xecc1dd852f153e) (w 0x11ec3fd8071135e 0x21cc25484af0882 0x674053404b8eea 0x1dc12580b3964a))) (q (q (w 0x132c19c83f10dbe 0x12e3ba88730096 0x31c3ba88f30fbd 0x641258077014e) (w 0xfc41fe847b0dbe 0x402584c9098e 0x100c00a400181ee 0x92c59280b30097)) (q (w 0x1e8407bc873018f 0x10c0a086ed00ee 0x1d5c03786da8247 0x40c065800680df) (w 0x4a613680771592 0xbb411f86d50ec9 0xc5402685f50482 0x9dc58f82691116)))) (q (q (q (w 0x35c08141499416 0xb1c1458071000e 0x39613685bb01ca 0x6ac0d481290dcd) (w 0x40c59a81e88253 0x2404094871d00e2 0x23042fa8227041a 0x394186831d0542)) (q (w 0x282c0a4806f04da 0x11ec25f847d08fe 0x4a600c81410882 0x1dc04887ab1951) (w 0x1d5c36d808300de 0x41c02280068293 0x54606080cb01ae 0x9b408180850201))) (q (q (w 0x110409281510292 0x4a438981410086 0x1c2091c0010246 0x184a094c13b021e) (w 0x9043178435005a 0x86413b81d917da 0x1dd403b80f6805b 0x48c00081410dbe)) (q (w 0x17bc45685f48003 0x48e0b98a3481ef 0x29f40ab80c11171 0xd1c1b284a310ea) (w 0x59462740218042 0xf6c11e88088293 0xbdc17c839508de 0x2243de809b052a))))))) (q (q (q (q (q (q (w 0x177c227806907fa 0x26e0a082610366 0x2cfa0a8c01907b1 0x64201809101ba) (w 0x29f41cc80c282a7 0x54251807f080e 0x1e840a9887302a2 0x10c3ac809b0dda)) (q (w 0x1eac51941698002 0x20c20180910272 0x26c3ab86db00de 0x1bfa037c0010086) (w 0xb2419181bb00ba 0x16ec2d285a7058e 0x12fc182871680bb 0x52438b4139895e))) (q (q (w 0x11fc23e85511202 0x164412685088293 0x17d42f780f7065e 0x8c50584c30292) (w 0xc141cf41498272 0x5ae25483f90982 0xf341d880390589 0xe62f181330b46)) (q (w 0x5de1c881b10729 0xddc22d850314b5 0x12a40b5817706d6 0x28a0bdc7130432) (w 0x1a0c3438a410402 0x804051863a82ff 0x262c23983310212 0xfe40bf84110b82)))) (q (q (q (w 0x5ec0118a0b098a 0x4260a482190e26 0x101c53e83990ae5 0x54251807f80fe) (w 0x1b9c0a9815110e6 0x2f920bdc0190f32 0x95437288090b7e 0x59436189cf189e)) (q (w 0x11f423d87170d06 0x4ca0bfc01908fe 0x2f41e6879f0ae6 0x137429184a516e2) (w 0x2b4205ec0190a86 0x1b940af834f03ee 0x5fc1e98015017a 0x4e40118a0b0986))) (q (q (w 0x16ec084817b08f6 0x26c375887300de 0x520bfc1690002 0x676128821d017a) (w 0x1b940d1c15f0fc9 0x1bac439817f033a 0x26c2dd810902f6 0x5ee037800102d2)) (q (w 0x14f405e8ba10949 0x101c1cc40bd8ade 0x140c07980b882ff 0x202411d859105e6) (w 0x3dc12a83670d2a 0x290433d810d189e 0x190431b81650d86 0x11f438b86830cce))))) (q (q (q (q (w 0x8c2618a0b08fe 0x43460340b98272 0x187431f861501e6 0x19941a8842900ca) (w 0x15541c883950cd2 0x3ce62780f707ba 0xc5c1978147187d 0x1ae463683710b22)) (q (w 0x3cc21681650722 0x8c50584c30172 0x2e623e847f0272 0xd0c0e5815703e9) (w 0x140c1c5804500a2 0x3bc206842f068e 0x5ac0bb836b08b6 0x14600c85bb0952))) (q (q (w 0x295205ec2510179 0x1940c781cf02b2 0x1a1c52080a305e6 0x73a051ca0b0d06) (w 0x227c198838f02b2 0x28c2e0898b1342 0x14401184c507f2 0x5ec05c82190e26)) (q (w 0x5a422080010212 0x72a028c06f0b76 0x52037c065032e 0x21cc0a9815100fe) (w 0x128c00a407f8032 0x1fe439815300fe 0x30c63783cd02fd 0x55c01c85e312d2)))) (q (q (q (w 0x14f43b287eb05ea 0x23c46f86c08147 0x9043ef85d7061a 0x6456484410182) (w 0x273c0518794811f 0x1e8404d86ed011e 0xac40df847b0086 0x280a04dc00100a2)) (q (w 0x70c01188610986 0x4e413481490bea 0x26c62c83151116 0x11f402880010882) (w 0xcb40a5402388fe 0xc3c1898765189e 0x23c25180e28137 0xc343d088730136))) (q (q (w 0x10c22086ed005a 0x6fc19c8219198e 0x1c4c092408f8562 0x2ca047c441011e) (w 0x26e089810f06ba 0x1440008023011d 0x7040ec8b4e8047 0x1b7a028cc59062a)) (q (w 0xb141a3894100fe 0x55c3b787cf0eea 0xa6414d8c2305ea 0x11a047c0230002) (w 0x1a41fe8a13153e 0x1ddc03f86df0282 0x16443ba80a38086 0x4011847b011e)))))) (q (q (q (q (q (w 0x17ac04486de811f 0x10c3bb80a300fe 0x52051c0230002 0x1b7c0a9815114fa) (w 0x443980a30bbe 0x23c3ba80c10046 0x8c3a5847b0046 0x14f426e8122811f)) (q (w 0x382051c019046a 0x169c2f140b98032 0x175c56480068187 0x2c8c2cd809281c3) (w 0x101c5ae4093883e 0x123400a40e38a7e 0x6410540ef893e 0x3de00c879e81e7))) (q (q (w 0xa82084c01906d1 0x64276410d8032 0x49600c83ae8247 0x29ba09cc01903bd) (w 0x643ef41498032 0x20600c80808297 0x2c620b2c0190311 0x6404c41698032)) (q (w 0x5ae00c822c8133 0x15209ec0190279 0x6411340558032 0x6600c812c82ef) (w 0x2e2096c0cf00e1 0x32c03840b984da 0x5aa0bdc1050202 0x2c1a0bfc4550842)))) (q (q (q (w 0x8a41de418988c2 0x2a720c7cb8f09a6 0x3f20cbc13f07d6 0xc7c0f7419d80e2) (w 0x16e411a81ab0592 0x23406941a584da 0x9b4419819c8357 0x6d463a41b181b6)) (q (w 0x65c52e8446836b 0x12840a5419786d6 0x70e03b80c68377 0x992094c12901fd) (w 0x92c03b8ba70356 0x4b4082407788c6 0x416231826d0202 0x118c16d816b0871))) (q (q (w 0x12f422e412d81b6 0x129c25583a48357 0x73e0118776838f 0x9ca0e9c7d90f31) (w 0x43b541d58b1e 0x18403141d78eda 0x1e6c021877c80c7 0x1e34011878283b7)) (q (w 0x1d620efc01f0eee 0x1e020f7c74d0086 0x1dc20fac7a10086 0x3443c341f78046) (w 0x7e6011877481a3 0x7ee3bc80430f19 0x303a0f5c40503d5 0xd843ab420b85ee))))) (q (q (q (q (w 0xbe406f8b1a8427 0x21b416a876481bf 0xc5412f888a8433 0x1e54021877a843b) (w 0x202453483f6843f 0x43450042279832 0x8b600f80ba8453 0x154c0c883170739)) (q (w 0x8ce00f87768323 0x8ee11b812b0f01 0x2a211ecb83031d 0x2a6068823b03e6) (w 0x31c219810b0dc5 0x147c0ec824110e6 0xe4c1c880c500c2 0xdac58781d7069e))) (q (q (w 0x8d418a828d0f16 0x1e1c05c874f03f6 0x2e611d80a90f0a 0x28a062c26d02f5) (w 0x62c587818504a2 0x1374115888b0f16 0x16dc0f8874f03f6 0x2a405c82370f0e)) (q (w 0xa2408287568147 0x122a054c0a30012 0x28c22080a9034a 0x4c409a81288153) (w 0xbd4074887b01b6 0x1e4c0cf822f0412 0x2415885e7062a 0x2a4051828908c6)))) (q (q (q (w 0x2e616f83d48153 0x2a42f380a30882 0x31e22082128153 0x1c403a80cf0b3d) (w 0x8cc23180db01fe 0x28c144800d0152 0xfb406d84d080eb 0xbec0d2807701d2)) (q (w 0x1d405180090512 0x1d400f80b880eb 0x11040e980a30882 0x6c43a640758146) (w 0x2a62db8abe80ef 0x80c079407780ee 0x107408781a7022a 0x13740bc800702da))) (q (q (w 0x31c03b40b98456 0x5a402740778362 0x243d085b105f6 0xa5c0b78298809f) (w 0x1112063c277166e 0x11c5a5852f09ae 0x50419c80890602 0x8d40e186eb1816)) (q (w 0x1e843c985b103a2 0x13fc03a8009009e 0x11e03b8277084e 0xa5c027c1570add) (w 0xe045ee40cf84ee 0xf2404f81ad0036 0x12843c180b9024a 0x33c17a8b0f01b6))))))))) (q (q (q (q (q (q (q (q (w 0x11c0fa817300ee 0x1da05cc4dd0456 0x31e27f8427018e 0x2c3c2508a3b0f05) (w 0x87c0fa80c705ea 0xa62023c0470172 0x6ea05cc2970436 0x1e04063c6e101b6)) (q (w 0x8c419d81410152 0x2e417b821d045e 0x1f0c06f885903b2 0x9dc21384ff00ea) (w 0x33e0238077062a 0x33c068c23502c5 0x13fc03a8047062a 0x7440e1404780ee))) (q (q (w 0x3b40ea877a80ef 0x82c0ab821d0ade 0x7640eb857104d2 0x2ec18a80df02c6) (w 0x12ec00f823507aa 0x402384ff00ea 0x33e27f8075008e 0x406781a50425)) (q (w 0x11e27f8075008e 0x21b419e820f0431 0x30ec1cf864f09d2 0x2a3c26083f9038e) (w 0x33e25384ab04ee 0xeec0d584d90389 0x33c01483910672 0x217a067c3730956)))) (q (q (q (w 0x105401482e707f2 0x33c3d18c790112 0x109c02381d3151e 0x1c407f402984ee) (w 0x33e17a80e9119e 0x86c15d40e988c6 0x3b643682770532 0x3a4076860903c1)) (q (w 0x1e8406d8cb906e6 0x8dc03a8009084e 0x292c51d40298052 0x1b8203ac78305ea) (w 0x25c044807780ee 0x16f405884d90b32 0x1e0c21383090192 0xa64436802b151e))) (q (q (w 0x76c3c0807504ee 0x1da015c029008e 0x21b4107833d0282 0xa43c1802b05f2) (w 0x1fec03886488057 0xa40158779092a 0xae0d882128053 0x33c07640298052)) (q (w 0x12b40cd823708c6 0x36c18a8c7f10ee 0x109c02381d30426 0x7f203ac0090052) (w 0x6c403a4077895a 0x5dc2bb803280eb 0x16642df85e11366 0x1fac08884d902ae))))) (q (q (q (q (w 0x2dc0988071019a 0x3c44678003015a 0x2c8413b80470efa 0x222c0c5831503b2) (w 0x1e0425080db0052 0x199430e864f00ea 0x2e417a82f71832 0xc5406f8b2103b2)) (q (w 0xa413b80bf084e 0xac02380750efa 0x84c03b81ec8007 0x4c00e83d503a6) (w 0x72014c0470006 0xae02380030026 0xac014826d0115 0xed2014c04703a6))) (q (q (w 0x182c24d8beb0736 0x34305802b8236 0xc1ea80290332 0x29a463685f68053) (w 0x2e5c23f84e91202 0xa0c01687650416 0x37c3b5898b0482 0x7643be8277017e)) (q (w 0x4c0148783062a 0xa411d80470006 0x12ec232817a8027 0x4c109826d0006) (w 0x59a001c0290476 0x3fc22a80710b42 0xc20c845f01b6 0x4c00080028027)))) (q (q (q (w 0x118430588388003 0x9ea019c76d0053 0x76422087750482 0xde44c340718006) (w 0x104c17285c1005a 0x2e945cb861b0d36 0xcc120828309b2 0xc5405f81d900e2)) (q (w 0x4051801304ee 0x8f2016c0030882 0x1d5c3a784611716 0xc0008047005a) (w 0xc344598282805b 0xdac26683f105ae 0x1184547849b171e 0x7bc0fa81fb04ee))) (q (q (w 0x11c021802d0eee 0x110400080a30026 0x22340f440138006 0x8841aa81a9042e) (w 0x314230826d0206 0xa016c0030026 0xb2019c013010a 0x314086803302ba)) (q (w 0xc000801301ca 0x1d2c3d786de8003 0x8c2ba874a8007 0xb82009c00103ee) (w 0xb60098001037e 0x106438d80d30201 0xb60168001037e 0xc0808ab91101)))))) (q (q (q (q (q (w 0x40df802d0046 0x77c20c8628805b 0xb60218441005a 0x10cc1bc8171133d) (w 0x1c3c20980a50d12 0x1a74663814700a2 0x28427486650eda 0xc540c981c105ee)) (q (w 0x37c4458c590aea 0x11043a781fb04ee 0xe0c5b540338002 0x18745f680ab000e) (w 0x2b240c581c11832 0x9dc4458c59062a 0x73c009874b0006 0xcc016845f0046))) (q (q (w 0x10c2208001037e 0x89a016c8e30027 0x1fc0fc403385f2 0x10e04783390dbe) (w 0x4c158802d0046 0x41c1e9801a805b 0x62c2a08228808f 0xdc01a81cd09f6)) (q (w 0x1b8c03c878504c2 0x5fc64585ad0b52 0x42dd878708aa 0x1e12028c0ff00c2) (w 0xc401a82230d0a 0x16a4210851b006e 0x1db46168051183e 0x4c15880ff11c6)))) (q (q (q (w 0x462018c02d0002 0x48a01ac00104b2 0x307c2d285ad025e 0x543c2878b0946) (w 0xd543b68b07139e 0x3042dd8b2301b6 0x4c01680310002 0x4c1588042805b)) (q (w 0x8e016845f0046 0x540868ae70249 0x401c85490a96 0x1044013403190e6) (w 0x10d421880150692 0x21cc018847b0946 0x273c3c282f50f16 0x1e2a013c0010eda))) (q (q (w 0xcf413086e300fe 0x77c52180270063 0x4627820b0882 0x10e05e8786806f) (w 0x1e14013878b0322 0x9e000876d139e 0xcd4179830d0081 0x9d4322814304c2)) (q (w 0xd414c875b0cc2 0x82c6278037004e 0x9e000844103be 0x113c01bc07f0dc5) (w 0x400982950f16 0xc400040418046 0x80402187848063 0x1940a1826118a6))))) (q (q (q (q (w 0x199433081470c8a 0xda021c76d0002 0x10c188833504c2 0xc400080350f16) (w 0x8a2018c44103be 0xa5c0e482750316 0xc4106815904ba 0x117c00980270082)) (q (w 0x9e01680230002 0x11ec251848f008d 0x6bc0914031808a 0xd616382c30b4e) (w 0xc8c09180bd00b9 0x1e143c58031006a 0x30407c8355139e 0x117c011876d004e))) (q (q (w 0x400985bb005a 0x40df81008027 0x113a011c01308c2 0x126c3758775028a) (w 0x417a8afd08f6 0x23a409384cc804f 0x2fa2016cb8f08c2 0x126441686eb061a)) (q (w 0x16ec5918001005a 0x9c0148b8f08c2 0x3084206800702d6 0x2e3c4928aaf00ae) (w 0x118401180ff0b76 0x126401640238026 0x1c0c480930036 0x118401180cb01ae)))) (q (q (q (w 0x90c00040138026 0x304c04388488037 0x1442011c0130f02 0x2425086e1119e) (w 0x18401180278026 0x36c17a82f701fa 0xc543d781930172 0x15d406f888b1642)) (q (w 0x9dc213800118b2 0x1b7450c8c408047 0x2e8c18789b5000a 0x4462e8a8f06e6) (w 0x1e044de801b03a6 0x1600082770026 0x210c0db83eb027d 0x4600980010d2e))) (q (q (w 0x37404c809b0279 0x5420180910ba2 0x113c17a86eb079e 0x443c9815f07ca) (w 0x157c2d880db03a2 0x4c2138213000a 0x6fc01187a10002 0x1600080130426)) (q (w 0x18142e48abd0291 0x1400487830023 0x4c10981bf0046 0xb8c11b40058002) (w 0x40df80050026 0x6e08b8000800b 0x15d4134804f0fb1 0x1dac00f80bb0002))))))) (q (q (q (q (q (q (w 0x8e00983d50026 0x8c0f1815f04d1 0x2ec24580010ed6 0x1400983d5003e) (w 0x21241ee886e8047 0xc5464685f50f52 0x8c25680df0aea 0x7c00080bb18b2)) (q (w 0x4c00282370916 0xb6009823a8047 0xf542ba87d905be 0x2ec25d848b0002) (w 0x4c002801f0046 0x1b8401380a6800b 0x250404a857d0afe 0xd1c1ad8b0905a6))) (q (q (w 0x4cc16285a30076 0x44bc89b315f6 0x1e0425080db0a7a 0x8e00288330026) (w 0x3dc0d984b70dc1 0x4c11b800105ea 0x2f5401d8224804f 0x9c4d981330046)) (q (w 0x400280db0942 0x8dc3b587810a7a 0x12dc06340238026 0x1e04002844f0dc2) (w 0x78c0af80130002 0x1dac3c080010046 0x12ec01640238026 0xca011c023005b)))) (q (q (q (w 0x268c52182f707f6 0x8dc00081410366 0x15f405940318026 0x168c2e680210132) (w 0xe440385e301ea 0x14f4213800115f6 0x43c09082528043 0x100c06e810d0276)) (q (w 0x8425183b50122 0x156402d802715f6 0x8b401881e508ca 0x8629e8013084e) (w 0x11ec06080810fb1 0x78c0d189cf1916 0x14018802103ca 0x8c2138001045a))) (q (q (w 0x8601680130f02 0x47c077835b01c5 0x3ca011cbdf03a2 0x100c06e810d1136) (w 0xf3c00a40278122 0xc94003402d813e 0x1a8c03e807b021a 0xec2018c8330226)) (q (w 0xc41ad813917f2 0x1bac25b802701de 0x143d084ad0112 0x24009823701b6) (w 0x3403540318042 0x8a019c0210002 0xac4018803303ce 0x8dc0108009000a))))) (q (q (q (q (w 0x57c22740238026 0x54c01640318002 0x1bac00d82f501b6 0x1401187930062) (w 0x8e0108009001a 0x1e4c1b98ac703a5 0x1a40ab815f0726 0x1bac2688c27089e)) (q (w 0x2406d80010026 0xfb41a384950042 0x8e0118495025a 0x256c186811d026d) (w 0x17cc04c8c7500b2 0x1734510888101ea 0x42f180390b7e 0x34011801f0eee))) (q (q (w 0xb629e80050042 0x1d8a018c1510009 0x6f43b880270ad2 0x794018802d04a2) (w 0x1425681970112 0x4c00f8777046e 0x8400680230eea 0x2adc38a8900804f)) (q (w 0x220403681b4805b 0x27fc01687d90102 0x7c3bb801308f6 0x14010800d0046) (w 0x9ba016c00102be 0x314c4428c1318fe 0xb42638333065e 0x6c0cb81e505f2)))) (q (q (q (w 0x282c013876f0112 0xac40098237095a 0x7c3bb8001000a 0x8400680230eea) (w 0x4c011802a8003 0x1dd43058021001a 0x4010800d0046 0x4587800e8003)) (q (w 0x9741318612800b 0x2d4078809d0c5e 0x216415f837704fa 0x15440ca8c710aa6) (w 0x592009c315040a 0x407380ff0942 0x3cc1248bde8037 0x172c2e687c9029e))) (q (q (w 0xa8c00d84370bc6 0x137400b856f094a 0x1b8400981d30a46 0x8ec10983150f5e) (w 0x35402982d10a7a 0x4002800f0012 0x6c0dc87828037 0x4002800f0012)) (q (w 0x418389b28037 0xdec2d682ac8043 0x8e00080e7060e 0x39c25087bf0041) (w 0xbfc53140218002 0x402a40278002 0xb600085d28057 0xc60008b4d007d)))))) (q (q (q (q (q (w 0x1dc2019c00104e1 0x3a01ac7770026 0x255428040378002 0x2c2b7854f0546) (w 0x1ddc01a803984a2 0xd6000801b0a7a 0x36418380c30559 0xf2a01dc00108f6)) (q (w 0x18d40bf857d01f6 0xfc15680990b42 0x14f406c830705fa 0xee29e803b0002) (w 0x52c53e804b11e5 0xfe000830701b2 0xfc25187071189 0x604003808d00da))) (q (q (w 0xc1c57d83870076 0x1ebc29e80130dce 0x6c29e80390002 0x28dc00a40398002) (w 0x30c27d84a3079a 0xbf415680990b56 0x6c06c830715f6 0xbbc37680010a7a)) (q (w 0x11ec57d803e8077 0x19c30d80af014a 0x1bc0e5802f00c2 0xec0ab82a314ee) (w 0x14f40ca82ef0dda 0x295c079402f8002 0x5c2b182a30077 0x6c128800b0ade)))) (q (q (q (w 0x76a020c0010a7a 0x10401a8039005e 0xce405986da805f 0x15fc23d857d01f6) (w 0x18d4061803108aa 0xab42d085a70b5a 0x14f406c830715f6 0xc6000801b0e96)) (q (w 0x1b42018707014d 0x1c36d8083011a 0xc40ab8181089e 0xdc000802f070e) (w 0xbe00d801f0056 0x1272018c0010891 0x6540e580610002 0xe1c06c80e0806b))) (q (q (w 0xd40ed87af0dce 0x42401d40358002 0xd4128800b0ac6 0x14f4018815702fa) (w 0xd6000801b006e 0x406c848301c1 0xc40ab844f0db6 0xac01780350eae)) (q (w 0x12941e68132805f 0xdc29e8251060e 0x1e0c009877d01b2 0x6c017874d003e) (w 0x1f5a017c0010056 0x148c18a81dd02c6 0x6c1ea88630fae 0x110400d848b0882))))) (q (q (q (q (w 0x6c00f802b003a 0xf9c007401d805e 0x743b6802f8002 0x3ac09540358036) (w 0x9c07985630016 0x5c00d800f0c16 0x4155400f8002 0x9e00080e6802f)) (q (w 0xc1a01cc001050d 0x4410403b8002 0x10e000881e8083 0xe1a022c0010699) (w 0x414840478002 0x13e00086728097 0x30e2028c00107ad 0x421140538002))) (q (q (w 0x15e000848280ab 0x11d202cc0010341 0x41b1405d8002 0x19e00082d080cb) (w 0x92034c00101b1 0x415440258002 0x1be000817480d7 0x106a038c0010635)) (q (w 0x400540758002 0x1e600082ae8017 0xb2a00cc0010031 0x3400940018002) (w 0x8f2015c02b006a 0x8ec00c878d08c2 0x7448d800d09fe 0x660158035006e)))) (q (q (q (w 0x1a407f805b0299 0x255202dc0470057 0x153c2b185f101ee 0x6c29e800b04a2) (w 0xa240fd8315006e 0x6400e8787046e 0x2e0c007818e8017 0x8e401b860b08c2)) (q (w 0xd40058037001a 0x170423485f28017 0x74017874e801f 0xe4003400b8016) (w 0x6e00f87828033 0x2a2a005c0710015 0x8c010843f007a 0x7600584a1004e))) (q (q (w 0x21cc0de8a7d16bd 0x28e402087750076 0x1d2c00987710006 0x860c180fc8007) (w 0xc4023806900de 0xc3ba80238066 0x3ec01f4003800a 0xec00e84a1013e)) (q (w 0x10c3d786e1006e 0x1743c04005804e 0xc3a6876b000a 0xdac63887868007) (w 0xb8422980330152 0x1d3c3b6877908be 0x81a001c0710006 0x76027800590c2)))))))) (q (q (q (q (q (w 0x11ec25f82450be5 0x26ec10a801c804f 0xcdc10887bd150a 0xd3c18a898b0676) (w 0x8e0118036803b 0x17c51c8a790029 0x1e3c034803b10e6 0xfa017c00b0dca)) (q (w 0x9200ac0150946 0x56c4ea84130a3e 0x55444b8ad30e26 0xd3c00e80270fca) (w 0xbc18a898b0076 0xc00987af006e 0x23cc43d401d8046 0xda012c4030122))) (q (q (w 0x38407d80250106 0x22844a086db0056 0x2c2f3804700d2 0x760018023003a) (w 0x55c23d880309dd 0xec018804b00d6 0x19fc34a402780d2 0x12d464886a10a3e)) (q (w 0x9143f9850107be 0xd3c18a847b001e 0xae40248052801f 0x1f942cb8161163e) (w 0xec007842f086a 0x1e1418a8037069e 0x1d3c01180130016 0x14c2007c003003a)))) (q (q (q (w 0x1c4007401d88fe 0x175c0ff8006801f 0x19c0348ac900b2 0x62dd80750002) (w 0xec02b80790041 0x109c1ea80690066 0x24540298272800f 0x1eec5b7858d009a)) (q (w 0x1dec18a85f30f52 0x2c0078003000e 0x13c00980048043 0xcdc5218211003a) (w 0x2c3bd83151316 0x3fc1a78920800b 0x12bc00284c108ca 0x109c003877b0042))) (q (q (w 0x3c03480030ef2 0x1c43a640038016 0x1dc001c00f0006 0x1dc418a80d0800b) (w 0xdc00280090006 0x84a003c003001a 0xdc220800f80aa 0xda003c0070006)) (q (w 0x23ea004c0030012 0xdb407f884900c2 0x1ea40c6844708ca 0x1418a8b6f1826) (w 0x1ee4505805506c2 0x24003844107aa 0x1040058003095a 0x61a002c003001a))))) (q (q (q (q (w 0x141444007808a 0xdc01480038006 0x1600184bb0476 0xc22080eb006d) (w 0x142208037001e 0x2c00380168007 0x1a4016819c800b 0x1e0c1708232800f)) (q (w 0x9a004c0030066 0xcc3ca800911da 0xc3d0800b0006 0xcc00382328013) (w 0x26004800d0006 0x2400f8033000d 0x260018232800f 0x11ec19c887f0dd9))) (q (q (w 0x106422f805114c2 0x1e3431e800b0006 0x3e001862b0006 0x12008c011006d) (w 0x3ec039806d0032 0x440074005800e 0x1132007c0030466 0x1ddc03281eb08c6)) (q (w 0x22008c003001e 0x2600780110baa 0x9400a400f884e 0x1a401b800510e6) (w 0xc47689410dda 0x16c00580070012 0xc47689410dda 0x400380090016)))) (q (q (w 0x7ec47689410dda 0x3c004800d0036 0x600580070006 0x1a45c7806301fd) (w 0xc004879508c2 0xc006801b0016 0x7c000800f0012 0x1e)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h33 h36 h44 h52 h53 h58 h59 h60 h62 h64 h75 h76 h78 h79 h96 h100 h111 h120 h122 h188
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
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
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
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1065 85),(R u120 Z2045 120),(R Z3262 u111 111)⟩,⟨Z289,Z1256,(R (R Z2353 u14 14) u62 62),Z3651⟩,⟨(R (R u76 (R Z614 u75 75) 76) u80 80),(R u78 Z1536 78),Z2607,Z3996⟩,⟨Z929,Z1810,(R u120 Z2906 120),(R Z4131 u62 62)⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1106 85),(R u121 Z2106 121),Z3328⟩,⟨(R Z400 u80 80),Z1322,(R u78 Z2374 78),Z3754⟩,⟨(R u78 Z704 78),(R u79 Z1595 79),Z2646,Z4018⟩,⟨Z962,(R u101 Z1889 101),(R u121 Z2938 121),(R Z4167 u62 62)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1154 u151 151),Z2170,Z3449⟩,⟨Z459,Z1372,Z2444,Z3823⟩,⟨(R u32 Z797 32),(R u101 (R u65 Z1698 65) 101),(R u120 Z2792 120),Z4043⟩,⟨Z990,(R u37 Z1914 37),(R u57 Z3117 57),Z990⟩⟩,⟨⟨Z141,(R u32 Z1199 32),(R u76 Z2256 76),Z3517⟩,⟨(R u76 Z501 76),(R u21 Z1462 21),Z2541,Z3908⟩,⟨Z899,Z1758,(R u120 Z2838 120),Z4088⟩,⟨Z1028,(R Z1983 u167 167),(R Z3207 u122 122),Z1028⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u85 Z1073 85),(R u120 Z2057 120),(R u120 Z3298 120)⟩,⟨(R Z296 u69 69),(R u121 Z1274 121),(R u78 Z2359 78),Z3666⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u78 Z1546 78),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4000⟩,⟨Z934,(R u36 Z1819 36),(R u120 Z2910 120),Z4136⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1110 85),Z2122,Z3415⟩,⟨(R Z405 u80 80),(R Z1337 u122 122),Z2385,Z3765⟩,⟨(R u78 Z715 78),(R u79 Z1599 79),(R u120 Z2686 120),Z4025⟩,⟨Z970,(R u101 Z1894 101),(R u121 Z2942 121),Z970⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1166 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3472⟩,⟨(R (R Z481 u12 12) u14 14),(R Z1391 u75 75),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3866⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1723 36),Z2796,Z4052⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1936 101),(R u121 Z3132 121),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z160 36),(R u120 Z1218 120),(R u37 Z2278 37),Z3524⟩,⟨Z505,(R u85 Z1484 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3913⟩,⟨Z904,(R Z1762 u100 100),(R u120 Z2842 120),Z4102⟩,⟨Z1036,(R u101 Z1996 101),Z3225,Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1078 21),(R u57 Z2070 57),Z3318⟩,⟨(R u79 Z335 79),Z1293,Z2366,Z3694⟩,⟨(R u79 (R u78 Z647 78) 79),(R u32 Z1557 32),Z2626,Z4004⟩,⟨Z943,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u57 Z2925 57),Z4143⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1130 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3425⟩,⟨(R u1 Z415 1),Z1341,Z2394,Z3810⟩,⟨(R (R u78 Z720 78) u80 80),(R u32 Z1614 32),(R u101 (R u85 Z2745 85) 101),(R Z4032 u62 62)⟩,⟨Z980,(R u101 (R Z1904 u69 69) 101),(R u121 Z3036 121),Z980⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1170 85),(R Z2217 u111 111),Z3495⟩,⟨(R u78 Z491 78),(R u76 Z1423 76),(R (R Z2485 u80 80) u111 111),Z3872⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1727 36),Z2823,Z4057⟩,⟨Z1016,Z1957,(R u121 Z3144 121),Z1016⟩⟩,⟨⟨(R u76 Z175 76),(R u120 Z1227 120),(R u37 Z2290 37),Z3560⟩,⟨(R (R Z534 u12 12) u15 15),(R u85 Z1493 85),Z2583,Z3982⟩,⟨Z921,(R u36 Z1772 36),(R u120 Z2888 120),Z4117⟩,⟨Z1040,Z2011,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1085 21),(R u121 Z2093 121),Z3323⟩,⟨(R Z349 u69 69),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u78 Z2370 78),Z3746⟩,⟨(R u79 Z656 79),Z1566,Z2642,(R Z4014 u62 62)⟩,⟨Z954,(R u37 Z1873 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4152 u62 62)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1141 21),(R Z2166 u122 122),Z3441⟩,⟨(R Z429 u137 137),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2408 u15 15),Z3817⟩,⟨(R (R (R u79 (R Z772 u75 75) 79) u80 80) u111 111),(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R (R Z2775 u53 53) u56 56) u62 62),Z4039⟩,⟨Z984,(R u37 Z1908 37),(R u121 Z3040 121),Z984⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1187 32),(R (R Z2221 u75 75) u111 111),Z3501⟩,⟨(R u78 (R u76 Z497 76) 78),(R u21 Z1449 21),(R u57 Z2490 57),Z3901⟩,⟨Z894,(R Z1737 u33 33),(R (R Z2828 u53 53) u56 56),Z4064⟩,⟨Z1022,(R u37 Z1961 37),Z3200,Z1022⟩⟩,⟨⟨(R Z190 u100 100),(R u57 Z1242 57),(R Z2325 u111 111),Z3635⟩,⟨(R u76 Z607 76),(R u32 Z1511 32),(R Z2591 u122 122),Z3986⟩,⟨Z925,Z1785,(R u120 Z2899 120),Z4124⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u36 Z2022 36),(R Z3258 u111 111),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1066 85),(R u120 Z2047 120),(R Z3263 u111 111)⟩,⟨(R u78 Z290 78),(R u121 Z1265 121),(R (R Z2354 u14 14) u62 62),Z3661⟩,⟨(R u76 (R Z615 u75 75) 76),(R u78 Z1543 78),Z2610,Z3997⟩,⟨Z930,Z1811,(R u120 Z2907 120),Z4132⟩⟩,⟨⟨Z35,(R u85 Z1107 85),(R u121 Z2109 121),Z3352⟩,⟨(R Z401 u80 80),Z1325,(R u78 Z2375 78),Z3755⟩,⟨(R u78 Z705 78),(R u79 Z1596 79),(R u120 Z2674 120),Z4021⟩,⟨Z967,(R u101 Z1890 101),(R u121 Z2939 121),Z967⟩⟩,⟨⟨Z87,(R u85 Z1156 85),Z2183,Z3469⟩,⟨Z469,(R Z1388 u75 75),Z2450,Z3824⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u101 (R u65 Z1703 65) 101),(R u120 Z2793 120),Z4045⟩,⟨Z992,(R u101 Z1932 101),(R u57 Z3118 57),Z992⟩⟩,⟨⟨(R u36 Z148 36),(R Z1205 u56 56),(R u76 Z2262 76),Z3519⟩,⟨(R u78 Z502 78),(R Z1470 u157 157),Z2548,Z3909⟩,⟨Z900,(R Z1759 u100 100),(R u120 Z2839 120),Z4090⟩,⟨Z1032,(R u101 Z1985 101),(R Z3209 u122 122),Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u85 (R Z1075 u69 69) 85),(R Z2059 u100 100),(R u120 Z3304 120)⟩,⟨Z300,(R u121 Z1277 121),Z2361,Z3668⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1548 u96 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4001⟩,⟨Z936,(R u36 Z1822 36),(R u120 Z2911 120),(R Z4139 u62 62)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1111 85),Z2124,Z3420⟩,⟨Z406,(R Z1338 u122 122),Z2387,Z3769⟩,⟨(R u78 Z717 78),(R Z1601 u96 96),(R (R Z2697 u100 100) u124 124),Z4026⟩,⟨Z971,(R u101 Z1896 101),(R u121 Z2943 121),Z971⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1167 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3488⟩,⟨(R u78 (R u76 Z486 76) 78),(R Z1392 u75 75),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3868⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1724 36),Z2797,Z4054⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1937 101),(R u121 Z3137 121),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R Z162 u12 12),Z1220,(R u37 Z2281 37),Z3525⟩,⟨Z528,(R u85 Z1487 85),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3916 u62 62)⟩,⟨Z906,Z1765,Z2849,Z4114⟩,⟨Z1037,(R u101 Z1997 101),Z3227,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1080 21),(R u57 Z2074 57),Z3319⟩,⟨(R u79 Z343 79),Z1296,Z2367,Z3742⟩,⟨(R u79 (R u78 Z648 78) 79),(R u32 Z1558 32),Z2630,Z4006⟩,⟨Z944,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u57 Z2926 57),(R Z4146 u62 62)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1131 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3427⟩,⟨(R u1 Z417 1),Z1352,Z2399,Z3813⟩,⟨(R (R u78 Z723 78) u80 80),(R u32 Z1620 32),(R u101 (R u85 Z2746 85) 101),Z4033⟩,⟨Z981,Z1905,(R u121 Z3037 121),Z981⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1171 85),(R (R Z2218 u75 75) u111 111),Z3496⟩,⟨(R u78 Z492 78),(R u76 Z1428 76),(R (R Z2486 u80 80) u111 111),Z3898⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1728 36),Z2824,Z4058⟩,⟨Z1019,Z1958,(R u121 Z3150 121),Z1019⟩⟩,⟨⟨(R u76 Z178 76),(R Z1229 u96 96),(R Z2299 u173 173),Z3598⟩,⟨(R (R Z537 u12 12) u15 15),Z1496,Z2586,Z3983⟩,⟨Z922,(R u36 Z1773 36),(R u120 Z2890 120),Z4119⟩,⟨Z1041,(R u36 Z2016 36),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1102 u150 150),(R u121 Z2096 121),Z3325⟩,⟨(R Z378 u136 136),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u78 Z2371 78),Z3747⟩,⟨(R u79 Z660 79),Z1571,Z2643,Z4015⟩,⟨Z956,(R u37 Z1875 37),(R u121 Z2935 121),Z4153⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1142 21),(R Z2167 u122 122),Z3445⟩,⟨(R u65 Z441 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2435,Z3820⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u80 80) u111 111),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R Z2777 u53 53) u56 56) u62 62),Z4040⟩,⟨Z985,(R u37 Z1910 37),(R u121 Z3041 121),Z985⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1190 32),(R (R Z2222 u75 75) u111 111),Z3503⟩,⟨(R u78 (R u76 Z498 76) 78),(R u21 Z1452 21),(R (R Z2511 u33 33) u53 53),Z3902⟩,⟨Z896,Z1755,(R (R Z2829 u53 53) u56 56),Z4082⟩,⟨Z1023,(R u37 Z1969 37),Z3204,Z1023⟩⟩,⟨⟨(R u78 Z284 78),(R u57 Z1245 57),Z2329,Z3644⟩,⟨(R u76 Z611 76),(R (R Z1525 u14 14) u62 62),(R Z2592 u122 122),Z3990⟩,⟨Z926,(R Z1791 u33 33),(R u120 Z2901 120),Z4125⟩,⟨(R u85 Z1060 85),Z2026,Z3259,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1068 85),(R u120 Z2051 120),(R u120 Z3292 120)⟩,⟨(R u78 Z291 78),(R u121 Z1268 121),Z2356,Z3663⟩,⟨(R (R u76 (R Z616 u75 75) 76) u80 80),Z1544,Z2613,Z3998⟩,⟨Z931,(R Z1813 u100 100),(R u120 Z2908 120),Z4133⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1108 85),Z2112,Z3412⟩,⟨(R Z403 u80 80),Z1328,Z2376,Z3756⟩,⟨(R u78 Z706 78),Z1597,Z2677,Z4023⟩,⟨Z968,(R u101 Z1891 101),(R u121 Z2940 121),Z968⟩⟩,⟨⟨Z88,(R u85 Z1157 85),Z2188,Z3470⟩,⟨Z479,Z1389,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3825⟩,⟨Z830,(R u101 (R u65 Z1704 65) 101),(R u120 Z2794 120),(R Z4048 u62 62)⟩,⟨Z995,(R u101 Z1933 101),(R u57 Z3124 57),Z995⟩⟩,⟨⟨(R u36 Z151 36),Z1214,(R (R Z2270 u100 100) u124 124),Z3521⟩,⟨(R u78 Z503 78),(R u85 Z1475 85),Z2551,Z3910⟩,⟨Z901,(R Z1760 u100 100),(R u120 Z2840 120),Z4094⟩,⟨Z1033,(R u101 Z1987 101),(R Z3210 u122 122),Z1033⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1076,Z2064,(R (R Z3313 u96 96) u124 124)⟩,⟨(R u79 Z331 79),(R u121 Z1280 121),(R u78 Z2362 78),Z3670⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1553,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4002⟩,⟨Z941,(R u36 Z1825 36),(R u57 Z2923 57),Z4140⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1112 85),Z2135,Z3422⟩,⟨(R u1 Z408 1),(R Z1339 u122 122),Z2388,Z3773⟩,⟨(R (R u78 Z718 78) u80 80),(R u32 Z1608 32),(R u101 (R u85 Z2736 85) 101),Z4027⟩,⟨Z972,(R u101 Z1898 101),(R u121 Z2944 121),Z972⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1168 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3489⟩,⟨(R u76 Z488 76),(R Z1393 u75 75),(R (R Z2483 u80 80) u111 111),Z3870⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1725 36),Z2798,Z4055⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R u121 Z3138 121),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u76 Z172 76),(R u120 Z1221 120),(R u37 Z2284 37),Z3545⟩,⟨Z532,(R u85 Z1488 85),(R (R Z2566 u58 58) u178 178),Z3917⟩,⟨Z908,(R u36 Z1770 36),Z2850,Z4115⟩,⟨Z1038,(R u101 Z2000 101),Z3231,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1081 21),(R u57 Z2076 57),Z3321⟩,⟨(R u79 Z344 79),Z1305,(R u78 Z2368 78),Z3743⟩,⟨(R u78 Z650 78),(R u32 Z1560 32),Z2639,Z4008⟩,⟨Z945,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u57 Z2927 57),Z4147⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1133 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3428⟩,⟨(R u1 Z420 1),Z1355,(R Z2404 u15 15),Z3814⟩,⟨(R u79 Z764 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2753,Z4034⟩,⟨Z982,(R u37 Z1906 37),(R u121 Z3038 121),Z982⟩⟩,⟨⟨(R u65 Z117 65),Z1180,(R (R Z2219 u75 75) u111 111),Z3498⟩,⟨Z495,(R u76 Z1434 76),(R Z2487 u80 80),Z3899⟩,⟨(R u85 (R u65 Z875 65) 85),Z1729,Z2826,Z4060⟩,⟨Z1020,(R u37 Z1959 37),Z3188,Z1020⟩⟩,⟨⟨(R u76 Z181 76),Z1235,(R u101 Z2311 101),Z3604⟩,⟨(R u76 Z605 76),Z1500,(R Z2588 u122 122),Z3984⟩,⟨Z923,(R u36 Z1774 36),(R u120 Z2893 120),(R Z4122 u62 62)⟩,⟨(R u21 Z1044 21),(R u36 Z2018 36),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1103 85),(R u121 Z2100 121),Z3326⟩,⟨Z389,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2372,Z3749⟩,⟨(R u78 Z702 78),(R u79 Z1591 79),Z2644,Z4016⟩,⟨Z957,(R u37 Z1879 37),(R u121 Z2936 121),(R Z4159 u62 62)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1143 21),(R Z2168 u122 122),Z3446⟩,⟨(R u65 Z450 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2437,Z3821⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u120 Z2790 120),Z4041⟩,⟨Z988,(R u37 Z1911 37),(R Z3050 u124 124),Z988⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1193 32),Z2250,Z3505⟩,⟨(R u76 Z499 76),(R u21 Z1456 21),(R u121 Z2516 121),Z3905⟩,⟨Z897,Z1756,(R (R Z2830 u53 53) u56 56),Z4084⟩,⟨Z1026,(R u37 Z1970 37),(R Z3205 u122 122),Z1026⟩⟩,⟨⟨(R u78 Z287 78),(R u57 Z1248 57),Z2330,Z3645⟩,⟨(R (R u76 (R Z612 u75 75) 76) u80 80),(R u78 Z1532 78),(R Z2593 u122 122),Z3992⟩,⟨Z927,Z1808,(R u120 Z2902 120),Z4126⟩,⟨(R u85 Z1062 85),(R u36 Z2029 36),(R Z3260 u111 111),(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1069 85),(R u120 Z2053 120),Z3293⟩,⟨(R u78 Z293 78),(R u121 Z1271 121),Z2358,Z3665⟩,⟨(R (R u76 Z617 76) u80 80),(R u78 Z1545 78),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3999⟩,⟨Z932,(R Z1814 u100 100),(R u120 Z2909 120),Z4134⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1109 85),Z2117,Z3413⟩,⟨(R Z404 u80 80),(R Z1336 u122 122),Z2383,Z3757⟩,⟨(R u78 Z707 78),(R u79 Z1598 79),(R u120 Z2680 120),Z4024⟩,⟨Z969,(R u101 Z1892 101),(R u121 Z2941 121),Z969⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1159 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3471⟩,⟨(R (R Z480 u12 12) u14 14),(R Z1390 u75 75),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u21 (R u1 Z836 1) 21),Z1712,(R u120 Z2795 120),Z4049⟩,⟨Z1001,(R u101 Z1934 101),(R (R Z3129 u53 53) u62 62),Z1001⟩⟩,⟨⟨(R u36 Z157 36),(R u120 Z1215 120),Z2276,Z3522⟩,⟨(R u78 Z504 78),(R u85 Z1481 85),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3911⟩,⟨Z903,(R Z1761 u100 100),(R u120 Z2841 120),(R Z4100 u62 62)⟩,⟨Z1035,(R u101 Z1988 101),Z3211,Z1035⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1077 21),(R u57 Z2067 57),Z3317⟩,⟨(R u79 Z334 79),Z1288,(R u78 Z2365 78),Z3690⟩,⟨(R u79 (R u78 Z645 78) 79),(R u32 Z1554 32),Z2625,Z4003⟩,⟨Z942,(R u36 Z1831 36),(R u57 Z2924 57),Z4141⟩⟩,⟨⟨(R u1 Z45 1),Z1129,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3424⟩,⟨(R u1 Z414 1),(R Z1340 u122 122),Z2390,Z3774⟩,⟨(R (R u78 Z719 78) u80 80),(R u32 Z1609 32),(R u101 (R u85 Z2742 85) 101),Z4029⟩,⟨Z979,(R u101 Z1901 101),(R (R u121 Z2945 121) u122 122),Z979⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1169 85),Z2204,Z3491⟩,⟨(R u76 Z489 76),Z1422,(R (R Z2484 u80 80) u111 111),Z3871⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1726 36),Z2806,Z4056⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1939 101),(R u121 Z3143 121),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z173,(R u120 Z1224 120),(R u37 Z2287 37),Z3546⟩,⟨(R (R Z533 u12 12) u15 15),(R u85 Z1490 85),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3981⟩,⟨Z920,(R u36 Z1771 36),Z2858,Z4116⟩,⟨Z1039,(R Z2009 u111 111),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1083 21),(R u57 Z2080 57),Z3322⟩,⟨(R u79 Z346 79),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2369,Z3745⟩,⟨(R u78 Z651 78),(R u32 Z1562 32),Z2641,(R Z4013 u62 62)⟩,⟨Z946,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u57 Z2928 57),Z4149⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1140 21),Z2154,Z3430⟩,⟨(R u1 Z421 1),Z1358,(R Z2406 u15 15),Z3816⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R Z2774 u53 53) u56 56) u62 62),Z4037⟩,⟨Z983,(R u37 Z1907 37),(R u121 Z3039 121),Z983⟩⟩,⟨⟨(R u65 Z118 65),Z1182,(R Z2220 u75 75),Z3500⟩,⟨(R u78 (R u76 Z496 76) 78),(R (R Z1442 u96 96) u124 124),Z2488,Z3900⟩,⟨Z883,Z1732,(R (R Z2827 u53 53) u56 56),(R Z4063 u62 62)⟩,⟨Z1021,(R u37 Z1960 37),Z3199,Z1021⟩⟩,⟨⟨(R u76 Z184 76),(R u57 Z1239 57),(R u101 Z2320 101),Z3613⟩,⟨(R u76 Z606 76),(R u32 Z1501 32),(R Z2589 u122 122),Z3985⟩,⟨Z924,(R u36 Z1775 36),(R u120 Z2896 120),Z4123⟩,⟨(R u21 Z1046 21),Z2020,(R (R Z3237 u59 59) u191 191),(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1104 85),(R u121 Z2102 121),Z3327⟩,⟨Z392,Z1316,(R u78 Z2373 78),Z3752⟩,⟨(R u78 Z703 78),Z1592,Z2645,Z4017⟩,⟨Z959,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2937 121),Z4161⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1144 21),(R Z2169 u122 122),Z3447⟩,⟨(R Z455 u75 75),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2439,Z3822⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u80 80) u111 111),(R u101 (R u65 Z1692 65) 101),(R u120 Z2791 120),Z4042⟩,⟨Z989,(R u37 Z1913 37),Z3105,Z989⟩⟩,⟨⟨(R Z139 u75 75),(R u32 Z1196 32),(R u76 Z2253 76),Z3506⟩,⟨(R u76 Z500 76),(R u21 Z1461 21),Z2537,Z3907⟩,⟨Z898,Z1757,(R u120 Z2837 120),Z4086⟩,⟨Z1027,(R u37 Z1972 37),(R Z3206 u122 122),Z1027⟩⟩,⟨⟨(R u78 Z288 78),(R u57 Z1251 57),Z2340,Z3647⟩,⟨(R (R u76 (R Z613 u75 75) 76) u80 80),Z1533,Z2594,Z3995⟩,⟨Z928,Z1809,(R u120 Z2903 120),Z4128⟩,⟨(R u85 Z1064 85),(R Z2035 u56 56),(R Z3261 u111 111),(R u85 Z1064 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
