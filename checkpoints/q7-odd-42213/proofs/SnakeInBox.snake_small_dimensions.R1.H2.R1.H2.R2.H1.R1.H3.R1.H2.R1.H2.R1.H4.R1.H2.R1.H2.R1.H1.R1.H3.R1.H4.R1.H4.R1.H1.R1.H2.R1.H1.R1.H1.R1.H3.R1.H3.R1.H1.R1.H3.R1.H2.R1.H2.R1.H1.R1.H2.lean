import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2570439 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040452239) (lf 6376087635) (lf 3178813)) (node (lf 927837190414786694) (lf 12685107355) (lf 9445746397716005191888) (lf 12215148598)) (node (lf 103364428988556) (lf 56630687948871) (lf 69826438291535) (lf 123159664394326)) (node (lf 26940786663461) (lf 14966972559) (lf 141304358756543) (lf 26940786663461))) (node (node (lf 2483200005) (lf 132503030849681) (lf 15101305045) (lf 3211601)) (node (lf 3025491222364862709779) (lf 4228309039) (lf 1062977070777794724) (lf 13087604776)) (node (lf 303139) (lf 745549) (lf 9372026984762365821102) (lf 16913301604)) (node (lf 128105521160357) (lf 7583965201) (lf 3195139) (lf 128105521160357))) (node (node (lf 4765048839) (lf 29140480991253) (lf 12913153249393756520526) (lf 3178861)) (node (lf 12147925125) (lf 4228259873) (lf 130857387475110) (lf 126455917625396)) (node (lf 88255274378863047984037892) (lf 7315529805) (lf 9445818464107209818288) (lf 88255274378863047984037892)) (node (lf 1053944579064430754) (lf 5839151123) (lf 3211543) (lf 1053944579064430754))) (node (node (lf 9731907717) (lf 105015777091751) (lf 14967038159) (lf 10939924496)) (node (lf 155035032051730) (lf 55531042021381) (lf 1639371844329504812) (lf 14362894422)) (node (lf 56628540203047) (lf 6376005711) (lf 8523833435) (lf 56628540203047)) (node (lf 3288719399) (lf 47834259308566) (lf 3326245) (lf 3288719399)))) (node (node (node (lf 1106053) (lf 62125695688745) (lf 14967087323) (lf 3350935)) (node (lf 792713258540826760) (lf 4094124085) (lf 1153045214564909264) (lf 14362632278)) (node (lf 120958896734348) (lf 118211393151111) (lf 13503521126143398363182) (lf 131955757547606)) (node (lf 22542538801160) (lf 6510223439) (lf 1153061708313116862) (lf 22542538801160))) (node (node (lf 10000343173) (lf 132503030800529) (lf 14832804045) (lf 3277149)) (node (lf 46732801122323) (lf 69823216672815) (lf 60480052543558) (lf 125355600674856)) (node (lf 1351843) (lf 1679555) (lf 62129722499121) (lf 16913317990)) (node (lf 6789194545579406164104) (lf 123709085573265) (lf 3293443) (lf 6789194545579406164104))) (node (node (lf 11208351879) (lf 29140413874196) (lf 140202833862875) (lf 3211631)) (node (lf 47832446984199) (lf 4161142816) (lf 132506789388457) (lf 139650057355316)) (node (lf 125905692598437) (lf 3984911095072614285324) (lf 1007699) (lf 125905692598437)) (node (lf 7315267629) (lf 51132995510293) (lf 3162395) (lf 7315267629))) (node (node (lf 9731940485) (lf 12752183462) (lf 1843297) (lf 13087408144)) (node (lf 1532059) (lf 125908377182341) (lf 132507057823917) (lf 1925315)) (node (lf 88859811120685952352403462) (lf 5302181903) (lf 17249050845) (lf 88859811120685952352403462)) (node (lf 3154436111) (lf 122060287959238) (lf 3260711) (lf 3154436111)))) (node (node (node (lf 1335431) (lf 7583703085) (lf 53332555817045) (lf 3293511)) (node (lf 936845489248239752) (lf 16980091067) (lf 1876069) (lf 15436374118)) (node (lf 14966841487) (lf 5436399685) (lf 132507192058031) (lf 126458870415456)) (node (lf 101716168335525) (lf 53331750412305) (lf 141304358904033) (lf 101716168335525))) (node (node (lf 13221666949) (lf 3691421747) (lf 1826911) (lf 3277151)) (node (lf 1220755) (lf 17114325179) (lf 131407277777095) (lf 16912810024)) (node (lf 55528357437477) (lf 1794255) (lf 62129655382064) (lf 17047576702)) (node (lf 1342104577880981538) (lf 132505178579089) (lf 3211529) (lf 1342104577880981538))) (node (node (lf 1122313) (lf 1499191) (lf 15101321431) (lf 3309935)) (node (lf 14563844233) (lf 1613893) (lf 131957033566376) (lf 123157516910646)) (node (lf 8412526040113556504708) (lf 14027432077) (lf 679987) (lf 8412526040113556504708)) (node (lf 12685025453) (lf 50583239688212) (lf 3326235) (lf 12685025453))) (node (node (lf 13758472325) (lf 12416622761) (lf 53332555735073) (lf 125353990062096)) (node (lf 14698373275) (lf 1026937276495052932) (lf 139104127393965) (lf 117661971955796)) (node (lf 100616656707719) (lf 14027448519) (lf 69827243663423) (lf 100616656707719)) (node (lf 4058562945784431820814) (lf 14564384981) (lf 3195179) (lf 4058562945784431820814)))) (node (node (node (lf 873787397950718084) (lf 7583703057) (lf 139103322218715) (lf 3244363)) (node (lf 3422724115) (lf 1135011022429913260) (lf 59380406698052) (lf 2064547)) (node (lf 122058542629006) (lf 4698177544) (lf 140203773452463) (lf 139653010145376)) (node (lf 101716168335497) (lf 62128917192781) (lf 141304291786976) (lf 101716168335497))) (node (node (lf 2617319431) (lf 3691405331) (lf 69825498701911) (lf 3162467)) (node (lf 14295408787) (lf 17114325167) (lf 130857454854310) (lf 116560312827956)) (node (lf 29140078338053) (lf 1053962173398220994) (lf 141303419314353) (lf 29140078338053)) (node (lf 1532079) (lf 5839167571) (lf 3195157) (lf 1532079))) (node (node (lf 9740061023700435124228) (lf 34088551858214) (lf 140202699612375) (lf 3219847)) (node (lf 14496727176) (lf 5704818693) (lf 62129722662989) (lf 131953610063926)) (node (lf 56628003282983) (lf 15906480269) (lf 2072757) (lf 56628003282983)) (node (lf 15906349229) (lf 52232641470487) (lf 3326241) (lf 15906349229))) (node (node (lf 13892722831) (lf 4228341787) (lf 53332488618016) (lf 16912613392)) (node (lf 14832328845) (lf 5302181895) (lf 62129856897103) (lf 15772319828)) (node (lf 127005875298439) (lf 14966972615) (lf 69827176546366) (lf 127005875298439)) (node (lf 12819226791) (lf 1794139) (lf 3326251) (lf 12819226791))))) (node (node (node (node (lf 155653) (lf 8781505959783715618958) (lf 8255168603) (lf 3326269)) (node (lf 1187857) (lf 12819325083) (lf 1013431976714764496) (lf 1597603)) (node (lf 120956615032972) (lf 56630687883271) (lf 69826438291503) (lf 125358687682646)) (node (lf 22542605918217) (lf 16040714383) (lf 140754603065566) (lf 22542605918217))) (node (node (lf 4630683653) (lf 97318390276241) (lf 139103322218701) (lf 3293521)) (node (lf 10403094675) (lf 8523341879) (lf 1892455) (lf 116559507521576)) (node (lf 319523) (lf 745551) (lf 9372022478413690945710) (lf 139653278580836)) (node (lf 128105521225897) (lf 62128917192721) (lf 3227907) (lf 128105521225897))) (node (node (lf 9597689991) (lf 33538661720085) (lf 12913288357932669026382) (lf 3244397)) (node (lf 12147925125) (lf 4094042145) (lf 132506789404901) (lf 15772057652)) (node (lf 88255274414894044026257412) (lf 6241755205) (lf 9445818464106941382832) (lf 88255274414894044026257412)) (node (lf 1417261) (lf 1744981) (lf 3277079) (lf 1417261))) (node (node (lf 11342520453) (lf 104465954168998) (lf 17114587351) (lf 92368640737296)) (node (lf 155037179535378) (lf 11953940565911115702276) (lf 1639370194458083372) (lf 15033983072)) (node (lf 56628540137479) (lf 7449747535) (lf 8523833403) (lf 56628540137479)) (node (lf 4228259887) (lf 51682885550102) (lf 3162407) (lf 4228259887)))) (node (node (node (lf 1335429) (lf 3288719377) (lf 14967070875) (lf 3227973)) (node (lf 936828446616682632) (lf 4094074925) (lf 1153045214430691536) (lf 15033720928)) (node (lf 12819062927) (lf 127008023044231) (lf 13503584177088541343790) (lf 16913186902)) (node (lf 26391030841352) (lf 7583965263) (lf 140203706269886) (lf 26391030841352))) (node (node (lf 11074084997) (lf 797232803100295312) (lf 16980353237) (lf 3293533)) (node (lf 46732801122309) (lf 11732696719070832541742) (lf 60480052543526) (lf 126455112319016)) (node (lf 1368227) (lf 1794253) (lf 62129789829200) (lf 139653412798566)) (node (lf 8560081976655523119240) (lf 132505178595473) (lf 3318163) (lf 8560081976655523119240))) (node (node (lf 13355835527) (lf 32988905898004) (lf 15101321435) (lf 3244399)) (node (lf 1252030384766599174) (lf 4026925088) (lf 131957033582820) (lf 13087719478)) (node (lf 125905424130181) (lf 14027432133) (lf 1007667) (lf 125905424130181)) (node (lf 4094009381) (lf 50583239802948) (lf 3195163) (lf 4094009381))) (node (node (lf 11611021453) (lf 101717107974313) (lf 53332690051153) (lf 116557896908816)) (node (lf 1794203) (lf 1026937276964839618) (lf 139104396091597) (lf 16107724912)) (node (lf 100617059377319) (lf 7449862223) (lf 1153060608667254972) (lf 100617059377319)) (node (lf 7449468967) (lf 14899937495) (lf 3309863) (lf 7449468967)))) (node (node (node (lf 1597575) (lf 3288670225) (lf 53332555767885) (lf 3342663)) (node (lf 1204243) (lf 12685058221) (lf 59930162520101) (lf 1925283)) (node (lf 12751945870) (lf 4765294601) (lf 140203907735759) (lf 15772418144)) (node (lf 101716705222823) (lf 6510223437) (lf 141304224686305) (lf 101716705222823))) (node (node (lf 7231862348606289805445) (lf 3959857203) (lf 53332690034775) (lf 3293535)) (node (lf 12147925139) (lf 12819292335) (lf 128108608413863) (lf 139649252048936)) (node (lf 29139809902597) (lf 1925327) (lf 132507192107217) (lf 16913399920)) (node (lf 1433773) (lf 132506252353681) (lf 3326217) (lf 1433773))) (node (node (lf 2751537159) (lf 34638307680295) (lf 140202833862863) (lf 3342703)) (node (lf 14564139157) (lf 5704884293) (lf 1941739) (lf 125356540198966)) (node (lf 1368103) (lf 14832738501) (lf 67076786634802) (lf 1368103)) (node (lf 11879686285) (lf 121510599237829) (lf 3178785) (lf 11879686285))) (node (node (lf 13758734477) (lf 101717040857256) (lf 53332622934096) (lf 126453501706256)) (node (lf 10403094669) (lf 1630279) (lf 8855504637150434525356) (lf 123159530176596)) (node (lf 127005875314855) (lf 14966989007) (lf 69827243532351) (lf 127005875314855)) (node (lf 11879702695) (lf 15101272279) (lf 3244331) (lf 11879702695)))) (node (node (node (lf 1409359877) (lf 91882494582086001678942224) (lf 15101305051) (lf 3260747)) (node (lf 1812127763) (lf 1564735) (lf 59380406698020) (lf 17046986878)) (node (lf 14899724430) (lf 5369282568) (lf 140203773255855) (lf 126459138850916)) (node (lf 128105521160359) (lf 53331750395921) (lf 141304157569248) (lf 128105521160359))) (node (node (lf 4764803079) (lf 92484965266054652776169490) (lf 69825498701903) (lf 3228003)) (node (lf 1220741) (lf 1144019321196298414) (lf 1071984270166769830) (lf 117659824472116)) (node (lf 55528894341157) (lf 1679437) (lf 9445818464107210014928) (lf 55528894341157)) (node (lf 1925295) (lf 6107603027) (lf 3227925) (lf 1925295))) (node (node (lf 9731907719) (lf 34088551858198) (lf 14967070935) (lf 3277179)) (node (lf 14497022100) (lf 6778560517) (lf 62129722662957) (lf 16912924726)) (node (lf 30239321546759) (lf 8707854109071898083468) (lf 1876181) (lf 30239321546759)) (node (lf 15906218125) (lf 52232641372183) (lf 3178789) (lf 15906218125))) (node (node (lf 11745222791) (lf 8254906427) (lf 141302345490649) (lf 139647641436176)) (node (lf 12684796045) (lf 6912925767) (lf 62129856897071) (lf 131955623329876)) (node (lf 6715398561535624495238) (lf 16040714439) (lf 69827176415294) (lf 6715398561535624495238)) (node (lf 11745419407) (lf 6376104027) (lf 3178801) (lf 11745419407))))) (node (node (node (node (lf 155655) (lf 1450033) (lf 6376087579) (lf 3277119)) (node (lf 2951695242168969052168) (lf 104466222637210) (lf 1153045214564942040) (lf 14227767331)) (node (lf 120958896783508) (lf 12027736550504854511622) (lf 69826438094895) (lf 126458199326806)) (node (lf 26940786663433) (lf 8781650092566125265038) (lf 140754603065534) (lf 26940786663433))) (node (node (lf 4630814725) (lf 132503030833321) (lf 15101305037) (lf 3178845)) (node (lf 10335977619) (lf 8523341871) (lf 56631493189671) (lf 117659019165736)) (node (lf 417827) (lf 181425459019852) (lf 1974385) (lf 15772467302)) (node (lf 128104984289417) (lf 101553901350691461298487312) (lf 3252619) (lf 128104984289417))) (node (node (lf 11208302727) (lf 32988906012708) (lf 12913288357382577635406) (lf 3309933)) (node (lf 14295408773) (lf 4161241136) (lf 128108608659625) (lf 131953475846196)) (node (lf 99517413531813) (lf 7315497029) (lf 9445818463007429755056) (lf 99517413531813)) (node (lf 3288703013) (lf 51132995625029) (lf 3293463) (lf 3288703013))) (node (node (lf 11342585993) (lf 12752191671) (lf 17114587343) (lf 98965710602256)) (node (lf 155037179789339) (lf 117111747289221) (lf 139104396091621) (lf 15302418532)) (node (lf 88858040197222780681601030) (lf 6375989319) (lf 8255135803) (lf 88858040197222780681601030)) (node (lf 7449485359) (lf 122610110881991) (lf 3211559) (lf 7449485359)))) (node (node (node (lf 1597573) (lf 7583703087) (lf 122060556427418) (lf 3211591)) (node (lf 936845489248256140) (lf 1423171021246464044) (lf 6913040483) (lf 15301640227)) (node (lf 14966546575) (lf 963883583311200390) (lf 13503584176538181550126) (lf 139652339056726)) (node (lf 26391030824968) (lf 5436465169) (lf 141304359002353) (lf 26391030824968))) (node (node (lf 13221568645) (lf 1080961229026328744) (lf 16980353229) (lf 3342685)) (node (lf 1243022085866012676) (lf 12819325111) (lf 56631426072614) (lf 15771959336)) (node (lf 1351717) (lf 1925325) (lf 62129789829168) (lf 16108052592)) (node (lf 8560118009301034107016) (lf 132506252353741) (lf 3326211) (lf 8560118009301034107016))) (node (node (lf 13356032135) (lf 12685090997) (lf 123710025162959) (lf 3260783)) (node (lf 1252047976952643590) (lf 1614019) (lf 128108541542568) (lf 116560447045686)) (node (lf 99517413499013) (lf 14832771277) (lf 811091) (lf 99517413499013)) (node (lf 7315234853) (lf 50583239802900) (lf 3244315) (lf 7315234853))) (node (node (lf 13758505101) (lf 12416639157) (lf 53332690051105) (lf 117657408552976)) (node (lf 14698111123) (lf 954875284410613892) (lf 139104396091565) (lf 2064579)) (node (lf 96218610196615) (lf 7449731087) (lf 2089087) (lf 96218610196615)) (node (lf 4228243471) (lf 14497276102) (lf 3326247) (lf 4228243471)))) (node (node (node (lf 1335443) (lf 7583703081) (lf 1567305453124927564) (lf 3162443)) (node (lf 1543675923) (lf 16980091061) (lf 55531981545509) (lf 16107462768)) (node (lf 14899429518) (lf 5436383241) (lf 140203907735727) (lf 131956428636256)) (node (lf 97318121824393) (lf 7583965261) (lf 141304291885296) (lf 97318121824393))) (node (node (lf 1105927) (lf 3557187603) (lf 69825498701915) (lf 3318163)) (node (lf 14295408787) (lf 140200551833775) (lf 131407143297191) (lf 100067638165556)) (node (lf 55528894308389) (lf 1794243) (lf 132507057660081) (lf 139654083887216)) (node (lf 1925293) (lf 1080987069898670284) (lf 3178765) (lf 1925293))) (node (node (lf 2751537157) (lf 30239992635415) (lf 15101321423) (lf 3252619)) (node (lf 14564139145) (lf 6778626117) (lf 1958123) (lf 126456051843126)) (node (lf 30239724216359) (lf 15906480325) (lf 2072805) (lf 30239724216359)) (node (lf 12684992677) (lf 990910679573102740) (lf 3211553) (lf 12684992677))) (node (node (lf 9731956871) (lf 4228358203) (lf 53332622934048) (lf 15771762704)) (node (lf 12684845205) (lf 5839118407) (lf 1957999) (lf 125358553464916)) (node (lf 127004935774343) (lf 16040730831) (lf 69826438225983) (lf 127004935774343)) (node (lf 12819243183) (lf 15101272277) (lf 3260715) (lf 12819243183)))) (node (node (node (lf 2483101701) (lf 97318524493969) (lf 14832853205) (lf 3293515)) (node (lf 3422740499) (lf 4228341815) (lf 55531914428452) (lf 98967321215016)) (node (lf 6509830161) (lf 5369266184) (lf 9372026984762366017710) (lf 15772450916)) (node (lf 128104447402121) (lf 7584096337) (lf 3162371) (lf 128104447402121))) (node (node (lf 2617434119) (lf 1482805) (lf 69825364451415) (lf 3309923)) (node (lf 1482901) (lf 4228358193) (lf 127558852591782) (lf 123157382692916)) (node (lf 55528894275589) (lf 5436448837) (lf 9445818464107210014896) (lf 55528894275589)) (node (lf 1532067) (lf 5704933395) (lf 3326229) (lf 1532067))) (node (node (lf 92918464454791) (lf 30239925518358) (lf 17114587355) (lf 3309947)) (node (lf 14497022088) (lf 55531042086981) (lf 1639371844329701452) (lf 139650191573046)) (node (lf 56628540153895) (lf 1695823) (lf 1876149) (lf 56628540153895)) (node (lf 8707709976289488437388) (lf 51682885648454) (lf 3227941) (lf 8707709976289488437388))) (node (node (lf 13892706439) (lf 4501284810151336230938) (lf 141302345474265) (lf 11275624488)) (node (lf 14832279693) (lf 5839052807) (lf 69826572574799) (lf 16913170516)) (node (lf 8486285992611741450374) (lf 13893165199) (lf 69826371108926) (lf 8486285992611741450374)) (node (lf 12819226767) (lf 6241869907) (lf 3211569) (lf 12819226767))))) (node (node (node (node (lf 1161947396767268868) (lf 3288719401) (lf 4501428942933745877018) (lf 3326271)) (node (lf 114908697043081) (lf 1548349) (lf 1153045214564942032) (lf 14228414548)) (node (lf 120958896783500) (lf 127008023109831) (lf 13503584177088541540430) (lf 15772336214)) (node (lf 26391030841380) (lf 1712209) (lf 140754602934462) (lf 26391030841380))) (node (node (lf 9463472261) (lf 132503030833297) (lf 16980386013) (lf 3244381)) (node (lf 1220629) (lf 69823216705591) (lf 61029808136231) (lf 123156577386536)) (node (lf 811043) (lf 1695949) (lf 62129856946257) (lf 131956831289446)) (node (lf 128105521160329) (lf 132506252353743) (lf 3260675) (lf 128105521160329))) (node (node (lf 13355786375) (lf 32988906012692) (lf 123710025195735) (lf 3342701)) (node (lf 47832446984211) (lf 4161241120) (lf 132506789404841) (lf 16912908340)) (node (lf 95119098552453) (lf 7315628109) (lf 1007715) (lf 95119098552453)) (node (lf 4094042157) (lf 51132995624981) (lf 3326231) (lf 4094042157))) (node (node (lf 1206988890464952324) (lf 12349530278) (lf 9371954918371161194702) (lf 100065222246416)) (node (lf 1269907) (lf 125907840311429) (lf 132507057823949) (lf 15436636262)) (node (lf 88859811084653856798556166) (lf 7449731143) (lf 1702429936633724986) (lf 88859811084653856798556166)) (node (lf 4228243495) (lf 122060287959238) (lf 3227943) (lf 4228243495)))) (node (node (node (lf 1204359) (lf 3288703017) (lf 1810525) (lf 3227975)) (node (lf 936845489248256136) (lf 12685107381) (lf 1594330349893869602) (lf 15302156388)) (node (lf 14966841499) (lf 1035941177349128326) (lf 140203907735783) (lf 125359358771296)) (node (lf 97318121824421) (lf 62128917192783) (lf 141304359002337) (lf 97318121824421))) (node (node (lf 13221601413) (lf 1080961229026328720) (lf 9298167940976811344076) (lf 3211615)) (node (lf 1243039678052057092) (lf 140200551866551) (lf 60480052314150) (lf 131952670539816)) (node (lf 29140078370853) (lf 1695939) (lf 62129789599792) (lf 2064619)) (node (lf 385069) (lf 123709085556881) (lf 3350935) (lf 385069))) (node (node (lf 891803995215036551) (lf 846777897163456660) (lf 140202833862871) (lf 3285391)) (node (lf 1252047979033059334) (lf 1630403) (lf 131957033582760) (lf 117659958689846)) (node (lf 6641602578041397330052) (lf 15906513101) (lf 811059) (lf 6641602578041397330052)) (node (lf 7315365933) (lf 46734747664404) (lf 3293467) (lf 7315365933))) (node (node (lf 11610988677) (lf 12416639145) (lf 53332689952801) (lf 123154966773776)) (node (lf 14698373275) (lf 1026932878448541828) (lf 132507057627309) (lf 17047249022)) (node (lf 127005338443943) (lf 4058707078566841466894) (lf 69827243663455) (lf 127005338443943)) (node (lf 7449600047) (lf 14899929286) (lf 3162411) (lf 7449600047)))) (node (node (node (lf 1597587) (lf 62125695639569) (lf 1567303803656110156) (lf 3195211)) (node (lf 1812111379) (lf 16980091053) (lf 59930162274341) (lf 2064419)) (node (lf 14899724442) (lf 5369282628) (lf 140203773452495) (lf 16913268832)) (node (lf 128104984289447) (lf 5436448785) (lf 141304291885280) (lf 128104984289447))) (node (node (lf 1543577607) (lf 3959873587) (lf 53332690001999) (lf 3342687)) (node (lf 12147925139) (lf 17114325175) (lf 130857454854342) (lf 13087703092)) (node (lf 55528088969221) (lf 1925339) (lf 141303419314385) (lf 17047715966)) (node (lf 1433763) (lf 1080978823360118928) (lf 3178773) (lf 1433763))) (node (node (lf 2751602697) (lf 34638307581975) (lf 17114603743) (lf 3187075)) (node (lf 12349243528) (lf 6778691653) (lf 1941613) (lf 15772074038)) (node (lf 25841275035655) (lf 13758931085) (lf 2072789) (lf 25841275035655)) (node (lf 12684992653) (lf 1761367) (lf 3244321) (lf 12684992653))) (node (node (lf 11745239183) (lf 8254890043) (lf 53332622835744) (lf 131951059927056)) (node (lf 12684845197) (lf 6912860231) (lf 69826572574823) (lf 126458065109076)) (node (lf 127005875364007) (lf 14027448463) (lf 69827176546398) (lf 127005875364007)) (node (lf 11879702671) (lf 123159866687700) (lf 3309867) (lf 11879702671)))) (node (node (node (lf 4630585349) (lf 132503030849705) (lf 16980353243) (lf 3342667)) (node (lf 5570224147) (lf 8523341883) (lf 59380406452260) (lf 100066832859176)) (node (lf 158336117121040) (lf 647245) (lf 8855513644349823500462) (lf 131956697071716)) (node (lf 128104984289445) (lf 6510223377) (lf 3187075) (lf 128104984289445))) (node (node (lf 4764917767) (lf 33538661834789) (lf 69825364418639) (lf 3342691)) (node (lf 1745045) (lf 4228358177) (lf 1071984270166769830) (lf 125356405981236)) (node (lf 88253503491431971867082756) (lf 6241787981) (lf 8892402629997261095088) (lf 88253503491431971867082756)) (node (lf 1925307) (lf 6107619411) (lf 3162391) (lf 1925307))) (node (node (lf 11342520455) (lf 34088551759894) (lf 140202699579599) (lf 3342715)) (node (lf 118759605043336) (lf 46734412128261) (lf 1639371844329701420) (lf 14228676692)) (node (lf 56627600613383) (lf 5436465223) (lf 1745077) (lf 56627600613383)) (node (lf 1433647) (lf 51682885648406) (lf 3309861) (lf 1433647))) (node (node (lf 13892968591) (lf 12819341499) (lf 141302345441489) (lf 12080930868)) (node (lf 14832607373) (lf 6912794631) (lf 69826572574767) (lf 139652204838996)) (node (lf 1384489) (lf 16040845519) (lf 572024230268092478) (lf 1384489)) (node (lf 16040583343) (lf 8255152219) (lf 3195187) (lf 16040583343))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7239cc2fb07b9 0xf7a39dc301086e 0x15242bd473d8772 0x7d422a811a8e7f) (w 0xf9e22f83e68e83 0x9623a1c2fb07c5 0x5040d882a902aa 0x167c2d285db0be6)) (q (w 0x1d16003859d0b46 0x15e23a3c2010101 0x152c12d474989ee 0xf7a3a6c57b0e97) (w 0x8c412d474f8aa2 0x1d4e1dc83cc8ea3 0x1d5607380b70201 0x12a22f4c64f0bd1))) (q (q (w 0x196430b4757891a 0x1a8c1fa86a68eb3 0x1d7615b82628eb7 0x9923afc54d0939) (w 0x8c41244761856e 0x1d9622883ea8ec7 0xf743b3c5490aed 0x1dae151857a8ed3)) (q (w 0x172a3b6c175009d 0x170406545cb8cb2 0x1dc62e080cc8edf 0x1d8a3b9c0bd01ad) (w 0x9623bac01d0036 0xb220f4c1ed03d2 0x13942b547778536 0x16ae2d585c48ef3)))) (q (q (q (w 0x17162ac85570d71 0x18723bdc4f70a5d 0x6c419285f70c6a 0x1dfe0b882668efb) (w 0xda61b4836d0ed1 0x17e21b6c145049d 0xf3a2fcc1b10b5e 0x153c24e47698772)) (q (w 0x1e0e23183ea8f03 0x1e1605e80bf0d71 0x1e1e34e826f0d69 0x1e1c138826d0d3d) (w 0x171e2d785c68f0f 0x13ac2b547898196 0xa8c164478b885a 0x1e3e07380a48f1b))) (q (q (w 0xabc0e047918172 0x1e4e246849c855f 0x15ea3cac4d70ad5 0x15441e747978ac2) (w 0x17de2fb81b08f33 0x15f23cdc4270915 0xdec291479d89ee 0x3b6076840c8f3f)) (q (w 0x1e8624684f70951 0x1e8e09582670d01 0x119a3d2c2a304b1 0x44c1bc840b8816) (w 0x154412347a78236 0xc943ac86488f53 0x1daa3d6c5090f57 0x168a3d7c7a50a96))))) (q (q (q (q (w 0x1c2f987b18caa 0x1c3d886188f67 0x8c412247b1864a 0x1ede21c83dc8f6b) (w 0x10323dcc11d08f1 0x9623ddc0eb083e 0xa5c0e047bd8462 0xc41ad42918522)) (q (w 0xa0c15d403189e2 0x16b2141c11b022a 0x153424c435b8b5e 0x61a2d7c3cb0b5b) (w 0xee41ee47bf826a 0x1f0e15187bc8f83 0x11da3e2c1350939 0xb5c1e547c78746))) (q (q (w 0x16942d180068f93 0x9242a883cc8b47 0x1f2e07481168b4b 0x194a3e6c2d70d7d) (w 0xb5c36947cf8bf2 0x1f4e10282c88fa3 0x6c23eac39d0635 0xe7c23c47b38f66)) (q (w 0x1f662a582468faf 0x9622f9c5f30361 0x186419247db8a9e 0xa4c14781c08c33) (w 0xa4e16b8316851f 0x1f7622e80eb0819 0x1efa3efc39d0525 0x43404447e1842a)))) (q (q (q (w 0x1f9603481088fc7 0xf2a3f3c54b0af5 0x167400347e98826 0xa7c3e7459d8b3e) (w 0x15dc2bd81ef0a12 0x1f3e15b858a8b3f 0x4123f5c1350311 0x88c04847ed81ce)) (q (w 0x1ac04647ef80d6 0x172632b85c88fe3 0x162a3f9c2270119 0x1b41da47f58562) (w 0x22a3fbc089011e 0x3ac08247f980c2 0x1ff607381128ff7 0x18ba3ffc05101ad))) (q (q (w 0x11143acc3250eb2 0x1fe603487f89003 0xb2a140c2810531 0xb441ea48038426) (w 0x201e1b88482900b 0x2026124854f0935 0x202e2a1834f0a79 0x15fe25485470afd)) (q (w 0xf84406c54d0951 0x204603b808e901f 0x422409c4f70aed 0x14640e0481580d6) (w 0x206622b8586902f 0x99a40dc48d0955 0xdec290481d809a 0x1404281877c8a43)))))) (q (q (q (q (q (w 0x20862a684ac903f 0x5f2240c40f0901 0x11406e482383f2 0x99440e8822904b) (w 0x12a2411c3ed04ce 0x1f341e748278a8e 0x1222415c3b91053 0x1e8c411482d88a2)) (q (w 0xe9c22684889047 0x20c617984c0905f 0x12cc133483389ea 0xa406d483587da) (w 0x2f4127402981ba 0x20e61d0831c906f 0x1dc101483b80ae 0x123417d84ac907b))) (q (q (w 0x210641083e0907f 0x412142c0e90509 0x20841ee484381d2 0x1bda422c2fb1043) (w 0xf82423c6fb09ee 0x1304267484985f6 0x212e1a7848a899f 0x12f21adc35b000d)) (q (w 0x15c18e484d8986 0x21461d08530909f 0xaba429c0770235 0xe843bd42af856a) (w 0x215622783ea8ef7 0x54c42bc29b04c5 0x216e27b852c90b3 0xa6c42ec4f50b15)))) (q (q (q (w 0x98c0fd811a90bf 0x123425641fb8566 0x19e410b873290c3 0x1e8e12887a290c7) (w 0x21960e082b10b0d 0x1d1a433c2d70e41 0x135429147478706 0x147e26a851e8a47)) (q (w 0xc3a28ec4d50a39 0xb3c186430f859e 0xbae16682ea861b 0xbba176c2cd05d9) (w 0xb3417842ef859a 0x5ee095817a859b 0x13ca0bec12b02f9 0x4a40a742f189a6))) (q (q (w 0x5460948150829f 0x1d82279c4d50f3d 0x1354290479f84da 0x59609181648a43) (w 0x59a0b4c12302d1 0x49411d41238246 0x4fe090813e824b 0x50a0a0c1210281)) (q (w 0x10fc1b441438242 0x7de0fb874082cf 0x1d1211dc2511045 0x16a400343698242) (w 0x16862d080068b53 0x6c2003c5a7000d 0x17c40d845a78bde 0x6c62fa81b08bdf))))) (q (q (q (q (w 0xc92092c5ff0249 0x185c19245f18c2a 0x17fe30d83248beb 0xc9230ac61d0649) (w 0x18ec24743258c3e 0x186e31f848e8c2f 0x123a30ec63d091d 0x196c2b3448f8c72)) (q (w 0x18e632f85668c3f 0x16fa2b3c65d0acd 0x195c2f145bf8cae 0x169e32b85a68bc7) (w 0x123a2f8c6570be1 0x19642dc448f8cae 0x168632c85a08b73 0x4922f7c6590bdd))) (q (q (w 0x19642fa41258cb2 0x16ee32a85ba8beb 0x179a2eec6550bb9 0x195430545e78caa) (w 0x183e32a860e8c17 0x193230bc6550c2d 0x193c003463b8c9e 0x6c632781b0800f)) (q (w 0x173a2ffc64f0bfd 0x18d430845cf8c6a 0x188e31a86228c23 0x18ca315c6350c55) (w 0x18d42d446338c6a 0x185631a86148b53 0x1782303c6090c0d 0x18242e845e18c12)))) (q (q (q (w 0x17b630485ec8ba3 0x16f22d9c6090b65 0x182430145bd8c12 0x176630485d88c07) (w 0x62304c6e90031 0xb3c00c432f865e 0xca61948018859f 0x6219ac3350031)) (q (w 0x1b9400c46358d42 0x18fe36f80188c7b 0x62326c6ed0031 0x1bac00c464f8dde) (w 0x195e37080188cab 0x6232cc6cb0031 0x1b8c00c465b8dce 0x197e35b80188cbb))) (q (q (w 0xce200cc6690031 0x1a0c19c4017802e 0x3600683388cd3 0x19a2009c0130671) (w 0x1a4c30443398d26 0x186e093861a8c13 0x123a30ec1270c39 0x49c30b448f824e)) (q (w 0x18d633e86348c2f 0x18fa31ec68f0c79 0x1a64326463f8d0e 0x193e34d864e8c9b) (w 0x195a32ac6950ca9 0x1a0432c46578d12 0x196e348865a8cb3 0x197a32ec68b0cb9))))))) (q (q (q (q (q (q (w 0x198400c465f8cfe 0x19862a782488033 0x127a334c1351011 0x1e041224683826a) (w 0x1eca35bc1350d43 0x4cc365c2350466 0x12f236fc24b048e 0x8c412346e182e6)) (q (w 0x1b9615782648dc7 0x168a373c2fb0d81 0xf7c1f183c105fa 0x1b1427b86c08dd3) (w 0x1bb616b87228dd7 0x12e2377c2190591 0x4d4122474182e6 0x7d40fe80888e8b))) (q (q (w 0xef41dd87b08f03 0x20261ce831c8f63 0x1272411c39908f1 0x29c2a6824f025a) (w 0xfba434c3d10796 0x1e64123486b8862 0x169c300828c90db 0x21be21a87968c03)) (q (w 0xe3e1c783990649 0x14aa438c09b01c5 0x57440d487389b2 0x21de12b818a90eb) (w 0x21e627a84310b05 0x1eea43dc2150595 0x2dc3c747bb88b6 0x21f62088324816f)))) (q (q (q (w 0x21fe30a864509c5 0xf2a440c23904b5 0x10d423a48838822 0x118c2c348858822) (w 0x22262078794910f 0x162a445c55104b5 0x1d408d488d88c6 0x208e2098822911f)) (q (w 0x22462f88625082d 0x574256489387f6 0x63424b8530912b 0x225e0348090892f) (w 0x1df244cc54b04b1 0x11cc27e85630826 0x226e437857d0af6 0x22244ec15b04b9))) (q (q (w 0x193244fc07500d6 0xe7429748a180ea 0xd5c01782ee9147 0x78c0f28578805f) (w 0x78c0f2857c914b 0x17c432084e0914f 0x2292455c1c91153 0x22660f181e11132)) (q (w 0x1382456c023093d 0xacc41e48af8392 0x22c62c68582907b 0x161a459c2b70b0d) (w 0x153c25648b58b1a 0x22e60f18258916f 0x12b245dc2dd0b5d 0x123424d48bd807e))))) (q (q (q (q (w 0xf4416e87b0917f 0xdac25448c1879a 0xf445e48c386ca 0x231615b8886917b) (w 0x962463c4630e6d 0x123424c48c98536 0x22b609b88ac9197 0x23361a18347093d)) (q (w 0x191a467c3670635 0x15ea468c8af0bf2 0x235614f88d38ac6 0x1bf246bc3470931) (w 0x123445e48d98abe 0x23762c6888691b7 0x10ec23b83630aed 0x238623186dc91bf))) (q (q (w 0x38a471c3890635 0x840c440e38b96 0x5c009863c8b97 0x143c2cd48e5801a) (w 0x2362473c5870b16 0xe2423b48d98ab2 0x23ae21883e891d3 0x23b619e83410b5d)) (q (w 0x1422475c2f311d5 0x158c2bc48ef8c96 0xd4e1a9803291e3 0x23ce03c83ab0119) (w 0x142247ac15304d1 0x183c30c48f78ca6 0x83c2fb48f9860a 0xa9416448fb840e)))) (q (q (q (w 0x34009865691fb 0xaaa47fc707002e 0x23543be46058c0a 0x240e1dd83ca9203) (w 0x123443a83670959 0xa6c39f490582ba 0x242600682ee920f 0x1852485c2b90b0d)) (q (w 0x1862486c43b086a 0x220a487c43b086a 0x118c37f48838776 0x244e27a857c9223) (w 0x11e248ac3710769 0x11da1cdc4130736 0x160c3984917873e 0x4c32a491989aa))) (q (q (w 0x1d3248dc72d002e 0x10b4084474d8546 0x160c0ff851e923b 0x1b4084491f8b0e) (w 0x88403b808c9243 0x249615c85849247 0x11da493c0750111 0x24a61c4831706ca)) (q (w 0x1fd4112821f0381 0x230c23b492b8a7e 0x24ae287892a925b 0x24be150816104b1) (w 0x12a2498c16304b9 0x24b4499c36306be 0x24ae263892a925b 0x14fa49ac6490a15)))))) (q (q (q (q (q (w 0x4fa49bc4c70a1e 0xdec187413f839a 0x170c065437b8962 0x8644284939800e) (w 0xc6249ec6af1277 0x11c187493f85ae 0x1d961f987649283 0x11da273c4e70941)) (q (w 0xde41874943873a 0x3724a2c3ed07d6 0xbdc254494780b6 0x1ac048494989f2) (w 0x13fc2b1877c9297 0xf742be857b06ce 0x98c0a98820929b 0xe7423948218536))) (q (q (w 0x2ec03080d6929f 0x135c1c3854092a3 0x25561ce853092a7 0x22a24abc4fd0aed) (w 0x59c1b74959839a 0x12720b3c4fd05ea 0x7cc0be436f85ae 0x16b62d683ce83e7)) (q (w 0x11d24adc2d707a1 0x10041e6495d8866 0xecc243495f87f6 0x160a4b1c59312c3) (w 0xfc43c149658a1e 0x25a61c3848292cf 0x12e2403c44d100d 0x114c2c4496b831e)))) (q (q (q (w 0x115c2c4496d8a26 0x42401380d892df 0xde41f640278176 0x19406b437987d6) (w 0x25ce10982c892e3 0x91a4bac30907d1 0xe1c2394977814e 0x7de0fb808e92f3)) (q (w 0x121a425c84b0ad5 0x29c3b4497b88ae 0x25fe15182c492fb 0x120a4c0c06d020d) (w 0xa8c12d4983884a 0x14ba4c3c231130b 0x14ba4c4c2190742 0x1b4048498b842a))) (q (q (w 0x5fc266498d8762 0x264614d8268931f 0xfaa4c9c11d0ddd 0x135c298499588b6) (w 0x26663bb858a932f 0x1de24cdc2b704d1 0x7ac285499d8b26 0x26861208552933f)) (q (w 0xfb24d1c17304cd 0x113c2c149a5808e 0x26a613d82c4934f 0x46a4d5c5e702d1) (w 0x188c2f549ad8096 0x1d3c12e49af874a 0x3400b863e8e9f 0x1db24d8c6f90026))))) (q (q (q (q (w 0x18fa3b6c30b00ea 0x1eca4d9c0b10176 0x24bc12e829d012a 0x87c29e49b584b2) (w 0x26de2b582910a22 0xc924dcc3b907c1 0x12fa4ddc34707f6 0xaa43be44bf8a1e)) (q (w 0x7ac0b249bd854e 0xd6a4dfc4a9095a 0x20624e0c0a90156 0xabc2c249c38b1e) (w 0x271e13f81c0938b 0x246e396800d1235 0x36a365c6cb048d 0xc4423949c987ee))) (q (q (w 0x24e24e6c3dd1397 0x92c1188235004a 0xfa249cc3c9048e 0x131437049cf87e6) (w 0x32444e81408dc3 0x17dc2f985a90bba 0x8041c1851e93a3 0x97402083e093a7)) (q (w 0x18542b349d58192 0x276617983e293af 0x273a11dc8350475 0x4841b74835889e) (w 0x98a090c68d024e 0xf7a093c16b0566 0xf7a346c58b0862 0xa6c44347678ece)))) (q (q (q (w 0x2776287858493b7 0x25c23b6c05d0ed9 0x1eac28549df84e2 0x278602f80d68f57) (w 0x1e52090c5550241 0x48434b4795850e 0xd640ed82f08243 0xd661fb80d885e3)) (q (w 0x20124f1c3c307ae 0x8744084805814e 0x4842ab868493cb 0xdcc24541218d2e) (w 0x1a5e05380da8d0b 0x14c24f3c5610aa5 0x11da4f4c347067e 0xa1c44449eb870e))) (q (q (w 0x5cc13782669113 0x212e211884a93db 0xba4f7c3b30911 0xbe08483d50ab6) (w 0x27c627a84d70a75 0x1d8a4f9c0510639 0x16344ee49f5814e 0x27de13789e093bb)) (q (w 0x26da0b3c43f02cd 0xcfc47649b7898e 0x59e1c5816691db 0xf2a4fcc1350ec5) (w 0x14c3d889c110fa 0xc5c18c83930712 0xc9243ec1210156 0x1f124fdc4110826)))))))) (q (q (q (q (q (q (q (w 0x26841e749fd891a 0xe445487b10ac2 0xc641a081cd003a 0x12743d08861062e) (w 0xd06090848d0932 0x1adc3e488890d05 0x15ac17881089113 0x145c229858285e3)) (q (w 0x25445e87b29343 0x92412281e304ea 0x8c43de825d030e 0x9123d9c12102ba) (w 0x8c43d98187038e 0x6c12447b382ba 0x5740c482310f66 0x154a3d9c135091a))) (q (q (w 0x4f412449ff8c36 0x280e2c785829403 0x9724b0c59112c1 0x27044fd4a0582ba) (w 0x281e09087c9079e 0x78c3edc7db0955 0xbec2544a0983ca 0x2392506c48d1417)) (q (w 0xfcc4f748e58e3a 0xf425749ef889e 0x187417e84f707c2 0x59c192861506b6) (w 0x1cda0b3c1210a9a 0x283e36386db0f3e 0x28462fa862f0885 0x284e063823904b9)))) (q (q (q (w 0x2b250ac1eb0a19 0x285e090859d0b6e 0xc6a50cc2711391 0x286e17a87c106c2) (w 0x50a50ec1c50285 0x2cc06d4a1f8bb6 0xe741cf86769443 0x289628c858a9447)) (q (w 0x205e26084d5102d 0x127424c81cd09c1 0x1a142424a278a9a 0x31c0648a168d0b) (w 0x28ae21284869453 0x10042394a2d875a 0x7ac297440187fa 0x15244ab4a2f83c2))) (q (q (w 0x14bc0e4887e92af 0x75c4e34a318a56 0x454081810503fa 0xf406641d7822e) (w 0xfa20fec25b04b2 0x136c3be49c7808e 0x48424e849b068a 0x158421e85768937)) (q (w 0x1d2e3a585789467 0x11d251ac58f1165 0x167a51bc477067e 0x48440f459f8242) (w 0x226e090889a903f 0x167236fc1210dbd 0x484003459d8242 0x168609085a0800f))))) (q (q (q (q (w 0xd6a3d8c1210f61 0x4842d1435b8242 0x16a609085a88b47 0x17e22fbc1210bed) (w 0x4842f945f98242 0x169e09085a68be7 0x6c22f7c1210bdd 0x48437441b18242)) (q (w 0x230609088c08dd3 0x1df2480c1211201 0x48447d477d8242 0x1806090860091f7) (w 0x2532468c12111a1 0x4844da494d8242 0x26f609089bc936b 0x1b2a49cc1211271))) (q (q (w 0x4844e046cb8242 0x48609089d09383 0x48a4e8c0650ce5 0x1b6a51cc5a90bd6) (w 0x16a42fb4a3b84de 0x28fe17f84ac947b 0x29060b984c50971 0x290e38181350d49)) (q (w 0x19e2522c0650351 0x148c29f4a47873e 0x5042d485de8a7f 0x23041ff89d69493) (w 0x10e42be49d78aa6 0x34009865c9497 0xc92526c713002e 0xa7447d4a4f86b6)))) (q (q (q (w 0x20fa528c2c70596 0x4d41244a5382ba 0x76c0ec810894ab 0x91c0108a4883b3) (w 0x90c24f41db848a 0xf7252bc2d7079e 0x186a52cc43f05ea 0x296e17d82fd1382)) (q (w 0x18123b7c5a10edd 0x4ec12246058362 0x297e04a8a1694bb 0x298621b84330c31) (w 0x293a531c1e50a11 0x54c4184a6585a6 0x29a6213856a94cf 0x1d4a535c1730981))) (q (q (w 0x15ac39746978d2e 0xc32536c4d3081e 0x128438e4a6f808e 0x60c4fa80d694e3) (w 0x12e24fac0510f7a 0x4d40c64a738986 0x13540cf896a94eb 0x12e402684b6833f)) (q (w 0x2074260496b89aa 0x96240ec4d502f2 0x5740c54a7782ba 0x29de1188a7694f3) (w 0x1cba53dc5570e5d 0x29fe38e8a7d8aaa 0x10bc0844a818f92 0x239402b8a749507)))))) (q (q (q (q (q (w 0xcdc199832d0986 0x2a1e0a984b8950b 0x154a544c0a90df1 0x2ec06b4a8b8c2e) (w 0x2a3e06383de951b 0x2a4605980c10c11 0x1c72024c0490235 0x157c37c4a9385ae)) (q (w 0x14ec2c9872e952b 0x13542698a978766 0x6d4115822d1533 0x12c1414a9b8376) (w 0xb4416b8a70953b 0x15643614a7189a6 0xd6c1e780a9153f 0x220c1c483250f62))) (q (q (w 0x1be453883170726 0x14c02a812d07e2 0x2a86179818b030e 0x29c2551c3330619) (w 0x61c18b86f9025a 0x165c29d838707e2 0x8142698aa31542 0x8b454d87130d5a)) (q (w 0x25ac0a982f3036a 0x2a6e26a84b90376 0x135418683e50f9d 0x10c43e74aa18666) (w 0x2a8454d4aa389aa 0x135425c896b02f6 0x135425b4a9b8376 0x2ec05882ce9543)))) (q (q (q (w 0x62c0288aa581b2 0x2a6c25c896b02a6 0x81434984d51542 0x29d43614a9b8d5a) (w 0x2a94028823b04da 0x1c7435682050d26 0x6ec0da822d0986 0x1cba11dc30b1536)) (q (w 0x281c53686c3052a 0xe4c1c487b10796 0xc6418b805300aa 0x1c4c1f886f905ae) (w 0x1ab4179823b07e6 0x2a6c261871d0a72 0x8ee0dd81b5045a 0xb5c1438a6d10d1))) (q (q (w 0x157c14d86f9058a 0x4d4361826d04ca 0x21a638e8205030e 0x21a2550c451139d) (w 0x135411d84c102a6 0x6d411685390986 0x8ee3568a9b0376 0x4d416b8a950d85)) (q (w 0x1c74356818d0632 0x2a563b783e090d3 0xcfc1fd8361149d 0xf741f08317012a) (w 0xee416b83cf0796 0x2a9e53d86f8954b 0xd44348055154a 0x81419982f3061a))))) (q (q (q (q (w 0x21a6383871d0d5a 0x1b0c554c5590e5d 0x54c0c381351557 0x8ec4348aad8982) (w 0x1c74356820509aa 0x6d41168a9b0986 0x2224397423b8376 0x81426a8aac90d3)) (q (w 0x8b454d84c30e3a 0x2ab635681bb036a 0x1c4c3d289ef0e61 0x1ec424e83890306) (w 0x14c16b85510a9a 0x21a455549ef80aa 0x23b4552870713de 0xc6418b805300aa))) (q (q (w 0x8ac16b8aad05e6 0x1c7411d86d70a72 0x6d41168a9b0986 0xfaa11dc6ad0376) (w 0x8ec553486987e2 0x27be4b5830c8477 0x12e40b9878d0dad 0x2a6e26a823b040a)) (q (w 0x81454d89990e61 0x29c418b499989aa 0x11bc0cf84b705e6 0x266611d84d51332) (w 0x130454dc2f30525 0x1c74396839d09aa 0x266426284c7032e 0x1c4c11d8a7b0df2)))) (q (q (q (w 0x2a962ab86f89333 0xbcc2cd831705ae 0x6d42b688171232 0x1c740cb81bf0d26) (w 0x131c396839d098a 0x2a92553c7130476 0x17e4556c72f13f6 0x14c427e84ff09b6)) (q (w 0x1cc446a84731146 0x1c74396839d154e 0x8ec10284c5098e 0x1d02553c9990e26) (w 0x2a9c25c474189aa 0x1f9c12c4aaf89aa 0xa8c55781531563 0x1d0436b89990e62))) (q (q (w 0x1b0a4cccaa70476 0xb143de8287106e 0x12e414d81530326 0x1b5c4cc858b033e) (w 0x81426a8aa70e82 0x2a44127419f8476 0x162c14d82c5050e 0x64c0ba820509aa)) (q (w 0xb3a4ccc23b031e 0x45c25b80a30186 0xaec4bf8287049e 0x64c0c789990e62) (w 0x6ec34984d502ea 0x94411d8205037e 0x1ef2051c4d50972 0x266626a824f950e))))))) (q (q (q (q (q (q (w 0xa6c151858b0e61 0x26643614a8789aa 0x1c1a051ca870146 0x120c1f980d712fa) (w 0x1be416b8293070e 0xbcc39784270aae 0x6940cf84d50982 0x131438e81a3032e)) (q (w 0xfaa051c23b0146 0xc320cfc19f07e6 0x13040d1819f103a 0x28c36b81730e82) (w 0x28e11d833309aa 0xee437c80bf12e1 0x131c0d1822f07ba 0x10c411d81bb036a))) (q (q (w 0xc2c38380a305e6 0x67e26a804d0972 0x20762f281cb0bdd 0x151c2b081230936) (w 0x1dac01e84fd09fe 0x1d344bf88d50afa 0x128c10282a31562 0x1c74051843102fe)) (q (w 0x8ec263872d098a 0x126c23187308937 0x118c051497d8146 0x26643d787309333) (w 0x12e40a980a30862 0x3723d7c97d09aa 0x1b5c3a081a50346 0x67c18683e50f5e)))) (q (q (q (w 0x28e051823b0666 0x1cc20cfc4d514d5 0x6d425d88170936 0x1b5c0df869309aa) (w 0x12da24dc23b033e 0x8ec26a849b032e 0xa2c52e40a38146 0x1d242a38a0a8477)) (q (w 0x8a4396849b89ee 0x1d0605187250cea 0x187a3d7c26f04c5 0xf041ef85530806) (w 0x123412e81630b46 0x26d230fc1b10be6 0x4f430f80c904ae 0x914123829d0276))) (q (q (w 0x8c44978205058a 0x17c230fc0a30e4a 0x105439686251292 0x25f639784690b26) (w 0x1df445484fb1145 0x26660518725040a 0x29ae17b8933062d 0x12344be87131332)) (q (w 0x15ac1a380a30e4a 0xf3c1e883bb081e 0x134c24e84990486 0xa1c0518725091a) (w 0x1be439782890516 0x1be416b897d94f6 0x266653e871d14f6 0xa8c548c88d0e61))))) (q (q (q (q (w 0x13543d786d7154f 0x1ebc36b4aaf8536 0x266455782c49567 0xa8c5594aaf840a) (w 0x115c2c54ab58536 0x135414d8ab50e62 0x8bc0418740956f 0x15ac2c785930e62)) (q (w 0xb14143872f084e 0x134c0dd81b5156e 0x2ac5004ab7840a 0x17cc55dc5a31573) (w 0x236c0638231125e 0x13543d7868d0dae 0x1a361dc80a30e4a 0x27542f980c71575))) (q (q (w 0x1b5c118892f04b6 0x1cc41dc868d056e 0xa2453d87410df2 0xb24162811d0516) (w 0x1c4c0518725040a 0x187c559468d956e 0x1a3414d8ab51332 0x29f438e8aaf0e0e)) (q (w 0x1a361ed825e8c3f 0x2a9a30fc61f1555 0x1dca3a0c4d50536 0x13544d3499984e2) (w 0xa2414585f8934f 0x25e62078978954f 0x8ac1168a990e25 0x2a6630f81bb036a)))) (q (q (q (w 0x2abe0ae88b70f49 0x452309c35b0c25 0xb5c4fe4ab381ce 0x2aee09a871c956b) (w 0x2ad455ec5550e39 0x1b0c53d872f0df2 0x187c356826704da 0x1dc255fc0a30e4a)) (q (w 0x15411c8ac18b42 0x29e412f87a500a6 0x2afc36b815d0546 0x28c39286ad07ae) (w 0x632561c2050c3e 0x9b402a86c30266 0xa6c13186d70ede 0xf0439f88bd0dae))) (q (q (w 0x1ce41f18aaf0a9a 0x2b0c383843905f6 0x28c39282051532 0x1cc254cc61f0d5a) (w 0x1dc2561ca991336 0x8e425685a105f6 0xa6c12f82590a9e 0x1dc636b80a30e4a)) (q (w 0x10c442284630e0d 0x14c02a87710b16 0x2b0c36b815d0316 0x1c94356820509aa) (w 0x187c54c87310146 0xc0c06488409533 0x14c02a87709083 0xadc36b815d14f2)))))) (q (q (q (q (q (w 0x1dc60518725040a 0x1612561c15d1089 0x1dc63b88ac589aa 0x19d41148a7d0995) (w 0x2b1414d82c9023a 0x1dc435680a3040a 0x2c430444cb9532 0x2b1605889708ee3)) (q (w 0x3cc08985810229 0x160603a808b01ae 0x160430480bb12e1 0xccc19683b5158a) (w 0x8b40d281a308d2 0x2a642658539045e 0x36a0d2c1b50376 0x163c397422f87ea))) (q (q (w 0x962265c1a50e26 0x1be229cc15d116e 0x10c41ee83b90ab6 0x1c1c17d84d50b06) (w 0x132c0518725134e 0x13322c0c1a50e26 0x1c1c54c8ab70146 0x69438984cb134e)) (q (w 0x2a7418741a58b02 0x94405183330376 0x1f4a265c3ef034a 0x16060d287310546) (w 0x19d4114879d0e59 0x11443898581023a 0xa8c05187250862 0x160626581a50e62)))) (q (q (q (w 0x57426584311561 0x28c39285810d5a 0x132e0d287310546 0x16061f6894101b1) (w 0x132e2658abf0dad 0x2ac245bc0a90edd 0x5741518aaf0d1a 0x1b5c30f86ad0d1b)) (q (w 0x1cc40518725157e 0x6962658707034a 0x656022819502f9 0x194a265c46307dd) (w 0x134187461f8bf2 0x65c0c784a09283 0x6540c980dc831f 0x64e0dd80a3034a))) (q (q (w 0x64c11584cd152d 0x13540da8a7f0922 0x64e05184d30376 0x10c42ca84810795) (w 0x63c409855505a2 0x1c742a3854d070e 0x13dc40d84ab0a5e 0x6d40c9872d045a)) (q (w 0x54c10284d30376 0x1be40518725034a 0x1c1a0c7c56d14f6 0x21840c9c3f305f6) (w 0x6940a98a7f031e 0x1c1a0c7c0a30e4a 0x218417982fb106a 0x1c940d2815314fe))))) (q (q (q (q (w 0x1c4c0c787310146 0x29f44be871c831f 0x65e27d877c832b 0xc742d8811d00b1) (w 0x6541c985a10596 0x281c09e87b1077a 0x5fc16b82ff093a 0x123453d86f9040a)) (q (w 0x63c430881b06ce 0x28c3928a7d0e3a 0x1efc35681a502a6 0x1c740d28153040a) (w 0x11ca051caab14fa 0x19d20c7c39d0872 0x13643be419580ca 0x12c18741a589b6))) (q (q (w 0x120616b83ce8457 0x4fe24e813f0931 0xb4c16c87b10799 0xefc21e83dc9037) (w 0x169c320483585f6 0x4dc170849c92fb 0x57c1818860934f 0xc741a1847894fb)) (q (w 0x235c23c4a978726 0x2a9254cc39305aa 0x16842fe4a9d910a 0x2abe14f88f0954b) (w 0x168a55bc2390aa5 0x255255fc5f302b6 0x8542984ac7842a 0x2b2e10a82c49593)))) (q (q (q (w 0x2b3639282f3033d 0x15aa54fc28b153d 0x992567c40f050e 0x5cc131426b84d6) (w 0x2b4e3a1872495a3 0x14aa56ac2110589 0x1f7c38e4ad78392 0x135415b85848fbf)) (q (w 0x18a420a4ad98e62 0xb5418b45ff8bfe 0x2b6e1a185fe8c53 0x2a8e21c8aa30e61) (w 0x45256ec41308f1 0x2b7e04480f981f2 0x179213cc27901c9 0xd9418b4ae18bde))) (q (q (w 0x2b840914ae386c2 0x17da572c4ff15c3 0x1d22573c2a5053e 0x26e2413c4f7104e) (w 0x12e43924ae991b6 0x13443df8ab502a6 0x1f8455e4aeb8e3a 0x2bb6361826902a6)) (q (w 0x1ab255dc5551575 0x1c92576c26f15da 0x15c542831b05f6 0xe1c1d986750426) (w 0x13542c9853d0a82 0x2baa542c0a309a6 0x13541fa86f90aaa 0xa6c5764aeb8d5a))))))))) (q (q (q (q (q (q (q (q (w 0x1b0c3978a850e5a 0x9bc35687131552 0x15e41b589ba95db 0x152c11a87e706b6) (w 0x1d4c3b4824905c2 0x2bac06c80a70cd2 0x4d40c680510072 0x1be42aa871d0f7e)) (q (w 0x1cb410a8aed14f6 0x1b0c13786ad150a 0x2bb639787131552 0x1b0c0bf821515d5) (w 0x215c3a44aeb8a4a 0x282c257854702a6 0x1ab20c9c4f70326 0x64c392819f15d6))) (q (q (w 0xf5c5548333061a 0xa43b880da833f 0x129c1a04029833e 0x296416b8a0b107e) (w 0x1c741dc8725091a 0x1ab426486f9098e 0x164c542853d0aae 0x1b0c05184d309aa)) (q (w 0x6a20cfc72f1552 0x25ac262805f02a2 0x2bac39286ad02f2 0x2aa405181b50326) (w 0x130439241938012 0x19d435682130ef6 0x2094023805b00be 0x1354014819301ba)))) (q (q (q (w 0x67c396872f15da 0xe8451740298e26 0x2a7c144811f0be6 0x1f0c151897f0592) (w 0x1d220c9caa90d86 0x84409185f30ac6 0x174c2f28193041a 0xa8c2ce85a10b46)) (q (w 0x64e55486c30f86 0x64c05582d90ed1 0x31c06483f50df2 0x1b0c11882a304b6) (w 0x1fb20c9c7131552 0x6a614384270162 0x29c10c819501b1 0x10520cac6e312fe))) (q (q (w 0xd0c31285530ac2 0x1d4c3b4859d092a 0x1c740538a010ec6 0x18242aa805f01b2) (w 0x1be41dc8427004e 0x6541438a7b0352 0x1cb4397817f0326 0x96c06380c9033e)) (q (w 0x2aa436182310546 0x4d41b440278e26 0x63454f82890266 0x9cc10a89f512fe) (w 0x32406380270d5a 0x1b5c11882a304b6 0x1b0c0cf872d0052 0x9e39787131552))))) (q (q (q (q (w 0x1c1a014cae50af9 0x9e38980270eca 0xb140c6812f15cd 0x62a0c9c21300ae) (w 0x656162829b11ea 0xc920cfc05b01b1 0x54c25741a986ce 0x10841ea434184c6)) (q (w 0x1c9426884b68ef7 0x215e22b8a02904b 0x9c398872f09aa 0x1cfc39c40278e26) (w 0x28624b5c29b0e27 0x2b3c16549f5817a 0x2a1601384d308ea 0x1be44a683991135))) (q (q (w 0xb1427f8a7b0516 0x10e439f857d10de 0x18444b494d804e 0x1d407383b50c12) (w 0xcb4542811d0cea 0x9c23480a30666 0xa6c39781170236 0x149410a8599129a)) (q (w 0xcdc199846908ce 0x10e455486c307ae 0x225e35680270e62 0x18406c855707ed) (w 0x39c03a86090176 0x9c234811d0cea 0x1be4442877c929b 0x2a160138a7b0516)))) (q (q (q (w 0x15841df87390b3d 0x2a14165820f0efa 0x253423b8a370712 0xa6c152811b022e) (w 0xcdc199846908ce 0x9c21c88d507ae 0x2aa436186ad112e 0xc4c24e44678e62)) (q (w 0x54c38e87eb026a 0x1c9425b84c10986 0x1edc39c854705e6 0x10e426a873f0af6) (w 0xb5c35b47eb804e 0x1cc423387ea929b 0x1cb43568aa90d86 0x12aa233c72f112e))) (q (q (w 0x13dc40987eb8a8e 0x54c4228724912f 0x2a1613787af15a2 0x1cfc3db87391599) (w 0x9c21c8a850536 0xa2c09c8244950b 0x48c2f285ef0b42 0x15f43db81eb094e)) (q (w 0xa8c06380c90e7e 0x2354118874d0f86 0x1b5a09cc0270872 0x119c0bf8139150a) (w 0x4e655486c30e62 0x12da233c0570635 0x163439749ef93de 0x1ce42aa8824950b)))))) (q (q (q (q (q (w 0x1be41dc83dd05e6 0x2a8c26a858d14f6 0x9c09c856d15b2 0x9bc3b048258e5e) (w 0x209609c8825153f 0x205a551c4311585 0x6d40a9825713b2 0x19d24ecc1bf0d26)) (q (w 0x2aa6013811d13be 0x29c2aa89f90e39 0x29ec4e44ac38d5a 0xf5c561802708d2) (w 0x209436b823d04e6 0x168a561c72f1556 0x284c3a78acd8192 0x2b3e14e85f28e9f))) (q (q (w 0x1ef234bc3f70d2d 0x2b4a568c2c50302 0x1b5c09c825713b2 0x7344aa49d9904a) (w 0x27643a785f30422 0x914010829d0542 0x1b5c1188027048e 0xd223a7caab104a)) (q (w 0x27ec1c784d905ba 0x154c39d85650c32 0x19c057848d0772 0x16d42db85f70246) (w 0xd6c2d485a30bca 0x31c0ed85a10b3a 0x84410c820d0192 0x1d3c16287bd04b6)))) (q (q (q (w 0x9140108ac302fe 0x1b5c1188027048e 0x27ba033caab104a 0xd2619984d5098e) (w 0x17f40e2811d0435 0x95c2d082c5058e 0x21140b18743018e 0x1cb41a48725125e)) (q (w 0x91c122802100ce 0x209436b823107ae 0x9c561817f1556 0x16a405583cc80cf) (w 0x1cec2fc85f713f6 0xee41188027125e 0x16d61fb80dc8693 0x205c25b819b033a))) (q (q (w 0xbcc06383490e4a 0xee43e0873d13aa 0x29ec14582890df2 0x1a4c26a81b500ce) (w 0x4e41eb8469037e 0x2aac41286d70462 0x14c2033cac3004e 0x8440e682cb08de)) (q (w 0x17f60b18840833b 0x1b5c0338431150d 0x22ec0574693904a 0x76c53085b709b2) (w 0x32406385a30b3a 0x1a4c163825b08da 0x2b0c0bf872d033a 0x91c122802100ce))))) (q (q (q (q (w 0x209436b8231004e 0x2a142c4419d9556 0x1a4e21884d50536 0x3240638aa50435) (w 0x96c0f081c5023a 0x1a4c16282c70f7a 0x914010819d0a4a 0x1b5c1188139048e)) (q (w 0x2b0c0bf8aab104a 0x1df20cec02700ce 0x9c15082bf1046 0x12e426287de8d27) (w 0x31c1ed83490e4a 0x1a4c3de825b02a6 0x10cc21b823109aa 0x1be4144828b004e))) (q (q (w 0x22c4396434994f6 0xee44ea83490d27 0x67453d872f0df2 0x1b5c118813909aa) (w 0x10c45618aab104a 0x2aa4356406780ce 0xb141638215017a 0x2dc30441398e5a)) (q (w 0x35c33a804500c2 0xb1c013811d017a 0x9b413282670536 0x154c2008324833b) (w 0x13f42b883470c36 0x228c239853109ee 0x9c1228135073a 0x4cc02985a28693)))) (q (q (q (w 0x9a40ca8153030e 0x17e42f98349046a 0x1b0c46a82150536 0x61a0cac2a5033a) (w 0x654548434991ea 0x135410a8349025e 0x1b0c14d80670e0e 0x18c06b4195833a)) (q (w 0x15c613782648803 0x1cb414d81950d5a 0x14f42aa8596832b 0x11a405184d309aa) (w 0xfc4544473b804e 0x14402980d90b46 0xe24556474f814e 0x62c160847508ee))) (q (q (w 0x19c38388f50e9e 0x23542f985f90536 0xa940ce86c3004e 0x153c0af8a3e8e9f) (w 0x1c943a782470dbe 0x4bc38e873b0986 0x1b0c0ca8133026a 0x1cc415286ad033a)) (q (w 0xc9454e872e832b 0x83c46f8a370bf2 0x9141a4854b0582 0x1cc446a82a5032a) (w 0x67436180270536 0x1c1c26a888d0d5a 0xa6c2b8829b00ce 0x15c626a888c832b))))))) (q (q (q (q (q (q (w 0x1f9c122813514fd 0x1c1c2b8873b8e62 0x674361819500ce 0xadc39d474f8d5a) (w 0x6540ce86c30e9e 0x1dfc304419d8d5a 0x19d44b88ac50176 0x9bc01382c7023a)) (q (w 0x298a0cac195033a 0x130432982f311c6 0x15f40a981850bf2 0x15c43988ab111aa) (w 0x1c1c3a084d50946 0x81c107802700ce 0x5745588a90830b 0x1d0426a81850e4a))) (q (q (w 0x24620c2c0670e0e 0xaec2b68463150a 0x4e429282c5030a 0x1c1c3a081bf0376) (w 0x4e60ca86d700ce 0xb143de81810489 0x4e436181858462 0x1b5c03387070e82)) (q (w 0x1c2e14139832a 0x254010819d83fa 0x1d443de8245007a 0x266436182310dc6) (w 0xb1c08e867500ca 0x19c3838741004e 0x1b5c09c86ad0ae3 0x130c38e4139832a)))) (q (q (q (w 0xc643ea82d70e5a 0x1c9426084b905e6 0x9c26a815302ba 0x1574549831c832b) (w 0x1440328675073e 0x25e4048472d804e 0x1cee30480690212 0x4d416b86610f89)) (q (w 0x1f8410388d08e9f 0xbcc2608153030e 0x19841e5887d0826 0x1f1424f87250a9a) (w 0x135409a82d7156a 0xa2c2aa871d004e 0x29ec37c872f0512 0x1f563568aab0272))) (q (q (w 0x13823bfc26f0efd 0xe2432185f3145e 0xef43d884990b46 0x28041e784130a9a) (w 0x155438e82d712b6 0x1b5c3a082310f7a 0x2c430480350efe 0x19c38380a70176)) (q (w 0x1be439782890516 0x18223efc02714f6 0x100620089f70f1e 0xb641e8481784de) (w 0x4142d0840f0156 0x24c06680e70b82 0xf944588282904b 0x19d403a804f0fee))))) (q (q (q (q (w 0xccc0dd84d5023a 0xf9601384690146 0x10441c481e10ef9 0x11d423b8a370592) (w 0xf9439d4841804e 0x209433a806501b2 0x54c01e8841023a 0x1b5c3a087bd0ea2)) (q (w 0x1c1c05187df102e 0xa24145828700ce 0x4e453d86f90e5e 0x4e63ea8aab004e) (w 0x1cee3e482d70ebd 0xd220cac7ff0329 0xd2623c82c11576 0x244207842f070e))) (q (q (w 0x18405d80690212 0xcb40dd86090102 0x11a405183370666 0x46c08b80e70786) (w 0x9c09c84310536 0x10c402482688ebf 0x83c3be40498272 0x4e423684130596)) (q (w 0x2441c38349004e 0x18403482870532 0x12430480810ebe 0xa9408b811b01ce) (w 0x1cc421a843b053e 0x13540da829b0b16 0x28c19981bf0376 0x8f401381390862)))) (q (q (q (w 0x1d7e05d87708693 0x9a429e84b3061d 0xccc26a856907de 0x4e421880a309a6) (w 0x42c1da80670e0e 0x42404480910202 0xccc196806900c2 0x182401384690146)) (q (w 0x25ca259c75f0f1e 0x12cc54144d3823a 0x1d7c3c7860900d2 0x9c2348337065a) (w 0x14dc5368a80865b 0x1541698a710f62 0x13c179831b062e 0x1cc406b843b04c2))) (q (q (w 0x22415b838701e6 0x53c08a87f7011e 0x2401a80750092 0xccc0da832d00b6) (w 0x4e421884690146 0x134c33a823d0786 0x9c3568aab0692 0x28e18783ee8093)) (q (w 0xa1c14c894d1579 0x1ab40df81b50092 0x1302024caab047a 0x654392875f0616) (w 0x1d043de8a7702a6 0x8f402486d704e6 0x19c38384d51556 0x21a437c40498d5a)))))) (q (q (q (q (q (w 0x1c1c2188049029f 0x35a024c13900ce 0x12413880bd0e5a 0x10043bf875e832b) (w 0x12720dac04904de 0x1f244ad854d0486 0x155438e82d7037f 0xa1c0348109081e)) (q (w 0x1bbc349828284c3 0x98433a8081023a 0xccc0dd84d50c12 0x209439781390862) (w 0x1d443de803d050e 0x15c43ef87070e82 0x12401381b50dae 0x9e03381950d86))) (q (q (w 0xf3c3b182d70281 0x7f4001809f0152 0x17bc2d385c10bb6 0x3641f282c903c2) (w 0x1cbc0a9802700be 0xa243ef87510f7a 0x15c43a082310516 0x65436181b50dae)) (q (w 0x1240bf80670e0e 0x10c40338707029e 0x2ac2d140278272 0xdac1b0852e8093) (w 0x4e603a866280cf 0xf740a7c03f14bd 0x6320cac3b90e7a 0x28d20dac01b026e)))) (q (q (q (w 0x163c2c341bb88ae 0xb7446b83ca84c3 0xcb61ff85528533 0x1052181c30315d1) (w 0xee424043338646 0xd2622b8960866f 0x115c15b85910b11 0xf9636d87370a1e)) (q (w 0x2b9c21f8a6311e1 0xb741e544018be6 0xd6c4fd83250967 0x5745098a4e89ab) (w 0x6340f081688a6f 0x1040c445718312 0x19d62aa86d28c13 0x1a4e36d899b0e6d))) (q (q (w 0x50c0c581af02d1 0x15e20a1c571143a 0x159c2a946ad8546 0x17942ef81428d87) (w 0x62236bc5a10b52 0x1be60ae8a79143a 0x1c1e0c48a1d0315 0x1b1c35e81bb0d91)) (q (w 0x4ec125471d8d6a 0xffc0d447258516 0x16a4573857b0afa 0x1cb628c89248353) (w 0x1cbe1e78adb0799 0x50a398c98b0d89 0x17c430c85db0bce 0x154c12a87068e83))))) (q (q (q (q (w 0x176c2f681428e0f 0x12ea0a1c48f0c36 0xffc3a0448f9226 0x1b5c04e81430aa6) (w 0x177c1ff8706813b 0xd6c2d483250c36 0xc4c17d809d018e 0xfc1a183b905ea)) (q (w 0x50e2aa86be813b 0x16ac06547078d8e 0x1cf416c809c8e83 0x293a04ec3b907ba) (w 0xf3a3afc2d905ea 0xcdc1dc83cd013a 0x6a61ad81a8813b 0x154a19bc9ab0be5))) (q (q (w 0x21643ce477184ee 0x6c2e5477f912e 0x6c010818c8b97 0x83c30f8a628fab) (w 0x7ac0ca87d5042a 0xa8c2be8ab106ce 0x23541dc83dd0d1a 0x1ffe13686da8fbf)) (q (w 0x1f543a0c74111f5 0x1f7c3b7803f012a 0xfc04e809511aa 0x1f7e39e83b907ba) (w 0x205e03a805b009d 0x1c5c33c83490e65 0x84c10a85590e6e 0x1f7c20781950faa)))) (q (q (q (w 0x15643494349813a 0xd7c1b3852a8d27 0x210601f876e904b 0x216639e83b907ba) (w 0xf2c1ee8023029d 0x53e04e83b90e7a 0x225e097828b0495 0x92c0c682bd0fcd)) (q (w 0x1f9e00f80250492 0x6a245bc0ab116d 0xf3c44b83430fce 0x23ec145897e8353) (w 0x1f9e2d185a90be6 0x15ec1b385610649 0xaf42fc88bb8afa 0xd9c2ff48d7840e))) (q (q (w 0x23d62bd857d0ac2 0xc4c17d81690315 0x23d415285f30bce 0x1e5a46bc8d511ae) (w 0x4bc1b4875f054e 0x8c40638763026a 0xd0c39e83dd007e 0x1e5e1dc83cd079e)) (q (w 0xb4c3af8a5b13cd 0x244e05483b905ae 0x23543e181550fcd 0x1cf41dc83dd007e) (w 0x1f9e3ef80a90156 0x1b5e01182d70dad 0x1e5e3b181330f2d 0x222248cc4ff0af9)))))))) (q (q (q (q (q (q (q (w 0xa9c469492585ae 0x8c4097836891a7 0x1441ac4369826a 0xf7401f88d6929b) (w 0xf341e783430e7a 0x216411a82470772 0x6a246bc133025e 0x235c0d4c249046a)) (q (w 0xf3439e83dd007e 0xf7401f88b70772 0x1e5a46bc73d0772 0x1f9e3ef88d70fce) (w 0x15ea46bc075009d 0x15f24aac56304ea 0x229c0c58ae703d6 0x104430a877d0626))) (q (q (w 0x91c17a89550826 0x4cc0978859046a 0xee41e683cf07ba 0xf7401f83cd0352) (w 0xfc45b873d0772 0x6a639e83b907ba 0xd9c2848413031d 0x1ef42be88bb02aa)) (q (w 0x270432982a314ee 0xfc3ef81a90f2e 0x1f9c39e83b907ba 0x1e5e2aa87d08353) (w 0x1f7e261850f096d 0x1b4c38781bb0e45 0xfc099876e8fcf 0x7c3a0818c90b3)))) (q (q (q (w 0x216412482331082 0xee41ee83cf007e 0x15543f347418e7a 0x28bc1f287328fcf) (w 0xc4c18887290316 0x4d43f3871705f6 0xbd42f843e5840e 0x21061a184150c4a)) (q (w 0x154c2f982fb0c2d 0xa2442083ff07ca 0xf9609781350772 0xbd417d86150c39) (w 0x185c30a86c28c2f 0xf94123485985ea 0xf3c3a082350492 0x2741dc83dd079a))) (q (q (w 0x109c38743e58352 0xd261a487068e83 0x1b5e17d83130dad 0xf92199c31f0665) (w 0xee41ee803f116e 0xcfc4d749558e7a 0xc742b88213042a 0x65400d80210faa)) (q (w 0xbd417d86d70796 0x2543b745718772 0x25ce1ee803f0daf 0xfc1f280950ae1) (w 0x255439e83b907ba 0x1d7c30e832c87cb 0xf341e781350686 0xbec1dc82310ec6))))) (q (q (q (q (w 0x25560c1831c8ae3 0x105414e833f0f7a 0x296c2a983ff0c72 0x18b411883b9026a) (w 0x5542f949798792 0x7a40f84999830e 0x48447d82a102aa 0x154c169875f0aca)) (q (w 0x15c44bc8a5b0796 0xee417a82fb0a0e 0x8c41ad86530b52 0x26d2283c12f026a) (w 0x9dc31c456582ba 0x4cc3b149ab87fe 0x16a42b849af8156 0xc4c43b4571935e))) (q (q (w 0x25e410a83cb058a 0xd6c1dc85070486 0x31c0648571135e 0xa2447d89988a0f) (w 0x15c611882450516 0x26bc2d485a30a0e 0x1ef2283c0c70192 0x9ec2a948778306)) (q (w 0x65404e497984b2 0x1cf41dc83dd0a0e 0xf2a4ccc1a907ca 0x2744cc80230692) (w 0x6a439e83dd0a0e 0xe921a4c3b907ca 0x138432286230426 0xbd418e85290392)))) (q (q (q (w 0xf2c1a488ad119a 0x6c01180210faa 0xf74283809d1332 0x6a41dc83e50e7a) (w 0x8fc14488588693 0x63423984111272 0xfc189831105a6 0x27ea11fc3b907ba)) (q (w 0xf2c1f2c3cf1382 0xbd439e803f047e 0x24e211fc3b907ba 0xfc18884770586) (w 0xbd401f83b907ca 0xf944e583ca87cb 0x1dc412343e58772 0x185c3af823510b2))) (q (q (w 0x27041e785078772 0xee4208841313f6 0xf9411f452985ea 0x6a41dc873d07ba) (w 0x1554363423f8692 0x154c13b8a5087cb 0x216430b861508e2 0x1a4c12a82f5063a)) (q (w 0x6241ee81530e0e 0x1cf40ca801b0042 0x104c20881a90772 0x8fc04e83c90692) (w 0x6a411f814e8353 0x168c2b8876e829f 0xee41ee803f0b52 0x120405580a90e7a)))))) (q (q (q (q (q (w 0x6a60a781350772 0x21c413e82c308ed 0x17242f1816904ae 0x22bc468835f0c82) (w 0x7240f0803f1156 0x153c2a3848d042a 0x6d44d388ad0312 0x104c0ca801b0042)) (q (w 0x2740a783490822 0xee41ee873d0352 0xf2c170819482d3 0x6a404e814f02d2) (w 0x163438a409d8772 0xe1c233414f8b1e 0x16444b084870cf2 0x1f9c38b873302d3))) (q (q (w 0x656207843107b6 0xf840d4c2fd0a0d 0xd0c4af8195047f 0x6561dc83cf079a) (w 0x1c7c1a4c58d1165 0x19e2283c5550da6 0xc6a2e4c07508ce 0x172432680bb129a)) (q (w 0xadc08b811b01ce 0xf0c1ed85070db6 0x11ac234843107ae 0xd0c4af8195047e) (w 0x6561dc83cf079a 0x1cdc11fc5550e45 0x141a0cac1950b93 0xbf43af45e38862)))) (q (q (q (w 0xe0c2c5461785a6 0x164445946238236 0x18452346938862 0x144021831b0c9a) (w 0xf0c30b83f701b2 0x10e053871707ae 0x27ec4e082fd10f9 0x46c07380430796)) (q (w 0x10dc21982b7022e 0x1b6c39986930e2e 0x2a421883b90bc6 0x10e2e4809d032a) (w 0x191421b862b0665 0x225c46684e11152 0xee41e6866912be 0x22cc3684195826a))) (q (q (w 0x178e01d86088b93 0x18261dc814f1249 0x29f445989650da9 0x222416e8a610b46) (w 0x1d7e21883b90b1a 0x246c21680730211 0x14641c182910382 0x162c07580e913a6)) (q (w 0x1b6415b81170236 0x10c4304875f0d2a 0x9c05480ab014e 0x62601b81888c13) (w 0x22a23afc49110cd 0x1a0c35b88cd0516 0x10dc219875f0796 0x1b6c39986930e2e))))) (q (q (q (q (w 0x65409a83b90c12 0x1bb44444609813a 0x622349c4910b26 0x6262f183e1007a) (w 0x1c6421b843309aa 0x182439b87350d26 0x4d40ca80ab0152 0x10e04e83b90086)) (q (w 0xc6c12181930749 0x188430b80530312 0xc9430a85f51382 0x47a0c9c0a90772) (w 0x2b9c16282c70426 0x64a1d2c12f0486 0x1554338419385a6 0x274218884f12c6))) (q (q (w 0x13561dc83cb081e 0xf0c26a894d0639 0xf2c2ff833f07ae 0x10fc39780a70326) (w 0x10c04e8439087a 0xacc11644d58772 0x23c045811b03a6 0x14433b83a900f2)) (q (w 0xcfc48d831d109e 0x64c1e585ff0676 0x1b6421381d701d6 0x10c426a86950e2a) (w 0x10f421f872f014e 0xee4021809d0872 0x83c20041d3804e 0xe940a98187040e)))) (q (q (q (w 0x174c32984c3097a 0xd6c2d185a90e52 0x14c17982fb0b3a 0x1ccc21c831d062e) (w 0x64c1e585ff067e 0x2ac05481d30e42 0x10f421c83b90e5e 0x64e021809d087e)) (q (w 0xd6c19288cd0965 0x6540c480ab0152 0x10f421f8193026a 0x10e04e83b90086) (w 0x14c40c9c46b0bfd 0x257c44b834310fe 0x85403383cd079e 0x74e1a28530832b))) (q (q (w 0x1c62116c9e90bfd 0xf43b744018b92 0xc54188818b07c2 0x19c1fd822c89ab) (w 0x13d426a898a845b 0x1b6c15b82150b16 0x8b41e587e70e6e 0x2ac10a84310772)) (q (w 0x74c19244d58152 0xd1443f41d3871e 0x90c165846f0a62 0x74c4e08189025e) (w 0xee40ca821500ce 0x90c0c445c98866 0x27ec23689c10596 0x85403385c90796))))))) (q (q (q (q (q (q (w 0xb122e4c3b9032a 0x15d41a2887f0516 0x854033898b0a62 0x27041d28188868b) (w 0xcf419286150bb2 0x13541e5843d068a 0x19c0ca85c9045a 0x10c04e83b9042a)) (q (w 0x26ec11a835a8087 0xf3c334824905c2 0x2a520cac135079a 0x654170823506ca) (w 0x4d41dc83cf0492 0xfec5308414832b 0x18b416b83cb119a 0x2ac05489c10b46))) (q (q (w 0x10c09a8189032a 0x1672021c09d0772 0x210431283e1018e 0x2820cac343082a) (w 0x31c1f04345818e 0x29842d181a909ab 0x257c1a181950872 0x27544d783cd079e)) (q (w 0xc6a0cac3b90462 0xd941b0829d10ee 0x100c31b84430c72 0x159430d8553074a) (w 0x16a44e08571025e 0x2a42ce85d30b46 0xee411889d5032a 0x9ec31c41a9935e)))) (q (q (q (w 0x1ef4257861b0aa6 0x15cc4ff427b8462 0xe9612e825b02ba 0x6a602181a90139) (w 0x29844fd82d30795 0x27042d181a9086e 0x26bc04e81950152 0x10c1dc823113aa)) (q (w 0x23341fd8414832b 0x18b409a83b90f92 0x27ec25941a99382 0x168c0d4843714c2) (w 0x4d43b180a91382 0x8c44d789d5032a 0x10e04e83b90086 0xf820cac50f14e5))) (q (q (w 0xc942e183650196 0x2ac1dc89c1000e 0x57425740078152 0x1af42c986c48353) (w 0x1b1c2ae87208967 0x15c642786648acb 0x172636885930db1 0x22022e9c5191405)) (q (w 0x262c39945e3818e 0xd841b581690c13 0x10c439b8a1106ca 0x1f5450b41698e2e) (w 0x6c18e4621842a 0x18e602181428c4b 0x13d42a788c90b11 0x1a4e0ae81a9095a))))) (q (q (q (q (w 0x17ba31cc5590c71 0x285c32487d5041e 0x56c0aa86210a12 0x96c12f874b046e) (w 0x18e42b246218546 0x9c0e045658086 0xa4601382908383 0xaba147c027051d)) (q (w 0x9c43242af804e 0x1b9601386e48c73 0x4a006c0270019 0x9c00b4013804e) (w 0x1d7e0138908802f 0x27123b8c0271255 0x9c4db4859804e 0x9e01381d690cb))) (q (q (w 0x15920ebc33f062d 0x8dc4bc456582fe 0x284c2e580ac90e3 0x212404a80ac90ef) (w 0x21f601183250b7a 0x17ca440c00d0cbd 0xa842fb48899516 0x23261dc87c89157)) (q (w 0xb5c2b249098aca 0xa644d385369237 0xee4246890514fa 0x13d439845378aca) (w 0xadc459858b0b1a 0x11ac2ac86b50d92 0x10c40218a0f1212 0x24ae0bf809d0872)))) (q (q (q (w 0x6d60da88af1159 0x127c146c1cf0519 0xc742f18183053a 0x28544c581b5015a) (w 0x294448d83cf10ee 0x16f430186450ca2 0x11b420989fb0c2a 0x24ac29b890908d6)) (q (w 0xee421b84390866 0x5fc2b28043013a 0x5fc0218a0e836b 0x3400b86588b7b) (w 0x884288883c90ef 0x13dc4c5451182ee 0x1c742ac85bc907b 0x16f60bf81b50086))) (q (q (w 0x2f438ec9f301ad 0xfec2ff82dd11da 0x159402186c70ffe 0x27421f8909036a) (w 0x1564456c5bd02fe 0x1b144b18570915f 0xb7447683471592 0x22bc35e840f0bfe)) (q (w 0xfec2de843f115a 0x27421880431212 0x15c60da817f0aca 0x18c22dec0170c99) (w 0x110c150829d0362 0xf3c2a78a2904b6 0xb7414c81370262 0x10c1dc85ff119a)))))) (q (q (q (w 0xfec2b881b50aca 0x5a216ec17f013a 0x103c1fd82dd063e 0x5a60da809d1212) (w 0x3400b80130cb5 0x22b62ac86bc85bb 0x1cc2457c55902d1 0x280c1c384f50a1e)) (q (w 0x1b24360858f090e 0xfec29b88ad115e 0x10c0b48909081e 0x6d40bf809d0862) (w 0x8446641698ae2 0xf3c31085ff1452 0x1a342f1891b0796 0x5a421e843f0546))) (q (w 0x2741dc81b50ae2 0x10e2b2817f0086 0x270404ec23113a9 0x5c009888082d3) (w 0x52427484a0836b 0x4e98992 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1927051767851252924138447939215366),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(19,999920074428203156),(20,21103786597938932179741861096685101062),(23,990910679573037204),(24,626464158473250091408106291333),(33,5839167529),(36,14647097629632178044934),(51,62128782958640),(78,391858251249393671),(81,1035949974515990662),(91,1482899),(113,216060074876946),(118,122060556427411),(124,122060622905485),(144,16617114660564635238629881849370001412),(145,10847144907794660253702),(146,14499402080404399087634),(147,101167352111273),(156,756683361539653648),(159,88255311515560969450618884),(160,10773348923201055662084),(161,139100301328436),(167,1157565308946219104),(168,1026919682631049348),(178,10846928735012546469894),(179,2576145824339438990847552293847044),(180,123615875171915710570340373),(189,819750800968704134),(190,1035923583082487942),(194,279256165937225769),(196,391858250309730311),(199,572019281593335895),(201,3505300258253619970124),(202,1148550411634647206),(203,279808000370424894123485380652),(206,25994192765705135744663556),(207,118757189099655),(210,34156176249234388490338350),(212,495452588557656105),(216,220455974060076),(218,981897982156111924),(221,140204712927415),(223,3726656680788855595061),(224,102266259734690),(233,123314603001751481291939888),(235,51132458647620),(236,130306893258900),(237,247606143699950350403966746630),(244,30239925592079),(249,1035925232349929606),(251,68009752131198894115766408),(253,122058140213423),(254,10256777048639016419346),(277,126457663250575),(278,508959540827103280),(279,123709353820308),(285,55528894382125),(287,139654956302436),(295,8781695141197050732597),(304,1148557008301703358),(309,104465887043753),(316,155037179830299),(317,67793183641017804737624870558896660518),(320,1135011022027194523),(321,1144036363358027918),(322,12752224443),(326,1423197409726906420),(327,103915996954786),(328,139100905914530),(329,55531042111558),(332,454917444139106381),(343,1148522920622260386),(358,125358554259588),(359,896305396087570564),(366,1035947774888738918),(373,125358554316997),(374,116561924366468),(375,125358017388676),(376,77380587588826833874288788),(385,463926292795531271),(390,117661570228358),(391,126457663250566),(402,224306412503116),(404,923326993851793540),(406,441403896880578610),(407,932334193106534532),(409,191321466445903),(410,986377388634980484),(411,30829748465705265861550086),(412,119860593524899),(416,7010591510953762545734),(418,26297162090371741957390355),(420,1148557009375445175),(425,66800715437450194964250757),(428,1008923978503454856),(429,224851335888900),(436,2576009637333004807194080471728132),(438,6936804533563641110676),(439,55531914567716),(444,14497276111),(445,131407277514886),(455,1837530776884428881),(461,436895898266763281),(466,8275537585286510760625446454632470),(498,15369404468),(499,1148536666665377990),(512,9445741894110068604982),(517,9371954918370892693659),(563,43985163067409),(576,55531042127892),(583,70126220825214540153864254),(587,34155881006742070077235208),(589,572019281995948094),(601,9482765963555997745204),(607,9408924972660920205478),(613,17114521798),(615,8855509140198292521126),(617,53330475032593),(618,391858252256043027),(627,8892375604549394137252),(628,1085493417432424617),(633,1144045712428294318),(643,9408979010350903754806),(648,1085494516071653521),(654,1144046262788341934),(655,1080995317645164718),(656,1144046262788087982),(657,1144045712428351662),(660,2555831227387850161384702540685318),(668,463909248687333417),(671,5152328797761643523430703074508974),(691,1819523526945357882),(703,4685968447312394502206),(704,1035946675981107348),(718,213856219611140),(719,38387896282777701094899756),(720,216055242866692),(721,218254266122244),(722,414377898519330836),(723,213858904293420),(724,222652312633348),(725,3318039),(726,486444290798026772),(727,486444291267928132),(729,3350793),(730,1008923978503749768),(732,3219733),(733,3252501),(734,9298140911131769749636),(735,3186967),(738,16979230772),(739,3350807),(740,9482765964655509372982),(741,22542538678277),(743,3318043),(744,3350811),(745,9408979015306290380975),(748,3350817),(750,3252517),(752,3350821),(753,47832917008403),(755,3252519),(756,3285287),(758,3350823),(759,216057927548972),(760,213861052039244),(761,217707194990636),(762,216060075294796),(763,222105241501740),(764,224854020571180),(766,56630687752199),(767,432396697558696012),(768,274751466596843564),(769,3350845),(770,4648863265240792809516),(771,3350847),(772,1135039054875328553),(773,3252549),(775,3252551),(776,3318087),(777,179771359150084),(778,222657145061452),(779,3320805793169309999122),(780,217709342736460),(781,224307217989731),(782,222108194734179),(783,201764276387884),(785,140202632405182),(786,43985028685829),(788,55530706542662),(789,3318109),(793,3318111),(794,756685010740740136),(796,9445881505701738938530),(797,3285359),(798,1026900988382969956),(799,954843394345042004),(806,138548264091780),(807,1143994578694602878),(810,1080944183911415920),(811,963850593599782998),(812,819735405523927094),(813,1035908187637710950),(814,1008886589873487968),(815,810728206269186100),(816,54429382639636),(820,486444288650321940),(826,139100435546166),(833,486444289657053225),(834,1153045214430691535),(841,77380661294669605875671081),(843,67707742059747063718666325),(848,454900949786730532),(854,69827176546359),(859,454900949786730537),(865,122106156801986368461291570),(869,18135842856281024290144260),(875,243207025671061508),(879,18135842856281025699545094),(880,1040457421293019305),(881,32989040254996),(882,1148519072331563170),(883,1035926876180766772),(884,1787980734951243780),(885,8855473082259450224692),(886,1144039658134085701),(887,62126567981073),(892,722988116472113698553806782468),(899,12080414772),(905,572013783833829438),(910,101165002522692),(914,55528894341140),(918,140754603008175),(919,3542180232853445001236),(924,56631157776466),(925,55531511914532),(926,51682885672982),(927,69825297276990),(928,1139536064882180192),(929,56631157776406),(930,454896551270432809),(931,131401304367238),(932,572024230469492798),(933,572017629976780822),(934,69825297047574),(935,454910295165706260),(936,34088551882774),(937,50583374045204),(938,103366240919692),(939,60480052568134),(940,192970331111500),(941,977373484559269928),(942,140200082071718),(943,1026940575633998021),(944,17114267831),(945,30240126828564),(946,1843415),(947,572017632124526614),(948,47834460618772),(949,69827176415287),(950,1040449722765156487),(951,243207025469734916),(952,631422266524079377970911060130),(953,12349513864),(954,30240126607365),(955,12818186272),(956,9445872508951536042172),(957,1013428677709955220),(958,3320765255823988736044),(959,6789226047683496304734),(960,860283745827127432),(961,17114530007),(962,9999908916),(963,101708449873960),(964,1842001935952134150),(965,1153060609002676412),(966,69822679744544),(967,1212563),(968,1745043),(969,56631627382820),(970,1153060607592603709),(971,1139510766987681846),(972,46733808001044),(973,1153060607929024720),(974,572019281996005438),(975,17114259637),(976,572019281996062790),(977,12349530275),(978,69822679760934),(979,9371954913422083604622),(980,45633759518740),(981,38085295888482371839295534),(982,33854018585810625662386222),(983,104465886945446),(984,3136320334185749331972),(985,463926290647785513),(986,32989040255012),(987,572010484829143110),(988,53332488618001),(989,16980336855),(990,34088551882790),(991,454892702644117542),(992,51682885673030),(993,69822679785510),(994,454917442998018089),(995,508960090515308561),(996,55531511914578),(997,14899724475),(998,1026919676791791668),(999,140203706269879),(1000,1026920776303419446),(1001,11878776864),(1002,26391030702085),(1003,53332488224785),(1004,67623992074260),(1005,495452588020785190),(1006,17114562779),(1007,1148550411634647238),(1008,508962286787174438),(1009,8228040575630760312968),(1010,990895282047819909),(1011,1139479981668958262),(1012,436895898602676292),(1013,67627347927078),(1014,120958896734355),(1015,936843841591451784),(1016,936845491127328910),(1017,8892267487367984693388),(1018,140203706269883),(1019,72543814246061062355009672),(1020,114358941237381),(1021,120960977436820),(1022,12751888526),(1023,138550881722422),(1024,4649007398023202455628),(1025,32988100558865),(1026,990910679572062229),(1027,8302025743849005637831),(1028,62128917086216),(1029,9445818464106941358256),(1030,60480052420678),(1031,495452589698629654),(1032,936845491261546632),(1033,572024230469492830),(1034,990895283725566097),(1035,108862792409223),(1036,140754602959038),(1037,3394583758416468148230),(1038,1328595429071634469),(1039,38387490413869084560539692),(1040,55617339674526364237086783),(1041,508960089911697440),(1042,62129655373895),(1043,572019281995808830),(1044,8412525992279229759508),(1045,8412525993378942713876),(1046,1153045214162247888),(1047,9445818456959042117839),(1048,130857387212871),(1049,127004733988935),(1050,69825901322327),(1051,103366442524836),(1052,62126970511368),(1053,62126970707985),(1054,572019281995890729),(1055,56631627538470),(1056,3542193746401441669189),(1057,120958897053844),(1058,56631157776422),(1059,8855473099851636269140),(1060,56630687973398),(1061,9445872500154570481852),(1062,1085494519158849702),(1063,43985028849681),(1064,62129655119889),(1065,122058542801041),(1066,140202833805527),(1067,140204713033953),(1068,9445881514498435940514),(1069,572019282331623472),(1070,140202632265839),(1071,140202631618623),(1072,56631627399206),(1073,1135039057156775977),(1074,633901773564598946092073427106),(1075,138553766617157),(1076,14899929301),(1077,14430027871),(1078,382843355748802580),(1079,69825498669118),(1080,441397847418920998),(1081,508967237811044429),(1082,495452590638030889),(1083,8043708269823003770934),(1084,140754602025055),(1085,62126433837088),(1086,2089311044680355616084878648836117),(1087,4021840617514677665836),(1089,53332421550148),(1090,572010485097603104),(1091,140754602877118),(1092,302088200883751101919889047596),(1093,45633893752854),(1094,140203706212542),(1095,122058542555271),(1096,418884249006489676),(1097,427893097528672332),(1098,463924642386993193),(1099,29140078370836),(1100,69822679752751),(1101,2576145823432560136173995950456876),(1102,247725470047715335),(1103,792728651904909447),(1104,1134987380178149508),(1105,62129789739056),(1106,69827176046639),(1107,69825296998447),(1108,4132561614353581309996),(1109,1819488887966720044),(1112,1148557009375576286),(1113,140754602934455),(1114,1148557009375445182),(1115,3136189716049103593478),(1116,247725470584791078),(1117,15053115172981817532478),(1118,56631425687559),(1119,59380540940324),(1120,30528771529027799841030148),(1121,56631426277455),(1122,140754602877111),(1123,138553432137854),(1124,55531511930965),(1125,59380540940356),(1126,55531578957860),(1127,61028264697864),(1128,33853944681723146380099628),(1129,69825297080375),(1130,8523595835),(1131,891803995416363143),(1132,1482836),(1133,56631627014151),(1134,1148557009375387838),(1135,572024229395554336),(1136,1004420926618452022),(1137,53331616120840),(1138,1026940575633997924),(1139,9408974511706595901630),(1140,53332622827552),(1141,118761684983879),(1142,55531042119757),(1143,14610325770565971460142),(1144,69826370846779),(1145,1085481321462112396),(1146,38386936971016125895204926),(1147,15053047628335000698926),(1148,30830929201458765682499590),(1149,222105241526313),(1150,69822209974304),(1151,981902380337037398),(1152,38386863166017186210103340),(1153,50583642480708),(1154,463926292258414633),(1155,105011884048467),(1157,140754602934447),(1158,1824027674583752780),(1159,1783495277937418316),(1160,1004420928631717972),(1161,2576081446922891215255984782090246),(1162,1080987069898653895),(1163,53332622442513),(1164,572019281391763503),(1166,1139523418284261516),(1167,9445881515601102094542),(1168,990904630581035153),(1169,1085481871150817420),(1170,77380586962747861326274601),(1171,792713258406576263),(1172,53331616104480),(1174,463924644199129120),(1175,56628540227631),(1176,463901001544548359),(1177,56631426162767),(1178,14462814868921438027822),(1179,77077913394052657503928489),(1180,28110661563314022130049030),(1181,7584186385),(1182,1080956276793737233),(1183,55531042029576),(1184,126457663250599),(1185,62128917299232),(1186,126458334470278),(1187,118759605018759),(1188,62129319985231),(1189,936845491127328904),(1191,62128917299292),(1192,12349218949),(1193,9445818464103182475345),(1194,360325356336767013),(1195,572019281391935567),(1196,4132561614353581309989),(1197,55531511914516),(1198,436899747497435168),(1199,52232909922324),(1202,1153061708514517214),(1203,17114521813),(1204,1013431976714764369),(1205,860257354729111639),(1206,9445881516150522241214),(1207,1153061708313141438),(1208,101166412365969),(1209,28412966863737468869582852),(1210,999917878962151559),(1211,81917643235378),(1213,1153061707440685264),(1214,200664764760108),(1215,69823015346224),(1216,990904630581084305),(1217,1013431976446263501),(1218,69822679760918),(1219,69822679785494),(1220,7584202769),(1221,62129789599785),(1222,1085480221950484616),(1223,128108541542441),(1224,12282282047),(1225,62128917037073),(1226,14698610903),(1227,130299711848496),(1229,17114259622),(1230,9335137994716412084412),(1231,13503584177088541343783),(1232,1153061707843379407),(1233,127005942538409),(1234,118761685328007),(1235,454917444138770437),(1236,67623992123440),(1237,1837537925454864445),(1238,122059146903687),(1239,382836208453361669),(1240,981901280825409620),(1241,116558232862804),(1242,255032272667680624427061526532),(1244,47834460635158),(1245,1837528577726980174),(1246,38386715538020300621275180),(1247,88859848212345678522023942),(1248,1842018980395655174),(1249,140204712927422),(1251,999917878961578119),(1252,1008923978503749780),(1254,3579091739247999860805),(1255,123709958054086),(1256,1035920832222511120),(1257,131957436235919),(1259,1405084437868432473283262590027107037763125252),(1261,140754602876991),(1262,1148557009375518910),(1263,99517144924305),(1264,101166412365959),(1265,1008887689518964821),(1266,936844941103079560),(1269,114905475432480),(1270,15503646889),(1272,9445818460806795092077),(1274,1008923978503725225),(1275,100616656552071),(1276,454893802491289620),(1277,1837521980522930254),(1278,463926291520200745),(1279,15053092659383337893938),(1280,454892702778163205),(1281,1148557009174143198),(1282,463901001544704022),(1283,250093207523088300872695193606),(1284,463901001477644326),(1285,60480052543575),(1286,60480052568151),(1287,138546921259060),(1288,4649011904371877331020),(1289,47832447107091),(1290,13503584176538181550119),(1291,234198726703366148),(1292,8265105231902517043348),(1293,47834460708872),(1295,14315123789751604518916),(1296,118759605313683),(1297,131951059804241),(1298,1148544913472209071),(1299,13429734144349726933060),(1300,3209981195393813356548),(1301,1153045214564843725),(1302,1153054010859307213),(1303,62127776063527),(1304,34156213138218936416452684),(1305,69826371084375),(1308,30829305680793252013326340),(1309,138550881624118),(1310,2140029502323630850052),(1312,1071983720276615337),(1313,8412679160296561352741),(1314,6789194545579406164113),(1315,138548129570897),(1316,30224768984008543076139012),(1317,572017632325853246),(1318,1008926177124515936),(1319,3320765255821304053764),(1321,463926292795285545),(1322,454892702778335252),(1323,3984951630218375176245),(1324,69824827506767),(1326,454896551270432813),(1327,234199826416320516),(1328,1783478785128718412),(1330,27203967239140392348729348),(1331,130857386434599),(1332,1153060608667295932),(1333,56631426146372),(1335,117661570228361),(1338,454892702644117512),(1339,463904850171043881),(1340,463901001410486280),(1350,12349145221),(1351,423386199232012307),(1355,53331481591816),(1356,454917444944371744),(1357,109408185655376),(1359,17114259625),(1360,15101255878),(1361,1004359347591372841),(1363,224854221955118),(1367,8523726907),(1368,572008833883758630),(1369,14899372174),(1370,463926292661051433),(1371,549493036112338963),(1372,454910295165779973),(1375,143617668984422448746939432964),(1376,387322213545590788),(1379,62129655521321),(1380,62129655382057),(1381,62126568210473),(1382,14647106637931078631428),(1383,1783460090746355756),(1384,2287666511357753499685),(1386,62126568210477),(1387,508967236401504301),(1389,432396697558696005),(1390,436895898468458528),(1391,8191349761011444990088),(1392,30829748429675369062522886),(1393,6375989316),(1395,222109872152620)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570439,get4 s2570439 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570439 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b617680630359 0xbb618f83210885 0x14de00680170c69 0xbc22b2c2b90381) (w 0x15ac2aa8a030a66 0xee40b442f1890e 0x15c645e89be82d3 0x284c150887d0245)) (q (w 0x179c05680050bc6 0x10cc21b8a610b76 0x5a436346218046 0xc943b087530db6) (w 0xf2c2198437067a 0x5a4310433d8772 0x10cc21b83251476 0xee41e587530d62))) (q (q (w 0x1ac2310c2d30086 0xf0c50c468d8086 0x1d4c053846907ae 0x25c433c468d8d1a) (w 0x29c19e8479023a 0x10c3a9868d0d62 0xee431083ca867b 0x286a19ec737067a)) (q (w 0x219a310c0d700a2 0xee41e5868d8aba 0x3400985bc8e63 0x76c0e282c48b7b) (w 0x58430e487d848a 0xa2c2b385f30aa6 0x9ec12b887d0512 0xdac1f088670922)))) (q (q (q (w 0x10c1dc8a1106ca 0x8c417685a90b46 0x1294091427b8c6e 0x96c12e82a105db) (w 0x214428544a587b6 0x95c16584af023e 0x76c43e81c5039a 0x17da0edc231048a)) (q (w 0x76c2b3c2890516 0x219c248861d125e 0x100c2a984a507c2 0x175c2f5827b0646) (w 0x8c432985a30b52 0x1b1c0548169013a 0x8c19e80430db6 0xee439883cd0796))) (q (q (w 0x9ee51d876083b7 0x76c12886b10e6e 0x139425041db8086 0xa7436143238992) (w 0x2642f183e1094a 0xcf60568a29000a 0x2892252c9d30235 0x2c32c45d78572)) (q (w 0x1bc32c46c3802a 0x41407480e70382 0x278a361c6c30212 0x1e5c1e5473180ca) (w 0x5a419e48818772 0x185419285bb0bce 0x10cc21b83b914c2 0x8c02182d30b77))))) (q (q (q (q (w 0x22041dc83cd0796 0x242c148488183b6 0x1d042c788ad85e2 0x10c4464870f0d1e) (w 0x76c1dc83cd014e 0x86402c47419102 0x220602180671436 0x22b2457c90b0c71)) (q (w 0x15543a048ad884e 0x1f2411f474183b6 0x1d060ed83b90e82 0x22cc2c68a9f0d5d) (w 0x9443c387609193 0x34034891c9213 0x9bc33e86350522 0xe0c10087471392))) (q (q (w 0x4c19d80068e8f 0x39c0758747006a 0x29c12883d70786 0x45c08d858b0706) (w 0x10cc2348431056e 0x10c3a989091237 0x15ac20f8a4c9213 0x144c14884ed0f16)) (q (w 0x53c3458715055e 0x2a7c353414f856a 0x76c48481bb0086 0x11a44e449098e82) (w 0x39c327491d84de 0x27dc06b802700c6 0x29c48e8719084e 0x1acc34d826f079a)))) (q (q (q (w 0xf0c0ed87411212 0x10c402183b907ae 0x1d0600d880883b7 0x275a484c9f50d61) (w 0x1564484492b853a 0x11a402183d70786 0x25362ac8a0e9213 0x17a41e786250679)) (q (w 0x18bc31886330b72 0x2844221833f0686 0x76c1fd80430772 0x1a9a19ec909129a) (w 0xf2418b45b99432 0x4c00686348bd3 0x1abc2c88a2d0c5f 0xb642d085b11102))) (q (q (w 0x39c07585e90ed2 0x10c4021867d004e 0x3241b0835d081e 0x17a61b289b9018e) (w 0x16e42f482710c41 0x10c1eb83c3017a 0x253448481db067a 0xabc147836c867b)) (q (w 0x9ae05e826b056a 0xa32157c2190459 0x1bbc1658531053a 0x874044428d8432) (w 0x8e449585e2856b 0xb8436085a3091a 0x1b14383858d12ca 0x8e61dc83cf0d8e)))))) (q (q (q (q (q (w 0x3cc14d87d30111 0x199403a81150236 0xd402f8239051a 0x29c05880bb0cbe) (w 0x1864236846b0862 0x27ec30183fb0826 0xcf4021869d086e 0x18c1ac436d83b6)) (q (w 0x10c34e83d70786 0xd6619e86bd06da 0x16ec01087930d81 0x8e42c689650792) (w 0x10dc30c86c50e0e 0x1b1c02183fb0826 0x39c1ac865f006a 0xdb42078431004e))) (q (q (w 0xcf435e81db0cfe 0xa4440a81c08473 0x199403a811b0572 0xd6432f8239051a) (w 0xdb401380e901ce 0x11ac23689fb0c06 0x103c21886bd086e 0xcf4363867f03b6)) (q (w 0xa362c7890a8473 0xd662c7829105e1 0xd6405385551055 0x1b1c11c828d06db) (w 0x19fc0ed840f0862 0x5cc4e94239867a 0xbcc37086e6851b 0x10c54f869c8b73)))) (q (q (q (w 0x8e619e82390d6a 0xcf605880bb0cb9 0x87e10f82250381 0x168c2f182790689) (w 0x5a412483cf004a 0x17441dc809d0462 0x1a0414886c282d3 0x1b54181867484f3)) (q (w 0xd436d82790bae 0x9d40f782aa8607 0x86437782cb0a5e 0x9ee13d86b084eb) (w 0x270418180431236 0x104c30c8169014e 0x8e41fd843713f6 0xaae21881db081e))) (q (q (w 0x91c246828913ad 0x168c4b282350daa 0x141c36c82e10b1a 0x1a7a1a2c6db079e) (w 0x702283c0430e62 0x41403585bb81d2 0x199a2f4c2910212 0xaac1a282750a0e)) (q (w 0x11b430383b90862 0x104c30c816908d6 0xfec11c843713f6 0x88c044450783b6) (w 0x3a407982b90382 0x196403a81150236 0x19428380b10176 0xee41a282750cce))))) (q (q (q (q (w 0x181c236846b0862 0x10c34f86810556 0x27ec209861902d2 0x8e40ed83fb086e) (w 0x2c405d86588557 0x10c415580350606 0x104c30c8169081e 0xfec11c843713f6)) (q (w 0x4e43a342ab83b6 0x162c13a80e701d6 0xadc46480270236 0xf5c1e18a9f0cfa) (w 0x181c236846b081e 0x18640b482ab04f6 0x8e421b89fb0826 0x10c21881db07f6))) (q (q (w 0x1d413a86628273 0xadc2c6811b0d5e 0x162a13ac6351166 0x16343ae811b051a) (w 0x9bc459828d856e 0x4e405880bb04ea 0x181c236846b04f6 0x18640b480430556)) (q (w 0xfec21b89fb0826 0x4e611c843103b6 0x1b44137828d0801 0x1c5c02186a70862) (w 0x27041e742758272 0x284422183430c6e 0x5a4313428d87f6 0xfec14683330c5a)))) (q (q (q (w 0x9d4155c3b9013a 0x4e611c81db0272 0xa3213ac5db0281 0x2b8c18e83170076) (w 0xc0e3cb86da851b 0xbec1ac85d30da9 0xc0c1e78317014e 0x1b6c2c78487070e)) (q (w 0x103c21883b90d02 0x9ea181c1db0272 0x4e402183030376 0x1ac40dd869e84f7) (w 0xbb42a943038086 0x11a415581da85db 0x4e611c827b0272 0x8e615982ad0381))) (q (q (w 0x193c13dc05f0b69 0x11a448e80bb0162 0x1b7413783d70786 0xd1609c80430d66) (w 0x4e4200c5590e6d 0xcfc1a1828c8887 0xd141dc83fb1422 0x76c09c84430d92)) (q (w 0x180e2aa86ec8a0f 0x141c1b08345051a 0x4e439b84430d92 0x1b22146c3b903b6) (w 0x27ec530816913ea 0xf0c23484370826 0x1acc0ed83fb07ae 0x5a614681390086))))))) (q (q (q (q (q (q (w 0x5a422182ab0d91 0x4e60ed8139051a 0xf2a0b4c2d70a51 0x154a0edc3b9139a) (w 0xa361ad84951356 0x14a417a8169140d 0x280414641698772 0xa361e78249048e)) (q (w 0x1a6436d826b0d8d 0x1a72135c7870d62 0xf5c4fa42ab8ab2 0x5c43ae434588d2) (w 0x272405d80b10cbe 0xf5c1e183450d6a 0x1e1c13582ab08d2 0x1ac44fa86c684d7))) (q (q (w 0x11a44fa434587ae 0x141e07581148887 0x1b02294c617079d 0x127c24684d710ca) (w 0xf2450b8021093a 0x1554414867f081e 0xfc36287070b1a 0x110c06383b907ba)) (q (w 0x9ac23483450556 0x4e439e81db0086 0x13a155c3c307ae 0x285a0b6c16d00f6) (w 0xf7401f83c90e82 0x76c13580c70772 0xaac294873d0086 0x31c20883b907ba)))) (q (q (q (w 0x4e439e81db04d6 0x4743e3426b8086 0xd1601f88b68557 0x14a61dc844387ba) (w 0xf7439e803f02d1 0x4e40ed826b0772 0x181e073802684d7 0xf5c1e189f50d4d)) (q (w 0x195422b86068c43 0xc741c3897a8c4f 0x18c02886270b22 0x1a42313c0d700be) (w 0x164422b82fb12ca 0x1dda313c6270d2a 0x39c32f4631840a 0x35c013806300be))) (q (q (w 0x10c31046338cfe 0x1a7e2ac86b08c43 0x1b0e2c785910e65 0xf2c383c5590d19) (w 0x1f323a0c3b90e63 0xee41e587478aaa 0x189a3a0c7410d8e 0x35c33c80511072)) (q (w 0x1a7c13889df0d1a 0x156405e8043081e 0x9ac1dc862107ba 0xdb2310c7410272) (w 0x1b1c2c784571216 0x103c310867f0d7a 0x1b421b6c26b0e82 0x9ac02186a7153e))))) (q (q (q (q (w 0x272413d833c8c43 0x262213dc3d70786 0x12fc25d871509ea 0x1940cc87110cde) (w 0xfdc06c82fb034e 0x1a9c1eb83c3014e 0x27fa25fc2f30086 0x9417d83ff06b6)) (q (w 0xf3c3b1828d0c2e 0x31c13d84bf079a 0xf7401f86210462 0x10c1dc86a70e7a) (w 0x9ee1b6826b0272 0x12fe43386e10e51 0x22b21acc5d306b1 0x1ac42e9c58f08ae))) (q (q (w 0x175c0e046218cfa 0x285415087bc8c4f 0x1fbc313468d8a1a 0x11fc23e802701d2) (w 0x262433c806501b2 0x11f622b86990d86 0x131c28782250a79 0xea41d785bc844b)) (q (w 0x89439989890cf2 0x121c01381d901d6 0x115c34c890b0c72 0x10944d085bc844b) (w 0x1a3423e82250836 0x89617d82f50e52 0x1ef21acc42706b1 0x11f609185f7053a)))) (q (q (q (w 0xa6c1638989023d 0x25942c382870caa 0x44348845705e2 0x1a342e980150016) (w 0x163c21382fb05ea 0x17544e08653044a 0x2a401f80ab0b42 0xd1405380430c42)) (q (w 0x1cf413d83b907ba 0x896135836d0272 0x9ea178c0130a6d 0x4c43b427b8606) (w 0x1f9c25f86da8607 0xf3c17982fb05ae 0x4e41ee827b0772 0x9ae1dc822504d6))) (q (q (w 0xa34012828b1491 0x8c40638763048e 0x8941e683cf04d6 0xdb439e83dd007e) (w 0x89609c80430772 0x1002135c4fb0a5d 0x5a40ed427b844a 0x1cf41dc83dd007e)) (q (w 0x4e4112827b0d92 0xa8410682c882d3 0x187411d847d051b 0xe5419283ff0aa6) (w 0x262408f8059063a 0x210c0e043458462 0x8ec23e81df0522 0x219427684e50e46)))))) (q (q (q (q (q (w 0x8c434d86b30b26 0x1cd21b6c4270e56 0x180c1e5836d068a 0x1a340b487190e6e) (w 0x29c02182fb05ea 0x16c44e086530b52 0x2ac2d085e50baa 0x1cf41dc83dd007e)) (q (w 0x9ec36480a90272 0x1b2439e8529044a 0x4e609c822504f6 0x1bb40b4c5550e6d) (w 0xee41128139079e 0x15cc15482ec8273 0x1a7a112c25b04ba 0x844116427b8086))) (q (q (w 0x194c16f85090796 0x17b42fa85a10bde 0x8dc02081230bca 0x96c12f84a703d6) (w 0x10e41dc83e10e96 0xa8c2f1843f087a 0xc6212fc0430272 0xbb616c83cf0036)) (q (w 0x29921a2c4270c0d 0xe54312436d85b2 0x194c16f8509079e 0x17942f685f50b42) (w 0xd9c25381eb0246 0x31c2be8ab10ac2 0xfc02182a30ed6 0x4e439e83b907ba)))) (q (q (q (w 0x10060e282ca85bf 0x181a23ec4ff0af1 0x9c438e44bf802a 0xc62272c5ff067e) (w 0x14a617e83e1006e 0x10f421c83c909c9 0x1cc413d8139087e 0xe8433345378772)) (q (w 0x14dc38383ce8c43 0xf3a29bc0bd0772 0xee41b682ed1452 0x32409c82a30bc6) (w 0x127a12fc25f07b6 0x7bc30e85090a4e 0xffc51985531176 0xc74092863b0642))) (q (q (w 0x171c2d583cb09ca 0x6c01085c10b86 0x9ec3b780cb05b2 0xf7417d803f11aa) (w 0xee452c873d012a 0x27ea065c5370272 0x25406581db0f12 0x14dc39e83dd007e)) (q (w 0x32e09c83b914b2 0x2784031855d0c79 0x1dbc049827101ae 0xf3c16c82d7007e) (w 0x1cf41dc83dd0196 0xb7c05e827b0a6e 0x1e1c31940cb8a6e 0x32c21880430d3a))))) (q (q (q (q (w 0xf2c20783cf014e 0xf943e641258772 0x2902092c1250196 0x15ea0edc6e10a42) (w 0x98c24e829b0a8e 0x297c0b986bf0042 0x1ad434e86e70b72 0xf3c1ee803f0196)) (q (w 0x4e4092873d0772 0x1f3213dc0430f0e 0x4941ee827b0b72 0x32c34e83b90d6a) (w 0x10fc12f40cb8086 0x4e406582df087a 0x1c19f871c8197 0xee429483cf014e))) (q (q (w 0x9bc09c843d0196 0x5bc0ba8278824b 0x9e629984ba84bf 0x1b6424384c710ca) (w 0xabc36886810b92 0xbcc36a805904be 0x212436d831d0b62 0x22dc19f85a107c2)) (q (w 0x1c05380a90156 0x10c1dc8529079e 0x103c21e84310196 0xf2c09c81250872) (w 0x29c06b41258772 0x164c1d3848684bf 0x164317893d04f7 0xcfc2d886b1063a)))) (q (q (q (w 0x1c2d089bb0676 0x9c07585291382 0x2a4055840f0c0e 0x1a9c1e783cb014e) (w 0x10c1dc81250cfa 0x10f421c84310196 0x702003c139087e 0x17fa013c2390f96)) (q (w 0x10fc21e83430872 0xabe00381258272 0x1932190c29b0681 0xcfe30384870b26) (w 0x13a40738239022d 0xcfc21388670c9a 0x1a3a19fc9f705a2 0xcfc09486990646))) (q (q (w 0xd1432a433f85a2 0x27dc19f87330d2a 0x76c4e8433f80c6 0x59c1d088bd0ce2) (w 0xc6c1c3833f0a4a 0x25c430b805107c2 0x29c054825f1382 0x4e42b683b90ea6)) (q (w 0xb6413781fb0196 0xb4c19282d705a6 0x10fc00382af0862 0x1a5a0b3c139087a) (w 0xf0c1378167024a 0x1b620b3c00707ae 0xcc19180690c42 0xdc031814b0636)))))))) (q (q (q (q (q (q (q (w 0x1f4401a83e10cb2 0x10f41dc836d0c2e 0x2a400382d1087e 0x29c21880cb068a) (w 0x1b4436d82af0ea6 0x59c34081390872 0x59e27f852c8297 0x1a403b82910211)) (q (w 0x1abc1d086630ff2 0xc6c1c384870b26 0xd41f08635006e 0x109c1a2836d0c2e) (w 0x4941e680a70152 0x52c33e86a70d62 0x10e421e843f000e 0x4e402183b90862))) (q (q (w 0x2ac51e40078196 0x110c1e741258152 0x1c06583b90e7a 0xa2c11a88888297) (w 0xa942b089390ede 0xd0c1dc88f51082 0xb5c16c88d5007e 0xee41ee813905f6)) (q (w 0x76e06580070e7a 0xa2c11a81410491 0x27ec49c876f0bc2 0xf24065804303b6) (w 0xb5c16c873d007e 0xee41ee813914b2 0x1cf201fc14b000e 0xee41e680070886)))) (q (q (q (w 0x502003c0cb007e 0x924123803f8396 0x186c52b8a5c8297 0xa9c2f789bb0aa6) (w 0x17942f681e70ae6 0xbec112825d04b6 0x10fc11883b907b6 0xdb40eb832483b7)) (q (w 0xf8417680c706b6 0xee404e804303b6 0x10fc21e80cb000e 0xb7c00340438272) (w 0x10fc1b640438086 0x2741e58139087a 0xee402183cd0152 0x1f020edc0cb000e))) (q (q (w 0xf2c1e681db1226 0xee404e82310086 0x1e00380cb0272 0x1482021c5210971) (w 0x10c442e409d83fe 0x4e608e87d68197 0x9ea0edc3b30915 0xd3c243422588aa)) (q (w 0xb7e02e889e855f 0x46a176c295106d 0x17c326432383ea 0x88c16f433f80c6) (w 0x13ec0b084aa85bf 0x54600481508683 0xa421a2ca2f1471 0x145c50143a783fe))))) (q (q (q (q (w 0x106421181b48773 0x12ae27a84ba8887 0xc32272c2fb0f41 0x274c2c545278a2e) (w 0xe425645298236 0x54c12e44ad8632 0x16e615887ca8a6f 0x122a303c2b304d1)) (q (w 0x3ac08143ad875a 0x12ae17984aa8917 0x7021d1c3a30a5d 0x22aa30bc223043a) (w 0xa1c084461d853a 0x189640f857e8c43 0x48a313c3950bfd 0x4cc1b4462f903a))) (q (q (w 0x18ce025830c86d3 0x161a31dc39f109d 0x19a21bfc58506fe 0x12f2329c24b0f2a) (w 0x13b40e040438086 0x13b40e8853c8cc7 0x1a3611088108cd3 0x2162077c0ef0819)) (q (w 0x145614882970a2a 0x1592255c1530955 0x8e408d45658562 0x1a7e28f85848d2f) (w 0x159a1c8c39108ed 0x5543f046e18b52 0x1bb6119877c8dcf 0x15aa34fc37f0d3d)))) (q (q (q (w 0x13c614881c109e2 0x159a303c1770c0d 0x16e40e04707841a 0x65e27c81968e3b) (w 0x129615b84a50f9d 0x62a398c0bb0fc9 0x2fc4d9473d80a6 0x1d2e22c83ee8e83)) (q (w 0x14523a9c1c911a1 0x58450445158b1a 0x12fe05884be8ed3 0x9a296c1cf0a59) (w 0x14323b7c23910a6 0x3ac08b450d8c3e 0x1dde03080d88c3f 0x1f62191c3230505))) (q (q (w 0x12ac2be4789857e 0x12ae21c87b71562 0x1e563db82f30979 0x4ac34d850f0971) (w 0x1e8608e86708f2f 0x1b2a329c1350ca5 0x1c96392824b027a 0x23f23e0c3a90905)) (q (w 0x1c1c16447c7840e 0x422383cae7058e 0x46a3e5c069018a 0x1f5e22a87d380f2) (w 0x1e408d8373011d 0x7340e285308fb3 0x1f9e0fa81c08fcb 0x2b9a3f7c3950a55)))))) (q (q (q (q (q (w 0x264439f48118422 0x1c923cac4390f2a 0x204416547258ace 0x13643f74811858e) (w 0x2823f7ca33064a 0x6bc2b34815846a 0x18a20d7c7071022 0xf6c21e8615072a)) (q (w 0x1c1e11982468c53 0x26c23f6c0b90fd9 0x100412548118752 0x235401444018516) (w 0x10e439f84aa8053 0x207617983188957 0x14cc0d58a6f0975 0x131c243827b0a6a))) (q (q (w 0x12ec0a8830c8977 0x131c243827904f6 0x9e6109818c82a3 0x1d9c374836711dd) (w 0x39c31f427b87c6 0x12ee082810900d2 0x1d9c1ef81ef0e7d 0x4bc090427b84f6)) (q (w 0x1e2a090c231026a 0xae410145158a2a 0x14640b7821d00ee 0x13b437d45338bd2) (w 0x91409785f28a6b 0xefc4b9827a8dd3 0x16dc057427b887a 0x84122443d8b3a)))) (q (q (q (w 0xf04547459d887a 0x1b5c1e083de8ecf 0x5543de43df887a 0x22a414c2a90daf) (w 0x79c2fc482b80ea 0x284c2f18767074a 0x27e41b483c1018e 0x1d8c37181cb0462)) (q (w 0xe96064889c86d3 0x293a1b4c23106d2 0xb5413d8a590312 0x92c2a882350046) (w 0x9ee09a87450d6e 0x4d435b88050495 0x20de2fc88f6900b 0x1676118859d0dc5))) (q (q (w 0x12f223dc47b0235 0x9a426884b9013a 0x155437a87bf02a6 0x1bec4f686a3042a) (w 0x155437a409d800e 0x155c04e86b89083 0x3ac4d8409d800e 0x194c0538105044a)) (q (w 0x109c3bc878b0dea 0x194e2c98007050e 0x1a8c329827b1081 0x94404e852513da) (w 0x1bfc35c86f30946 0x47a04ec0070aae 0x13fc4c487ef0bb2 0x10fc3148567035e))))) (q (q (q (q (w 0xa42aa86fb0dea 0x3242ce828b0f86 0x1bfc15185e3130e 0xa600386fb0946) (w 0x8541b487d50879 0x167414486fb0052 0xa8c2f189870192 0x542014c0070dfe)) (q (w 0x1a8c4d884ed0896 0x1de4112856b0f16 0x109c01485930ca6 0x3240a9859d050e) (w 0xa8c4c387c30bc6 0x1ae41eb809d0d9a 0x1c2ab86ff0de6 0x109c34289b08053))) (q (q (w 0x1d1204ec2871096 0x5f413141518462 0x9ee1188a0482fb 0x46a1b4c54d07b9) (w 0x1dc3ec81130816 0x10fe1cf84668817 0x1272233c5370979 0x283209bc13705b6)) (q (w 0x179c325453789ea 0x1ce42a68a0a8b3b 0x179e29185408bb3 0x1cfa1dcc4530771) (w 0x21143a1873904ae 0x18a652c859e88a7 0x142a13cc05704f1 0x192e3248875120a)))) (q (q (q (w 0xa42329c2210381 0x1d9c21e46078c0e 0x204c2a487388d0b 0x18160f786048e87) (w 0xb2c16382110c39 0x1f6602d80d68ef3 0x1fbe02a82db1011 0x14221f0c3c107c1)) (q (w 0x1cfc284c57703de 0x15c41f148138a92 0x15c639c82fb0a9a 0x15aa205c2210815) (w 0x291400c48438b32 0x2c00881290256 0x31c5664845802a 0xa8414e8ae09097))) (q (q (w 0x24d2427c75104ba 0x283441f85f503d6 0xc5c00f82e290a7 0x182c53042e38636) (w 0x212c1f042e385c6 0xb6c16a8a610b46 0xb5617d85fd062e 0x16c42d083c109a9)) (q (w 0xf6c23342db80b2 0x7c16d43db85e6 0xbec2fe83170636 0x146c10087f6803f) (w 0x18542b387788403 0xf861df889085b7 0x2242233c3471121 0x154a26ac433086e))))))) (q (q (q (q (q (q (w 0x2834389856f07b2 0x222c42443d9891a 0x146c12a83d88a37 0x212c4984255907e) (w 0xa7430e85f30b52 0x203c12b84ae87b3 0x12e4026830c8a37 0x54c4cd456f896e)) (q (w 0xa94162460b8fc2 0x216604a843c8ef3 0x86e10d85a70bf5 0x245a288c5110bd1) (w 0x125c40445fb823a 0x91224bc39d042a 0x179409e85ef0512 0x217611d81231472))) (q (q (w 0x1ef42f1825b0192 0x47440148658462 0x1ea63d483cc9007 0x1f0243bc155157d) (w 0xd841b447c188aa 0x163c48f43699266 0x222620c84849103 0x262c445c4f50b05)) (q (w 0x1bd43d986f6913b 0x227437d855512ca 0x1bd429b86f6913b 0x14de2aa896510ae) (w 0xa6c3de8a2f10c9 0x7c2aa88190dea 0x14dc37d83b70106 0x1bc41958331113a)))) (q (q (q (w 0xe1c44483f507e6 0x20e2e28419090e 0x95437b88d90051 0x1bfc15185550dea) (w 0xfcc37884690106 0x1332041c88907ea 0x54c334826704de 0x139441f81c10df6)) (q (w 0x155420686f501e2 0x70212ac6f70d0e 0x1bd407884e50a6a 0x9542b58555081a) (w 0x1bfc34383310a46 0x15c33540f18dee 0x9bc08d875b00ee 0xc6c07881fb0566))) (q (q (w 0x236401486f705f6 0x1b340dd8487070e 0xfd41f986f10106 0x20e444841908d2) (w 0x3c63e685ad0d7d 0x1aea0fdc1ff0575 0x18fa12ac6b9000e 0x20a195c557000e)) (q (w 0xb5c46543318896 0x10663f58578876f 0x133617984f5099d 0x133e47f80071361) (w 0x148e1b88013061d 0x15f229ac4471111 0x1f7229bc43b09fa 0xc1c25b45ad883a))))) (q (q (q (q (w 0x113c13046698a2e 0x1f7c026819484c3 0xf7e34283de809b 0x13d428785790c9d) (w 0x24dc2cb85448d0b 0x1c3664545898e 0x191c271475b8d9e 0xe6443948198bf2)) (q (w 0x5de0bb82668733 0x203e407887907c5 0x14fe193834b0a7d 0x21ce00385570de5) (w 0x18fa43cc55704a9 0x151c218836f10d2 0x13d43cb86850afa 0x4ac134829b0972))) (q (q (w 0x21c643885ee8f2f 0x4c445f81c9030d 0x130609584c08263 0x211610282191089) (w 0x25443b8547026d 0x1d8c11d868511e2 0x8c415187c3130e 0x5409a87970cb2)) (q (w 0x12e427a80110016 0x156433f41378256 0x18f434d8635026e 0x12f40db85210aaa) (w 0x4ac19586570972 0x4de008800b002a 0x64a3cbc26f0f45 0x1f2414c831715c6)))) (q (q (q (w 0x15242ab868705ae 0x15f434284030a8e 0x4dc3cb86590546 0x1a6c29085550c7a) (w 0x13d425e82f3036e 0x5400586990972 0x1e6a09bc12b0022 0xe1c345858f07e6)) (q (w 0x81429781939146 0x4ac09480650356 0x262400c832b0cae 0xa66008800b002a) (w 0x18d410a81931315 0x2c19586570532 0x143c34a8011002a 0x1a6425c84f5026e))) (q (q (w 0xebc4c141378256 0xa6621084828327 0x75a09bc1370d21 0xcac34c41d78686) (w 0x2c290c6890807 0x1a62342c0150022 0x54005863f0aae 0x2234327479b8022)) (q (w 0x9a432c82a30f47 0x2c342812b0536 0x1a3a444c0150022 0x1a541ce82930aaa) (w 0x160c501858d0d16 0xbcc32784630d32 0x4434884c10f36 0x2276342800b002a)))))) (q (q (q (q (q (w 0xb243e381c71201 0x1f24238846b058e 0x131c3228635144e 0xe2447686550c2a) (w 0x18f416b8317073a 0x2c00a886f0aaa 0x1a2a44fc6990022 0x227e179889f0eca)) (q (w 0x22723acc7590881 0x1a44260879b113e 0x130644481370d0a 0x1962342c44f1405) (w 0x222614d82a304d2 0x130409b837b07dd 0x54444437b8022 0x222609580110016))) (q (q (w 0x22242be843106f5 0xdee26084f50d36 0x1d4401e809510b9 0x197c11882590dc6) (w 0x13142ac86590c7a 0x834161867d0f2e 0xe7445189431316 0x1a44008800b002a)) (q (w 0x12141a6833890bb 0x163c1f985350912 0x217457188009113 0x18f426c856d07ae) (w 0x19f42958691098a 0x2c008839d1316 0x24a416d485d802a 0x197c441885d0582)))) (q (q (q (w 0x18f413882d709b2 0x1e5c26288450cb2 0x262c295820d0cfa 0x2224345839d1146) (w 0x155c34a868708c6 0x1a641bd850f0a2e 0x4427a80150016 0x148434881370982)) (q (w 0x4de008800b002a 0x4400580150805 0x19fc2ac869886f7 0x116422f83388807) (w 0x1a3c2aa86988983 0x18d43cd8137156a 0x4400587970a43 0x2c2904635802a))) (q (q (w 0x672290c0150022 0x67611880a90156 0xc9c09b84a30145 0x18d40de82bb08c6) (w 0xdec32b81b70806 0x28e008800b002a 0x243445d886f0c49 0x164c34d868b0546)) (q (w 0x6f619d878b0b1a 0x158425483650ef9 0x1d2427b879d0a8e 0x1a5428f87a30546) (w 0x1a642b385f9037a 0x1b8c14382890516 0xcec19384a3036e 0x2c32c8231125e))))) (q (q (q (q (w 0x1e8a312c0150022 0x6f40b1851f0f86 0x159c34c85f90b52 0x5414382890516) (w 0x128c0db80110016 0x236c12e41bd864e 0x17742d1814102c6 0x118c294451f8be6)) (q (w 0x5400586570d23 0x58c0ce46958022 0xa743cbc7bd0d37 0x14840bf81c50a3e) (w 0x2a405581bd0f6a 0x28c118892f0c4a 0x19643cd8657026e 0x2c1bd84030c6a))) (q (q (w 0x193a3d1c0150022 0x128c3d1897f0d2a 0x189405480ab037a 0x28c3cd8231125e) (w 0x195c20186350cb2 0x2c00a813706f6 0x1a6c3e146958022 0x4dc05186250546)) (q (w 0x18d432c879b0cae 0x44005837b0806 0x1940d5469b802a 0x1a3c04084c90452) (w 0x147c11d84630236 0x193c3d182c5053a 0x6f43da86950d36 0x24bc31280a90156)))) (q (q (q (w 0xc9c290817f0146 0x4dc0db812b0252 0x1964118879b0cae 0x44005837b0c6a) (w 0x1d2a051c403002a 0x188c0088339061e 0xa6c151864f0982 0x4a6008800b002a)) (q (w 0x4a43cd87970dc5 0x100c31a86590146 0x4dc251837b0cae 0x4ae008800b002a) (w 0xfa20d5c7bb0671 0x109c0d5844d100e 0xef40fe41b787e6 0x1260548048837b))) (q (q (w 0x195c05181ab0d31 0x44005801506f6 0xc460814a8357 0x1ef40b181fd033a) (w 0x17742b385ab14ee 0xd742fc89fb0be6 0x1964118892f0356 0x1a640db868b026e)) (q (w 0x4ac144828b0c6a 0x1e6c32b80a30806 0x44005801506f6 0x18d432c80a30252) (w 0x128c1bd86570806 0x440058015026e 0x461de83cc8017 0x23c200ac371061d))))))))) (q (q (q (q (q (q (q (q (w 0xd3424240a3854e 0x17e431b84408253 0x2c1678aa08257 0x197c2b382c4826f) (w 0x226c2ac86150422 0x15f423984ff0826 0xe74326886f0a6e 0x118c1f8864f0c7e)) (q (w 0xb3c1f783ed0862 0xcd4194832f149a 0x15aa09bc1370016 0x193432d81ab8c0e) (w 0x14c420784f709ae 0x16641ce84731146 0xfbc2188451149a 0x149432782a30cb2))) (q (q (w 0xca419782cf066a 0x132c09b82c10016 0x14b209bc00b059e 0x250c52641b78422) (w 0xcbc194813707e6 0xfb209bc00b066a 0x4dc19cc00b059e 0xb3c1f741378862)) (q (w 0x1d6209bc00b026e 0x1dea1bdc3950716 0xcac32643cd87ea 0xcbc194813711fe) (w 0x259209bc00b066a 0x24642fb432b8b22 0x2ac0a0440395ce 0xa241198245048e)))) (q (q (q (w 0x9de13b86008883 0x222260c2151145 0x1cda28fc09106ee 0x107400645218aae) (w 0x9bc06b452d8852 0x2fc1fa80d88c03 0x40c14081088c0f 0x18961c586268503)) (q (w 0x92a1e6c0bf0799 0x6d2313c1c7038a 0x18d62048373069a 0x6d232bc4f512dd) (w 0xec4491465b883e 0x1a6e03c82828d2b 0x13023a5ca9b0d7d 0xc12260c6c50dd6))) (q (q (w 0xe74149880900a6 0x110c1d681b48ef7 0x8aa1d6c535105e 0x71445f422b86fa) (w 0xfb23cbc4db10b6 0xb4048479b8616 0xb617582cd06ae 0x6d2166c39d0a55)) (q (w 0xfd412a42eb8762 0x18d41f7435787e6 0xd3432d887906e2 0x1f7c026830c8c6b) (w 0x18d631a86c68cb7 0xf9a3d1c2a30d69 0x14144be43e786e2 0x692403c8a909c2))))) (q (q (q (q (w 0x734403853709fe 0xeb2403c499093a 0x1b1c43c83ad86ae 0x211645e8930905f) (w 0x217622d84610369 0x9f2440c44f1101 0x1e40da4237846e 0x704156826884fb)) (q (w 0x88633f8221044e 0x107c2b580ef0cc5 0x19fc148878b036a 0x163445a88b103fe) (w 0x144c22f88b081df 0x144e16987e8836b 0x15dc2b182a50bf1 0x191c18b83670afa))) (q (q (w 0x22a4270843b0712 0xbcc1f746638a4a 0xc5c444c4310fd3 0x198c20988ed08e6) (w 0x21e41b78499039a 0x14242bd46639106 0xc1418b846b0a13 0x183c32480ad000a)) (q (w 0x17c430c85f50b6e 0x15dc1b38316815b 0xc6244dc43b0712 0x183c000801b060a) (w 0x120444d8619015a 0x153424685130f92 0x1f3444186630a8e 0x1afc292887907ae)))) (q (q (q (w 0x198e02d882a815b 0x20ba2e2c0ad0b89 0x14942e286bd0966 0x21e423180ee8967) (w 0xc12259c4b30d92 0x171618b831d0076 0x20be21d838908e5 0x227624486350909)) (q (w 0xd041cc80a30ef9 0xd0627b848d0f2e 0x10a41f8885d07d5 0xb4440e83ec8f2f) (w 0xf0c3cb878507aa 0x3623cbc05107e2 0xfc43cb83c30f0a 0x72e0e5849e8f2f))) (q (q (w 0xb7c0b685bb0229 0x1074245416d80ea 0x2b9c45382c88917 0x71e0e382c8903b) (w 0xe7429b83411461 0x21bc36086c50dd6 0x227e15184d28683 0x1f9a1afc35f06d1)) (q (w 0x1c2a1b4c27f03a2 0x1bfa3f3c6fd000e 0x22ae38688a7800e 0x45232ac1370ca9) (w 0x1c22456c0eb0896 0x1c35248b5800e 0xb5c2d746a58d46 0x21844cf8756916f)))))) (q (q (q (q (q (w 0x22f61838aa090c3 0x1b1a460c8190a55 0x10b427848c990f2 0x188e232862289e3) (w 0x14fa468c00b115d 0xde42c0435586aa 0x5240d684e88a7f 0x106c2258486835b)) (q (w 0x160600686548837 0x1bd2477c0eb01ce 0x23d638188f1800e 0xca47bc39315b9) (w 0xd2c140810903aa 0xa5408441d5869a 0x22e40c3434b884e 0x1144094882c9173))) (q (q (w 0x1c2ab86f68253 0xe140ff851c91fb 0x1c1228ec3090236 0x23fe22888fd91fa) (w 0x120c16e83711541 0x242647e84270f76 0x2424226844705b9 0x155438d42dd91fa)) (q (w 0xe1c55082f30526 0x23f44c185570dee 0x23f216ec2dd11fe 0x12ba16ec2dd07e6) (w 0x187a0f3c1e703de 0xfa4385444788ba 0x193437e89ad000e 0x39c06c80bb017e)))) (q (q (q (w 0xfbc385444d822e 0x193437e89ad000e 0x11e247fc0bb017e 0x291c08e847709aa) (w 0x1c37e86070e2e 0x19e419d83ef0e16 0x1d44d6807d0026 0x1ca226ac61f0236)) (q (w 0x47423b877105aa 0x162433c8a470b36 0x1d7c1c1807906ee 0xba417281d90e42) (w 0x1bc0a3803307a6 0x1c5c00386fd0d32 0x1c4214828083b3 0x7640e0807f0b7a))) (q (q (w 0x1a6400386fd0c0e 0x187c074844d0236 0x13543268a3b04e2 0x76608b80e701ae) (w 0x19e4523840f0f71 0xb560d980770502 0xb5404086170121 0x16f438b807103aa)) (q (w 0x764385862307e6 0x46c34c84d50c9a 0x45c074844d01ce 0x76606b82710c3e) (w 0xb9c04086170059 0x2419382e503aa 0x70403781470066 0xce2078620805b))))) (q (q (q (q (w 0x291c08e8479058e 0xb42de80790cf2 0xb634c81c100de 0x1be1fa83f30fcd) (w 0x1cdc151802d0e2e 0x3a430f811b03b2 0x35c13880d91476 0xb608b80e7067e)) (q (w 0xa0421282d50e2d 0x6cc03f85bd00e2 0x9c430f811b005a 0x45c073833f01ae) (w 0x264c5158716805b 0x179a038c7330b2a 0x13bc10f85970a8a 0x1c634c81c100e2))) (q (q (w 0x1c41a68621058d 0x28ec0ec87370546 0x187c03e801300e6 0x3a434c807b0382) (w 0x3640378717023a 0x1d433c833f01ae 0x45c073802d0c9a 0x39c47f402d8236)) (q (w 0x1222016c02d022e 0x219c18e406f87ce 0x2243aa88a080e3 0x193407480a480f7) (w 0x1a6403b80750382 0x45203fc06b017a 0x16f407581050812 0x1b403f808f0756)))) (q (q (q (w 0x35a03dc0bd00f6 0x424040c0bd049a 0x157c21741d9869a 0xdcc08d83690212) (w 0x44a126c6990b7a 0x3ac08082d586d2 0x35c13981d9049a 0x22423482510d32)) (q (w 0x102421741d98116 0xfba126c107022a 0x16f2174c37306e2 0x1b5a126c24d01d6) (w 0x1ccc56488190542 0xba4126833b0762 0xa2414589f90e16 0x1bf43718007050e))) (q (q (w 0x29c05e80bf0d8e 0x22c1c384690d62 0x5341a9408b83b2 0x3a407581c10b7a) (w 0x1d5408081090c9a 0xb20a6c699051e 0xfda086c10b021a 0xda44bf8117118e)) (q (w 0xd342148091040a 0xa1c08180d90d32 0x1c0ce41d98202 0xa6c3a887bd007a) (w 0x122c20486fd005a 0xa1c37181d90b7a 0x9cc08681010206 0x1dc06b814d0d8e))))))) (q (q (q (q (q (q (w 0xb6128807500f2 0x45c09088c70e15 0xa6c150829d0546 0x1b8c3da802115a2) (w 0x404143828f0d8e 0x1934358809301ce 0x1a64016806100ca 0xb603a807708d2)) (q (w 0x2ce06080b30c99 0x161a060c92f07b1 0x225c43f410d88ba 0x18402d864c829b) (w 0x936451873283b3 0x1c4a016c02d0115 0x22e17d84391042 0xcfa147c0b703b1))) (q (q (w 0xba613880df1442 0x194523855d00e1 0x35c2af86fd00a2 0xba41f9871704e2) (w 0x157c37e80070e16 0x206c1e84071817a 0x19e452387b885d3 0xba405380d703b2)) (q (w 0xd40078737105e 0x271a193c55f0dfa 0x1c5c1f980dd08a2 0x1bf4003870b064e) (w 0x218c12643278abe 0xbdc1b38729109a 0x183c37c8304849b 0x9344fd86190bc2)))) (q (q (q (w 0xc6c43382d705b2 0x10442098a470c76 0x1c5a126c679000e 0x99c36d824d1542) (w 0x1440ec8047008a 0x1ac411e83270ee6 0x1c2c01a800f00e2 0x1162af86fd000e)) (q (w 0x93626987650e2d 0x574394830b11ad 0x1c3858ab102a6 0x1ec48a42f78546) (w 0x7e41a888d70102 0xa0c08d808f0112 0xbdc21880750646 0x93433c81d904da))) (q (q (w 0x1c435880090546 0x157c37e80070e16 0x1cdc02287ff001e 0x1bf4003870b0eca) (w 0xfac38540098abe 0x3e2af86fd000e 0x1ccc0ec83a10cf1 0x1c841b684c30126)) (q (w 0xc6c49f831906c6 0x20c427a84b900a2 0x57427a872901b2 0x15f42b0803d02a6) (w 0x10c42bd874d1562 0x1ac400480b3001e 0xa8c2af86fd00e2 0x1a4016400f8e6e))))) (q (q (q (q (w 0x19e405b864d03b2 0x3c1f98717113e 0x2405980070e16 0x157c37e80710d62) (w 0x158c403400f8e6e 0x10c42bd857d0a8e 0xc74179839307de 0x1c844338883127e)) (q (w 0xfcc028855d0e2e 0x99406d80d70536 0x2cc00786db0ffe 0x1c38587370012) (w 0x1b6a004c55f0dfa 0x159408d400f8f3e 0xb4034806b00fe 0x231c00480710d32))) (q (q (w 0x157c37e80070e16 0xb633c80090ada 0x2400780bd09a6 0x19e414780710d62) (w 0x11603886b109a6 0x1ac402880570059 0x1fa418d402d80e2 0x654390407b805a)) (q (w 0xfbc179830f127e 0x1ccc059817b005a 0x291c1ce807500ee 0x188c038800f04a2) (w 0x231c022829b0236 0x1c38580090ada 0x1ea016c55f0dfa 0x15b4463802d017a)))) (q (q (q (w 0x2400780070e16 0x3e38b855f0dfa 0x3c016c3f310a9 0x1bf4003870b0012) (w 0x65439440098abe 0x1ec2007c15302ba 0xb5c1e88481068e 0x26f42e381fc808b)) (q (w 0x15441dd83bd064a 0x11cc065852e80e3 0x154c13b89a880f7 0x1dec24684fb032e) (w 0x1ec41ad860f0132 0xd9c02283250c32 0x1ae416b82931106 0x14c26c84db0f2e))) (q (q (w 0x125c3f78ac91316 0x1b1c43c83d7073a 0x29c022407f842a 0x14402a805301b2) (w 0x1b1c55088788103 0x36405380f08133 0x24fc1c580510102 0xd5c04c82f3062e)) (q (w 0x1fc35e849105ae 0x1fc3cb86b880ff 0x160a03fc6c710f2 0xbd4471408188c6) (w 0x2ce17283d48133 0x1b1205bc2270ca5 0x1ac3f940cb80fe 0x1afc25980ca81e3)))))) (q (q (q (q (q (w 0x21e445e81978aaa 0x32a126c6bd0d8e 0x1ae42aa86bf015a 0x32e363824d0d92) (w 0x32c126c7971191 0x9443c389a28197 0x1d74065c0cb0d3a 0x5fc3c3426d82e6)) (q (w 0x162a136c25104da 0x223213bc3ef096a 0x32c1ce898b09ea 0x9b434e88c90d8a) (w 0xa3e1ab885484db 0x2324065826d0d7a 0x9b44ee86c684db 0x32e06582b70196))) (q (q (w 0x9b60da85550965 0x1b2436381b501dd 0x1ebc260869c81df 0x1bac36084af02a6) (w 0x1b1a172c0cb0a4a 0x11843bf8787032e 0x1b0412a82510862 0x9520cbc3c30196)) (q (w 0x65e0cb83c307de 0xbcc413829b05c9 0x9543b286bd032e 0x65e1e180cb0d82) (w 0x1b24172c4630949 0x32c2928255032e 0x3bc36241978786 0x3be3648463032e)))) (q (q (q (w 0xedc18b859712a5 0x15b435f87cd015a 0xd540d642f58d7a 0x87c17a84c909d2) (w 0x1b0433f82ad0472 0x15b427982f30786 0x994065826f024e 0xf0c12a83ef04de)) (q (w 0x16c0258088835b 0x1ac11388f3061e 0x10fc332421f8ede 0x1a741f782f3043e) (w 0x32c33f86bd035a 0x95407781970d8a 0x164c36340ef8786 0x1b1407783f3113a))) (q (q (w 0x3be1e18255032e 0x8820d6c0bb0eed 0x7ce065822903e6 0x44406a806502f9) (w 0x25140f9808d0122 0xec403689230cc6 0x217435e85fb0cca 0x954077843108a2)) (q (w 0x65c36283c30196 0x32c12686b88197 0x7840f284ae8197 0x197a06ac1e70592) (w 0xa842d340ef897e 0x2b4248814282fb 0x1b220cbc6c70d72 0x954363819704da))))) (q (q (q (q (w 0x1fc0a141e78d7a 0x1a740f386c50d8e 0x6f62a881bc80ff 0x79e2b182a7046d) (w 0x1c203fc24d00fd 0x1afc26c87c909b6 0x1ae41eb80cb0d6a 0xf943cb86c5105e)) (q (w 0x2b436340718d7a 0x19042df81bc815b 0x73c4bf41bd89be 0x14941eb81bd0392) (w 0x1ad403880ad0922 0x1af43cb86b90196 0x17c432084dc837b 0x2b424881bd0a26))) (q (q (w 0x20bc35c80710a4a 0x1c635e879710de 0x1b1c03888b70285 0x1e8a038c7970d72) (w 0xbaa038c0710196 0x65c35e40ad8756 0x128c47c41438f2e 0x32c35a83410a6e)) (q (w 0x202401d82a30d8a 0xf9435f87cd0526 0x10440a186c5073a 0x1e5c35c80710826) (w 0x1af406586b507ae 0xf5c46440719192 0x23c036827c8287 0x2b411480650122)))) (q (q (q (w 0x1aec13686c6815b 0x65e03886c90286 0x1db425f80bb0cbd 0x17ec23186650a66) (w 0xe74239840f0d8e 0x1fc33f81970d8a 0x1aec35e80710d92 0x1cc407741bd8286)) (q (w 0x11cc14b82df081e 0x1b14294839d0aca 0x1fc33f87bb015a 0x1af42fd8665037a) (w 0x1aec03886c908c6 0x41a0dec6c70286 0x217c4c441c98b76 0x1d2c1f741f38dde))) (q (q (w 0x1ae40de84310aaa 0xe740a186bb0f2e 0x1fa4149421f8d7a 0x16cc03381d28443) (w 0x1fdc16c8059040a 0xc2402583170636 0x3bc01a839d05e6 0x6f4218817f07de)) (q (w 0x1af4208840f0d8a 0x50c35d87970d72 0x12e03f866500ca 0x8743c082010b15) (w 0x12c39880690522 0x1b1c0f9866500ca 0x19fc1ce8479081e 0x10c403886c900fe)))))))) (q (q (q (q (q (q (w 0x65c36286bd037a 0x197c05d81d48097 0x18d41bb84bf076a 0x1ac16f80910112) (w 0x185c032859b11a2 0x1b240de84310b72 0x1af408e866500e2 0x3be03f867f0096)) (q (w 0x3be077821f0d89 0x1f742b286351295 0x19411480ad088e 0x12c077811d0cca) (w 0x1af403f80710d92 0x164c1d6404b8cfe 0x1c6363804b10f2 0x181a03fc3570095))) (q (q (w 0xf54168831d00a2 0x12c35d80070d72 0x1c3c28635070e 0x115c24140ad8d76) (w 0x1aec00386b90842 0x1ae41fa80ad0096 0x1b2402586bb000e 0x3be1f98482815b)) (q (w 0x12c364828f0159 0x2324550804a815b 0xc1c22189688287 0x21e4228807f0286) (w 0xc5a025c04b0d8e 0x1e5c35c804b0e8e 0x50c17986c710f2 0x12a42a386ac8097)))) (q (q (q (w 0xbcc02586c10dd6 0x1ad403880ad0286 0x55445c404b8196 0x1fe4ee870480e3) (w 0x692041c4490105 0xa2445184fd10de 0x1b9c15182310e8a 0x23c2056cac7042a)) (q (w 0x19413940cb8aae 0x18f20a1c0d901b6 0x3ec0898075014a 0x239207dc0f700d2) (w 0x1c820aac46108b6 0x5540cbc7030196 0xaec03b8115037b 0x3ec11c856504fe))) (q (q (w 0x1b4035868f01ee 0x21e043838481f7 0xc240fc81ff009e 0x18f407580130236) (w 0x3ec03487ed020a 0x3e4036815500ee 0x3e603b806d02aa 0x21a0e9c3a903ed)) (q (w 0xdc40474087808e 0x21e0fa8087009e 0x65a0eac41d0ff5 0x119408c40f981f2) (w 0x3a408a41978aca 0x1a3c07c81c1037a 0x754472807900d6 0x23c405f806d01f6))))) (q (q (q (q (w 0x3e603681550e06 0x18f407680ff0509 0x1dc03a88e50382 0x1b4035868f00f2) (w 0x3e408d80f900d2 0x7ec0fc808681db 0x1a3c2b282390382 0x21c0dc8282810f)) (q (w 0x21e34785650472 0x1b4043850711c9 0x21e03580ed01f2 0x1a40438ab30c79) (w 0x3f4206408781f2 0x42c472863d014a 0x3b4043807900ea 0x21e036806901f2))) (q (q (w 0x404052c2910e41 0x21c34780770162 0xdcc47240ed81ce 0xda4204808d069a) (w 0x2c434781010206 0x39c04380ed022a 0x44c03b80a481db 0x296076868f01ce)) (q (w 0x39c05280b10201 0x20cc29740a5810e 0x1da40f840ed862e 0xaa40f4850302c2) (w 0x3ee44c81f081f3 0x3f62ab80070df5 0x3fe08b83810225 0x1bda080c5df027d)))) (q (q (q (w 0x1c0209fc705000e 0x27ac2a0415590e6 0x6e6065870282c3 0x320dec3750769) (w 0x24340d741f185ce 0x6f61a881bc835f 0x7ce183846107dd 0x7d611982890e89)) (q (w 0x7de20f842d1361 0x2ce006852d0165 0x7ee06482fd07c5 0x16a20ffc1e110c9) (w 0x8ec30e80c90042 0x9745098245048e 0x672100c2310f7a 0x1f0c124821f807a))) (q (q (w 0x89e11882a3130e 0x8c412d821f04b1 0xa8c150850c843f 0x29540ad81248467) (w 0xa2414587bf0dce 0xb12092c2150462 0xb5c351423783c2 0x9564498476849b)) (q (w 0x9b600b80130b01 0x160a13ec5610eb1 0x9b213fc51708be 0x2b82142c41f085a) (w 0xa740be428f8512 0x2fc1f880da82fb 0xab623287d2854f 0x5215dc7bb05e1)))))) (q (q (q (q (q (w 0x1ac3f88089008e 0x192428440158456 0x11e1c4846b0bea 0x23a2173c463115d) (w 0x2f402542eb886e 0x1004376824685e3 0x78e16382cb03c6 0x46c0c9807511dd)) (q (w 0xb520c9c7d7022e 0xadc08640f581ea 0x13fc452852e85ab 0xbde0e6885a85eb) (w 0x1e2c03689230521 0x164c112841b1362 0xbf621386870766 0x1b408383690119))) (q (q (w 0x112c088810f04da 0x1bda046c7c10906 0x1bc4088c0290936 0xebc4d887bb060b) (w 0x11a434387c1011a 0x109c37f86fb0536 0x11a411e8110811b 0x44637f86f10df6)) (q (w 0x12c14a87850209 0x106c2c78111061f 0x109c14d80eb0f76 0xc9e3c2834a8223) (w 0xc1219fc06d0096 0x1bec14d846907e6 0xc162c786ff047a 0x17a425d805b03a5)))) (q (q (q (w 0xa542138687017a 0x12c19f89b100f2 0xebc40840bd860a 0x9b4036866283a7) (w 0x12a182c1d308aa 0xc14243433f8ab2 0x109c23d841b060b 0xc121a0c07505fa)) (q (w 0x109c1a08111017a 0x22b40e9430585fa 0x74a182c075060a 0x45a1a0c47f0662) (w 0xd0417e80eb0222 0xa444c0826c8223 0x46608c807700f2 0x17a40e0803104d9))) (q (q (w 0x1fe4034807700f2 0x46407480e70caa 0xbf43438111017a 0xd042138487060a) (w 0xa43a186f68063 0x115c22886ff0de2 0xcfc11e80310862 0xc617e86fb08d2)) (q (w 0x1bdc014823d064d 0x9b4378806d0e86 0x115c22584510dfe 0xbf437d84690862) (w 0x2f621380310f82 0x120c0e980eb061d 0x44605e84270062 0x44411e808d0325))))) (q (q (q (w 0xc405e84850b1e 0x12a018c42705fa 0x30c025408d828a 0x30e2ae804a817b) (w 0x9ca088c2710095 0xa540254119847a 0x64e46c804a828b 0xa20e9c2ed0095)) (q (w 0x8f41404029847a 0x26004804a84e3 0x2802025c23d0285 0x6320a1c2e10f32) (w 0x1334250423d842e 0x135c297831b02a6 0xe840c582d1025a 0x15c41c823d10a2))) (w 0x85e0bf8525042e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,712789),(4,2064436),(5,163),(6,119860593524869),(7,77078319244939167470526503),(8,50583239294995),(9,119860593524871),(10,1035937327514755217),(11,119860593524883),(12,657604719426961424),(15,3800421136335905292304),(19,999899734268543138),(20,9372085527150213128245),(22,17114603735),(23,990910679573037204),(24,1139534415011127380),(25,81373256458301),(31,10773348932546904498180),(33,9372026980913873535142),(34,32946955209650384962371588),(35,2576168110887034298529327126028364),(36,1787975784867209222),(37,972877585003454517),(38,1148550411634647175),(51,62128782958640),(55,77380661308245835498840271),(56,247725470450524196),(61,77076031272140709898616880),(63,77078356138419077612617814),(64,140754603065559),(65,9445881522747592106068),(67,125354057506916),(69,6789226047682825166935),(70,95119098552372),(76,53332153065480),(78,633901772974222062693200330813),(81,69826370822199),(82,125354191757412),(86,38387564191842027025375273),(89,8043753310768690528389),(91,1085469776657268881),(94,10000310324),(96,255041944553902433571421962244),(97,1876020),(101,139103522553943),(106,56629546836000),(113,216060074876946),(118,8523143421719732584496),(119,1013431976714756304),(120,1085481871016599694),(122,851277647224938638),(124,572013781216280623),(125,38387453335714109019439118),(126,139104327958615),(127,13893091482),(128,122105234464770586342391812),(134,140754602909886),(136,12416524340),(140,101717040758837),(144,1764713253186938012756388855562244),(145,10847144907794660253702),(146,34155881029255670637436969),(147,101167352111273),(148,1153045214162247885),(149,237713202851810145944050450476),(152,463926289976598566),(155,80273342496881),(156,6510313489),(159,126458200227942),(160,10773348923201055662084),(161,454910295165534213),(162,16980090932),(165,88255274419400942389723140),(166,269901155030468521481029885972),(167,631425893412187144059192475744),(168,454896551404675113),(170,139103255052384),(176,633898146676459607517467230240),(178,10846928735012546469894),(179,572019282331172911),(180,17047527550),(182,67102688660462515377995911),(187,127005942538415),(189,819750800968704134),(190,213859239911468),(194,279256165937225769),(196,391858250309730311),(199,572019281593335895),(201,688180),(202,1148550411634647206),(203,9408771817283609903246),(206,25995041347460474903633926),(207,118757189099655),(210,34156176249234388490338350),(212,495452588557656105),(213,77380587570814084632207522),(214,14496702597),(215,38387564173826530413551648),(216,220455974060076),(218,1148557009375387855),(219,62129789444141),(220,139103523487844),(221,140204712927415),(222,1080995317242536077),(223,3726656680788855595061),(224,102266259734690),(227,34088954470432),(228,8117414164831204032652),(229,486444289657118765),(233,139100570288180),(234,120410818969748),(235,6241755206),(236,138548264181897),(237,9445818456959310561425),(241,27203708975711215706963988),(243,571990141984759834),(244,30239925592079),(248,1031444175261311109),(249,15503909071),(250,55529297059881),(251,1139532215988371540),(253,51682885427207),(254,10256777048639016419346),(255,2069055869756830250668593640701991),(256,3726634149045950914598),(267,125901665017873),(269,33852062992223840661471248),(271,3173222820734921252885),(272,999917321554927696),(274,1139543211977179343),(275,4685860351023115575332),(277,15436669071),(278,508959540827103280),(279,123709353820308),(281,33551454981412405790564396),(283,34088887377959),(284,105015642783906),(285,55528894382125),(287,139654956302436),(294,954855486757838888),(295,8781695141197050732597),(298,29319882598398821862572064),(303,12349145109),(304,1148557008301646014),(309,508963388110798895),(310,131956026753228),(312,9298149899635568771125),(314,14315123785353289572356),(315,9408879931166014554279),(316,2751758353),(317,463901001746030614),(318,38387933104204405648506956),(319,1153061707843297487),(321,1144036363358027918),(322,139104328851662),(326,62126098341920),(327,252558206088528760762347610118),(328,139100905914530),(329,55531042111558),(332,1013431976446304464),(339,14430150840),(341,62128917299217),(342,140201625632913),(343,9445800442560935329997),(346,6457121613859492298888),(349,9335020888480307019816),(358,62129789829217),(359,896305396087570564),(362,140754602909879),(365,279801652587471650594130083872),(366,139103657795686),(367,95119098388615),(369,247617327813474943094565208134),(370,1148549861811609783),(371,1153061706769203362),(372,414377900196921350),(373,53332153065504),(375,125358017388676),(376,1220660),(378,572024230469304367),(379,4685981958108189401125),(385,981897982156128310),(390,117661570228358),(400,6789226038336976109631),(401,1144036363358052494),(402,224306412503116),(404,923326993851793540),(405,1148550411634614494),(406,441403896880578610),(407,932334193106534532),(408,1153060607929049172),(409,191321466445903),(410,986377388634980484),(411,30829748465705265861550086),(412,972895726811005060),(414,123155302629472),(415,2072628),(418,279805279438555332391464910852),(420,1148557009375445175),(428,77078356093389130800840852),(429,224851335888900),(431,56630687965263),(436,105016045478050),(438,3320796782121629925382),(439,55531914567716),(444,14497276111),(445,4169396558455429054545),(447,140754602811582),(455,1837530776884428881),(456,436900846203306001),(460,508967237811183693),(461,436895898266763281),(465,508967237542346769),(466,391843407506776071),(467,1139542110183596194),(475,59380540940373),(476,1148557008704381135),(486,15101239492),(493,70126220361300344066990130),(495,3468379745205874638852),(496,3431486257062616875084),(512,29140078297108),(513,14905541230838709436460),(517,628946386002710180864017440904),(524,572017632728301606),(542,378313914779222020),(544,88255274563521079140515880),(547,17114554558),(553,572013783833829431),(563,490943492714561614),(574,572024230469156911),(576,55531042127892),(583,70126220825214540153864254),(597,70126220505421030774784055),(598,463924642387099655),(605,66498742345049960996716628),(607,14899970195),(613,17114521798),(615,981902380739707084),(617,53330475032593),(626,572019281996062807),(627,8892375604549394137252),(632,9445872489157440684194),(644,110621398517234025747955790),(646,38085258954455229361668140),(648,626470506182420855094754050193),(649,53332018872397),(650,77380661434357069687218338),(653,4058747614811174461495),(654,5152326320067807220812740979441799),(655,932341889620869256),(656,17047396478),(657,1035947775090065607),(659,9408915964910768808070),(660,1148549861811667134),(666,9445872500154771898583),(667,572019281593229374),(668,463909248687333417),(671,126458334470292),(690,140200551743650),(691,222105442885678),(695,1071984270166900942),(696,10847149437785720930344),(703,4685968447312394502206),(718,3006759),(719,38387896282777701094899756),(720,216055242866692),(721,218254266122244),(722,414377898519330836),(723,213858904293420),(724,222652312633348),(725,3318039),(726,17114554581),(727,486444291267928132),(730,1008923978503749768),(732,17114579131),(738,12027736550504988786756),(739,3350807),(740,9482765964655509372982),(741,22542538678277),(743,3318043),(744,3350811),(745,1148557008301211796),(747,140203236507823),(748,60480052510807),(750,3252517),(752,3350821),(753,47832917008403),(756,9335043388883439091857),(758,3350823),(759,216057927548972),(761,217707194990636),(762,216060075294796),(763,222105241501740),(764,224854020571180),(765,6510329873),(766,56630687752199),(767,432396697558696012),(768,100616656552072),(769,1144053402029432901),(770,4649079440771954163756),(772,1135039054875328553),(773,9408663698452865523753),(775,3252551),(776,3318087),(777,179771359150084),(778,222657145061452),(779,837766848812695697),(780,217709342736460),(781,224307217989731),(782,222105577119788),(785,17114456254),(786,508959540692861009),(787,29140346839060),(788,314473646348514927370023092268),(789,3318109),(791,252558206272996199300352745478),(792,12819243040),(793,117661570228367),(796,9445881505701738938530),(798,1026900988382969956),(799,954843394345042004),(805,970583076095590595141503926313),(806,138548264091780),(807,1143994578694602878),(810,131951194325124),(811,1153061707440439407),(812,819735405523927094),(813,9408924972111030304974),(814,1008886589873487968),(816,54429382639636),(817,114358941220999),(820,1148545463832207567),(826,139100435546166),(833,486444289657053225),(834,1148557009174143191),(838,1085481871150817416),(840,1148549861811609790),(841,77380661294669605875671081),(842,1085480221883375756),(843,999899734134243470),(845,9371945902373397184657),(847,9445881515601101832366),(848,454900949786730532),(850,117661972627496),(859,454900949786730537),(865,141304358772848),(869,18135842856281024290144260),(879,18135842856281025699545094),(880,2250741493062791380996),(881,32989040254996),(882,1148519072331563170),(884,119685870012375052243550249),(899,32989308690452),(905,572013783833829438),(910,1148539962448511138),(914,14905424104259827433478),(918,140754603008175),(919,3542180232853445001236),(920,120958896709765),(924,56631157776466),(925,55531511914532),(926,26391030841351),(927,69825297276990),(928,10000318548),(930,454896551270432809),(932,572024230469492798),(935,454910295165706260),(936,34088551882774),(937,4132561606655657517102),(939,60480052568134),(941,117661972742198),(942,140200082071718),(944,17114267831),(945,30240126828564),(946,1843415),(947,51682885427219),(949,69827176415287),(950,1040449722765156487),(951,999899734134243473),(954,30240126607365),(955,118757189099653),(956,69823015288879),(958,3320765255823988736044),(959,6789226047683496304734),(960,860283745827127432),(961,17114530007),(963,101708449873960),(964,553977392339886100),(965,1153060609002676412),(966,69822679744544),(967,1212563),(968,1745043),(969,56631627382820),(970,70126220757660545743331415),(973,127008090284167),(974,572019281996005438),(976,1026899886589354017),(978,69822679760934),(979,9371954913422083604622),(980,414377898989232148),(981,38085295888482371839295534),(982,33854018585810625662386222),(984,3136320334185749331972),(985,463926290647785513),(986,32989040255012),(987,572010484829143110),(989,16980336855),(990,34088551882790),(991,454892702644117542),(993,69822679785510),(994,454917442998018089),(995,69822142816288),(996,55531511914578),(997,990909028627521669),(999,140203706269879),(1000,1026920776303419446),(1001,122059683774609),(1002,26391030702085),(1004,101165003055239),(1005,495452588020785190),(1006,17114562779),(1007,1148550411634647238),(1008,508962286787174438),(1009,8228040575630760312968),(1010,62127776047141),(1011,16913187028),(1012,14899929159),(1013,67627347927078),(1014,120960574783635),(1018,140203706269883),(1020,114358941237381),(1022,12751888526),(1024,4649007398023202455628),(1025,53330340814865),(1026,66498890031566697129222185),(1028,62128917086216),(1029,9445818464106941358256),(1030,60480052420678),(1031,9445881440274957778966),(1033,110621398472192531379150926),(1034,3025504733163744821267),(1035,108862792409223),(1036,4021840609816753848364),(1038,14905541220390194741280),(1039,38387490413869084560539692),(1041,508960089911697440),(1042,62129655373895),(1043,572019281995808830),(1044,571987392802971689),(1045,936828446482432135),(1046,1153045214162247888),(1047,69825498677327),(1050,69825901322327),(1051,33854018585804027250196524),(1053,62126970707985),(1054,572019281995890729),(1055,56631627538470),(1056,139102448812116),(1057,76776124679023917602144444),(1058,463924641380319239),(1059,8855473099851636269140),(1060,56630687973398),(1061,1787976884513071108),(1063,252556392699817353217094893574),(1065,311994743623349231121865490508),(1067,140204713033953),(1068,378315014492176388),(1072,110621361578704934185582662),(1074,252570296601175567708568535080),(1075,138553766617157),(1076,14899929301),(1077,14430027871),(1078,382843355748802580),(1079,69825498669118),(1080,118780577708301172588511270),(1082,495452590638030889),(1083,17531453724441157293981700),(1085,62126433837088),(1086,247606748421128088847904817158),(1087,4021840617514677665836),(1088,77078356133924276428005582),(1089,53332421550148),(1090,572010485097603104),(1091,140754602877118),(1092,14429184071),(1093,140754602934383),(1095,122058542555271),(1096,418884249006489676),(1098,463924642386993193),(1099,29140078370836),(1100,69822679752751),(1101,572024229395554372),(1103,572010482681323537),(1105,62129789739056),(1106,69827176046639),(1107,139652204838999),(1108,4132561614353581309996),(1109,139652339761278),(1112,1148557009375576286),(1113,140754602934455),(1114,131955757547605),(1115,59380406648917),(1117,15053115172981817532478),(1119,59380540940324),(1120,279807698028244488926941003820),(1121,56631426277455),(1122,140754602877111),(1123,138553432137854),(1125,59380540940356),(1126,55531578957860),(1127,61028264697864),(1129,69825297080375),(1130,8523595835),(1131,891803995416363143),(1133,56631627014151),(1134,1148557009375387838),(1135,572024229395554336),(1136,1004420926618452022),(1139,9408974511706595901630),(1141,118761684983879),(1142,55531042119757),(1146,125358688600164),(1147,53332018831392),(1149,222105241526313),(1150,139103657705574),(1152,38386863166017186210103340),(1153,50583642480708),(1154,463926292258414633),(1155,105011884048467),(1158,1824027674583752780),(1159,1783495277937418316),(1160,1004420928631717972),(1164,572019281391763503),(1168,990904630581035153),(1170,77380586962747861326274601),(1171,792713258406576263),(1172,53331616104480),(1174,463924644199129120),(1175,56628540227631),(1181,7584186385),(1183,55531042029576),(1184,126457663250599),(1185,62128917299232),(1187,118759605018759),(1188,62129319985231),(1191,62128917299292),(1192,12349218949),(1194,360325356336767013),(1195,572019281391935567),(1196,4132561614353581309989),(1197,55531511914516),(1198,436899747497435168),(1199,52232909922324),(1202,1153061708514517214),(1203,17114521813),(1205,860257354729111639),(1206,9445881516150522241214),(1210,999917878962151559),(1211,81917643235378),(1215,69823015346224),(1218,69822679760918),(1219,69822679785494),(1220,7584202769),(1221,62129789599785),(1222,1085480221950484616),(1223,128108541542441),(1225,62128917037073),(1226,14698610903),(1227,130299711848496),(1229,17114259622),(1230,9335137994716412084412),(1234,118761685328007),(1235,454917444138770437),(1239,382836208453361669),(1240,981901280825409620),(1242,255032272667680624427061526532),(1245,1837528577726980174),(1248,1842018980395655174),(1249,140204712927422),(1252,1008923978503749780),(1255,123709958054086),(1257,131957436235919),(1261,140754602876991),(1262,1148557009375518910),(1266,936844941103079560),(1270,15503646889),(1272,9445818460806795092077),(1276,454893802491289620),(1277,1837521980522930254),(1278,463926291520200745),(1282,463901001544704022),(1286,60480052568151),(1289,47832447107091),(1295,14315123789751604518916),(1297,131951059804241),(1299,13429734144349726933060),(1302,1153054010859307213),(1303,62127776063527),(1304,34156213138218936416452684),(1308,30829305680793252013326340),(1313,8412679160296561352741),(1315,138548129570897),(1317,572017632325853246),(1318,1008926177124515936),(1321,463926292795285545),(1322,454892702778335252),(1328,1783478785128718412),(1331,130857386434599),(1332,1153060608667295932),(1333,56631426146372),(1338,454892702644117512),(1339,463904850171043881),(1340,463901001410486280),(1350,12349145221),(1355,53331481591816),(1356,454917444944371744),(1360,15101255878),(1361,1004359347591372841),(1363,224854221955118),(1367,8523726907),(1368,572008833883758630),(1370,463926292661051433),(1371,549493036112338963),(1372,454910295165779973),(1376,387322213545590788),(1380,62129655382057),(1381,62126568210473),(1383,1783460090746355756),(1386,62126568210477),(1387,508967236401504301),(1389,432396697558696005),(1391,8191349761011444990088),(1392,30829748429675369062522886),(1393,6375989316),(1395,222109872152620)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570439 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62e0c58a670635 0x8f620e842904d9 0x8da139caa71375 0x16a211bc2010c3a) (w 0x1bfa140c8770e7a 0xa5614d82a31386 0x1ba170c4590b05 0x2114560406f889e)) (q (w 0x9762a883bd04ba 0xbb605d80b10651 0x1c3217ec15d0f85 0x29a438543058ba6) (w 0x5f413a430f850e 0x9d6055821f0f6a 0xc9e2c283690a79 0x7be0f581ef0f79))) (q (q (w 0x1c5a1a0c2090a5e 0x824135434b8842 0xc0440683dc84d7 0x25b2180c43709f2) (w 0xec1ad43518b22 0xd560f7857886a7 0x1ac21abc4291241 0xe74517435b8aae)) (q (w 0xda62aa86b086c7 0x4221b8c2a51231 0x121a05ec069017a 0x7143da43738b26) (w 0xdde1c5852a86eb 0x87a1c0c7650d4d 0xef455b43838536 0xea630685c4870b)))) (q (q (q (w 0x13dc17a8a2f0fd5 0xb4c1c9831685eb 0x71e0e382c6875b 0xebe45281e10fd5) (w 0xd861b08ad700cd 0x1ac21e9c4131001 0xd417443d5884e 0x1ef401e875087b3)) (q (w 0xec055861287c7 0xf4440485c5077a 0xe741698513075a 0xf9e02482e887cb) (w 0xea2204c88908e5 0xe7431243a98bea 0x136c10888b70a62 0x1204024833e881b))) (q (q (w 0xdc44ab803b0be6 0x2b8c557831d062e 0x1ac412684fd0716 0xd6c35183690d52) (w 0x240c1fd85768837 0x14bc10681a50ac2 0x1aaa106caaf0a56 0x83427a84f7096e)) (q (w 0xd6c351831705e6 0x3ba106c3690d52 0xe7435383d508a2 0x93420d820d070e) (w 0x1aa41ad852509a2 0x1e1c0e940ef86d2 0xfec096813b0ed6 0x103445b849f0ac2))))) (q (q (q (q (w 0x93435880ef09b6 0xda4354835b0d46 0x2b8c2fd805881df 0x1242d086190b62) (w 0xb0c29740598152 0x11443683671252 0x220c02c839d062e 0xe9c2b5412d89b2)) (q (w 0x109c2c7868504c2 0xc5c01d812c841b 0x2ac0a1412d873a 0x1a9c404812d0157) (w 0x135c358833f041a 0xd6c351824d0cfa 0x3bc35983690d52 0xc5c01d80588287))) (q (q (w 0xe7444188090826 0x1a9c227835880b3 0x1acc33e86b100b2 0xedc35588b701de) (w 0x15342408021014e 0x9340a1849f0932 0xda4354835b0d46 0x3bc19f86b081df)) (q (w 0x50e14b82e681df 0x3bc357858d0cfa 0x8343c582ba841b 0x3bc357858d036a) (w 0x73c0e5420d8d62 0x22a42a3889a8397 0x1262130c49f093a 0x15242a6889b1152)))) (q (q (q (w 0x104c1308243079e 0x220c0e5833f037e 0x151c02385c48577 0x17d41db84990c1a) (w 0x190a173c4131152 0x126417c84e10092 0x226c1c48547062e 0xeb2173c41305ce)) (q (w 0x20bc45488ed0812 0x1a8409d82e70b5e 0x1aa444183d710da 0x4ee1ad86a306d2) (w 0x104c44d80470751 0xedc24c88b70a8e 0x4ec19f40479106 0xda4354824d0576))) (q (q (w 0x1ac41ad86a301de 0x22a2077c20d0d66 0x8361e7813b8776 0xf2c2a983ff1151) (w 0x73410682410276 0x1a9407783808277 0xcc44d840ef86b6 0x108c157856a841b)) (q (w 0x9361c687b08483 0x19aa140c2810bed 0xf3437840318062 0x1bc2157c2d105ae) (w 0xd6e02283598aae 0x1242f9829d043d 0x4f41ad85570de2 0xabc465879314d6)))))) (q (q (q (q (q (w 0x8ec246892f108a 0xd6e0dc833f0462 0x10601c8041127d 0xc1634487c30609) (w 0x10451c82a1043d 0x29c05580a9060a 0xc161f18ae08083 0x213a1b4c3e31471)) (q (w 0x161188005012a 0x1060bf804106b1 0x109c1fa80bf005d 0x1c2420188aa805f) (w 0x164c2c78ae30c56 0xd1c18785ff082a 0x15341dd849909ae 0xbc378848107a2))) (q (q (w 0x10412382870512 0x8c411d8469055e 0xbe1ad81b9067e 0x30412b83c11091) (w 0x1042f1843c8083 0x16a411b40c18bfa 0x1414a83e310ca 0x1ed4100813d0182)) (q (w 0x155c118823b0dc6 0x90413640c1800e 0x20c22b83b90656 0x1c23480290b1e) (w 0x8943c5820c8107 0x215c45588470b26 0x20c47e8a0d09ea 0x155c0608287084e)))) (q (q (q (w 0xcfc0dc802f000e 0x29c2e9402f82fe 0x23f419f802913f2 0x3bc005846914a6) (w 0xa02041c02f0372 0x49414488cd0ea6 0x2ac34180710152 0x1d3c11d8151037e)) (q (w 0xb5c07782311486 0x6e404186f1067e 0x21da017c557005e 0x155401740718512) (w 0x30615483548107 0xc7418b801b06a5 0x12e429384bc8037 0x340f884e6824b))) (q (q (w 0x19ac003866c827b 0x806032860083e3 0x1b3a106c0770569 0x9bc0934237805e) (w 0x15ac35082911486 0x109c3818689061e 0x9064f680ee824f 0x135c1db868311fa)) (q (w 0x1b3c2c9833f024e 0x155c37882d7005e 0x702093c5550e06 0x211c45142578f02) (w 0x11d214ac6ff0df6 0x3ba157c8f71002 0x544387405f80be 0x2fc11742b58da2))))) (q (q (q (q (w 0x7fe0ff87bc845f 0xc3e2c286311015 0x1d3c1e381bf0d6d 0x3bc0dfc92505ae) (w 0xd4e3a780ee8657 0xb2c14f820f0bf1 0xd563e38aa7058e 0x21621acc2a508f9)) (q (w 0x1d441f1835b8042 0xe9e19f80088703 0x11021d4c5570eb5 0x1df42f089c10e4a) (w 0xec41289fb0c2a 0x10442098809062e 0x14c4108852b03ca 0x178422043b9873a))) (q (q (w 0x104420989fb0efa 0x29c1a986748783 0x4644a886590fb2 0xf1e25f85570d9a) (w 0xc0c0fc830911ad 0x1dc036805b0236 0x2f42f481090cb2 0x12fc1e3814505e2)) (q (w 0x1e0205ec7bb0d02 0x40c14882ed00b6 0x41e036810f020e 0x22434080f51085) (w 0x20ac1a783b100ea 0x51207ac05b00da 0x3d408487d90232 0x22408980e90c2e)))) (q (q (q (w 0x1144231805b00ea 0x1184181810700da 0x46207ac6810f76 0x1cc40308145041a) (w 0x39c32c410792a2 0xbb42f48103020e 0xc0c036868101ea 0x95a07ac7bb08c2)) (q (w 0x46c16f80e901e6 0x1d6c07a80bd022a 0x1d402d8681017e 0x2794036852281e7) (w 0x2f43b6816d041a 0x17a402d87bb01ea 0x3ce1d4868101e6 0x2ec034820d0bd1))) (q (q (w 0x12fc05e865900ca 0x1a0407983a901ea 0x10b420f830280d3 0xf8c17440bd80d2) (w 0x1d43a040f3843e 0x41e21581f681eb 0x1adc44181cb05cd 0x4d41a982d70e76)) (q (w 0x18f2087c0ef026e 0x155c31f41158656 0x1141db4115822a 0x5b62ab864c828b) (w 0x193a0e5c5550c99 0x195408a858d021e 0x5b431f80070c9a 0x672087c1cb0c7a))))))) (q (q (q (q (q (q (w 0xc7401d86590546 0x6447683ad0402 0xb9c41781390276 0x21b424981cd014e) (w 0x220c00380470d42 0x18f416b81370576 0x5b431f810f0396 0x90c1e740198c9a)) (q (w 0x187424f8a27058e 0x24a430a88a90c8a 0x8ec16b888311ee 0x132c32740478462) (w 0x5b426782cf0032 0x2c1978329066a 0x64550865c8033 0xcd40b684cf059e))) (q (q (w 0x66005832f0652 0x2ca087c46112e9 0x7941d740b3818a 0x4de2c68326822b) (w 0x1472090c1330241 0x88c077407d80fa 0x51e0a380ee82db 0x3ba046c08d01dd)) (q (w 0x131c07741cb898a 0x7de11480ee83cb 0x3ba100c21d01dd 0x19407741a38346) (w 0x18e03180ee80cb 0x3ba02ec05d01dd 0x69c077420d84de 0x6860d080ee834f)))) (q (q (q (w 0x3ba0cdc19b01dd 0x5bc077416b82d6 0x5d60ba80ee82df 0x3ba0b9c17301dd) (w 0x66407741498292 0x6460c880ee8333 0x3ba0b8c17101dd 0x5fc0bd40ef8222)) (q (w 0x5ee0bf84d08223 0xcfa08cc17f0231 0x10f200cc64d0032 0x154411a80230312) (w 0x4d43a286b70496 0x4460fc811082ff 0x143c00582cf096d 0x19540f2864f0caa))) (q (q (w 0x7e6452821a8313 0x86e1eb808302a9 0x273a10ec20d04cd 0x266c473858b096a) (w 0xcc35b4223856e 0xce09a82d70e76 0x8a602981eb066d 0x3342ed80030281)) (q (w 0xa2414585ab0b4e 0x58c12382490ace 0x8c412c821f04b6 0x95e2c68514846b) (w 0x50212cc4f906ed 0x2e400c426f8042 0x5c413140b9818a 0xaee1458ad4818b))))) (q (q (q (q (w 0x1c5216fc34d0ad5 0x11843e942e790f6 0xc0e115811a85e3 0x23ac413432787d2) (w 0xc8441343298f3a 0x7fc43e432189ee 0xf8c16285e3125e 0x7fe1508231030a)) (q (w 0x8e01280230ec5 0x1c5a012c2530081 0x94e1eb804182aa 0xb7a195c05d124d) (w 0x2934275853b026e 0x1a2c4b2850f08b2 0xcfc38b413784fe 0x29dc0a786d084ff))) (q (q (w 0x161c4b2829b0e22 0x554292845905c2 0x155414382b485bf 0xb7c526878b04ae) (w 0x5540da868b04fe 0x79409b427f8e2e 0xb840a78586826f 0x1a2c12b8a4d08b2)) (q (w 0xeda0a7c1b50a4a 0x1b8c024864309c2 0x155c3c586f3050e 0x8ec3dd8a4d0676) (w 0x53c3688231108a 0x1c4424681b50a4a 0x1c5c0aa827f026e 0x4de38b85550e1e)))) (q (q (q (w 0xedc3c98a6b12b1 0x2a8c349414f891a 0x5743ed42b585f6 0x4c00b801885bf) (w 0x84c53c400d801a 0xfd40ed401380ae 0x23c0de8088802f 0x13d44e9852f040a)) (q (w 0x76e2aa859a837b 0x232c055812d0639 0x76c3e8839d0da6 0x76e36886cd0db2) (w 0x18e02f80630031 0x76e17281db0da9 0xea4197c20d0ec1 0x166c19f859b03b6))) (q (q (w 0x199c03281bc83b7 0x221c040829b1326 0x6f60ed86d9073a 0x1a7a19ac06b0a3d) (w 0x83437281b3056e 0x76c00581bd0367 0x6f40d986d0837b 0x1a7a0d9c1db0016)) (q (w 0x83415b875d02d6 0x5ae0ed81b30752 0x5ac0d9c32f0db5 0x206414486e282d7) (w 0x9641b0848d0792 0xb6c496892909f2 0xe744a1847907f6 0x6f6118892f11ee)))))) (q (q (q (q (q (w 0x1ef411a84a70525 0xe7416182bf1146 0x1620edc231125e 0xa6c11a40598792) (w 0x6f402382598d22 0xb6e1eb8231125e 0x1ef41f1828f058d 0xa34348829b0576)) (q (w 0x512147c2db0e4e 0x123416b80ab14d6 0x8c44978145846a 0xd8c57042db843e) (w 0x1b8c14482db0e4e 0x1ef41f1821f0386 0x118c294829b0aca 0x14a21a6c3d70016))) (q (q (w 0xd8616383538536 0x18dc20b831f0889 0xfec1b08aa70c5a 0xe741eb894308f2) (w 0xd862b689110df6 0xd8e08387410975 0x540a9851f11ae 0x5b414b87bd00d6)) (q (w 0x19ac14d856500ca 0x24441b0811d0a52 0x15b41a686f7125e 0x6a1a6c2310016) (w 0x5aa1b0c0a90792 0xe0c371434d869a 0x1ccc39481db0d22 0xd3437e828f07ae)))) (q (q (q (w 0xf8c16d428f82d6 0xf5c348834d8536 0x5ac14786f30e22 0x25dc02581f0851f) (w 0x1c240de811d03b6 0x8c412880070e0a 0x4e413982ca837b 0x47410c85fb1276)) (q (w 0xc04497839d003e 0x6f437b86fb0de2 0xa3c1fb80410462 0x2340e9416b82d6) (w 0x2c348808d8aca 0x4020dec00901de 0x220c4048615003a 0xb5c1b784d91292))) (q (q (w 0x30c381848d076e 0x1c0de87050e12 0x1c02080c16b0326 0x2340dec2530d22) (w 0x40400480ef0016 0x220c0a7408d82d6 0x1b542aa86d30fa2 0x250443540ef8a4a)) (q (w 0x15ac207821d08ea 0x99414d82c7050e 0x2c10686e509da 0x3ba080c1b50b1a) (w 0x4ea077c10111ee 0xedc16b836f125a 0x23dc2aa8703091a 0x1c29280ef0e0a))))) (q (q (q (q (w 0x4ee106826481df 0x372077c0ef0365 0x3bc1d3416b80ca 0x2f433340ef811a) (w 0x4740da88c5017b 0x8340b541d38b1a 0x74c1fb83a90cda 0x3bc0d9816b823a)) (q (w 0x5aa077c08d000e 0x2634006416b800e 0x340a1878a8367 0x163400581b50f76) (w 0x50c02387028287 0xcfc2aa80070a4a 0xb2c0e282748287 0x76e00387b50dc6))) (q (q (w 0xb641e481410cc1 0x9961e08929125a 0x9ce0fb80650365 0x291c14d84470c46) (w 0x17741328479046a 0x76c14582890be6 0x8c43948047125e 0x50c00480070a4a)) (q (w 0x8d20a1c0ef011a 0x8c438d892f13b6 0xa3e4ed821e84cb 0x1443dd81f70365) (w 0x11c40a7831d0ce6 0xb5c0da85250826 0x53c147895a829f 0x47413282d71106)))) (q (q (q (w 0x53e00385550b1a 0x2b3a0d9c5550e05 0x29ac02282db0092 0x8ec24683b7108a) (w 0x24bc0d982d70156 0x1c046814f0e0a 0x11607782310286 0xcfa0a7c7bb04e5)) (q (w 0x111c0064045808a 0x26341a682658c46 0x1ca433c81f700ca 0x474077808d000e) (w 0x11400480450286 0x74c08086cc808b 0x4061fe832c81df 0x232a0a1c2311122))) (q (q (w 0xb2418882890ea6 0x13d414d8757058e 0x11d421888b10b0e 0x24b454c814308f2) (w 0x14942aa86f5091a 0x74e118892f0b1a 0x74c08e814f0cd5 0x23419f81b501de)) (q (w 0x11437e80450dee 0x236c2ce816481df 0x354065883f10c2 0x14942b6855505d6) (w 0x19433540d585f6 0x203c06a811d01ba 0x1bc417d83a9041a 0x50c4ae40d58b1a)))))))) (q (q (q (q (q (q (q (w 0x32c2468a9910a6 0x14942b6855505d6 0x1e403a83628197 0xe1c346808f0522) (w 0x19ac00f81f700ca 0x1a1c06a80cb023a 0xfdc37e833f0de2 0x11437b808d01de)) (q (w 0x1c5c2c68136808b 0x18c068878e8197 0x32e06583a681a3 0x2202022c08d008a) (w 0x1f9a037c58f00de 0xb43ad808d8376 0x124412c40d5808a 0x3be118892f000e))) (q (q (w 0xb6a037c3f300dd 0x123442286910536 0x1c077806f0e42 0x20c3f340ef8462) (w 0x11406a80ef026f 0x35416e872881ab 0x1bc00440d5808a 0x53e19f87e681df)) (q (w 0x35606a804501de 0x11406a806f0df9 0x20c0dd86cc80df 0x11406a806f0dfa) (w 0x356016804480df 0x1bc06a81270fcd 0x32037c045000e 0x3be2c88351021a)))) (q (q (q (w 0x1b32086c0790019 0x20c37e4165865e 0xa6c32b851a83a7 0x3540e9816484b3) (w 0x2022022c04500de 0xe8a037c0230eea 0x15543f340d58432 0x111c156800c82cb)) (q (w 0x9ce22e800c83a7 0x4b609683b9116d 0x1b4c3e880ab1012 0xb3a147c6d90da2) (w 0x12fc1858063151a 0xb3e23185690996 0x1c7c33b811d008d 0xb3e167859a85bb))) (q (q (w 0xf04144836b1181 0x11dc23c828d03b6 0xd3c1da41db9046 0x1ac048851f03ba) (w 0x76e3d081da83bb 0x8ce033829d0465 0xb740edc22103b5 0x7040e181dd1446)) (q (w 0x175c23182910b72 0x864076428d88c6 0x7040ee866f0742 0x118c2eb85b90522) (w 0xa34387871505ae 0xb3c0d0819b034e 0x132a076c1cb0b36 0x8820cdc0810962))))) (q (q (q (q (w 0x3b40cd4311873a 0xb5c096831c81db 0x66a096c06f073a 0xa3c07681a3059e) (w 0x155436d40ed8396 0x7720d1c28f0337 0x19e43718065050e 0xa6c0a48993043e)) (q (w 0x175c2cd85870c72 0x166c44541498aaa 0x52410285551146 0x2c0d183d708c6) (w 0x15543994149808a 0x6220a4c149051f 0x21c195828d028e 0x8840ed8065014a))) (q (q (w 0x175c2dc81c10386 0x5b41ce856d08c6 0x7040e181db0e42 0x2c1ce83110b72) (w 0x21e02284630bae 0xb3c08480d30f05 0xa1413684f100e6 0x16e40e082910f76)) (q (w 0x147c052c4630bae 0x1940e0816d00d6 0x21c39982dd0b72 0x68c0a484630bae) (w 0x1c5a043c0450016 0x19a405240d38aaa 0x2c07680870e2e 0x2960b28087808a)))) (q (q (q (w 0x1c384812d0e05 0x21c020875b014a 0x5cc106875c810f 0x21a076c045014b) (w 0x32043c045014a 0x1d9404340a589e2 0x1f9a0a3c165025b 0x4b43ad8147005e)) (q (w 0xbe0228241010e 0xa6c043c8c711cd 0x54c2b686db0f7a 0xbc2aa819502e6) (w 0xc3c006412d808a 0x5ac0da858d05c2 0x79428786d10db6 0x16340404147808a))) (q (q (w 0x103c10f895a8103 0x340e987dd0536 0x19a403281f7131a 0x1c5c023811d0cf2) (w 0x9040a380810e42 0x1140f2850f0a4a 0x11e017812d07ae 0x7dc2a183ab0add)) (q (w 0x160c21885fb0cda 0x1c3f387010b1a 0xbc02281e50a1e 0x113c4b24047808e) (w 0x5cc25c40818b22 0x4da096c1e50a1e 0x1c09686cf0102 0x11401780470102)))))) (q (q (q (q (q (w 0x1bc1ce8344805f 0xbe01783a6808f 0x206035816d0121 0xc2c0ba805d11ad) (w 0x4b62aa86fc80bb 0x8cc06a4147805e 0x52610c89930bf6 0x41c0b5c16d0669)) (q (w 0x1942dc85e90382 0x174017800b0e82 0x175c0a4866b008a 0x1b34118823b1222) (w 0x114251856d01da 0x1bd437e86fb0de6 0x16da083c02f028e 0x84057838102fa))) (q (q (w 0x1d0406f4005800a 0x2c38e40af928e 0xc3425e40df8bae 0xcac28f81a10322) (w 0x37c0b6806b03ba 0x19400585d70522 0x16a430e87bc81bf 0x10c40fd8767008e)) (q (w 0x19ac03280af01be 0x155437a823b0292 0x1b3411883f700de 0x1bec02284a301da) (w 0xbc08386f30de2 0x37e1958740815f 0x2be08380af0fcd 0x143c4ee829b049d)))) (q (q (q (w 0x2bc02286fd03ca 0x2be01780ed0d9a 0x3b601786fd0376 0x3b436687650105) (w 0xbc37e802f015e 0x1dc1008202815f 0x3b628c816f0572 0xbc057833f0df9)) (q (w 0x2be0af873c805f 0x2a9c2f989fb07cd 0xe74057826b09f2 0x41e14482151146) (w 0xaec08387cf0da9 0x13d42c5829b1596 0x225a083c2151146 0x51e43f86190092))) (q (q (w 0x1b62083c463020d 0x6f2083c10705ca 0xbc08386d1056e 0x10442098146820f) (w 0x2bc298807b09f2 0x8541ce8ab51146 0x1c143ad82b7028f 0x1c040038709005e)) (q (w 0x51a083c007020e 0x14320a3ca770536 0x27e41448819063e 0xa6c10f8acb0576) (w 0x14c41a084f50b16 0x118c0a3839d1146 0x41c10a80070ada 0x1442da4147805e))))) (q (q (q (q (w 0x8540a388fd14f2 0xbc08382510232 0x29dc2318352828f 0x51c393870902bf) (w 0x51e0038107005e 0x51c388815f02a9 0x161a0a3c02f020e 0x1ca40afca770536)) (q (w 0x51c2cd810708c6 0x41e0a387e7005e 0x41a0a3c0a90021 0x234083416f805a) (w 0x2360b7875b02de 0x2343d981650e05 0xbc003816f027e 0x41e18384ca811b))) (q (q (w 0x162c14d8993017a 0x85447088a309ea 0x1b44017808d0ada 0x9dc134416f8db6) (w 0xa1419e85e882eb 0x2624337811b00ea 0x13d428b85191146 0x854565829b0b16)) (q (w 0x5d615b81748313 0x5be231816f011a 0x1d8a0c8c0490d95 0x14c3de819d0306) (w 0x13d42c5818b0536 0xf5c046839d1146 0x686017816f042a 0x155405389f90e1d)))) (q (q (q (w 0xa1400680730212 0x16e414381c1020e 0x2c0c485d70f76 0x6840178717011a) (w 0x2a4038410782de 0x54405587e10476 0x41a038c23113f2 0xf244aa410788c6)) (q (w 0x8244514109848a 0xcc053874e82df 0x1554039871f0067 0xadc2eb8265004e) (w 0x234017800b08c6 0xca013c1070e66 0x155438f82dd00d6 0x118c2eb85b90382))) (q (q (w 0xbc00580270db2 0x41c3998715011a 0x182c38140278eca 0x9c01780070aaa) (w 0xea403881b28067 0xbc00380270066 0x9c45a80270fce 0xfec2334027874e)) (q (w 0xe744a1847900ce 0xb9448881748067 0x9c36680270ada 0xc7c4fc84e280e3) (w 0x21dc2868647012a 0x1ef415d8289154e 0xa6c53b81850ea2 0xd0456484f50b16))))))) (q (q (q (q (q (q (w 0x24441ce806f1146 0x1c401786fb042a 0x1bcc0c9856d004e 0xf82038c765004e) (w 0x15ba039c7390602 0x1cc37b855502f6 0xd1c3e7843108ca 0x228c564807b09ea)) (q (w 0x1c437886f3073a 0x1bec10a86fd056e 0x1812039c02f004e 0x1cc366407b8512) (w 0x1d044e44073804e 0xcc08e866b128e 0x1bcc1fb839d1592 0xbc37d8119042a))) (q (q (w 0x9c039825100e2 0x6ec019c0270326 0x1cc04186cc80e7 0x1bf4013803300e2) (w 0x223c00c4027804e 0x1c603f87e68067 0x88c039c22b0995 0x237446386db0236)) (q (w 0xb54006407f8ada 0x1f9c2c682570c46 0x9c005807f0d9e 0x20e003829b00ff) (w 0x6a2046c00700fd 0xc54189847706d6 0x51c15f83cf13f6 0x26d45608191077a)))) (q (q (q (w 0x61c09785f30bf2 0x29e413d815d006e 0x8c44d782a1053a 0x41e46e8728806f) (w 0x41c043c9dd010d 0x9c017856d006e 0x5d61eb80830536 0x1efc11d80a910ed)) (q (w 0x62611889af13f2 0x287a0bac175074d 0xa742f7864b02fa 0x4c40d9417d8542) (w 0x61c00e803702fa 0x1c43f38a7902ba 0x9c292856d000e 0x5d4041802f0536))) (q (q (w 0xde0078720803b 0x7600e80cb004d 0xa6c22b8a2d01dd 0x7600e80270b22) (w 0x1ef410f8a55006d 0x1c01380090462 0x29dc0834037805e 0x9c01b89dd067e)) (q (w 0x2632041c02f003a 0x20c046406180c2 0x6fc45986d28107 0xbc013858d0aaa) (w 0x3be15b86da8197 0x118c07780cb067d 0x14c1b640838106 0x1c6c0df833e8197))))) (q (q (q (q (w 0x22c44b284f505be 0x118c013858d005e 0x13408841318aaa 0x4c401b404d832a) (w 0x1c5a01bc083003a 0x14e2041c27f0b1a 0xadc03f41118fd2 0xa240c4407f8d9e)) (q (w 0xb142aa8703067e 0x1f9c003801d005e 0x76003803700fe 0xde23180730235) (w 0x66c039c2b70119 0x1b5455a86d280ff 0x1fc1d3802f00e6 0xd4073801880e7))) (q (q (w 0x19e40c8811712a2 0xaf42aa85f3118e 0x15b453b829b053a 0x7410782070426) (w 0xbc1288119135e 0x4c42aa87288263 0x118c0af40c38186 0x41c1c189f88263)) (q (w 0x1c01381310e36 0x1ecc3904107805e 0x41c2c681318e52 0x30c1d3802f004e) (w 0x192412e88708187 0x21d4246850b134e 0x5742aa8703120a 0x83c06187050fce)))) (q (q (q (w 0x9c292856d040e 0x1c0178073003a 0xec40df867080e7 0xb8400684eb0a82) (w 0x814017858d036a 0x30e013850f003a 0x1cc06180ef0119 0x1fc017801d0426)) (q (w 0x16340df408d874e 0x2343f3814f0e06 0x1c013802f00fe 0x15b4026808680ff) (w 0x9440138073005e 0xb0c0b0408780fe 0x10c4006818509d6 0xcfc45882e10536))) (q (q (w 0x8142c681b513ba 0xaf410f408d8a1e 0x24061c15113f2 0x9c043808d0e42) (w 0x1fc0038073003a 0x30c19f4009805e 0x1c43f3804d11ea 0x128c00e80270012)) (q (w 0x1fc128800700e6 0x9c0178083005e 0x2409b802d0013 0xadc01b400980fe) (w 0xca00ec0090d9a 0x4c33580b700c2 0x16e408b826501ce 0x24013800b0536)))))) (q (q (q (q (q (w 0x24440178111005e 0x1bdc00e80090ada 0xd2401340138012 0x2436680090dfa) (w 0xdfc12b8272803b 0x2437e858d0016 0x1b3400e82b7004e 0x163415a401d8012)) (q (w 0xbc00e86f7004e 0x1bf400480130de2 0x119405240138012 0x160c39682b108ba) (w 0x143c005858d13ba 0x4c00480270dfa 0x11e2009c9670013 0x2fc490401d84aa))) (q (q (w 0xb62ab8716804f 0x1bf439b8823035d 0xbe00989430f76 0xbe01787bb0e65) (w 0x193a019c30907dd 0x1bfa01bc0b10176 0xfec1ae83d707a6 0x104c0d740618026)) (q (w 0x250c1ce847900c2 0xb341a381ae80e3 0x11e40308071108e 0x250a030c39d1286) (w 0x186030830710d6 0xb1c1648115154d 0xd84038c40115ce 0x23dc192861508f2)))) (q (q (q (w 0x1cd4393835d110a 0xc8c04740738026 0x19404080790ede 0x10c403983871446) (w 0x62039c00b0026 0x12fc03e80790ff2 0xe1c511801308c2 0x1cc23a8477081e)) (q (w 0x120416c803e80e7 0xd842e287630dc6 0x7cc039403f88f2 0xbc00680610df6) (w 0x20043018928805f 0x104419d83d700c3 0x4c1ce84790e6e 0xbc00986ff1286))) (q (q (w 0x1cc0d7894280e7 0x1cd2039c02f0676 0x1b6203ec01300e2 0x17141e2803f0482) (w 0x11e41b0807d0e4e 0x10ec192890d07ae 0x243c30785dd110a 0xfe19d80130e6a)) (q (w 0x8143b7878d0db1 0x19403680910102 0x10c401f83871446 0xfe00580130e6a) (w 0x8040b682910391 0x19403680910e66 0x11d41c38a23081e 0x1cc37d803f08ee))))) (q (q (q (q (w 0x1cda017c00b005e 0xf5c23c83fb00c2 0x3201fc8f70026 0x23c157807907f2) (w 0x19ec03281f7131a 0xe1c1cf838908d6 0xfe00983d7007e 0x23c03c87bb0019)) (q (w 0x1cdc03281f7131a 0x11dc1c3839f0cf6 0xbc00986ff007e 0x52c2a581f8807f) (w 0xb6416b82c90416 0x171457382890ace 0xd84038840103c6 0x11e447b8885064a))) (q (q (w 0x243c48685dd0c1e 0x10ec47b852507ae 0x10040a085a480c3 0x83406b407192b6) (w 0x1a3434d80bc80e7 0x3ca03ec6db0cce 0x1cc03e407f8546 0x1f43c7806280fb)) (q (w 0xf5c03880a700fe 0xe7c1c384310026 0x243c1f380010bba 0x184235843b11ee) (w 0x2402000c03f005e 0x12b2030c615103a 0x152c2a7850905fe 0x27041e481c5048a)))) (q (q (q (w 0x18414584010596 0x1854328832508ea 0x23dc44284770712 0xbc292800100c3) (w 0xcc3a04001807e 0x2540a5403380e6 0x33203ec5a300e3 0x170c465807d0006)) (q (w 0x6c42f98ae10bb6 0xb1c44c82890b4e 0x1f0c15182c9038e 0xcc3668231130a) (w 0x2a5c1a3800d0076 0x224419d834303ae 0xf5c20784bf00c6 0x1eec21a843b0862))) (q (q (w 0x43404740038dfa 0x1940fb8033931a 0x11e409c83870cd6 0xe37e87bb0006) (w 0x3d437e868d0bd1 0x2c0fb8065011e 0xe1c1cf840f0cd6 0x4001847708ea)) (q (w 0x9d2000c02f007e 0xafc29887b5039a 0x1cc36e80f30582 0xeec4af87c9014e) (w 0x194237846d07ae 0xe009811d0cf6 0xb4c31b801b07a1 0xf5c0018801088a))))))))) (q (q (q (q (q (q (q (q (w 0xe236814708de 0x9d405380730db9 0xb0c10882930f52 0x194001806706ca) (w 0x4c1eb811d0cf6 0xda001c46f08da 0x1cd200dc0a707b2 0x32001c0130006)) (q (w 0x1cdc14d87bb0fa6 0x6c03986dd01e6 0x6e009806507ae 0xd7400687bb0e6d) (w 0x1940fb898d0036 0x11b4218811d0cf6 0x52001c0130006 0x5c4027823902da))) (q (q (w 0xdc02e8075018a 0x2c032820d00e6 0xcc1d5800c802b 0x15aa00dc1f7131a) (w 0xbe14382c3132e 0x103c01780590dc5 0x16641ce806f08e6 0x1cdc3dd801b0e6a)) (q (w 0x19ec03280150dba 0xc0098469023a 0x1b6c03486668007 0xbe0b8821c802b) (w 0x254403980b10031 0x1b8a01dc20d00ca 0x87c16d81ef0c5e 0x1f0c151803d0afa)))) (q (q (q (w 0x23541188985044e 0x5c401d8672807f 0x70c40f826702e6 0x4ec14d82390afa) (w 0x235401f8015041a 0x103c23684110826 0xee005811d07ae 0x19403c832315bd)) (q (w 0x1b6c33380bd002a 0xba401a8018802b 0xd605380b10176 0x1b6c05e84610029) (w 0x1cc06880da802b 0x1fc01a8015041a 0x20bc08e801307ae 0xe00080030076))) (q (q (w 0x15f200ac0e700c5 0x45a01ac2a903de 0x8c2d04015802a 0x7f410f85c107a2) (w 0x8e0a3823107c6 0x1ac0b680df00e5 0x474335823900ca 0x2b8201dc13b0016)) (q (w 0x6c37d879d0576 0xf437e80650f76 0x26143e182a30cd6 0xd44698231023a) (w 0xfe00986ff08da 0x79c3a4809b008d 0xf415185630512 0x13e11889850f86))))) (q (q (q (q (w 0x16a42ed839900e1 0x17dc2d3877d09ee 0xaec517804f15c2 0x6c37d839d00de) (w 0x21bc03286fd0f76 0x1f0c151866b007a 0x20bc118811d130a 0xf600986ff007e)) (q (w 0x184430d84950b89 0x17ac2f685530492 0x11c091809f012a 0x8c42b180a309ee) (w 0xf4366403f945e 0x600180010076 0xe2bb87890af9 0x20f201dc01302d1))) (q (q (w 0xe74304403d873a 0x1554394873309ee 0x1c8a01dc03b0002 0x6fa027c72b156a) (w 0xf438d80598b32 0x1c8202ec01308d2 0x1c7a033c729156a 0x19c02e8727156a)) (q (w 0x4c000803b009e 0x13e00987368077 0x13c2aa80590e45 0x13e00084690026) (w 0x13d402982150315 0x10d44878a3107ce 0x128c417847307ca 0x53202cc39d0922)))) (q (q (q (w 0x27ec208841306c2 0x182456484fd00b2 0x42aa839d0922 0xa3c027803b07ae) (w 0x134c2ba80d480bb 0x226c4fd40678556 0x1f1439d83610a8e 0x1f44034c1350e9e)) (q (w 0x2c0d5406b8da6 0x15d415d887e80e3 0x103c1f28473086a 0x262c26b84fd00e2) (w 0xf5c2cc81bf1592 0xe7425184690026 0x174027839d00d6 0x1a201dc0010076))) (q (q (w 0xe7401d872110ce 0xee02e804f0002 0x220c35b81cf04c1 0xb5c39d88cd093e) (w 0x401d871f026a 0x225a01dc05d009e 0x7b43be404f86c2 0xa2c18d895f06ca)) (q (w 0x23dc04282430512 0x9e402b839f0bf6 0x474109880309a6 0x3dc34a800c80bb) (w 0x1dc3b7811308c2 0x1eec14882970566 0x118434b40698016 0x2c1d5807901e2)))))) (q (q (q (q (q (w 0x2484331803680d7 0x34216806d0762 0x1cdc03587bb00d2 0x4c36e805d0cf6) (w 0x27ea01bc03b0002 0x1f621d846d06aa 0x140440f804f13f5 0x1faa027c4130822)) (q (w 0xc15f854b0212 0x11c4027857d0aee 0x13e03e806111aa 0xe4c23783550649) (w 0x32c18d4081886a 0x10d404087e9062e 0x20bc0a380838862 0x23ec05783e6810b))) (q (q (w 0x1732043c6150c32 0xb0407080af07ce 0xeec2b0886f080e 0x23542398393010e) (w 0x51c417808500c2 0x198c1764085809e 0x21e03683b11242 0x282046c1350e75)) (q (w 0x152c39e836d019e 0x204c2e2877d03d6 0x39444b80030a12 0xd8432888fb0c1a) (w 0x18542fa85d10b8e 0x2354209841113f6 0x23e03e806108e2 0x168c06780e51029)))) (q (q (q (w 0xf1402985ab0b9e 0xc6c2fb85f305b2 0xc1b38505062e 0x1243744003912e) (w 0xbe42a582a5057e 0xd8418b889b1176 0x11c404780030792 0x104c03e806111aa)) (q (w 0x4bc48040038822 0x1cf40298157031a 0x185430c88fb07ce 0x4bc0c6408f91aa) (w 0x220c2cf82c1062a 0xe4c047856110de 0x20bc041806108e6 0x40428003028e))) (q (q (w 0xdc01d852507ae 0x1a4043800c8007 0xde00587bb00d6 0x1ac01b842d0019) (w 0x4bc14040378f76 0x1b8c3da829d0152 0x135c2b582871596 0xe7410a85310682)) (q (w 0x103c4d787350e6e 0xc6a01dc4690b32 0x2a9c16488bb08e2 0x89c0c281830302) (w 0x20a415187c300fa 0x104c00983d70076 0x1dc3fe864e8077 0x87c2f487d90536))))) (q (q (q (q (w 0x2c4a883d7014e 0x1dc3a7823e80ef 0x4c39b805d0cf6 0xc1288119081e) (w 0x11c4467405d8002 0x15f40c180610f5a 0x1f0c03e8227009e 0x149402e88290546)) (q (w 0xc00083d70076 0xa0201dc4130822 0xa843718897057a 0xbc4006404f853a) (w 0x1eec0278077085a 0x19ec011829b0e6e 0x51c4d7801307ae 0x13e12881190272))) (q (q (w 0xf5c027882f00fd 0x39c0ec8032809f 0xec027403381d6 0x1b82001c0030002) (w 0x20a4151818507c6 0x13e07480fe8077 0x1bdc26b80710df9 0x16641ce803d1592)) (q (w 0x103c37f84690df6 0x295409686f480bb 0x72030c0030002 0x15c1cf88df152e) (w 0x1bfc01b866b023a 0x152c37e80578026 0x4001805d00c2 0x17ec33540618026)))) (q (q (q (w 0x1bfc02b80370ae6 0x15e00180010026 0x1ac03489210019 0x1eec02b84d30cd6) (w 0x1bf405380030002 0xc000805d00c2 0x5ba02bc40f0026 0x15c366405d89fe)) (q (w 0xa8c19440578006 0x7a451780fa80c3 0x2c0e040698552 0x1de005863880d7) (w 0x17a203ec00b0471 0x2c288407f8016 0x21600580b68107 0x18a005c00b032d))) (q (q (w 0x2c40314087816a 0x148a047c0dd01b6 0x246550882d0252 0x2563d3837d0c65) (w 0x9a04dc06301ad 0x1e4404d4027847a 0x235a04dc0bf041a 0x241c1ee409f82f2)) (q (w 0x102a04ac2f3012a 0x10ac03f40a18566 0x9c40e887e280ff 0x2fc21480270206) (w 0x19400d402780da 0x5600a80d88147 0x83406d808701b9 0x8240b3408787ea))))))) (q (q (q (q (q (q (w 0x187453b40a590fe 0x15421e85a9112e 0x8540648a79018e 0x1da02ac231140a) (w 0x11ac171407788ca 0x10cc21b88528153 0x8c40f780688163 0x2de00186fe80d3)) (q (w 0x1ca205dc0030df5 0x15841bd40bd91fa 0x30e1ac8069006a 0x1e72052c0a50ef9) (w 0xd641c5839504fa 0x92a062c2f5054a 0x13dc0db862705ee 0xf5c29088aa8197))) (q (q (w 0x1ee145807a819b 0x38a067c5490901 0x17943718097080a 0x48c14481e711aa) (w 0xaec1f180c315c2 0x25e11887a50546 0x30e37980010de1 0x1bfc38c80030e19)) (q (w 0x4c36e40dd8012 0x4c38540df8d9e 0xc37b40e18e6e 0x39600186fc81c7) (w 0x39e38080130e31 0x1b6a074c2890e0d 0x155c01840eb8752 0xa2c1ba897e8063)))) (q (q (q (w 0x1ed413786e281e7 0x3de1b487bc81eb 0x3ee0d2838f0a61 0x3fe15183050f85) (w 0x159c3be890d0721 0x54c218848e8207 0x41e15187c307de 0x22aa084c07d04d1)) (q (w 0xa9420c410d8012 0x1bfa088c50302b2 0x49c38541138012 0x14d404841158082) (w 0x45e08a87088123 0x93433741238eca 0x87c3dd801b079e 0x2ac02888ed07c6))) (q (q (w 0x30c16b8319062e 0x41c38b82f30aae 0x1b4407381e50546 0x1c5438787110482) (w 0x23a00dc1170246 0x90411b40ab841a 0x1d9438280410e16 0x90404b86d0820f)) (q (w 0x41c07387110036 0x5cc0bb80428037 0x1b3a021c1cb041a 0x1c142b68043012e) (w 0x10e00d81230a4a 0x2404bc5570e15 0x10e3b280430e1a 0x6e02180d30035))))) (q (q (q (q (w 0x155c12980870db5 0x9043ad40438036 0x10e00d83d70086 0x2fc082810b0029) (w 0xa1c1a584310506 0x21940ef81ff006a 0x9442b682a30e42 0x6c12983f50aae)) (q (w 0xa43f340158086 0x15b400d83d7006b 0xf5c0754015802a 0x36c0cc81248087) (w 0x364031805f016a 0x3640d380da80bf 0x2fc1eb873700be 0x54089855707ea))) (q (q (w 0x156c00d8253000e 0x540048034802b 0xf5c05e801b07ae 0x26c36740158036) (w 0x17ec0258666806b 0x2e412083eb0862 0x5401a83f10f36 0xd604d80430946)) (q (w 0x8ec1228005048d 0x5ac03b40058462 0x1940768357001a 0x166c39981490cf2) (w 0x2fc251801508d2 0x75a021c5ad006a 0x17ec175801d07b6 0x19e4523811d0272)))) (q (q (q (w 0x16b402181e50146 0x1c8411d8005050e 0x542ab855b0e6e 0xd411883c30946) (w 0x142ab80e0800b 0x9141ad8246800b 0x19b405f807e803b 0x47421888690e16)) (q (w 0x7840f582c90afa 0x7414480ff03be 0x1d4407987a507c6 0x8c41e184a3002a) (w 0x10e00280350546 0x2ac40f280470e65 0x10e425580c70192 0xa8c0218557130e))) (q (q (w 0xd42518015000a 0x3040678702800b 0x67407480ff0aaa 0x3cc25583e30186) (w 0x7943f388ab0546 0x128c00a84690012 0xdc407b4035800a 0x3f421c85e300de)) (q (w 0x1df2021c2a3002a 0x14dc01f841300d2 0x30c3848023073a 0x1e941f1886f0086) (w 0x22ac15180f3130e 0x8c400480350fce 0x14251801508d2 0x128c00a80050002)))))) (q (q (q (q (q (w 0xd412080ea806b 0x128c00a80050002 0xb2c0e280f4800b 0xc942ee8aa70f6a) (w 0x11bc1c980b114c2 0x10dc118892f073a 0x12340a140358866 0xc5c09c83430152)) (q (w 0xbec21b8035003e 0xe741c987aa806b 0x17ec1df801f06be 0x24bc01a87390bb2) (w 0x8c41e18005017a 0x1fb403180d8803f 0xfd401ac2870696 0x91c1ad825a807f))) (q (q (w 0x26d2021c7b50462 0xe1c14c4025804a 0x96436180250fca 0x91c3da80210086) (w 0x17f417d8457007e 0x8c41e18737017e 0x1041fa80150aae 0x3aa00ac097003e)) (q (w 0x10a00ac0150136 0x58c02083f5006a 0xa8c38987bd0872 0x1405e80eb017e) (w 0x562ab80150786 0x5200fc43908a5 0x86a00ac0970136 0x1f9c05e80eb003e)))) (q (q (q (w 0x1400a8045114e 0x5402288a6803f 0x8340454021800a 0x1405e8021003e) (w 0x10c42138372804b 0xe3430a85eb0ae2 0xc6c0f88387072e 0x20d4128805100ca)) (q (w 0xc8407e802502aa 0x83400280bd05f6 0x543f38021003e 0x28b411284ce806b) (w 0x98a01fc593084e 0xfc0b8843112d6 0xcc401a80d70e82 0xbec19080fd0b26))) (q (q (w 0x2f4010801f041a 0x940aa8007000a 0x15fa00fc0150fce 0x2a9c40f890d1176) (w 0x1b8c07487250826 0x21bc10f82350046 0x8c407c80f30de2 0x1c3415183e30e0a)) (q (w 0x1400a8045003e 0x17cc024872e8043 0x151c2a485611186 0x13dc3a4879d155e) (w 0x3cc01081150e12 0xf8c382823101f2 0x14022870d0546 0x8600a801f0de2))))) (q (q (q (q (w 0x5423483f7011d 0x9601080eb041a 0xd944af80cb0255 0x314190877f04be) (w 0x1c2427b8aaf0de2 0x26240f88065022a 0x13dc01080eb041a 0x1c1401281150e12)) (q (w 0x54022801f0e1a 0x2fc29f4015800a 0x1400a83f1003f 0x8400080148043) (w 0x164c29a809c8003 0xfcc030801d0df6 0x512012c2310de6 0xf8c1eb86fd043e))) (q (q (w 0xccc3974035802a 0xef41c285610046 0x2ae439285a90c56 0x9410f8235091a) (w 0x261c07c83e3006a 0x6c01082310546 0x9600a83d70002 0xa6c19485c90121)) (q (w 0x1b441f98451064e 0x6c00280250db6 0x9600a83d70002 0xc0c14d82930469) (w 0x11441798483070e 0xfcc49784271542 0x37c07080e70462 0x1400980250dfe)))) (q (q (q (w 0xf5c000801b0042 0xbc19e4005802a 0x1405583f300e6 0x1405580d1002a) (w 0x227c33540018002 0xbf436640058d9a 0x5600080e30006 0x540008119054d)) (q (w 0x1e6c05c80da8037 0x6e00d80010232 0x1406d89470e81 0x408c801b0006) (w 0x6c29080dc8037 0x2b6a00dc01307ae 0x186c1e783330202 0xec4fc83bd0022))) (q (q (w 0x1bcc31689af0092 0xa240168aa70be6 0xbf4151815b030a 0x8c407987c31052) (w 0x41eb86d101ce 0x6418588168023 0x159c2d581fd0126 0xa8c4a88153030a)) (q (w 0x1411887c31052 0xc05b80150d9a 0x464008801b07e2 0x1600983d70002) (w 0x463c880b30671 0xde400f879b132a 0x661458102802b 0x6b40cf878f0671)))))))) (q (q (q (q (q (q (w 0x94402b81390cd6 0x1c414a401b8006 0x2242cc834f040a 0x1b421680371056) (w 0x1d402d800d01ca 0x4e43a0866b021e 0xc4ca80570036 0x141288013002a)) (q (w 0x6e2aa870e802b 0x7e00087170e9e 0x26544d283790021 0x864d280d88023) (w 0x85c38a84c30279 0x1ddc015870f0cde 0x1e3c1798339127e 0x2654000837907da))) (q (q (w 0x8429f80d900a2 0x5406c80110de6 0x410387788023 0x7e00f86f28043) (w 0x5400880a7017e 0x11e404084748023 0x3ea00ac001105e 0x155402e86f50bf2)) (q (w 0x39443780370176 0x19ac41782c3057e 0x37402b80150272 0x3a41eb800504a2) (w 0x441f88003112e 0x210407240258002 0x4012824b026a 0x9600883f10006)))) (q (q (q (w 0x2ec02e803d066d 0x61c0c6803700a6 0xa24161824301ca 0xae12880010516) (w 0x85456585751145 0x39401b80bb129e 0x19ac00a80250056 0x94400180570272)) (q (w 0xf5c1f880dd000a 0x1c5a001c0010022 0xb2c109866f006e 0x6fc00d401585ce) (w 0x9e433780370b32 0x1400982430e2e 0xfc400186f30002 0x5400040138022))) (q (q (w 0x84c53a801a802b 0x1242ea8053023e 0x1bcc00085f30bde 0x1c5401b866e8037) (w 0xa7c1628acb0426 0x401087170036 0x561eb80dd002a 0x83c0c381530211)) (q (w 0x4c00a81c3025e 0x41f88005003e 0xe3b280110006 0x20da002c1310001) (w 0xc3858a4b0132 0x44037884a8023 0x17cc02885570e16 0x7405f828901ae))))) (q (q (q (q (w 0x1f0c4c382a302b6 0x441482fd01e6 0x4600182310786 0x48433085cb0879) (w 0xbec509829d112a 0x2f40078a77125e 0xc38583a5000a 0x46a002c0010462)) (q (w 0x1f7c026846506fa 0x3e00180010cb6 0x3c404280330015 0x11941d580790fea) (w 0xa1c33c8357001a 0x1c8409a815104f2 0x143c05f85ad001e 0xc1e180eb000a))) (q (q (w 0x4439b87330002 0x400180eb0232 0x1440c540058aae 0x228c05e84f501ae) (w 0x854385839d00aa 0xc05f83c30002 0x3ac08c80050aae 0x102002c0010006)) (q (w 0x4640028003045e 0x5fc00040058002 0x3e00181648017 0x3c0dc8135044d) (w 0x22ac3ad80010de2 0x1400187e70012 0x20dc1b387b6801f 0xa8c469857d0e7e)))) (q (q (q (w 0x3c21c80f305fa 0x2400088ab1052 0xc00280410eb6 0x4e00181168023) (w 0x1f9c17e88fd0052 0x22ac234875b0002 0xc00280090022 0xa2420980a48023)) (q (w 0x61443785370046 0x407982a3015a 0x1bc402080110eb6 0xc00280090e1a) (w 0xec3ea8762802b 0x234c3b38121042a 0x1c37f88290872 0x240008041002a))) (q (q (w 0x4400180050eb6 0x11a410d87e68023 0x1d6c008800f0006 0x1bc2002c003000a) (w 0x1c2007c003012e 0xe6c00c401189ae 0x200c44287c70512 0xc0208001023a)) (q (w 0x29c04188fc802b 0x2343a78ab5081e 0x542aa81f10372 0xf0c000810d000a) (w 0x56001870b001e 0x135c02c840f00e1 0xe7401e8ac911fa 0x400485990e12)))))) (q (q (q (w 0xf0c00a8041021a 0x14001870b001e 0x640df81b88033 0x4004870b0b32) (w 0xc00a800f0786 0xc2aa870a802b 0xa2c1b885f28033 0x1d3c35b822d0092)) (q (w 0x63401c82d7011a 0x6e409a87e103ea 0x854385810d0032 0x400783c30006) (w 0x3e00a84690026 0x3c403e804f00d5 0x32009c0790756 0x9e2006c1d506ae))) (w 0xac001026a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,434216),(1,1761333),(2,1490997),(3,712789),(4,2089172),(5,454911396757864501),(6,959379982945255569),(7,704565),(8,9445872503453373620333),(9,1085481321932112017),(10,6778429457),(11,9445818456959310536849),(19,5111761498744551613711868574629941),(20,9372085527150213128245),(24,139103321096208),(30,572019281996029993),(31,76473450434700799884574932),(32,15034138720),(51,572019281592918033),(61,4649079440772155490357),(65,76473450461721295787819153),(74,76775054650753704660811863),(79,8523287575395078045831),(80,628946386002710177015726743688),(87,56628070391815),(94,15436791910),(102,17046683735),(106,62129789739025),(119,140204645539894),(136,69825900961833),(150,15369666644),(159,126458200227942),(189,131957033566249),(199,572019281593335895),(233,140201424306321),(236,138548264181897),(248,117661972430864),(276,274853518469820125193754173449),(316,2751758353),(330,76775645018628802216624176),(332,1013431976446304464),(342,140201625632913),(375,125358017388676),(408,1153060607929049172),(427,959379433189441681),(467,52),(486,15101239492),(495,3468379745205874638852),(617,53330475032593),(626,572019281996062807),(765,6510329873),(788,314473646348514927370023092268),(865,141304358772848),(879,18135842856281025699545094),(905,572013783833829438),(928,10000318548),(968,1745043),(970,70126220757660545743331415),(991,454892702644117542),(994,454917442998018089),(997,990909028627521669),(1008,508962286787174438),(1025,53330340814865),(1026,66498890031566697129222185),(1039,38387490413869084560539692),(1050,69825901322327),(1053,62126970707985),(1105,62129789739056),(1119,59380540940324),(1126,55531578957860),(1130,8523595835),(1150,139103657705574),(1223,128108541542441),(1230,9335137994716412084412),(1272,9445818460806795092077),(1278,463926291520200745),(1286,60480052568151),(1317,572017632325853246),(1338,454892702644117512),(1380,62129655382057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570439 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x340ec80a10025 0x3600180bf0f22 0xd5c00680ef03a5 0x5433c800b050e) (w 0x14128855b0e42 0x2fc0078557000e 0x4d42ad8720801b 0x155c000867904f2)) (q (w 0x151c2a686288027 0x20143e289fd0516 0x10c4066855b0e42 0xecc00b82990d86) (w 0x10841fa82d10026 0x4399800d079a 0x352006c00f0aae 0x200c269806700f6))) (q (q (w 0x400282510cf2 0x1622009c0030082 0xadc0e982ad004e 0x1f840a98794802b) (w 0xf4390817b017a 0x76400a87370ab6 0x4c45184f50f22 0x1400180410b36)) (q (w 0x854292800f0aae 0x20ec00040138002 0xbba00ac3cd05a2 0x201414383570f96) (w 0x5433c855b0e42 0x4c1e6842107ea 0x155c00080bf001a 0x3c003812d001b)))) (q (q (q (w 0x283441a881e8027 0x1d0402d809e802b 0x233400a88fd0106 0x2437f8003081e) (w 0x140078007001a 0x8a200ac001026a 0x29d43df8a4b0e26 0x5423a82c3057e)) (q (w 0x2c04a81f10516 0x235400986f50bf6 0x94400180410872 0x2437f8001000a) (w 0x1c00686fb0dfa 0xf7c36f400b801e 0x2bc0978133050e 0x84c13c899d0862))) (q (q (w 0xcc40188427007e 0x242348029027e 0x1c001800d0002 0x4fc0888593001e) (w 0x1bfc00080030052 0x3437d86fd0012 0x2c234800f000e 0x22fc1d989f0802b)) (q (w 0x4fc4c781f1141a 0x1bd409a802904f2 0x2c2348593002a 0x2400080030df6) (w 0x3c003800d0dfa 0x103c0088ac88017 0x85414a818f073a 0x2437f80410b32))))) (q (q (w 0xc00585250002 0x3c003800d0dfa 0x139409f4001800a 0x11a400986f50052) (w 0xc37e800b0002 0x1c00680090dfe 0x3a7001e 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h14 h15 h28 h32 h33 h36 h44 h52 h53 h58 h59 h60 h62 h64 h75 h76 h78 h79 h96 h100 h122 h188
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570439 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1171 85),(R u37 Z2287 37),Z3598⟩,⟨(R Z349 u69 69),(R u85 Z1481 85),Z2482,Z3986⟩,⟨(R (R u78 Z718 78) u80 80),Z1782,Z2823,Z4124⟩,⟨Z990,(R u101 Z1999 101),Z3247,Z990⟩⟩,⟨⟨(R u1 Z43 1),Z1218,(R u78 Z2368 78),Z3690⟩,⟨(R Z429 u137 137),(R u32 Z1558 32),(R Z2590 u113 113),Z4021⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1875 37),Z2856,(R Z4146 u62 62)⟩,⟨Z1030,(R u36 Z2030 36),Z3319,Z1030⟩⟩,⟨⟨(R u1 Z104 1),Z1296,(R Z2404 u15 15),Z3810⟩,⟨(R u76 Z499 76),(R u32 Z1614 32),(R (R Z2646 u113 113) u123 123),Z4043⟩,⟨Z906,(R u37 Z1908 37),Z2909,Z906⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2080 57),Z3424,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u76 Z178 76),Z1372,(R u79 Z2426 79),Z3899⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1732,(R (R Z2777 u53 53) u62 62),Z4084⟩,⟨Z954,(R u37 Z1960 37),(R u57 Z3117 57),Z954⟩,⟨(R u21 Z1130 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3496,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1189,(R u101 Z2304 101),Z3613⟩,⟨(R Z400 u80 80),(R u32 Z1501 32),(R Z2486 u80 80),Z3998⟩,⟨(R (R u78 Z723 78) u80 80),Z1809,(R Z2829 u53 53),Z4129⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u36 Z2016 36),(R Z3261 u125 125),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z63 65),Z1227,(R u78 Z2373 78),Z3746⟩,⟨Z469,Z1571,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4026⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1890 101),Z2875,(R Z4152 u62 62)⟩,⟨Z1036,Z2046,Z3325,Z1036⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2411,Z3820⟩,⟨Z532,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2686,Z4049⟩,⟨Z922,(R Z1931 u166 166),(R u57 Z2924 57),Z922⟩,⟨(R u21 Z1080 21),Z2135,Z3441,(R u21 Z1080 21)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R Z1393 u75 75) u89 89) u123 123),Z2435,Z3905⟩,⟨(R u79 (R u78 Z647 78) 79),Z1758,Z2792,Z4094⟩,⟨Z962,(R u37 Z1971 37),(R u122 Z3196 122),Z962⟩,⟨(R u21 Z1141 21),(R (R Z2218 u75 75) u105 105),Z3503,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1197 32),Z2330,Z3649⟩,⟨(R Z405 u80 80),(R u78 Z1536 78),Z2541,Z4004⟩,⟨(R u79 Z770 79),(R u36 Z1819 36),Z2839,Z4134⟩,⟨Z1017,Z2020,Z3298,Z1017⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1239 57),Z2382,Z3754⟩,⟨(R u78 (R u76 Z486 76) 78),(R u79 Z1595 79),Z2626,(R Z4032 u62 62)⟩,⟨Z896,(R u101 Z1895 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4161⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2053,Z3352,(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨Z141,Z1341,(R u79 Z2415 79),Z3824⟩,⟨(R u76 Z606 76),Z1712,(R (R Z2699 u100 100) u124 124),Z4056⟩,⟨Z934,(R u101 Z1935 101),(R u57 Z2928 57),Z934⟩,⟨(R u85 Z1104 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3449,(R u85 Z1104 85)⟩⟩,⟨⟨(R u78 Z291 78),(R u76 Z1434 76),Z2450,Z3910⟩,⟨(R u79 Z660 79),(R Z1762 u100 100),Z2799,Z4114⟩,⟨Z970,(R u101 Z1985 101),Z3226,Z970⟩,⟨(R Z1154 u151 151),(R u76 Z2253 76),Z3519,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1202 32),Z2358,Z3665⟩,⟨(R u1 Z414 1),(R Z1548 u96 96),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z4014 u62 62)⟩,⟨(R (R u79 Z774 79) u80 80),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2850,Z4140⟩,⟨Z1023,Z2025,(R (R Z3315 u96 96) u124 124),Z1023⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1251 57),Z2388,Z3765⟩,⟨(R u78 Z492 78),(R u79 Z1599 79),(R (R Z2642 u113 113) u123 123),Z4039⟩,⟨Z900,(R u101 (R Z1904 u69 69) 101),Z2903,Z900⟩,⟨(R u85 Z1066 85),(R u57 Z2067 57),Z3413,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z162 u12 12),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2420,Z3868⟩,⟨(R (R u76 (R Z613 u75 75) 76) u80 80),(R u36 Z1727 36),Z2765,Z4061⟩,⟨Z943,(R u101 Z1941 101),(R u122 (R u121 Z2979 121) 122),Z943⟩,⟨(R u85 Z1111 85),Z2183,Z3475,(R u85 Z1111 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u21 Z1461 21),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3916 u62 62)⟩,⟨(R u78 Z706 78),(R u36 Z1772 36),Z2812,Z4119⟩,⟨Z982,(R u101 Z1995 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z982⟩,⟨(R u85 Z1166 85),Z2276,Z3525,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1180,(R u37 Z2290 37),Z3604⟩,⟨Z353,(R u85 Z1487 85),(R Z2483 u80 80),Z3992⟩,⟨(R (R u78 Z719 78) u80 80),Z1785,Z2824,Z4125⟩,⟨Z992,(R u101 Z2000 101),(R (R Z3258 u123 123) u125 125),Z992⟩⟩,⟨⟨(R u1 Z44 1),Z1220,Z2369,Z3694⟩,⟨(R u65 Z437 65),(R u32 Z1560 32),Z2594,Z4023⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1879 37),Z2858,Z4147⟩,⟨Z1033,Z2031,Z3321,Z1033⟩⟩,⟨⟨(R u65 Z115 65),Z1305,(R Z2406 u15 15),Z3813⟩,⟨(R u78 Z502 78),(R u32 Z1620 32),Z2674,Z4045⟩,⟨Z908,(R u37 Z1910 37),Z2910,Z908⟩,⟨Z1076,Z2117,Z3427,Z1076⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z1388 u75 75) u89 89),(R u79 Z2427 79),Z3900⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1737 u33 33),(R (R Z2778 u53 53) u62 62),Z4086⟩,⟨Z956,(R u37 Z1961 37),(R u57 Z3118 57),Z956⟩,⟨(R u21 Z1131 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3498,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1190 32),(R u101 Z2317 101),Z3635⟩,⟨(R Z401 u80 80),(R u32 Z1511 32),(R Z2487 u80 80),Z4000⟩,⟨(R u79 Z764 79),Z1811,(R Z2830 u53 53),(R Z4131 u62 62)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u36 Z2017 36),(R (R Z3263 u123 123) u125 125),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1229 u96 96),(R u78 Z2374 78),Z3747⟩,⟨Z479,(R Z1579 u15 15),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4027⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1891 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4153⟩,⟨Z1038,Z2047,Z3326,Z1038⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2412 79),Z3821⟩,⟨(R (R Z533 u12 12) u15 15),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R Z2694 u100 100) u124 124),Z4052⟩,⟨Z925,(R u101 Z1932 101),(R u57 Z2925 57),Z925⟩,⟨(R u21 Z1081 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3443,(R u21 Z1081 21)⟩⟩,⟨⟨(R u78 Z287 78),Z1422,Z2437,Z3907⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z1759 u100 100),Z2793,Z4096⟩,⟨Z967,(R u37 Z1972 37),(R Z3208 u125 125),Z967⟩,⟨(R u21 Z1142 21),(R (R (R Z2219 u75 75) u105 105) u123 123),Z3505,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1199 32),Z2340,Z3651⟩,⟨Z406,(R u78 Z1543 78),Z2548,Z4008⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R u36 Z1822 36),Z2840,Z4136⟩,⟨Z1020,(R u36 Z2022 36),Z3304,Z1020⟩⟩,⟨⟨Z87,(R u57 Z1242 57),Z2383,Z3755⟩,⟨(R u76 Z488 76),(R u79 Z1596 79),Z2630,Z4033⟩,⟨Z897,(R u101 Z1896 101),Z2888,(R Z4163 u62 62)⟩,⟨(R u85 Z1060 85),Z2057,Z3359,(R u85 Z1060 85)⟩⟩,⟨⟨(R u36 Z151 36),Z1352,Z2416,Z3825⟩,⟨(R u76 Z607 76),(R u36 Z1723 36),(R u101 (R u85 Z2736 85) 101),Z4057⟩,⟨Z936,(R u101 Z1936 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z936⟩,⟨(R u85 Z1105 85),Z2154,Z3469,(R u85 Z1105 85)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z1442 u96 96) u124 124),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3911⟩,⟨(R u78 Z702 78),Z1765,Z2802,Z4115⟩,⟨Z971,(R u101 Z1986 101),Z3227,Z971⟩,⟨(R u85 Z1156 85),(R u76 Z2256 76),Z3521,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1205,(R u78 Z2359 78),Z3666⟩,⟨(R u1 Z417 1),Z1553,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4016⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2852,Z4141⟩,⟨Z1024,Z2026,(R (R Z3316 u96 96) u124 124),Z1024⟩⟩,⟨⟨(R u1 Z92 1),Z1256,Z2390,Z3769⟩,⟨(R u78 (R u76 Z496 76) 78),(R Z1601 u96 96),(R Z2643 u113 113),Z4040⟩,⟨Z901,Z1905,Z2906,Z901⟩,⟨(R u85 Z1068 85),(R u57 Z2070 57),Z3415,(R u85 Z1068 85)⟩⟩,⟨⟨(R u76 Z172 76),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u79 Z2421 79),Z3870⟩,⟨(R (R u76 (R Z614 u75 75) 76) u80 80),(R u36 Z1728 36),Z2766,(R Z4063 u62 62)⟩,⟨Z944,Z1957,(R u122 (R u121 Z2980 121) 122),Z944⟩,⟨(R u85 Z1112 85),Z2188,Z3488,(R u85 Z1112 85)⟩⟩,⟨⟨(R u79 Z343 79),(R u21 Z1462 21),Z2467,Z3917⟩,⟨(R u78 Z714 78),(R u36 Z1773 36),Z2813,Z4120⟩,⟨Z983,(R u101 Z1996 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z983⟩,⟨(R u85 Z1167 85),(R u37 Z2278 37),Z3545,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1182,(R u37 Z2291 37),Z3610⟩,⟨(R Z378 u136 136),(R (R Z1496 u89 89) u125 125),(R Z2484 u80 80),Z3995⟩,⟨(R (R u78 Z720 78) u80 80),(R Z1791 u33 33),Z2826,Z4126⟩,⟨Z995,Z2009,(R (R Z3259 u123 123) u125 125),Z995⟩⟩,⟨⟨(R u1 Z45 1),Z1221,(R u78 Z2370 78),Z3742⟩,⟨(R (R (R Z455 u75 75) u89 89) u105 105),(R u32 Z1562 32),Z2610,Z4024⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2859,Z4149⟩,⟨Z1034,Z2035,Z3322,Z1034⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2408 u15 15),Z3816⟩,⟨(R u78 Z503 78),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2677,Z4046⟩,⟨Z920,(R u37 Z1911 37),Z2911,Z920⟩,⟨(R u21 Z1077 21),Z2122,Z3428,(R u21 Z1077 21)⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z1390 u75 75) u89 89) u123 123),(R u79 Z2428 79),Z3901⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1756,Z2790,Z4088⟩,⟨Z957,(R u37 Z1969 37),(R u57 Z3124 57),Z957⟩,⟨(R u21 Z1133 21),Z2201,Z3500,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1191 32),(R (R Z2325 u105 105) u125 125),Z3644⟩,⟨(R Z403 u80 80),(R (R Z1525 u14 14) u62 62),(R u57 Z2490 57),Z4001⟩,⟨(R u79 Z765 79),(R Z1813 u100 100),(R Z2832 u53 53),Z4132⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u36 Z2018 36),Z3292,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1230 u96 96),(R u78 Z2375 78),Z3749⟩,⟨(R (R Z480 u12 12) u14 14),(R u79 Z1591 79),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4029⟩,⟨Z883,(R u101 Z1892 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4155⟩,⟨Z1041,Z2051,Z3327,Z1041⟩⟩,⟨⟨(R u65 Z130 65),(R u122 Z1327 122),Z2413,Z3822⟩,⟨(R (R Z534 u12 12) u15 15),(R u101 (R u65 Z1692 65) 101),(R (R Z2697 u100 100) u124 124),Z4054⟩,⟨Z926,(R u101 Z1933 101),(R u57 Z2926 57),Z926⟩,⟨(R u21 Z1083 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3445,(R u21 Z1083 21)⟩⟩,⟨⟨(R u78 Z288 78),(R u76 Z1423 76),Z2439,Z3908⟩,⟨(R u78 Z651 78),(R Z1760 u100 100),Z2794,(R Z4100 u62 62)⟩,⟨Z968,(R u37 Z1974 37),Z3211,Z968⟩,⟨(R u21 Z1143 21),(R (R (R Z2220 u75 75) u105 105) u123 123),Z3506,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1200 32),(R (R Z2353 u14 14) u62 62),Z3661⟩,⟨(R u1 Z408 1),(R u78 Z1545 78),Z2551,Z4010⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R u36 Z1831 36),Z2841,Z4137⟩,⟨Z1021,(R u36 Z2023 36),(R (R Z3312 u96 96) u124 124),Z1021⟩⟩,⟨⟨Z88,(R u57 Z1245 57),Z2385,Z3756⟩,⟨(R u76 Z489 76),Z1597,Z2639,Z4034⟩,⟨Z898,(R u101 Z1898 101),Z2901,Z4164⟩,⟨(R u85 Z1064 85),(R Z2058 u100 100),Z3372,(R u85 Z1064 85)⟩⟩,⟨⟨(R u36 Z157 36),Z1355,(R u79 Z2417 79),Z3854⟩,⟨(R u76 Z611 76),(R u36 Z1724 36),(R u101 (R u85 Z2742 85) 101),Z4058⟩,⟨Z941,(R u101 Z1937 101),(R u122 (R u121 Z2977 121) 122),Z941⟩,⟨(R u85 Z1107 85),(R Z2165 u105 105),Z3470,(R u85 Z1107 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u21 Z1449 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3913⟩,⟨(R u78 Z703 78),(R u36 Z1770 36),Z2806,Z4116⟩,⟨Z972,(R u101 Z1987 101),Z3231,Z972⟩,⟨(R u85 Z1157 85),(R u76 Z2262 76),Z3522,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1214,(R u78 Z2362 78),Z3668⟩,⟨(R u1 Z420 1),(R u32 Z1554 32),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4017⟩,⟨(R u32 Z797 32),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2854,Z4143⟩,⟨Z1025,(R u36 Z2028 36),Z3317,Z1025⟩⟩,⟨⟨(R u1 Z102 1),Z1288,Z2394,Z3773⟩,⟨(R u78 (R u76 Z497 76) 78),(R u32 Z1608 32),(R (R Z2644 u113 113) u123 123),Z4041⟩,⟨Z903,(R u37 Z1906 37),Z2907,Z903⟩,⟨(R u85 Z1069 85),(R u57 Z2074 57),Z3420,(R u85 Z1069 85)⟩⟩,⟨⟨Z173,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2424 79),Z3871⟩,⟨(R (R u76 (R Z616 u75 75) 76) u80 80),Z1729,(R (R Z2774 u53 53) u62 62),Z4064⟩,⟨Z945,Z1958,(R u122 (R u121 Z2981 121) 122),Z945⟩,⟨Z1128,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3491,Z1128⟩⟩,⟨⟨(R u79 Z344 79),(R Z1470 u157 157),Z2473,Z3982⟩,⟨(R u78 Z715 78),(R u36 Z1774 36),Z2814,(R Z4122 u62 62)⟩,⟨Z985,(R u101 Z1997 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z985⟩,⟨(R u85 Z1169 85),(R u37 Z2281 37),Z3546,(R u85 Z1169 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u32 Z1187 32),(R Z2299 u173 173),Z3612⟩,⟨Z392,Z1500,(R Z2485 u80 80),Z3996⟩,⟨(R (R u78 Z721 78) u80 80),Z1808,(R Z2827 u53 53),Z4128⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2011,(R (R Z3260 u123 123) u125 125),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z62 65),Z1224,(R u78 Z2371 78),Z3745⟩,⟨Z459,Z1566,Z2613,Z4025⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1889 101),Z2862,Z4150⟩,⟨Z1035,Z2045,Z3323,Z1035⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2409,Z3817⟩,⟨Z528,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2680,(R Z4048 u62 62)⟩,⟨Z921,(R u37 Z1913 37),(R u57 Z2923 57),Z921⟩,⟨(R u21 Z1078 21),Z2124,Z3430,(R u21 Z1078 21)⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),(R (R (R Z1391 u75 75) u89 89) u123 123),Z2429,Z3902⟩,⟨(R u79 (R u78 Z645 78) 79),Z1757,Z2791,Z4090⟩,⟨Z959,(R u37 Z1970 37),(R (R Z3129 u53 53) u62 62),Z959⟩,⟨(R u21 Z1140 21),(R (R Z2217 u105 105) u123 123),Z3501,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1193 32),Z2329,Z3645⟩,⟨(R Z404 u80 80),(R u78 Z1532 78),(R (R Z2511 u33 33) u53 53),Z4002⟩,⟨(R u79 Z766 79),(R Z1814 u100 100),Z2837,Z4133⟩,⟨Z1016,Z2019,Z3293,Z1016⟩⟩,⟨⟨(R u65 Z68 65),(R Z1232 u96 96),Z2376,Z3752⟩,⟨(R (R Z481 u12 12) u14 14),Z1592,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4030⟩,⟨Z894,(R u101 Z1894 101),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4159 u62 62)⟩,⟨(R u21 Z1044 21),Z2052,Z3328,(R u21 Z1044 21)⟩⟩,⟨⟨(R Z139 u75 75),(R Z1335 u89 89),Z2414,Z3823⟩,⟨(R (R Z537 u12 12) u15 15),(R u101 (R u65 Z1698 65) 101),(R (R Z2698 u100 100) u124 124),Z4055⟩,⟨Z930,(R u101 Z1934 101),(R u57 Z2927 57),Z930⟩,⟨(R u21 Z1085 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3447,(R u21 Z1085 21)⟩⟩,⟨⟨(R u78 Z290 78),(R u76 Z1428 76),Z2444,Z3909⟩,⟨(R u78 Z654 78),(R Z1761 u100 100),Z2795,Z4102⟩,⟨Z969,(R Z1983 u167 167),Z3225,Z969⟩,⟨(R u21 Z1144 21),(R (R (R Z2222 u75 75) u105 105) u123 123),Z3517,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1201,(R (R Z2354 u14 14) u62 62),Z3663⟩,⟨(R u1 Z411 1),(R u78 Z1546 78),Z2560,(R Z4013 u62 62)⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2849,(R Z4139 u62 62)⟩,⟨Z1022,(R u36 Z2024 36),(R (R Z3313 u96 96) u124 124),Z1022⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1248 57),Z2387,Z3757⟩,⟨(R u78 Z491 78),(R u79 Z1598 79),(R (R Z2641 u113 113) u123 123),Z4037⟩,⟨Z899,(R u101 Z1901 101),Z2902,(R Z4167 u62 62)⟩,⟨(R u85 Z1065 85),(R Z2060 u100 100),Z3412,(R u85 Z1065 85)⟩⟩,⟨⟨(R u36 Z160 36),Z1358,(R u79 Z2418 79),Z3866⟩,⟨(R (R u76 (R Z612 u75 75) 76) u80 80),(R u36 Z1726 36),Z2753,Z4060⟩,⟨Z942,(R u101 Z1938 101),(R u122 (R u121 Z2978 121) 122),Z942⟩,⟨(R u85 Z1110 85),Z2170,Z3471,(R u85 Z1110 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u21 Z1456 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3914⟩,⟨(R u78 Z705 78),(R u36 Z1771 36),Z2811,Z4117⟩,⟨Z980,(R u101 Z1988 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z980⟩,⟨(R u85 Z1158 85),(R (R Z2270 u100 100) u124 124),Z3524,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1215,(R u78 Z2365 78),Z3670⟩,⟨(R u1 Z421 1),(R u32 Z1557 32),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4018⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u37 Z1873 37),Z2855,Z4144⟩,⟨Z1028,(R u36 Z2029 36),Z3318,Z1028⟩⟩,⟨⟨(R u1 Z103 1),Z1293,Z2399,Z3774⟩,⟨(R u78 (R u76 Z498 76) 78),(R u32 Z1609 32),(R Z2645 u123 123),Z4042⟩,⟨Z904,(R u37 Z1907 37),Z2908,Z904⟩,⟨(R u85 Z1073 85),(R u57 Z2076 57),Z3422,(R u85 Z1073 85)⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2425,Z3872⟩,⟨(R (R u76 Z617 76) u80 80),Z1730,(R (R Z2775 u53 53) u62 62),Z4082⟩,⟨Z946,(R u37 Z1959 37),(R u122 (R u121 Z2982 121) 122),Z946⟩,⟨Z1129,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3495,Z1129⟩⟩,⟨⟨(R u79 Z346 79),(R u85 Z1475 85),Z2478,Z3984⟩,⟨(R u78 Z717 78),(R u36 Z1775 36),Z2815,Z4123⟩,⟨Z989,(R u101 Z1998 101),(R (R Z3237 u59 59) u191 191),Z989⟩,⟨(R u85 Z1170 85),(R u37 Z2284 37),Z3555,(R u85 Z1170 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
