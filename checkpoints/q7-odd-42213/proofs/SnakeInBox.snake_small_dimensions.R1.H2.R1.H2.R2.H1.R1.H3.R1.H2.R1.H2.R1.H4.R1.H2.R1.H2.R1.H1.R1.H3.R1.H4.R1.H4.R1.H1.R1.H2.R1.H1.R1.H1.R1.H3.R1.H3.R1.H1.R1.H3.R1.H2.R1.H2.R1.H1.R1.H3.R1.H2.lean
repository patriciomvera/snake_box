import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2689881 : Store4 := (node (node (node (node (node (lf 57349) (lf 132503030833321) (lf 1099005867797004484) (lf 57349)) (node (lf 44532435656713) (lf 103916332548268) (lf 2023669) (lf 44532435656713)) (node (lf 10335977612) (lf 14027432133) (lf 3260715) (lf 10335977612)) (node (lf 22542605918217) (lf 51682885648406) (lf 15301640227) (lf 22542605918217))) (node (node (lf 2483200005) (lf 12550856883) (lf 9076870068535266394310) (lf 2483200005)) (node (lf 5570207763) (lf 393248) (lf 16577781975) (lf 5570207763)) (node (lf 1351843) (lf 13893165199) (lf 3342667) (lf 1351843)) (node (lf 8560118009301034123400) (lf 745555) (lf 100067638165556) (lf 8560118009301034123400))) (node (node (lf 4764803079) (lf 9002857884217955877012) (lf 925797) (lf 4764803079)) (node (lf 12147925139) (lf 1026932878448541828) (lf 3252619) (lf 12147925139)) (node (lf 99517145063557) (lf 123709085556881) (lf 3211631) (lf 99517145063557)) (node (lf 12685025453) (lf 6376087639) (lf 131953610063926) (lf 12685025453))) (node (node (lf 92918464454791) (lf 101717107974313) (lf 1974385) (lf 92918464454791)) (node (lf 14564139157) (lf 1035941177349128326) (lf 3277083) (lf 14564139157)) (node (lf 88859811084653856798556166) (lf 14698569875) (lf 126453501706256) (lf 88859811084653856798556166)) (node (lf 16040583343) (lf 141302345441489) (lf 126458199326806) (lf 16040583343)))) (node (node (node (lf 1335429) (lf 1080961229026328744) (lf 1099004218327990436) (lf 1335429)) (node (lf 97316510998665) (lf 4228309039) (lf 2056439) (lf 97316510998665)) (node (lf 14966841487) (lf 7449747535) (lf 3350935) (lf 14966841487)) (node (lf 26391030841352) (lf 999917878962176198) (lf 1925283) (lf 26391030841352))) (node (node (lf 10000343173) (lf 29140480991253) (lf 9076870068535266164902) (lf 10000343173)) (node (lf 10403094675) (lf 1859779) (lf 138004414546106) (lf 10403094675)) (node (lf 1351717) (lf 8781650092566125265038) (lf 3162451) (lf 1351717)) (node (lf 1342104577880981538) (lf 1126021967331868826) (lf 123157382692916) (lf 1342104577880981538))) (node (node (lf 11208302727) (lf 34638307581975) (lf 1957999) (lf 11208302727)) (node (lf 1745045) (lf 6912925767) (lf 3326211) (lf 1745045)) (node (lf 125906229436549) (lf 1728595) (lf 3252619) (lf 125906229436549)) (node (lf 1433647) (lf 15101321435) (lf 15302418532) (lf 1433647))) (node (node (lf 11342585993) (lf 101717040857256) (lf 141303419363537) (lf 11342585993)) (node (lf 14497022100) (lf 5369282568) (lf 3326241) (lf 14497022100)) (node (lf 127005338443943) (lf 5704818709) (lf 11275624488) (lf 127005338443943)) (node (lf 7583703087) (lf 140752589668560) (lf 126458870415456) (lf 7583703087)))) (node (node (node (lf 1597575) (lf 3959857203) (lf 61029808136231) (lf 1597575)) (node (lf 7674638247921714299016) (lf 4228309039) (lf 2056403) (lf 7674638247921714299016)) (node (lf 14899724430) (lf 7449731087) (lf 3342661) (lf 14899724430)) (node (lf 92919941079177) (lf 1108007568553951430) (lf 13087604776) (lf 92919941079177))) (node (node (lf 13221601413) (lf 3557064724) (lf 132506789404841) (lf 13221601413)) (node (lf 1220629) (lf 6778560517) (lf 770110) (lf 1220629)) (node (lf 55528088969221) (lf 7584096337) (lf 3318163) (lf 55528088969221)) (node (lf 1925295) (lf 794709) (lf 131953475846196) (lf 1925295))) (node (node (lf 13356032135) (lf 34088551759894) (lf 7584210991) (lf 13356032135)) (node (lf 12147925125) (lf 56630151012359) (lf 3293461) (lf 12147925125)) (node (lf 30239724216359) (lf 6107619411) (lf 92368640737296) (lf 30239724216359)) (node (lf 4228243495) (lf 14967070935) (lf 117661971955796) (lf 4228243495))) (node (node (lf 13758505101) (lf 12685107355) (lf 1153054011731804336) (lf 13758505101)) (node (lf 155037179535378) (lf 1695949) (lf 3326245) (lf 155037179535378)) (node (lf 127005875364007) (lf 1098997070630109332) (lf 12215148598) (lf 127005875364007)) (node (lf 3288670225) (lf 6913040483) (lf 15772450916) (lf 3288670225)))) (node (node (node (lf 1089541) (lf 3959840787) (lf 60480052314150) (lf 1089541)) (node (lf 1204243) (lf 4228259873) (lf 9224480056518695862450) (lf 1204243)) (node (lf 303139) (lf 16040730831) (lf 3195211) (lf 303139)) (node (lf 128105521225897) (lf 15101272277) (lf 125355600674856) (lf 128105521225897))) (node (node (lf 7231862348606289805445) (lf 6936804533563976614036) (lf 131957033566376) (lf 7231862348606289805445)) (node (lf 1243039678052057092) (lf 117111747289221) (lf 3162371) (lf 1243039678052057092)) (node (lf 88255274378863047984037892) (lf 132506252353743) (lf 3342691) (lf 88255274378863047984037892)) (node (lf 3288703013) (lf 6510338139) (lf 123157516910646) (lf 3288703013))) (node (node (lf 2751537159) (lf 1107989974287311026) (lf 132507192058063) (lf 2751537159)) (node (lf 47832446984199) (lf 118211393151111) (lf 3277079) (lf 47832446984199)) (node (lf 56627600613383) (lf 14698586323) (lf 116557896908816) (lf 56627600613383)) (node (lf 12819243183) (lf 6510338129) (lf 15772319828) (lf 12819243183))) (node (node (lf 13892722831) (lf 16845856923) (lf 811091) (lf 13892722831)) (node (lf 1794203) (lf 1925327) (lf 3326247) (lf 1794203)) (node (lf 8486322024707362447522) (lf 1761367) (lf 14228414548) (lf 8486322024707362447522)) (node (lf 91882494582086001678942224) (lf 6778806309) (lf 16108052592) (lf 91882494582086001678942224))))) (node (node (node (node (lf 155655) (lf 132503030833297) (lf 1099005867797004452) (lf 155655)) (node (lf 44533509398537) (lf 1564735) (lf 2007267) (lf 44533509398537)) (node (lf 12617728148) (lf 13758931085) (lf 3309867) (lf 12617728148)) (node (lf 26940786663433) (lf 47834259308566) (lf 15302156388) (lf 26940786663433))) (node (node (lf 4630683653) (lf 12282388627) (lf 9076870068535266394278) (lf 4630683653)) (node (lf 1812127763) (lf 1614019) (lf 16577781943) (lf 1812127763)) (node (lf 1368227) (lf 16040845519) (lf 3178833) (lf 1368227)) (node (lf 8560118009301034107016) (lf 6376087579) (lf 13087703092) (lf 8560118009301034107016))) (node (node (lf 2617434119) (lf 9002857885867424645268) (lf 925741) (lf 2617434119)) (node (lf 14295408787) (lf 1630279) (lf 3260675) (lf 14295408787)) (node (lf 125906229469349) (lf 132505178579089) (lf 3285391) (lf 125906229469349)) (node (lf 12684992677) (lf 6376054863) (lf 14228676692) (lf 12684992677))) (node (node (lf 11342520455) (lf 12416639157) (lf 7584211025) (lf 11342520455)) (node (lf 14564139145) (lf 4765294601) (lf 3326235) (lf 14564139145)) (node (lf 88859811120685952352403462) (lf 8043744303020015894674) (lf 15771762704) (lf 88859811120685952352403462)) (node (lf 8781505959783715618958) (lf 1153045214564909264) (lf 15772336214) (lf 8781505959783715618958)))) (node (node (node (lf 1597573) (lf 1080961229026328720) (lf 1099005867796758692) (lf 1597573)) (node (lf 114908697043081) (lf 516151) (lf 2023651) (lf 114908697043081)) (node (lf 12751945870) (lf 6375989319) (lf 3178821) (lf 12751945870)) (node (lf 26391030824968) (lf 1108007568621101266) (lf 16107462768) (lf 26391030824968))) (node (node (lf 11074084997) (lf 3557179428) (lf 9076870067985174806694) (lf 11074084997)) (node (lf 14161191059) (lf 1613893) (lf 7449862207) (lf 14161191059)) (node (lf 29140078370853) (lf 1712209) (lf 3277139) (lf 29140078370853)) (node (lf 1433773) (lf 6510305365) (lf 125356405981236) (lf 1433773))) (node (node (lf 13355786375) (lf 34088551858214) (lf 7584211047) (lf 13355786375)) (node (lf 12147925125) (lf 5839052807) (lf 3350935) (lf 12147925125)) (node (lf 6641602578041397330052) (lf 5839167571) (lf 3187075) (lf 6641602578041397330052)) (node (lf 3288719399) (lf 123710025162959) (lf 15436636262) (lf 3288719399))) (node (node (lf 756683911430455428) (lf 34088820293658) (lf 141303419314353) (lf 756683911430455428)) (node (lf 118759605043336) (lf 5369266184) (lf 3178789) (lf 118759605043336)) (node (lf 100616656707719) (lf 46734747664404) (lf 12080021539) (lf 100616656707719)) (node (lf 3288703017) (lf 1153045214564909264) (lf 15772418144) (lf 3288703017)))) (node (node (node (lf 1335443) (lf 3557187603) (lf 60480052543558) (lf 1335443)) (node (lf 936845489248256140) (lf 12819325111) (lf 1859795) (lf 936845489248256140)) (node (lf 6509830161) (lf 4058707078566841466894) (lf 3211591) (lf 6509830161)) (node (lf 101716705222823) (lf 123709622509781) (lf 116559507521576) (lf 101716705222823))) (node (node (lf 11074183301) (lf 103916265447589) (lf 132506789388457) (lf 11074183301)) (node (lf 46732801122323) (lf 55531042021381) (lf 7382745150) (lf 46732801122323)) (node (lf 55528894341157) (lf 6510223377) (lf 3162467) (lf 55528894341157)) (node (lf 1925307) (lf 191321466421332) (lf 13087719478) (lf 1925307))) (node (node (lf 891803995215036551) (lf 105015777091751) (lf 7449927759) (lf 891803995215036551)) (node (lf 14295408773) (lf 56630687883271) (lf 3326229) (lf 14295408773)) (node (lf 25841275035655) (lf 5839151123) (lf 98965710602256) (lf 25841275035655)) (node (lf 7449468967) (lf 14967038159) (lf 123159530176596) (lf 7449468967))) (node (node (lf 918828891648401540) (lf 12819325083) (lf 1085498367650955440) (lf 918828891648401540)) (node (lf 155037179789339) (lf 1679555) (lf 3211559) (lf 155037179789339)) (node (lf 127005338427527) (lf 9002984002601856041108) (lf 1597475) (lf 127005338427527)) (node (lf 7583703081) (lf 1594330349893869602) (lf 131956697071716) (lf 7583703081)))) (node (node (node (lf 1409359877) (lf 12282405043) (lf 135805726957799) (lf 1409359877)) (node (lf 1543675923) (lf 507952) (lf 16443547861) (lf 1543675923)) (node (lf 319523) (lf 14027448463) (lf 3244363) (lf 319523)) (node (lf 6789194545579406164104) (lf 123159866687700) (lf 126455112319016) (lf 6789194545579406164104))) (node (node (lf 1105927) (lf 9002857885867424759972) (lf 1958123) (lf 1105927)) (node (lf 1220755) (lf 125907840311429) (lf 3187075) (lf 1220755)) (node (lf 88255274414894044026257412) (lf 123709085573265) (lf 3178861) (lf 88255274414894044026257412)) (node (lf 401453) (lf 53332690001999) (lf 125356540198966) (lf 401453))) (node (node (lf 2751537157) (lf 1107986675685277862) (lf 132507192058031) (lf 2751537157)) (node (lf 1252030384766599174) (lf 127007486173319) (lf 3293463) (lf 1252030384766599174)) (node (lf 56628540203047) (lf 14295916691) (lf 117657408552976) (lf 56628540203047)) (node (lf 12819226791) (lf 6510338081) (lf 131955623329876) (lf 12819226791))) (node (node (lf 927837190414786694) (lf 9224227824150620029082) (lf 811059) (lf 927837190414786694)) (node (lf 14698111123) (lf 1794243) (lf 3162411) (lf 14698111123)) (node (lf 8486285992611741450374) (lf 52232641470487) (lf 14362001443) (lf 8486285992611741450374)) (node (lf 132503030849705) (lf 6778560549) (lf 132503030849705) (lf 132503030849705))))) (node (node (node (node (lf 1161947396767268868) (lf 132503030800529) (lf 1044961022799544484) (lf 1161947396767268868)) (node (lf 44533509529617) (lf 4228341815) (lf 2007251) (lf 44533509529617)) (node (lf 12617678988) (lf 5436465223) (lf 3326251) (lf 12617678988)) (node (lf 26391030841380) (lf 51682885550102) (lf 15436374118) (lf 26391030841380))) (node (node (lf 4630814725) (lf 12550824083) (lf 8781695141208057757862) (lf 4630814725)) (node (lf 3422740499) (lf 1630403) (lf 16577650871) (lf 3422740499)) (node (lf 1466531) (lf 14966972559) (lf 3211601) (lf 1466531)) (node (lf 385069) (lf 14967070875) (lf 116560312827956) (lf 385069))) (node (node (lf 4764917767) (lf 1499191) (lf 827437) (lf 4764917767)) (node (lf 1220741) (lf 5839118407) (lf 3293443) (lf 1220741)) (node (lf 99517413499013) (lf 132506252353681) (lf 3309935) (lf 99517413499013)) (node (lf 11611185293) (lf 12913153249393756520526) (lf 14362894422) (lf 11611185293))) (node (node (lf 9731907717) (lf 12416639145) (lf 7584210993) (lf 9731907717)) (node (lf 12349243528) (lf 5369282628) (lf 3211553) (lf 12349243528)) (node (lf 100617059377319) (lf 1744981) (lf 131951059927056) (lf 100617059377319)) (node (lf 1450033) (lf 123709958062288) (lf 131955757547606) (lf 1450033)))) (node (node (node (lf 1204359) (lf 1466419) (lf 1892455) (lf 1204359)) (node (lf 792713258540826760) (lf 516143) (lf 2023635) (lf 792713258540826760)) (node (lf 14899429518) (lf 7449731143) (lf 3227973) (lf 14899429518)) (node (lf 97318121824421) (lf 1108004270019068102) (lf 98967321215016) (lf 97318121824421))) (node (node (lf 13221568645) (lf 3557179412) (lf 132506789404901) (lf 13221568645)) (node (lf 14161240211) (lf 6778691653) (lf 901214) (lf 14161240211)) (node (lf 29139809902597) (lf 6510223439) (lf 3178845) (lf 29139809902597)) (node (lf 1925293) (lf 794715) (lf 126455917625396) (lf 1925293))) (node (node (lf 11208351879) (lf 34088551858198) (lf 62129856897103) (lf 11208351879)) (node (lf 14295408773) (lf 6912794631) (lf 3178773) (lf 14295408773)) (node (lf 8412490009117514285188) (lf 6107603027) (lf 3219847) (lf 8412490009117514285188)) (node (lf 4228259887) (lf 15101321431) (lf 1925315) (lf 4228259887))) (node (node (lf 9731940485) (lf 12819341499) (lf 132506789224625) (lf 9731940485)) (node (lf 14497022088) (lf 745551) (lf 3227941) (lf 14497022088)) (node (lf 127005875314855) (lf 1098997070630109380) (lf 12080930868) (lf 127005875314855)) (node (lf 3288702993) (lf 140752589619408) (lf 131956428636256) (lf 3288702993)))) (node (node (node (lf 1597587) (lf 3959873587) (lf 60480052543526) (lf 1597587)) (node (lf 936845489248256136) (lf 12819292335) (lf 1859763) (lf 936845489248256136)) (node (lf 158336117121040) (lf 14027448519) (lf 3227975) (lf 158336117121040)) (node (lf 97318121824393) (lf 14564384981) (lf 117659019165736) (lf 97318121824393))) (node (node (lf 13221666949) (lf 101716973625493) (lf 128108541542568) (lf 13221666949)) (node (lf 46732801122309) (lf 1459221260487139332) (lf 2105584) (lf 46732801122309)) (node (lf 55528894275589) (lf 7583965201) (lf 3228003) (lf 55528894275589)) (node (lf 1053944579064430754) (lf 1826911) (lf 116560447045686) (lf 1053944579064430754))) (node (node (lf 1122313) (lf 855785096552530086) (lf 7449927727) (lf 1122313)) (node (lf 14295670933) (lf 12027736550504854511622) (lf 3211543) (lf 14295670933)) (node (lf 56628003282983) (lf 12470404365078758055954) (lf 100065222246416) (lf 56628003282983)) (node (lf 7449600047) (lf 1008928926708973774) (lf 125358553464916) (lf 7449600047))) (node (node (lf 9731956871) (lf 16845889723) (lf 1153054011731607728) (lf 9731956871)) (node (lf 1269907) (lf 1925325) (lf 3227943) (lf 1269907)) (node (lf 127005875298439) (lf 1098995421161226388) (lf 1597603) (lf 127005875298439)) (node (lf 62125695639569) (lf 15504023779) (lf 15772467302) (lf 62125695639569)))) (node (node (node (lf 2483101701) (lf 12550840499) (lf 128108608413863) (lf 2483101701)) (node (lf 1812111379) (lf 507936) (lf 16443547829) (lf 1812111379)) (node (lf 417827) (lf 14966972615) (lf 3260747) (lf 417827)) (node (lf 8560118009301034123428) (lf 1794139) (lf 15771959336) (lf 8560118009301034123428))) (node (node (lf 1543577607) (lf 9002857885867424759956) (lf 1925347) (lf 1543577607)) (node (lf 12147925139) (lf 125908377182341) (lf 3195139) (lf 12147925139)) (node (lf 99517413531813) (lf 132505178595473) (lf 3309933) (lf 99517413531813)) (node (lf 368677) (lf 6510338135) (lf 126456051843126) (lf 368677))) (node (node (lf 2751602697) (lf 1107989974287311014) (lf 131407143362735) (lf 2751602697)) (node (lf 1252047976952643590) (lf 127008023044231) (lf 3326231) (lf 1252047976952643590)) (node (lf 56628540137479) (lf 14698602707) (lf 123154966773776) (lf 56628540137479)) (node (lf 11745419407) (lf 53332622835744) (lf 123159664394326) (lf 11745419407))) (node (node (lf 1187857) (lf 12685107381) (lf 679987) (lf 1187857)) (node (lf 12684845197) (lf 1925339) (lf 3195179) (lf 12684845197)) (node (lf 1384489) (lf 52232641372183) (lf 14362632278) (lf 1384489)) (node (lf 132503030849681) (lf 55531914428452) (lf 132503030849681) (lf 132503030849681))))) (node (node (node (node (lf 1106053) (lf 797232803100295312) (lf 9003056068993060733092) (lf 1106053)) (node (lf 114908697059469) (lf 516155) (lf 2007219) (lf 114908697059469)) (node (lf 12819062927) (lf 6376005711) (lf 3178801) (lf 12819062927)) (node (lf 22542538801160) (lf 9076798002144061571270) (lf 1925155) (lf 22542538801160))) (node (node (lf 9463472261) (lf 1482805) (lf 9076843046387410583718) (lf 9463472261)) (node (lf 3025491222364862709779) (lf 1728707) (lf 16846119099) (lf 3025491222364862709779)) (node (lf 1859747) (lf 16040714383) (lf 3293521) (lf 1859747)) (node (lf 483373) (lf 14698569883) (lf 117659824472116) (lf 483373))) (node (node (lf 4765048839) (lf 30239992635415) (lf 200118633267244) (lf 4765048839)) (node (lf 1482901) (lf 6912860231) (lf 3318163) (lf 1482901)) (node (lf 125906229502117) (lf 1008921229322190992) (lf 3342703) (lf 125906229502117)) (node (lf 12684992653) (lf 123710025195735) (lf 15033983072) (lf 12684992653))) (node (node (lf 11342520453) (lf 12416622761) (lf 62129789599792) (lf 11342520453)) (node (lf 14496727176) (lf 4698177544) (lf 3293473) (lf 14496727176)) (node (lf 96218610196615) (lf 5704933397) (lf 11274616867) (lf 96218610196615)) (node (lf 3288719401) (lf 140752589668568) (lf 125359358771296) (lf 3288719401)))) (node (node (node (lf 1335431) (lf 3691421747) (lf 61029808365607) (lf 1335431)) (node (lf 936828446616682632) (lf 4228341815) (lf 2023603) (lf 936828446616682632)) (node (lf 14899724442) (lf 7449862223) (lf 3293509) (lf 14899724442)) (node (lf 101716168335525) (lf 1108007568621101254) (lf 100066832859176) (lf 101716168335525))) (node (node (lf 11074117765) (lf 29140413874196) (lf 128108608659625) (lf 11074117765)) (node (lf 945853788618653843) (lf 5704818693) (lf 901182) (lf 945853788618653843)) (node (lf 55528894308389) (lf 7583965263) (lf 3211615) (lf 55528894308389)) (node (lf 1532079) (lf 745557) (lf 15772057652) (lf 1532079))) (node (node (lf 13355835527) (lf 30239925518358) (lf 7584211023) (lf 13355835527)) (node (lf 14295670933) (lf 56630687948871) (lf 3227925) (lf 14295670933)) (node (lf 1368103) (lf 5704933395) (lf 10939924496) (lf 1368103)) (node (lf 7449485359) (lf 15101321423) (lf 16107724912) (lf 7449485359))) (node (node (lf 11611021453) (lf 12685107379) (lf 1153054011731804368) (lf 11611021453)) (node (lf 118759605043336) (lf 22146662478) (lf 3309861) (lf 118759605043336)) (node (lf 127004935774343) (lf 972894631594852500) (lf 12214255651) (lf 127004935774343)) (node (lf 7583703085) (lf 1859683) (lf 126459138850916) (lf 7583703085)))) (node (node (node (lf 873787397950718084) (lf 3691405331) (lf 56631426072614) (lf 873787397950718084)) (node (lf 936845489248239752) (lf 105015844192430) (lf 1728691) (lf 936845489248239752)) (node (lf 1335331) (lf 14966989007) (lf 3162443) (lf 1335331)) (node (lf 128104984289447) (lf 15101272279) (lf 123156577386536) (lf 128104984289447))) (node (node (lf 13221798021) (lf 103915996881045) (lf 131957033582760) (lf 13221798021)) (node (lf 1243022085866012676) (lf 125908377247941) (lf 2105568) (lf 1243022085866012676)) (node (lf 88253503491431971867082756) (lf 12396716473473078771728) (lf 3309923) (lf 88253503491431971867082756)) (node (lf 1417261) (lf 53332690034775) (lf 117659958689846) (lf 1417261))) (node (node (lf 22541129293831) (lf 9076653869361651925158) (lf 13503521126143398363182) (lf 22541129293831)) (node (lf 47832446984211) (lf 127008023109831) (lf 3227927) (lf 47832446984211)) (node (lf 56628540153895) (lf 14430150867) (lf 13087408144) (lf 56628540153895)) (node (lf 11879702695) (lf 1843297) (lf 126458065109076) (lf 11879702695))) (node (node (lf 11745239183) (lf 12550824091) (lf 9445818464106941382832) (lf 11745239183)) (node (lf 1532059) (lf 1695939) (lf 3309863) (lf 1532059)) (node (lf 6715398561535624495238) (lf 1098997070629994644) (lf 14227767331) (lf 6715398561535624495238)) (node (lf 7583703057) (lf 1876069) (lf 131956831289446) (lf 7583703057)))) (node (node (node (lf 4630585349) (lf 12148170899) (lf 131407143297191) (lf 4630585349)) (node (lf 3422724115) (lf 4161142816) (lf 16443416757) (lf 3422724115)) (node (lf 811043) (lf 16040714439) (lf 3293515) (lf 811043)) (node (lf 8560118005452542083208) (lf 778331) (lf 131952670539816) (lf 8560118005452542083208))) (node (node (lf 2617319431) (lf 9002839869819446395028) (lf 2056427) (lf 2617319431)) (node (lf 14295408787) (lf 954875284410613892) (lf 3227907) (lf 14295408787)) (node (lf 125905692598437) (lf 132506252353741) (lf 3342701) (lf 125905692598437)) (node (lf 11879686309) (lf 6510338127) (lf 15772074038) (lf 11879686309))) (node (node (lf 9731907719) (lf 1107989974220161190) (lf 1080995317913600174) (lf 9731907719)) (node (lf 14563844233) (lf 963883583311200390) (lf 3195163) (lf 14563844233)) (node (lf 88858040197222780681601030) (lf 14430134419) (lf 125353990062096) (lf 88858040197222780681601030)) (node (lf 12819226767) (lf 141302345490649) (lf 125358687682646) (lf 12819226767))) (node (node (lf 26940249612297) (lf 12685058221) (lf 6577340466) (lf 26940249612297)) (node (lf 12684796045) (lf 1053962173398220994) (lf 3244331) (lf 12684796045)) (node (lf 26940786663461) (lf 51682885648454) (lf 15033720928) (lf 26940786663461)) (node (lf 97318390276241) (lf 128108474179749) (lf 97318390276241) (lf 97318390276241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9722fdc2c906fd 0x90a12ac255091e 0x9fc11cc239090e 0x9620a2c0d1028a) (w 0x50411c42438436 0xd2c1c0425d81a2 0x17fe18180728bfb 0x102a300c2c90709)) (q (w 0x108a202c4050906 0x12ba205c48f092a 0xf2417f46038896 0x11f41c04605879e) (w 0xddc242836e8c0f 0xdde107824c86df 0x8961128223052d 0xe261c4848d071d))) (q (q (w 0xdc21c7c3f10825 0x153428c4609819e 0x164c1cc85968c17 0x183e107822e8c1b) (w 0x1822308c3cd0715 0x17c40da4609893e 0x184e090813d0286 0x137a30ac28b0961)) (q (w 0x135406d44df8a9a 0x1866247823c8c2f 0x39230dc4d501b9 0x131c26d461d818e) (w 0x136e2258466898f 0xbbc28185310a3d 0x5ac12d461f8352 0xc4618884ac8c43)))) (q (q (q (w 0x14160d484cb0a09 0x952311c35706e1 0x11ec1fe462582d6 0x135e2a484d68c4f) (w 0x18a606380c90b49 0x18ae2c682650b41 0x18ac13382630b1d 0x137626584dc8c57)) (q (w 0x6fc0da462d81b6 0x18be07a80ae837f 0x18ce06186318446 0xe2231ac3f107f9) (w 0x125c12d4637879a 0x11f41b54639891a 0x140e28181a88c77 0x3ee1b080fb0751))) (q (q (w 0x15c431ec4a504b5 0x94231fc123024a 0x4bc11846418516 0x1916145824a8c87) (w 0xc741d2c3a507a9 0x1502323c1110216 0x115c324c2ef0c16 0x19361de86148c97)) (q (w 0x1427f8549097d 0x1946107822a8c9f 0x92a329c3bd06fd 0x9cc14b4655841e) (w 0x132232bc111021a 0x87c05744c98996 0xa4c0e181b48997 0x86c121823f047a))))) (q (q (q (q (w 0x196e11084988cb3 0x6d232ec12f0309 0xa2c32a465f8442 0x198e094822e8cc3) (w 0x1702332c12f07f9 0x5da333c5bb0882 0x12334c1d70326 0x16aa25fc4c1097e)) (q (w 0x14142a344c1855a 0x19b615685ba8cd7 0x48c0b8865f04b1 0x19be10d823a8cbf) (w 0x197c11082750931 0x19c60b88123036a 0x6a2339c283095d 0x13fc0d4464f8c9e))) (q (q (w 0x146e28d82ee89ff 0x19d613f827d0369 0x1233bc1c30479 0x19a225cc4bb0972) (w 0xa1c33544bb8246 0x12b425881d508ae 0x19ae15e84068cd3 0x40a33cc12f030d)) (q (w 0xaf41b7467b81ea 0x19fe1de85948cfb 0x40a319c35b0c65 0xd5c1c5468181f2) (w 0x9e413b84988d07 0xbbc305852e84ef 0x9c6138828084f3 0xa82297c1dd00f5)))) (q (q (q (w 0xaac1b7460b83e2 0x1a1e18a83e48d0b 0x12b2344c4790825 0xfc420a468b8896) (w 0x1a3e028825a8d1b 0x187a348c31f08bd 0x105a349c45308aa 0xfd4211469588f2)) (q (w 0x1a3c0ed817a8d2f 0x1a661c6825b04b2 0x18162d185af0c09 0x12c234cc63f0d31) (w 0x107412d469b8506 0xa4074441d871a 0xcd4175469d81da 0x78a350c05d0d3f))) (q (q (w 0x5c412b41e380ee 0x1a9616484168d47 0x1a541c146a787e2 0x1aae07b827a8d53) (w 0x8e2356c3930d05 0xdfa014c0290056 0x1abe16486958d2a 0x6fa358c2c90705)) (q (w 0x12c21341bf83b2 0x1ad606783728d67 0x8fa35bc42b086d 0x1ad235cc483092a) (w 0x1235ac49f06ae 0x17417544c98992 0x1af60ba825a8d77 0x1afe24e8149047d)))))) (q (q (q (q (q (w 0x86c12181db04b5 0x136e19a84da8d83 0x90a361c4a30d45 0x19dc11f46c58946) (w 0x1b1e14182548cef 0x15960f981f10ac9 0x1b2612a81dd0221 0xfc420b46cb852a)) (q (w 0x196636086588d9b 0x1b3e164844b0831 0xf9a31fc2450c7d 0xfd421046d1876a) (w 0x17fe01885fe8da7 0x5e2297c04d0a5d 0x10fc25441798246 0xb8615282e08953))) (q (q (w 0xd8a16fc2a505bd 0xa8c15f4363854e 0xb0615182c0857f 0x5ea0bbc12302ed) (w 0x10ec22f417b8246 0x536090814c88bf 0x1ad20a5c1210295 0x4840df46b5872a)) (q (w 0x1a4621d8690837f 0x58a0afc11b02bd 0x46c0b041638236 0x4de08c813682c3) (w 0x4ea09cc1190271 0x126c335413b8232 0x197e251865e8cd7 0x1072188c3c30621)))) (q (q (q (w 0x128c338441d8942 0x1a6612286988ce3 0x12262c4c50009 0x130c00244bd897a) (w 0x130e27d81a8800b 0x6a227dc4fd0351 0x145c17741a98a02 0x140628c82ee89fb)) (q (w 0xbba28bc51d05dd 0x148417745198a3e 0x1476295835485df 0xfca1aac52906a9) (w 0x14e41f9451f8a6a 0x14a629b83f28a43 0x130a1f9c53307e5 0x152c27e44c38a96))) (q (q (w 0xd562a5835489fb 0x12f21f9c54b07e5 0x153427d44bd8a9a 0x14062a6850089f7) (w 0x13b2267c549099d 0x152427a44ed8a92 0x14362a4850c89eb 0x147a28ac5490a29)) (q (w 0x150c002451f8a92 0x6a62a181a8800b 0x134228bc5430a2d 0x14c427344d18a62) (w 0x143e298850e89cf 0x1312293c5310a4d 0x14c428c44c58a62 0x13c628484f08a33))))) (q (q (q (q (w 0x13e2271c50909c5 0x142426944f98a12 0x13a628484e889a7 0x5a284c5cd002d) (w 0xa9c00b42f785ee 0xa8e1518016854f 0x5a295c573002d 0xaa400b42a5854a)) (q (w 0xbce17980168553 0x5a17dc2fb002d 0x172400b45318b22 0x14d62e180168a67) (w 0x5a29bc5cf002d 0x16cc00b45398b8a 0x15262e580168a87 0x5a2a5c5c7002d))) (q (q (w 0x155c00b454d8b46 0x5600a82fe802f 0xbfa2abc57505fd 0x4417f400b8016) (w 0xbfe2c485568023 0x14aa284c5890a11 0x49c154452b822e 0x148608f85208553)) (q (w 0xfca294c11f0a51 0x47c28f43f3823e 0x14c62b485308a3f 0x14d2299c5830a65) (w 0x162c29b45358af2 0x14e62be85388a6f 0x15222a1c5710a85 0x15fc2a545498b0a)))) (q (q (q (w 0x15362b6854c8a97 0x95200bc54f002d 0x129434c454f8cbe 0x15ce313822a8aaf) (w 0x8443274575825e 0x8b409685918426 0xac0a645a38462 0x109a2d9c23f0cee)) (q (w 0x17160b685c38946 0x14c22e3c20f0459 0x16b22e4c0bf019a 0x112c2d645cb8592) (w 0xd6c15145cd8b62 0x108a2e7c36f0c12 0x4bc115462782da 0x1a6615583748cbf))) (q (q (w 0x193a31dc63b0459 0x12c2327c15502b2 0x28c07846d58772 0x1b5e0f982a08147) (w 0x87c36cc35f015d 0xbba36dc0c101ea 0x85c12643ab8756 0x1b7e078826a8dbb)) (q (w 0x12c2370c47d0499 0x2c41ba46e3876a 0x1b9e19884668dcb 0xc0c374c0310581) (w 0x1bb610a847e8dd7 0x7360e681cf095d 0x148a377c4a50719 0xa540f1452389fa))))))) (q (q (q (q (q (q (w 0x1bc623d841683c7 0x1bce08d811d0c89 0x1a3237ac045082d 0x104a37bc1cf0396) (w 0x1bd237cc30b061e 0x2841aa46f58086 0x97a1aac3670742 0xa1c25846fb894a)) (q (w 0x1bfe1f886f48dfb 0x1c061ee83090959 0xa1c14e4703877e 0xfe61fc847e8e0b) (w 0xa8a383c32d05d1 0x137c0784709806e 0x1c2e010818681e3 0x2c00a80110a65))) (q (q (w 0x1c3e0a781888e1b 0x1c22388c0d506e9 0xefc25847098242 0x19ce22486728e27) (w 0x111a38ac14f04bd 0x115a38bc5190a7a 0x7ac28147198a8e 0xa3414f471b83ce)) (q (w 0x116c0b884228e3b 0x2c00885388e3f 0x61a390c5e3002a 0x1bf430f4723829e) (w 0x1c8e09487228e4b 0x622393c2c30711 0xee428c472982a6 0xccc1ee472b877e)))) (q (q (q (w 0x1cbe0fe80928e5b 0x412398c35f054d 0x1dc049473380e2 0xa54351473583fa) (w 0x35433a823c8d47 0x23603a808c8e6f 0x1ce62cc82610b75 0x92a39dc6f7053d)) (q (w 0x93a0adc28902b6 0xc14209473d82ba 0x59412b473f8612 0xb440ae84168e83) (w 0x1d0e0de813685a3 0x1d16261853b088d 0x166a3a3c14f04a9 0x128c35e47498592))) (q (q (w 0x1d2e15682e68d7b 0x18423a6c04b05c1 0x1243594611872e 0x1d3e19883dc8d67) (w 0x1d461c5831d05c1 0x17c0764753871a 0x1d5e16482e48eab 0x5323acc6b9080d)) (q (w 0xd641ba414d8cee 0x9540a786948eb7 0x1a5616484b10506 0x100a3aec1470805) (w 0x194072475f87ea 0xd5c1c64761818a 0xc4618883128ec7 0xba2189c44f058a))))) (q (q (q (q (w 0xab41fe47658592 0x1da61c986228ecf 0x12ba3b5c1d702f5 0xe64304476d88ca) (w 0xdc424086108edf 0x1dce1e586868ee3 0xe3218dc31b0221 0x9c07347758942)) (q (w 0xe32013c0c5020a 0x39218ec38b063a 0x7c414f477780d2 0x1dee16c83888ef3) (w 0xdc23bec0c901cd 0xf3c1f2477f86b6 0x1e0e145829a8f03 0x1e16107828b0499))) (q (q (w 0x1e1e0fb833508cd 0x119a3c4c35d0715 0x1c404b478b83e6 0x5dc211478d8686) (w 0x33c1ca86228f1f 0xd741e8838a8c47 0xdce06483728f23 0xa6a3c9c22304b5)) (q (w 0x44c15047958506 0x1e660b6825a8f2f 0x1e6e067849f047d 0x1a0a3cec1e50535) (w 0x127411f4683894a 0x8fa3d0c21b0f3f 0x1e8e24e8143017a 0x4420e2c1c50295)))) (q (q (q (w 0x149c27b47a5809e 0x50c3d04527866e 0x5429a47a784c2 0x1ea62ec80110016) (w 0xe241c582dd0e61 0x31429a47318942 0x7ec0d047ab8176 0xd2c1c147ad82d2)) (q (w 0x109425082de8f5f 0xe7c17747b18846 0x196e251865a8f67 0xa4614782910c3d) (w 0x57a0a5c0370295 0x1ed6209841703a6 0x13223dbc3f50b89 0x6d23dcc0b3016a))) (q (q (w 0x164411647bb84da 0xe6e1cd80e88b23 0x1eda3dec3970711 0x6f43a247b7885e) (w 0x11c1c1474587f2 0x8aa3dfc0d9049e 0x15ae2b58119023a 0x19623e0c0d10a55)) (q (w 0x98c2c38117018e 0x107620e85568f87 0xd2c2bd84a50f85 0x127408e811f08fe) (w 0x1e6c1ff83748aaf 0x12742ab8577019e 0x11fc1a482630436 0x1c421ffc11d023e)))))) (q (q (q (q (q (w 0xab42bb4557893e 0x16041fe82ab0aae 0x47423f834907fe 0x1a8a1ffc11f0232) (w 0x19d411c45818946 0x5ac05e87c08d47 0x1c46130821b04b6 0x1f062c381170ce9)) (q (w 0x86c38884810476 0x7640ce423b84c2 0xffc11d816504aa 0xa5412a423b84c2) (w 0x14aa3e1c16507ff 0x95413d816b0152 0x4f43e181b50526 0x122411d8033046e))) (q (q (w 0x86c2c381170e22 0xd2c23f403384c2 0x47c08e849f0aee 0x8f43e187c08153) (w 0xcc130821b0152 0x4760a086a28153 0x47e25282610d81 0xcc2c381170239)) (q (w 0x2a42bd8261023e 0x6d409e86a2823b 0x14ac1af80af04e6 0x188408f8243023a) (w 0x45c054857b094a 0xcc130821b0b0e 0x2a60b886968067 0x187208bc3450129)))) (q (q (q (w 0x46408d818700aa 0xce13180330ace 0x1dda08cc3bd0959 0x1bcc2b7411b84ce) (w 0xc543d840338066 0xc7c16f411d884a 0x39211bc423023f 0xcc2b5423b80c6)) (q (w 0x9ce05886848067 0x2a2295c31707d9 0x126c37540a98946 0x159e1b8810506de) (w 0x12a607c84a90931 0x1d8a2b5c49f0c45 0x10c43d6456f894a 0x15ee13387a28aef))) (q (q (w 0x173a2c3c2650475 0x127c39b45cf819e 0x188e25283908c43 0x10a2189c3c30625) (w 0x15ea212c4250916 0xcbc1894429843e 0xeae3dc83aa8627 0xb94173832d00b2)) (q (w 0xb341d5448b8066 0xeae019848b058e 0x612245c3f10cc9 0x4bc328457b8dee) (w 0xfc416484128ccb 0xb941a486988d2f 0x17c4386469986fe 0x1bae01f815e8d47))))) (q (q (q (q (w 0x1bce06b8217049d 0xcc25c84cd016d 0x1c360dc813a8def 0x1e6a388c0bd01d1) (w 0x536067849f029a 0x1bda295c52b07cd 0x1eea39bc0d701b2 0x40408181df038e)) (q (w 0x3723bbc10f021a 0x1e8e126824b0086 0xe223d6c0510711 0xf0425647b18096) (w 0xf041e1861e8f77 0xcec00547c18066 0xcc33447c38682 0x1a4e01986928cd3))) (q (q (w 0x193a2d1c0330b45 0xcc25c464f8066 0x1601980048973 0x132225ec0330979) (w 0xcc25f44c98066 0x131601984c4897f 0x1412281c0330a05 0xcc27f45058066)) (q (w 0x130e01984c289ff 0x6a227dc03309f5 0xcc39241a98066 0x187e019861e8e4b) (w 0xa4238dc0330e35 0xcc2c842918066 0x1d1601987448b23 0x187a019c0330f71)))) (q (q (q (w 0x13dc0b047b9865a 0x13dc0af47c5898a 0x1f1e04d86f5098a 0x96a3e4c2cd082d) (w 0x10bc21147cb8816 0x13ba3e6c3f502da 0x57a3e7c139098a 0x152a0afc4ff09ea)) (q (w 0x17ac00a800b0022 0x1f4e26482ee8fa3 0x11ec14387450455 0x12941c5474588f2) (w 0x1b023ebc35f0fab 0x1ec407346c184c6 0x13f429683b28fb3 0x8b401087ce8767))) (q (q (w 0xb141bf452d8456 0x12f430b47cf8786 0x1f6e099822a8c2f 0x1bda337c2610cdd) (w 0xedc28d47dd8136 0x73c22b43b78776 0x32c13186be8fbf 0x1e6625187988d7f)) (q (w 0x12c23f0c4a30f99 0x12c16f47e3877a 0x1f9e20285f08fcb 0x62a313c4a30c4d) (w 0x14421047e9825e 0x10f421d87eb8846 0x5d4347842a8fdb 0x92a3f7c43d0876)))))))) (q (q (q (q (q (q (q (w 0x55c0c4440f881e 0x1fce221861e8fe3 0x97a3fac0c7047d 0xd415f47f78946) (w 0x1fee09785ae8ff3 0x52e201814b0801 0x17623fec43d035a 0xd4c23f47ff8166)) (q (w 0x200e06280e49003 0x1422402c0d70701 0x442403c0bd0196 0xf3416f4809809a) (w 0x81c1a282f907ca 0x202e0d881ad0412 0xd2c24c849f0bb1 0x10fe21e843f0692))) (q (q (w 0x203617c837905bd 0x16fa405c7ed1015 0x79440584a30f06 0x1341da86569017) (w 0x128c2df81770c2a 0x10ec21e8421084a 0x13c32b404d8362 0x128c25082df101f)) (q (w 0x178a408c2f90362 0x1fb44068813872e 0x13440583df1022 0x82421d834508de) (w 0x1360d881ad040e 0xf7e15582ad0fcd 0xf7a3f3c2f905bd 0x61417285d90252)))) (q (q (q (w 0x12dc237832b072a 0x1342ce81e50fce 0x53c16181ad0412 0x10f421181b10fda) (w 0x1e943f347ed8876 0x128c250829707aa 0xbf417c81b30fda 0x20223f3c04d0362)) (q (w 0x128414b817707aa 0x10ec21084250946 0x10f417e82f90366 0x17aa3f6c1b1009a) (w 0x1362df804d0c9a 0x178c25082dd0f1d 0x10f40d8843b009a 0x126c3fc404d8fda))) (q (q (w 0x4bc2f887fd080a 0x3b407382630b5e 0x6240c280550252 0x1f9c2ce81e505ea) (w 0x128c211814f0fda 0x13621d843d009a 0x39c06280bb0549 0x98c3f485ae8f1f)) (q (w 0xa941af8223083a 0x16243c7805500ca 0x17c4103859d03ca 0x6c40d68209085a) (w 0x176220ec2dd009a 0xe5c2f583950762 0x1e5412c441d883a 0x4bc2d7821b04c6))))) (q (q (q (q (w 0x1e3e2f881e5030a 0x1e3a3f3c3cd0f79 0x10ec20e842b029e 0x82421684a3087a) (w 0x167402681b1035a 0x86c131814c883b 0xab42d785d9029b 0x16740c582e7025e)) (q (w 0x185c1c1478f8be2 0x8ac23e82130fd3 0x1fb6122814d0b5e 0x26c1cf83070fa5) (w 0xdac1bf838305ca 0x1fb23fcc34b055a 0x1fe42ec814d0ff6 0x1c01d878f00b6))) (q (q (w 0x79417c82c305be 0x5362f185f10b3a 0xdac37b809f07f1 0x98c3cd85d9055a) (w 0x1642d7821b087e 0x624094801d025e 0x534215814f030a 0x10ec251841d0bc6)) (q (w 0x17c42ce81e5087a 0x6b4104804d085a 0x7943c1404d8362 0x13420ec5bf029b) (w 0x17c43098402809b 0x10fe21e81b30362 0x189e21e843b0c4d 0x189c0cc879504a9)))) (q (q (q (w 0x7940a685bf02da 0x18542df404d809a 0x81430185f88c4f 0x1e3e02685f50ac6) (w 0xa0c3cac26504a9 0x1fb60a685bf0f3a 0xb1e163873f05c9 0x10fe2f8849d087d)) (q (w 0x14223fcc37d04a1 0x193a388c0630e22 0x16ba405c2110426 0x294200822f093a) (w 0x12fc2f881290136 0x16c15582ad07be 0xcdc17482e500b2 0xf0428d85010a4a))) (q (q (w 0xd2c3d787cf06fe 0x10f416483990bb2 0x204c02685f50bd6 0x1ad43fd480d8bd6) (w 0xf7c20285d90be2 0x62c17381290556 0x101436685f087bf 0x16ba3fdc1290302)) (q (w 0x55c2df82630462 0x1342fa81e5030a 0x204e24d84029023 0x1b3401a85f1057e) (w 0x204409481810ff6 0x15407680e70162 0x79421e82f507be 0x18da0c0c04d0bea)))))) (q (q (q (q (q (w 0x8aa0c0c1810586 0x1bd430b85af025a 0x11e41a9825504c6 0xdfc14185bf08fa) (w 0x17d425883850c2a 0xed41f243df809a 0x1674104834507be 0xb240d881ad040e)) (q (w 0x1342fa81810bc6 0x82423085eb101a 0x6c40d6820700fa 0x19121efc7ed0b3a) (w 0x43231bc1570de2 0xab424547fb81ea 0x8ac09785f0901b 0x121c10d85af0ffa))) (q (q (w 0x167414186fb041a 0x1ff63f681e50536 0x16c10b84bd0c35 0x1fc4128864500b2) (w 0x1ff42df81570516 0x1342fa859d06f2 0x62a30dc1e50fda 0x98c02d85af025a)) (q (w 0xa0c12a85bf0c2e 0xd4c25886f50b7e 0x17ec1c2863708f2 0x186c2f183bd0592) (w 0x1342fa81e507be 0x1aa21efc7ed0b3a 0x1422169c2d301b2 0xe64074461b8176)))) (q (q (q (w 0x55c378824a8d53 0xa2c12a85be8497 0x1d3407346f18506 0xeac2ec474d871a) (w 0x10243a682ab072a 0x4a409780b10be2 0x18442f5822b045a 0x121c24b821b0b5e)) (q (w 0x1e74141825f041a 0x17d421e82f90b3a 0x5342df84a5009a 0x664378829a829b) (w 0x5361ef81e5029a 0x1abc1a981590c2d 0x142400c86010bf6 0x43c08880f500ea))) (q (q (w 0xbe42f583d5077a 0x17d40a685e305fa 0xe641f643ab809a 0x79414d82830756) (w 0x121e05986168757 0xb241bf83b507d1 0x11b4235804d0bea 0x5342f1834b07be)) (q (w 0x5341d885ea829b 0x167410383ab0bb2 0xa6c14182550332 0x6c40d6846b08da) (w 0x5361ef824503ca 0x1f40cc86c70f1d 0x6b40a6820b0412 0x53620e83df0362))))) (q (q (q (q (w 0xa2c31b87f90961 0x6540bd419982ae 0x1442b741958092 0x100a104c17b02f2) (w 0x53421e8197031a 0xdfc255829a8417 0xb2420b841908f2 0x17d40a6814f03ca)) (q (w 0xf341c343ab809a 0xbe4252816b05c2 0x5341c9820906ae 0x178c20e81b1009a) (w 0x126c10543878756 0xd1c25b846e8417 0x1a3422585f9040a 0x10ec0cb820b0be2))) (q (q (w 0x5340a782f905ea 0x82e02685f5070e 0x178c10583950411 0x53402681b10756) (w 0x82e02882e08413 0x6360cb818d0809 0x4a4202846b07d9 0x16741038185068a)) (q (w 0x6b400382bf031a 0x5340a781e505ea 0x412003c2090362 0x17fc14082bf006a) (w 0x65c102843f031a 0x6b42f8800702f6 0x53417a81b30362 0x3b2003c209009a)))) (q (q (q (w 0x1340a681950326 0x10d40c040358362 0x1a9c2f180350b3a 0x1342fa800707ee) (w 0xf8a003c14d029e 0xcac34583b5096a 0x1c2fc844b08ce 0x1e02685f503ca)) (q (w 0xd61cb82c90bc5 0xd2c1bf84ab0f39 0xe5c01a85e30832 0x17d40a6814f000e) (w 0x17ac10485d9009a 0x1e10485d90762 0xb8201ac69d0e61 0xab41b5404d809e))) (q (q (w 0x6061de8694829b 0x14220c6c74307f9 0x1a4c256419380ea 0x8aa0cac3d9075a) (w 0x114c25641978422 0xf041bf4207877e 0xe1e164820986a2 0x7341d5c4c30a75)) (q (w 0x1c1415081bb088e 0xf8e262871a87bf 0xcda20ec71b0541 0xacc1fe443f8a46) (w 0xa1c257446b8262 0x11be0f9829a88db 0xa6a291c16d04a9 0x7a430f469583de))))))) (q (q (q (q (q (q (w 0x1d0e27d84f28de3 0x1e3e183830b05c9 0x1ab23a1c74302c1 0xa1c28146ad894a) (w 0x14bc088479d851a 0x5b4237859c8fdb 0x1b3e36785f48fe3 0x98c12d814f0fe2)) (q (w 0x180c2fa47f18436 0x1b3a3f8c7f10946 0x90c12a84a3029e 0xa0c3f846cf84c6) (w 0x12ac1bf46cf8d9e 0xb2420b841908f2 0x954251814f0bea 0x1fc613182830486))) (q (q (w 0x14bc403811b02f5 0x95408884a31012 0x98c17c81b10486 0x62432487de8a5f) (w 0x201c0a780e500aa 0x103425187ef04b6 0x18723f7c21b04c6 0x1fe60d8817b0092)) (q (w 0x62c1fb81eb088d 0x13f402a85b30a76 0x86c13180c701ca 0x12043fa81290b3a) (w 0x16743f787f904b6 0x17c23f7c21b04c6 0x5ac36688070f4e 0x1bfc3d747fd829e)))) (q (q (q (w 0x1dbc27c85d90f6a 0x1fd430983f10f66 0x1ff412d86390902 0x5f43cc85f50592) (w 0x9140d981b10fde 0x12bc367821b04c6 0x1fc425883c10786 0x1a7438887f88d9f)) (q (w 0x96c1e6803501da 0x1b3c2f18397094a 0x1b3e2c482630436 0x1c4625784650535) (w 0x62406c801d097d 0x74c12886f3030a 0x14042a084570fbe 0x12bc18781990a36))) (q (q (w 0xa2c30a87110782 0x1ebe36785bf0a83 0x46c072806300f5 0x31c13382f90362) (w 0x167408dc1b10cae 0x16fc30a83b50f5e 0x19439847af8d9e 0x201c03d85f501ce)) (q (w 0x1674161880f0c6e 0x162432b811b0712 0x18541da82f90362 0x178c1cb86cf0b7e) (w 0x1ec4284411b8f5e 0x193a2c4c0ed0d3a 0x62c0c4812d0256 0x1ebe251842a8d9f))))) (q (q (q (q (w 0xa0c1e687a50f79 0x1fbe24286108f7b 0x1f4039c0730209 0x4541cc80c9004e) (w 0x113c17783af0bb2 0x1f0428284e7095a 0xa6c14682870f3a 0x17ac17a81ad0542)) (q (w 0x12bc14387c08fe3 0x1fc40f48465095a 0x4ac3ce41e98886 0x7c402e829b0316) (w 0x45c03681928fe3 0x146407a87f10ac6 0xebc3e78103020a 0x38c07085d90696))) (q (q (w 0x46c2d780070732 0x53c3fb85f481c3 0xa0c14381890d9e 0x53c3d741178536) (w 0xf7c1fb8679086a 0xf941da84b10532 0x158c1a282df08e6 0x39c02a811703e2)) (q (w 0x142404c82230176 0x1c21e82f90876 0x17e408d85af06f2 0x4ac2d141938b3a) (w 0x17c039443d8462 0xa3421e80b101ce 0xec17a81ad0536 0x1b3e02f80e680e7)))) (q (q (q (w 0x7c42d185630162 0xec03981eb039a 0x38408d85af0326 0x9c2fc82650b3a) (w 0x17e4132859d01c2 0x454382841c81c3 0xbbc28c84e90fe2 0x17641a583af0f9e)) (q (w 0x17ac08d85af0732 0x1cc0e6843c883b 0x3a40c980b10076 0x3842ce841d0d3a) (w 0x6cc14085af03d2 0x1ce2f5811b035a 0x1e542fa814f0d49 0xa0c14687450a46))) (q (q (w 0x21403f87648327 0xa6c0e78457022a 0x15140c984af053a 0x1f3c177851909d2) (w 0xe642ec834b075e 0xa042d781e901c2 0x17ac08d81ad0366 0x18c30d407f80e6)) (q (w 0x1fc076869d01d2 0xa040f480e100e6 0x17ac08d81ad0366 0x16740f8829a80e7) (w 0xd1413287bd0ac6 0xf942c48509096a 0x9c1e687d707ce 0xa0403985e3072e)))))) (q (q (q (q (q (w 0x17ac08d81ad0366 0x10c01983b2804f 0x12bc187839f0f66 0x198430a85c7049a) (w 0x9c2df820f0516 0x9e2f5811b0b5e 0x1062039c0d30cf9 0x21612a807f829e)) (q (w 0x18542df869b0a5d 0xbf417c83d707aa 0x38601383bd06f2 0x46e221844f0c3d) (w 0xa3408c8193875a 0xef437e81f30536 0x4120f4c59d004e 0xd1c08880c9010e))) (q (q (w 0xec423a82830bb2 0x17e414084b70962 0x6cc21d81ad03d2 0xf5c1ea800705ea) (w 0xef41bc82fd05f2 0x17d2043c0e1004e 0x1e54291814f0d5e 0x9c1de869b04ca)) (q (w 0x6b6326802681c3 0x21c0d680e10b7d 0x3860338802810f 0x19520d6c3ad0f71) (w 0x8ac145829b02fe 0x57416941e9841e 0xb4e1ed829c8503 0xbd60e881d50829)))) (q (q (q (w 0x12403286db0a11 0x44c06380e50ac6 0x96c141829d004e 0x129410d82630486) (w 0xbba17ec0870bc6 0x113c290847f0742 0x8ac09786e70896 0x16425f4347804e)) (q (w 0x45c0a78185025a 0xd1c106821304be 0x178c252850509fe 0x1bf40f98283010e) (w 0x45e14682fd0b5e 0x8ac0c2820d0e29 0xd1c0958116868f 0x21c2f184a503e6))) (q (q (w 0x45e17e85af0506 0x1424058806701c9 0x834111816b045a 0xf56132825904aa) (w 0x178c25281170b3a 0xa0c17e85af010e 0x12dc23841178bf2 0x9c1eb80070876)) (q (w 0x17641ca874c800f 0x193c37d80b3092e 0x17d425282f9029e 0xe543ff43db8162) (w 0x15402c80e7097e 0xa641ef44158162 0x178c1ed84150312 0x45c2308283010e))))) (q (q (q (q (w 0xbf42d786fd09fe 0x5643e443db851a 0xf6c11685a308f6 0x17c4003842d0bea) (w 0x45c096812f0256 0xa342ce82fd0b5e 0xf740ca8668800f 0xd1c14c81eb0e06)) (q (w 0x178c25286fd000e 0x45c2308283010e 0x167417e85af004e 0x21c2f184a507aa) (w 0x12c414182fd0b5e 0x5fc11540078c4e 0x45e107829b0caa 0x5663d1800509b1))) (q (q (w 0x8ac021809b0042 0x83c2e383770caa 0x656106866282ff 0x1de217ec35f0c61) (w 0xec401343478226 0xbe617c82e0804f 0x128417c82970f49 0xe5434183890716)) (q (w 0x6c401385d906ae 0xed404385e30366 0x2d425f4007800e 0xc3c1838466804f) (w 0xdfc02287dc810f 0x62a0d8c34b0bfa 0x62a098c01b0262 0xc342564025804a)))) (q (q (q (w 0xbe61a5814c8367 0x1e741e187df095d 0xf6e32584ae87ab 0x58a1efc3af05dd) (w 0x10560c3818b0396 0x1c5a20ec047030d 0x6940b1443b875e 0x1054386813b0312)) (q (w 0x28e051826a8277 0x4ea0d2c28b095d 0x12f426284f309de 0x61c3868188887b) (w 0xf041e182ee88e3 0x4ce099823088eb 0x11c2284c2630d89 0x4ea238c47f048e))) (q (q (w 0xfcc29084eb09f2 0x4ee21e80a508fe 0x131429084ef08e1 0xb2409d80d70992) (w 0x4ee022834b05c6 0xfce28d84d701b5 0x4ea238c4c701b5 0xd2c1bf85fd055e)) (q (w 0xabc16287d28277 0xd2c09d836a898f 0x55430f413b85f2 0x7c01242f9859e) (w 0x13be0ba8426804b 0x62a291c01b0e15 0x1c6a297c01b0042 0x10fc175447188e2))))))))) (q (q (q (q (q (q (q (q (w 0x11430b4563858a 0x167609582308b13 0x62a243c0b5090d 0xab421e45af8376) (w 0x1d4029443d8046 0x11409686168b7f 0x7c238818a8bb3 0x176411782110b12)) (q (w 0xd2c1bf836b008a 0x146429444718bfa 0x8b2294c2c50592 0x11c609d84710426) (w 0x10f22c4c3af0a35 0x11c2171c2c905c6 0xd2c1bf8045090e 0x7cc293443d8bfa))) (q (q (w 0x14bc175841503e2 0xb8c0d8801b0042 0x185a171c2c50592 0x26c17144878136) (w 0xd2c1bf804508e2 0x58a171c43d0bfa 0xb1416482ef09f2 0x2d4096860e887b)) (q (w 0x11c425f858888e3 0x149e16280d701b2 0xdfc29381b10275 0x6c617185fd0696) (w 0xf7c30f84e30145 0x91c0dd82c5075e 0x14bc0c381510492 0x4ec0d8801b0042)))) (q (q (q (w 0xb8c2fe837f0a4e 0xba2051c3b10696 0xb2c263413b807a 0x6c6020841c82a3) (w 0xe0c021803d030d 0xbc0e241b18362 0x71602a8188805f 0xacc3d982130991)) (q (w 0x91e097836b045e 0x84c171c30b0fd1 0xdac11782470566 0xe0a117c12f0696) (w 0x21c223424781ae 0x13240f3853b05de 0x4b42ce85a30972 0x107611682130462))) (q (q (w 0x187c02c871b0e51 0x79c26144c78a32 0x10c22381890a76 0xc3c1c1878b007a) (w 0x1074263830b060e 0xe7c2ce822d0422 0xb8c2c4441d8696 0x2d41a581b1097e)) (q (w 0xda420e42e38166 0x36c1c144c78146 0x1417784d90616 0x2cc05a834b0066) (w 0xb2c02c82e689b3 0x149e0f9843a89c7 0x1464293879d0535 0x138c26c4527873e))))) (q (q (q (q (w 0x28c20e84c7073e 0x6c4171822e883b 0x28c1a5841d025e 0xda43c78588845f) (w 0x1efc2e380b3097e 0x28c238834b041e 0x10b4200422f845e 0x107606b86dc85c7)) (q (w 0x6d2171c3f505c5 0x1c2a741b5800e 0x131e003867088e3 0x19d226cc0070cb1) (w 0x1c0df44e3800e 0x2e003800a837f 0x52008c0070021 0x1c3104015800e))) (q (q (w 0x153e00387c28a77 0x11fa003c0070eed 0x1bdc1c1809f0a52 0x1d1c0c34529890e) (w 0x178e005854c8bb3 0xa840c5805d0229 0x13a429381eb037a 0xec405183c308ea)) (q (w 0x149e144850289d3 0x17ae0c4803d0705 0x12ba17cc2f90af5 0x10522bdc1d303a2) (w 0x6c010846b07e2 0x140a20ac0b70002 0x111423f821905f2 0x54c2f5421987e2)))) (q (q (q (w 0x13f4261871b0616 0x2dc37b84cd09a2 0xbe615684e882a7 0x10f210cc3f90431) (w 0x10f60c2829b03a2 0x105626784f50829 0x111422083d50879 0xe7c1e185190a8a)) (q (w 0x27c1c1821907f2 0xc17c836b0136 0x13a41e185190696 0x6c210cc0a3073e) (w 0xdac15984bf07f6 0xf0c28d8219082a 0x8bc051834b073e 0x1114148421989d2))) (q (q (w 0x35c20e83830616 0xe7c27482190696 0xa441ed42b38146 0x1b7c27d42918432) (w 0xa7408a84e509be 0xa4418583830492 0x4c429181e703e2 0x6c423d83f10dee)) (q (w 0xe7c1d8822f07fa 0xbe41b582b30146 0x110422282190696 0x8540a9413189d2) (w 0x1114098802107f2 0xacc051839f045e 0x8641a582f906d6 0x12743ac40a389d2)))))) (q (q (q (q (q (w 0x178a098c1430866 0x160a0a9c0150022 0x86609281210f3e 0x8be219813f0809) (w 0xa4600580150a61 0x1ed2159c4810c31 0x1b401c42f98dea 0x14b40dc829a8073)) (q (w 0x48411f43d58456 0x3142a543db824a 0x8040da44158176 0x50c337443d83f6) (w 0xa4c0da446b893a 0x3e40864295852a 0x139607a800689bf 0x19c2af8429002d))) (q (q (w 0x1532274c06300d2 0x1c033806301ea 0x19b2003c56d01ca 0x4c615585c10262) (w 0x8b41b5821302a1 0x16220a8c3af0696 0x26c05a84bf058a 0xa420a8c04502a2)) (q (w 0x5441bf42918022 0x13d610d879882a3 0x5462fe834b02a1 0x13ee3cc84950b89) (w 0xab403e84410ac5 0x12740ba859900d6 0x15a410d84d904b6 0x1542cd82b30782)))) (q (q (q (w 0x1ac41c180e50052 0xa605183bd0696 0x12bc12881d302c1 0xb2c014858f0516) (w 0x13e41a583830d62 0x12fa014c0a308ea 0x8342c787bf01ae 0x166424e823d09b2)) (q (w 0x15417382ad055e 0xacc014837d01ca 0xf0c28d85690696 0x1b02014c0a30782) (w 0x19042c7407d8946 0xb2c2cd816100fa 0x72427c83830d62 0x163c14186c881af))) (q (q (w 0x10ec0f687830536 0xfa425a8461066e 0xb9c17482ad0656 0x35c1be80e500aa) (w 0x1404292802909c6 0xed42b4834b08ea 0xef42cb83c30782 0x11d2014c0c70146)) (q (w 0x74c023816109f2 0xe0c25782510822 0x35e051828b0696 0xabc1b5801b05cd) (w 0xd2c23a84c90393 0xace15787d283db 0x35c1be80d903d9 0xa4315828b083a))))) (q (q (q (q (w 0x1b143a440298146 0x18ac2c784b10506 0xd2c014837f0c2a 0x12043a040298146) (w 0x51411f84e3052a 0x7b610d814104ba 0x40c11c80f70c25 0x86610c86cb09c6)) (q (w 0xfa624e86b90805 0x199a208c451095d 0x14a427183f70aee 0x150c00c806704ba) (w 0x15c42de823b09ca 0x152212ec267076a 0x10aa0f6c58503da 0x128c0b682570ce6))) (q (q (w 0x27c23f83ef03da 0x152204fc21b0132 0x6427a858509ca 0x9742c3809f016e) (w 0xe0c16186b10596 0x661e08267076a 0x26c06d8001016d 0x134c014834b0032)) (q (w 0x86200cc47509ba 0x10bc1f4409f84ce 0x27c33685bd0286 0x99c1a582ad0d62) (w 0x13a419a813083db 0x99c15682e9013e 0x4c272409f80aa 0xdf404f80e48263)))) (q (q (q (w 0xd2c00c836b03da 0x660148267076a 0xb2c1c1803d05cd 0x5bc217819e813f) (w 0x66063801882df 0xacc0e4873706d5 0x364145841d0696 0x6406bc0d706fa)) (q (w 0x162200cc3c10786 0xdfc02280db09ae 0x17f404d85fd0696 0x36e00c834b0f9e) (w 0x19c2a187a70a65 0x26413380e50476 0xabc15680450c2e 0xd2c1bf80db06d6))) (q (q (w 0x31c01480190bfa 0x1a00cc0190c2a 0xed4051858d0c56 0xd2c1b580b10032) (w 0x8bc0b785cc8053 0xa0c14a84af027e 0x2ec2a680630c4a 0x1e2b68007018a)) (q (w 0x128c3db86910f99 0x18ac00384c081b7 0xed42d080a30b1a 0x1e01482ab0032) (w 0x5b4014c69b04a9 0x642d0858d0b96 0x18ac003834b06fe 0xf0c06b40078146))))))) (q (q (q (q (q (q (w 0x1e00386150782 0x8aa00cc0b101c9 0x1e7438840d7837a 0x1f7c14d413f8886) (w 0xcc23a416f895e 0x1c1a5836b013e 0x8c40de8138813f 0xabc1b480070146)) (q (w 0xf0417784f1055a 0x21204fc09f0786 0x73414d40858506 0x27c0a880068147) (w 0x27e21884fa800f 0x108a0a8c237084d 0x1f940d041c98d22 0x86622d842283db))) (q (q (w 0x8be06384e30471 0x102c18f843d03d9 0x5b43cc809f0442 0x28e14680a2813f) (w 0x111a0f6c3af0c3d 0x3e408042378756 0x8ee19582e48473 0x6d212bc2850a4d)) (q (w 0x97c24a82210432 0xb7a10cc4a3052a 0xc9c32b404f809e 0x109a12ec45d0646) (w 0x128c3e541c98392 0x12b414386928567 0x10b43af431f8962 0xd2e14a8470864f)))) (q (q (q (w 0xd8a1b5c12b0455 0x196c13d80ad074e 0x3243d540ad8442 0xd8e1ca868284f7) (w 0x1c7a1bec21b0d7d 0xf6c26c43a78946 0xd61e680348757 0xd204fc431013d)) (q (w 0x2ec0984035872e 0xf6e189861e8263 0x39a087c0f9021d 0xc0415f43e980ca) (w 0x36e0f080da8877 0x164221ec35b0c5d 0x4ce0998231026a 0x96a0b1c03f02c5))) (q (q (w 0x1c7222dc1250246 0x116c1a5447583ce 0xc5c04a434b8946 0x137603c811108b7) (w 0x1e72272c1d90369 0x102c12f41ef83de 0x12c425682830892 0x1f82205c4a3077a)) (q (w 0x7bc15040db81b6 0x88412f41ef853a 0x13d6108822c89d3 0xe1227dc0c30cf5) (w 0x11e06c824f008e 0xa8a293c2c305cd 0xadc17f8011002a 0x1a141754529857a))))) (q (q (q (q (w 0xad21f0c32b07c2 0xb4047450b8a16 0x2e2296c2c10062 0x158e25c8545899a) (w 0xe022b8c3531009 0xe062b1848706a6 0x121e0f981f70aa1 0x15de05f80cd0a95)) (q (w 0x8c2047c075011d 0x9ce097857504e6 0x9522c8c5050e31 0x11e41bf45c582f6) (w 0x42c1d281108bc7 0x17ea1d2c07709ba 0xb6c21544dd88fa 0x15420b9c45d02e6))) (q (q (w 0xbfc15340918122 0x11760fe81b485ff 0xa0c145825f0b71 0x62c0b181848bd7) (w 0x15c62b8856282c7 0x13622f8c20f06d5 0x392067c0cf04c6 0x75422b44d980be)) (q (w 0x3241b74457895a 0x10141fa84368beb 0x62c15581290812 0x17e60fa805d0d76) (w 0xb2423c82f90709 0x98c1d542f98bf6 0xa2414287428bfb 0xad2307c377049e)))) (q (q (q (w 0x184e17482e5003e 0xede309850d076d 0xa042b18353048d 0x20c15042478592) (w 0x18041a986168107 0xe641f242818bf6 0x1866024825e8c2f 0xa6a30dc6e10d61)) (q (w 0x5d412f4621851a 0x189e04d85628c4b 0x19060a482bd0811 0x7e60fc84c30a0d) (w 0x163a283c1130e59 0x4d4115464f8516 0x107412680d90f8a 0x182a126c20f0caa))) (q (q (w 0x1164369460b8226 0x196e00e81848cb3 0x198e25f85890ac5 0xc6e1e7831b07c9) (w 0x178e39f83070bc5 0xb861c683d305c1 0x108c210805102ed 0x122424786aa8cdf)) (q (w 0x19ce0f082968ce3 0x19d62d280070b4d 0x1ada2bcc0070af1 0x1ea233dc2c30892) (w 0x12ca33ec721000e 0xdb2259c3bf089e 0x1b8c1c546838a52 0x1a7624484910d0b)))))) (q (q (q (q (q (w 0xbba1c0c5710701 0x3543b44571875a 0xf0c1d946a5893e 0x12c432683c10d57) (w 0x1c2da46b1800e 0x17e235fc5b70d6f 0x78415946c9866a 0xace0d5817108e2)) (q (w 0x11c60918127084d 0x18fa365c2630c7d 0xa2c2a1463f84ca 0x1b76141825f0da7) (w 0x3c00481250026 0x112425781230942 0x48c09384a10846 0x3c0a846df8b0a))) (q (q (w 0x185a0a8c1270246 0x11241da857f023a 0x48c25784b10fc6 0xa2c2bc800f024e) (w 0x15f40a884a30a86 0x3c00485850dbe 0xcec00b411d8026 0x162c25a86c907d6)) (q (w 0x4c217842d0a62 0xdb21f5c00f0012 0x120424683eb0582 0xdb61cc82f10012) (w 0xe641b686870855 0x12c41da83bd0afe 0x1c29a81270246 0xdb600780090026)))) (q (q (q (w 0xa0c14587f70a85 0x1614091812506da 0x3c0048013023a 0x150c14586b086db) (w 0xdb416f842b0946 0x161409381230afa 0xb7e009800f0012 0x14d41ca83570d09)) (q (w 0x1b7400780130012 0x240098123024a 0x49436e436d801e 0xb7c2c284a10246) (w 0xfae009800f0012 0xebc13cc2790789 0x12c418783b106f2 0x1614250836d095e))) (q (q (w 0x12ba16fc3eb05be 0x2409280130dba 0x106c2248123001e 0x4762c2811d05be) (w 0xb7e09381211025 0x114c39283bd0765 0x14cc34b844508aa 0x14d4164820905be)) (q (w 0x24009800f000e 0xdb6124860085bf 0x16c14d84ab0501 0x10cc29881570306) (w 0xb9416f84630a6e 0x102415582e7007e 0x160c24d81270242 0x47416480070a6a))))) (q (q (q (q (w 0x16e009800f0012 0xed40c1c6170afd 0x104c23c837f07b2 0x102415582e50656) (w 0x160c24d81270242 0x4c00780070a6a 0x10fa140c2c90012 0xdfc02e820907b2)) (q (w 0x105c21984790a62 0xa04231805b0a6e 0xaac17282e70bc6 0x4842c1849b0812) (w 0x1c29a82c9024e 0x24009811d05be 0xf640c1405b801e 0x3c19580070a6a))) (q (q (w 0x60e1da80090026 0x60c10484450e49 0x1a9c0e982c90bc6 0x99c3cd41838d2e) (w 0x91a104c121024a 0x153409982e5003e 0xba401f84350412 0xb7c20683f70306)) (q (w 0x74c00385350592 0x47402d86970d4e 0x91e00780090026 0x13cc1c183530979) (w 0x4cc12386eb0f8e 0x7c01f82090a9a 0x5f40c182e905ca 0x1a5c353843503a6)))) (q (q (q (w 0xb7c02d83f707e2 0x4c16480070a6a 0x474206800f0012 0x1294170836280b7) (w 0x145a099c39506ae 0x28428e800505a2 0x4d41f883f90742 0x202a002c20f0ca2)) (q (w 0x197c22286cd0046 0xe3429882c30916 0x142a184a50c7e 0x14e429a839506ae) (w 0x1600780130012 0x150c097863f0ad1 0x2400985c70462 0x2429c8005001e))) (q (q (w 0x1608e800f0026 0xd5c2e380b106e1 0x4c0048535072a 0x14d40998543001e) (w 0x126c00780130012 0x47420680050b06 0x2400985390a6a 0x15ac2b64005801e)) (q (w 0x4c29c8535000a 0x187a002c00f0012 0xe7c0f381eb042a 0x1e0c32284af061e) (w 0x14c40ab828b0c2a 0x484092823f04ce 0x242a1856d023a 0x15b20c1c013001e)))))))) (q (q (q (q (q (q (q (w 0x18442bf41d3818e 0x60c24084850762 0x24009853903a6 0x1b2c02d8005001e) (w 0x2402d85390ada 0x9e20c1c00f0026 0x12c41d883af08a6 0x129412f8283095e)) (q (w 0x1408e81250246 0x4c00780090a72 0x4960ab86608247 0x48c2a1811d0a62) (w 0x74e009800f0012 0x83c05980b502b1 0x826185861e82b3 0x3c00485c70a85))) (q (q (w 0x1bfc12742478026 0x13b425f813902ba 0x5740ac413989fe 0x6e409c82850caa) (w 0x2d432881d302fa 0x83c0ad82470166 0x48c2a18005023a 0x3c004805b0306)) (q (w 0x48c2a187830026 0x3c004801300b6 0x260598026800b 0x3e09381210805) (w 0x9e145876d0f05 0xa9c15286e30721 0x152208ec00500b7 0x47608e84a10c06)))) (q (q (q (w 0x14d2090c4a50da5 0xf343e883950762 0xa9417d8391071a 0x1415382f305ee) (w 0xe4208ec11d0242 0x10e2090c2a7054a 0x48e215842102da 0xdd424d84410a65)) (q (w 0x14d415382a304f6 0xbdc08e8721000e 0x47600282fb05e6 0x1d6a093c3990be9) (w 0x113c2564139893e 0x32c29c4159810e 0x17c29c40cb817a 0x19c29c415d80ca))) (q (q (w 0xbd439d418380c6 0xb5c32c41b987e2 0x91e0f986e683a7 0x412140c1f30309) (w 0x6ec15041c38386 0x3241cc80e685a3 0x404138810485bf 0xb861e3878884e3)) (q (w 0x16fa01cc2bd0071 0x1d432383a503ae 0xd94314837086c7 0xe8615b836e8707) (w 0x39a1d2c4970c21 0x173412343c5818a 0xcfc0a942478b62 0x7dc26d43c78672))))) (q (q (q (q (w 0x136190804c83ef 0x12ea1f5c2dd0add 0x146210842300a2 0x1a0a209c2770951) (w 0x12840e944178936 0xe5c1cc867483a7 0x10d628686128837 0x54a21cc6f50e79)) (q (w 0x9aa231c3d107a6 0xa4c274426b842a 0x15b40fe8203036a 0x10b40e941fd894a) (w 0xa4e22b84b083a7 0xcb4256830d05c9 0x17c047430d877e 0xbac02082d4811f))) (q (q (w 0xb743ba445785ca 0x12a625287928917 0x120415585270719 0x18a41ab837106de) (w 0x12ee02a839506ca 0xd9426dc62901cd 0xd1a25dc3950976 0x78422f43478516)) (q (w 0xc418182be89d3 0x9b40e084e48063 0xb0c03f825e8383 0x1fe1c58389092e) (w 0x5c405481e104bd 0x47c2e140a98946 0x361af800d07ea 0x86c13682530479)))) (q (q (q (w 0x1b141198402823f 0x124424e83f5015a 0x108a056c35f06b6 0x2ac056811f001a) (w 0x3624e83f50946 0x132c36282350805 0x3424c827704ea 0x127410d83f50946)) (q (w 0x2ae24e875c801b 0x3405580a90369 0x3610d83f50026 0x4e29a80070a71) (w 0x1a3a056c0070ba5 0x128c0ba85c304c6 0x34009821b07ea 0x14a4200401386fa))) (q (q (w 0x9d424c8359023f 0x127410d841f04be 0xfd41d380ab036a 0x1164251801302a2) (w 0xa9c13184c682e3 0x5d424e83f50292 0x101c33582a28467 0x109c0ba8233046b)) (q (w 0x2ac24e800d02e2 0x128c009815107ea 0xa940a4823482e3 0xfd4211842102ea) (w 0x4c0a8800d093a 0x47429b42338946 0x127411a8149023b 0x170c0548690846b)))))) (q (q (q (q (q (w 0x86c1fa823502ea 0x128c0098151001a 0x4e11981710466 0x2a625182dd09dd) (w 0x12741fa87090805 0x4861da812082a3 0x5442038149095a 0x128c21084710892)) (q (w 0x4c054800d093a 0x524201415187ea 0x2a4006849d054a 0x3c009815107ea) (w 0x128c312400d893a 0x86c13186bc801f 0x4c1be811c8027 0x17f2006c00d085a))) (q (q (w 0x32009c49d0946 0x1652006c013017a 0x2f62c98013800e 0x192a08fc49b023d) (w 0x73c232830f073e 0x54614d84b1095e 0x33a0b8c221037d 0x19240b740cf893e)) (q (w 0x12bc258830f073e 0x5d60d683dc82df 0x153a0d6c2d70fcd 0x1541f041bf85c2) (w 0x1df406483e707ca 0x18541da86750836 0x169c2d0864d0b52 0x8d60dd829a8467)))) (q (q (q (w 0xdec10a840f0dd9 0x12c430d83c10d26 0x17ec1a8869284a7 0x94e129828f0956) (w 0xc2422382b105c9 0x12fa13bc5190626 0x187c13b83090276 0xe141bf835106a6)) (q (w 0x13fc3e0853f095a 0x12b209dc5030a0a 0x1ab213bc4b103aa 0x127432042b1879a) (w 0xc4e2168658857f 0x48a01cc0d30071 0xc743a641238946 0xe160be86c886f7))) (q (q (w 0x9c21f0c7830b6d 0x9c2017c02f0386 0x75c33741c38bfe 0x150a207c4730846) (w 0x107e15282a70dde 0x12d2213c0070ba9 0x116629583e50672 0x103a232c0c30efd)) (q (w 0x12840a481430876 0x10b4171832707ea 0xaec1714471893a 0x12461a2872e88e7) (w 0xf2e19d83cb07c9 0x12b20d9c30b0365 0x1062183c309060e 0xb9a0e8c1d103aa))))) (q (q (q (q (w 0xf241f34309856a 0x131e07c83a88933 0x139609382ab0d41 0x18da276c3590edd) (w 0x86c31e44ef8e4e 0x145e1d7843e8a1b 0x9da28ec1eb0541 0x18541f94277877a)) (q (w 0xd4e1a9835108a6 0x1c1a1f9c56d0069 0xae41b74527858a 0x80e101845c8573) (w 0x1f54398848508e5 0x6b40a9856d079a 0x54e251839705c2 0x54c1e684b507cd))) (q (q (w 0x15320a9c5a9072e 0x136c09880730d66 0x10b42d2839907ea 0xe6425183e7096a) (w 0x3c2a640738b4a 0xa0c06680bf092e 0xf2425883a1082e 0x1cc1da8605079e)) (q (w 0x169c00385a50732 0x49a039c5a902a6 0x33606680e7005a 0xb141f283b50cd1) (w 0xaac16082e7067e 0x18a40738055024e 0x12ec2d38445019a 0x16c420d840d06ca)))) (q (q (q (w 0x16a403985ab0882 0x174183843e819b 0x13043a582e5075e 0x19d41e683890586) (w 0x110420d80cd0b4a 0x1ce2d480730b56 0x4ea066c5a50762 0x11142c881538366)) (q (w 0x1bf413b81190882 0xf6c22342c1877a 0x9dc282853f075a 0xc9a1edc3bd0dfa) (w 0xf6c22185b1005e 0x18a416085ab0936 0x3341b284bb0b4e 0xbe206817d00e6))) (q (q (w 0x1692039c3bd0051 0x169c25d80cd8762 0x5b4122862b00e6 0xfca039c02f0b1a) (w 0x16a401782450c56 0x11042d5407380e6 0x95404f85b101b6 0x5b4122862b0ada)) (q (w 0xbe039802f0b1a 0x1734301828300fd 0x16b42308397079a 0x1632039c4a5005e) (w 0x10640a78795048e 0xbc23085cd0b5a 0x964123862a80ff 0xbc1228623092e))))))) (q (q (q (q (q (q (w 0xed4345409f894a 0x1b9a06dc02f0b5a 0x1b5425981b70de2 0x15b404f8283052a) (w 0xd9433a80730b52 0xbc23085cd08da 0xa0c03f409f81b6 0x16a404f82c30c06)) (q (w 0xbc2d6867500e6 0xec42d4407386ca 0x27e1cb83e480ff 0x1fc1cb82e1078e) (w 0x19d425280730b62 0x3141f4407f86ca 0x15341af875281b7 0x1dac0fe424781b6))) (q (q (w 0x17120fec02f040a 0x25c08480e300d2 0x23c12381fd0126 0x154c1a180710e6a) (w 0xf3423185a90a0e 0x19d4252807f076a 0x1cc2d88365005e 0x12b43dd86aa80e7)) (q (w 0xf5c2d284bb0b4e 0x1bd41a9407f80e6 0x23e30085fb08f2 0xf5c04783c10765) (w 0x1cc2d284bb0b4e 0x1fc01785ad08a6 0x194c021835280ff 0x16b42e586010d5e)))) (q (q (q (w 0x12ec2d383bd005e 0xef425680730b4a 0x1cc2d284bb0b4e 0xbc03f85a8805f) (w 0x72c0e78418805f 0x130a039c1d1053e 0x3342d4407f8512 0x24e147826a811f)) (q (w 0x168425d864d0b4d 0x23e047802f0b52 0x131a066c36d0d5d 0xf941e3835d0d3a) (w 0x1684145808f079a 0x71c2b340e3805e 0xf1c0e183590472 0x12c41da83e5068a))) (q (q (w 0x1c2d28629024e 0xa2c04780e30b4e 0x23a071c02f0b42 0xf12071c0e30836) (w 0xd4398826900ce 0x71e01782328213 0x23c1eb839f04f1 0x12c407185b1089e)) (q (w 0x168414581c706f2 0x6942d0408f805e 0x2aa017c08f005e 0x17f2047c3f5085a) (w 0x9a2055c485091a 0x38e07380e900d2 0x14ca023c0470701 0x3dc07a81b506c6))))) (q (q (q (q (w 0x71e03785830216 0x14cc1ac826f015d 0x1dc03a86a3036a 0x3fc2c1810b00f2) (w 0x1c407e806f00da 0xf241e786a281ff 0xf4c1e886a28217 0x73c32685de839f)) (q (w 0x1dc086810b0bce 0xa5413685bb052e 0x1bc2c180fd01fe 0x22c19440ff80e2) (w 0x76c0f080530117 0x3e4008811105b2 0x1b427d81030a66 0x1c40e7807701fe))) (q (q (w 0x74632685ba821b 0x252045c04b0115 0x7640458053062a 0x4440ed81e100a7) (w 0x40c29980f90022 0x3fc036807109f6 0x7640e3408b80ee 0x74207cc07700da)) (q (w 0x226044804903c6 0x1dc04480f90129 0x42c2f3810d0bbe 0x1a0435183170646) (w 0x226045807101fe 0x224299863303a1 0x177c045810b0bce 0x2260368071021a)))) (q (q (q (w 0x2240da80f70205 0x32407f806f0b06 0x1c40e785df084e 0x14cc25380fa8113) (w 0x1dc03a86a3036a 0x1c4037858300f2 0x224088808900da 0x19cc0ed80528117)) (q (w 0x14e2c18295036a 0xa5402981af0cad 0x137c35140538b06 0x22c044807100a6) (w 0x1fec299405380de 0x14e044806d00a6 0x14cc1b082750751 0x1d408386a3036a))) (q (q (w 0x22c029807900ee 0x1bc038806d0112 0x2ec08040538b06 0x1e6a036c0f500a6) (w 0x131a03bc21b04c6 0x84c40040898792 0x3de02482548117 0x178407cc0070bad)) (q (w 0x33e067802e81f7 0x11da07fc1bd0461 0xaec005405180a2 0x40e39581ee8203) (w 0xf92083c34107d9 0x4361e6810b837e 0x19a2082c4e30209 0x3541d5415382a6)))))) (q (q (q (q (q (w 0x36c02f82a6835f 0xae400541bf81ce 0x72e0e5824c838f 0x95c06c80210989) (w 0x1bcc115822d0fb6 0x73e1078655049e 0x4720e8c35906e1 0xab42c9406d80da)) (q (w 0x4400582fe83b3 0x78e27e850a83c3 0x3a203fc28500fd 0x1e720f7c0c9072a) (w 0xa0c08741fd85a2 0xa441ce86ab0962 0xd9430683e5067e 0x35c017410f8b2e))) (q (q (w 0x11f41a4813b0c12 0xbe2119c7cf0366 0x91e280864b09e6 0x14240db830304e1) (w 0x166c2c881270192 0x118412383510bf6 0xa3414582830466 0x193c25684b1050e)) (q (w 0xed41e482910962 0x165c1b2860d021e 0xe541ab8770821f 0x1a9401742338b92) (w 0x95e06a802e849b 0xba135c3bb0e01 0x87c01740c7818e 0x9b623e80d6843f)))) (q (q (q (w 0x119a06ac0d50209 0xba082c451039a 0x4f4017426f84fe 0x8fe11f802e827b) (w 0xba0a2c145005d 0x8f401742438486 0x906120802e847b 0xba068c0d1005d)) (q (w 0x127c01740c18182 0x9fe24e802e84eb 0xba133c267005d 0x98401741418282) (w 0x98e131802e84c3 0xba10dc21b005d 0x9f4017421d843a 0x50e0a1802e84fb))) (q (q (w 0xba0a3c147005d 0x89c13441498292 0xa3e1d5802e84d3 0xba14bc4e3005d) (w 0x19dc01742b98d6a 0xb0635c802e8577 0xba16cc6db005d 0x16cc01742ff8b9e)) (q (w 0xc5629d802e8607 0xba18bc739005d 0x132c01743278ede 0xd063d0802e8653) (w 0xba1a4c429005d 0xdf401743538d82 0x1f603e802e86c3 0xba1b6c46b005d))))) (q (q (q (w 0xafc017422f845e 0xdf6284802e857f 0x9c21c0c61d005d 0x155c0174271844e) (w 0x4e609c802e873b 0xba0e1c2270385 0x13b4017400d801a 0xeae238802e8753)) (q (w 0xba1e0c50d005d 0x32c017407780ee 0x42611381088197 0xba0d7c1af005d) (w 0x89c07140ab8156 0x52e113814a81c7 0xba047c08f005d 0xd0c04b402f81aa))) (q (q (w 0xd540508544812f 0x89e0fa818a81ab 0x12bc258830f04f1 0xc1c0d982e88687) (w 0x53c33d840486ab 0x4a423382e90906 0xcd41c281890556 0x7d402e869f044e)) (w 0xfac17d08c2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,163),(3,712789),(4,1787975784867209222),(5,119860593524869),(6,127008962437172),(7,1040435979809603719),(8,119860593524871),(9,117659019157544),(10,119860593524883),(11,657604719426961424),(12,12349145109),(18,37936372719621),(19,925751),(20,101167352037470),(23,959362389014315060),(24,14228693133),(25,1842018980395655174),(26,1040455223410622626),(28,8449568142649289932933),(35,28412966872745219692077060),(38,15436669071),(39,117661570228367),(40,42540285934638844825996185863988912310),(41,125354057506916),(45,74356870735914802328141886),(54,8855464055819211931748),(57,56629546836000),(59,117110270623796),(62,127005875363892),(63,213859239911468),(65,44532368547849),(66,6789226038336976109631),(67,62128782958640),(68,137454054760658),(69,53881908666387),(70,792713258406576263),(71,1085494519158644788),(72,515036255277526834930159779856),(73,3959873562),(75,8892253978218370007176),(79,123709958054096),(81,47),(84,8560329705974398378119),(85,116010758864948),(86,123159530176599),(94,117661972627496),(96,10000425012),(99,1220660),(101,963852242866847796),(102,463922444504653879),(103,1108002618603749428),(104,10000310324),(106,387355753012436996),(107,3557179437),(109,14496702597),(112,12349415557),(113,972877585003454517),(120,216060074876946),(123,855785096552194183),(124,126458065109079),(125,126458200227942),(127,3557138452),(128,1031444175261311109),(129,62128917307424),(130,7583957039),(131,1153045214162165905),(132,571996308418526274350740684853),(133,74357239941050742504300677),(134,9076811512942943150213),(135,72845639872590696703254568),(139,34088551882793),(140,7382769751),(141,508967786828480558),(142,131951194325124),(143,8560320698775345209550),(144,74356870735914802328141919),(145,72544330867513709645316279),(146,56628540252201),(147,15101239492),(152,1818771),(153,1035946126090887302),(155,10773132750418941878276),(156,986405429537046580),(157,391851654380896300),(158,95119098552372),(159,3309681),(160,92919806599220),(161,125905424130100),(162,101166680678452),(163,125905692565556),(164,125905155432500),(165,73753035317191151914909749),(166,55531042127892),(168,835646),(169,33853686508386851261628460),(172,7583948848),(173,56628540227631),(174,963850594338021462),(175,17531416839961858464342022),(176,10847144907794660253702),(177,88859811120687052333850660),(183,7517028414),(184,860288146155643045),(185,9076838540037728886919),(186,3579091720553550413856),(187,819750800968704134),(188,1035927981531660455),(189,1035923583082487942),(191,47283161194549),(192,828762943663120471),(193,963863238788849750),(198,88255311515560969450618884),(201,508967787298242606),(202,98417364082708),(203,3959857188),(204,56630687752233),(210,901175),(212,220455974060076),(214,127008694264015),(215,9076897079684515684404),(216,391858250309730311),(217,647239),(218,102266259734690),(220,56631627210784),(223,7969943788434276630673),(224,105016045478050),(225,887303694525268021),(226,75319768064038),(227,8043753310768690528389),(228,74357793388417197140197542),(229,2069055869756830250668593640701991),(230,401455),(231,454911394811650086),(232,1098998720098902164),(233,1085494519158989007),(236,954855486757838888),(240,981900731069595794),(241,3689754184893097091076),(244,3691421737),(246,382848853172666412),(247,14430150840),(250,1108011409998159889),(251,7584145425),(252,33852062992223840661471248),(254,27112497184),(257,1085469776657268881),(259,6913007695),(260,3505286737007833628716),(261,126457663250599),(268,72846340961463739788607650),(269,12282388532),(270,12550823988),(271,12013690932),(274,105015374364819),(279,828757999954968628),(281,8302003224198446628904),(282,507949),(283,504458137739575340),(284,14698053772),(285,14026326084),(286,9002857885867223187508),(287,9002839868169239298100),(288,9002857882567748780084),(289,1107989974287310900),(291,2271904726710786008636225233469480),(293,463909248687333417),(294,123709488275508),(297,499956189325877292),(298,104465954168998),(299,14295408692),(302,131407143362742),(304,101717107875892),(305,12416639028),(307,12416524340),(308,101717040758837),(309,53332153065504),(310,5570469933),(311,12684992564),(312,94567933247541),(313,972894624278814761),(314,16443416628),(315,6510272559),(316,432397797070389326),(317,10000318548),(318,12685107252),(319,16443547700),(320,62125158744100),(327,9076897063741529686068),(328,981897982156013608),(329,1648379043114631246),(330,105015642783906),(331,103915527094324),(337,887298196832829572),(338,896305396087570564),(339,950348591616016516),(340,124804368744580),(344,123709488275639),(345,1044962119492493487),(348,118211795779636),(349,9002839868169843277876),(351,1031448573777059892),(352,1022418281489924148),(355,56631426146372),(360,368672),(361,6510338110),(364,14429610036),(367,15101239432),(368,1108009218089877719),(369,1099010815733571780),(375,27381153870),(377,923326993851793540),(378,56631426015279),(379,932334193106534532),(380,10847149437785720930344),(381,986377388634980484),(382,118209782120595),(383,7969952795632591732788),(385,604183654732187160241427783732),(387,663631),(388,11953940565910712549380),(390,6510207044),(392,4058707082415199346758),(393,9076883578784258318534),(394,7859141735599918301236),(395,8412548518521824772136),(397,123709555335358),(398,1108004270019068111),(399,56631157801004),(403,123709354033204),(404,945840594076459060),(416,8449437548706731819060),(417,52782598635582),(419,53330005270545),(420,125905423982644),(421,127005942538412),(425,135252212572212),(426,647176),(432,125906363392052),(433,67707741960662927671361671),(437,29140413947945),(438,1031427681043161140),(439,118761551593620),(441,1098997070630109380),(443,34088551882774),(445,9076834030941080535188),(446,127006345191476),(448,12349145140),(449,1098997070630109236),(451,6912958551),(452,122060287959238),(455,60480052568134),(461,1008923978503749780),(462,117112082825268),(464,1031443076219510932),(466,135255031472307),(467,8892375605650314944687),(468,123709756710964),(469,596759038545247567517482139700),(473,52782598619214),(475,30226724586605828014473286),(480,968375087236694068),(485,1013428677844263057),(490,30225433125349140077887494),(495,27381112910),(496,117659958689840),(497,2140043011473245519876),(500,118757189099653),(501,8523368657785120546951),(508,55530840539173),(511,101167352111270),(514,127558718357668),(517,8560329682331609342039),(519,4990069521536893074359935017861288),(520,7583809583),(521,9076897086833086054555),(522,123155302629472),(526,47832917008403),(527,65289927088805083517845558),(530,1071984270166769830),(538,1787984033285275718),(540,463924641380319239),(541,116562259910788),(542,117109934948499),(543,4132503067558626836496),(555,12027736550504988786756),(556,123709958062287),(557,8228180198764080906376),(559,131957436039342),(562,134154915848339),(566,901179),(567,7583809577),(570,3154452512),(579,92368641335345),(581,1040450275608510599),(584,8892344049661161619596),(588,140752589643992),(596,968375087236694163),(604,213856219611140),(605,14430150708),(606,216055242866692),(607,218254266122244),(609,213858904293420),(610,222652312633348),(612,224851335888900),(615,3252501),(616,3318037),(617,3350805),(619,3252503),(620,101165003055239),(622,56631157776435),(626,1013427021730357265),(627,3318049),(628,131957436039359),(631,8191327264450965594153),(632,3350821),(634,3959857172),(636,3350823),(639,217707194990636),(640,26374520910),(641,222105241501740),(642,224854020571180),(643,6510329873),(647,3318085),(650,3252551),(651,4132503064809847767056),(652,27179827278),(653,26575847502),(654,3020234784),(655,218259904036963),(656,224307217989731),(657,22542538678277),(659,53332153065480),(660,1031444175731146949),(661,140752589619407),(662,8412652158497456267406),(663,26391030702085),(665,1026900988382969956),(666,954843394345042004),(668,963850593599782998),(672,5838921769),(673,819735405523927094),(676,1035908187637710950),(677,1008886589873487968),(689,378313914779222020),(690,131951059410985),(696,27381211214),(697,55529901039652),(698,55529901039657),(699,1008923424519667808),(701,385063),(704,1040432681274720431),(707,100616656552071),(708,26575806542),(712,33854018585804027250196524),(718,29140078370836),(721,1955562061588078952454),(727,24741763383304),(735,891803995416363143),(739,3691421716),(748,7010591510949131485192),(757,9076806988449306116159),(760,30240126902313),(764,604187283169807904525403889681),(767,108313439240333),(768,56631157776406),(769,7584145470),(771,51682885394454),(773,6509895697),(775,252556392699817353217094893574),(778,770103),(780,9076653868811560231047),(783,405366851309518892),(784,393263),(787,378315014492176388),(788,9999908916),(789,101708449873960),(790,1842001935952134150),(791,115460667506835),(792,115461003051155),(793,14295687315),(794,56631627382820),(795,56629546901545),(796,116010826260646),(797,46733808017428),(801,55528894308372),(802,3691397158),(803,1008923977631383694),(805,4132570628150711140398),(806,6510272567),(807,100066832932904),(808,3691421732),(809,53332153090118),(810,34088551882790),(811,122058005921934),(813,216195324652363781),(814,454892702644117542),(815,55528894382121),(816,3691421734),(817,351292317014999044),(818,55529028624425),(819,131956697645110),(822,1026920776303419446),(824,135802438254779),(828,454892702174330888),(830,981902380739707084),(831,963862685744357416),(832,14698381460),(836,60480052420678),(837,7584145502),(838,60480052568102),(841,499956189527228460),(842,7583809581),(843,60480052568151),(844,73752333976052207662530630),(845,1564766),(852,123709353820308),(859,116560447070262),(861,43985028849681),(862,1040432681274720391),(863,117661972742198),(865,8523251547150365376687),(867,101167352037439),(871,118757189099655),(872,140752589619295),(875,7583637536),(876,968371786755506323),(882,1098995421161226261),(884,125358017388685),(892,56631426277455),(893,968378385771675814),(894,770107),(897,6510207008),(898,483360),(900,108312969494662),(903,91812442480648),(905,6510207038),(907,504458139887321132),(913,91820294217736),(914,423387848230944812),(917,27179884639),(920,8523395679932774629508),(921,112712559526033),(929,30829748429675369062522886),(933,55531042029576),(935,62128917299232),(936,74357424381469331744678022),(938,118759605018759),(939,56630687957060),(944,12349218949),(945,1108004270019092678),(947,55531914567716),(953,1013428677844263111),(957,999917878962151559),(958,14497259656),(960,123709555343567),(962,3691421718),(963,7584202769),(965,62129789599785),(966,1085480221950484616),(967,6375989316),(968,135254628827351),(971,6509953041),(974,27112497196),(982,999917878961823879),(984,999917878961578119),(992,427889797248696364),(994,30829305680793252013326340),(999,5839142991),(1000,1008926177124515936),(1002,999917878962176183),(1003,999917878961954963),(1004,999917878961668231),(1005,55528894382125),(1009,6510272574),(1011,15101255878),(1013,9076870068535266394247),(1014,999912379725963408),(1015,135256373731543),(1017,508956241151082542),(1030,463926292661051433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689881,get4 s2689881 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689881 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89e10e827d0481 0x107a13ec2630485 0x6ec0c24385800a 0xe9437d43c58256) (w 0xf3408443c7894a 0x123c11f4109872e 0x4ac2d743c98902 0x5d6395817487a3)) (q (w 0x10f21edc129047d 0x95c29c83f3843e 0x5240328038882f 0x106e12b80e880cb) (w 0x182c2ad84d9082d 0x52420d83990bba 0x1e5c2ee441b84ae 0x156c0f880e90732))) (q (q (w 0x87c15f853909b2 0x9fc20d82c1047e 0x60c07242bf84ae 0x95c15f85950692) (w 0xd240c18380857f 0x61c10f83da8583 0x61e072805502ba 0x13621a4c28b0539)) (q (w 0xa640b743db818e 0x4a40ab818b03e6 0x57410f823f030e 0x165413f80e500aa) (w 0xf6c065441b8582 0xf821a4c3490836 0x16541a4855b03e2 0xe021a4c2450582)))) (q (q (q (w 0xa0c12a814f038a 0x17920e2c1f10536 0x9540f981df0922 0xa5c07e814f0316) (w 0x4a402a815d0652 0xe6c055823d030e 0x15f4063834101ca 0x7142ad821b04fe)) (q (w 0xb042ca83490b6e 0x85c06e40fd857e 0x92c3228251008a 0x13fc2c884d702ae) (w 0x4bc22341878516 0x7820e2c1a7032e 0xdfa0efc35b06b2 0xeec22682cf0d12))) (q (q (w 0x7f60fe829c83c3 0x1f64076826904ad 0xac41e682330f62 0xf3c22c42178726) (w 0x16541eb810e8467 0x1662087c233042e 0xdc422082178936 0x3241b7830103be)) (q (w 0x8ce08782330b3e 0x8cc08784b507d9 0x104264410f8732 0x51e0a382408083) (w 0xc5436181810b35 0x95c13a82bb052a 0x86c2b4810f0b2e 0x165c326858f0c56))))) (q (q (q (q (w 0x3341234233821e 0xeb408d84b10c96 0x165c08c82770dfa 0x35c0a940cd821e) (w 0x33410387cf08fa 0x9dc37e83ad0236 0x165c1bc867f0232 0x85a066c233021e)) (q (w 0x8406a837107f2 0xd941088197045a 0x3342ca839506ae 0x3541fc40d78192) (w 0xff206ac22b026a 0xd9406a847b0452 0x126c2cc836f0556 0xe54064835706e2))) (q (q (w 0x192a06ac0cd0b2a 0x12c434981d5061a 0x163c3ea83b5095a 0x110422280d50b8e) (w 0xdbc15583ad01ae 0xd5c1b8849b0b32 0xe5408785970192 0x6ba06ac0cd0b2a)) (q (w 0x35e13a84a504c6 0x16541ab83950705 0x33606a8275019a 0x82a06ac3ad0a31) (w 0x193c3f383c70636 0x16541cb84b10506 0x43e0668593000e 0x43c0d7c3b10b2d)))) (q (q (q (w 0x43e20680cd0b26 0x164c00383cd0b29 0x43403d41d5819a 0xe9c05487310222) (w 0x12c40ea82830c9e 0x128421683f50ad2 0x1c2ca839703a6 0x43c2cd80cd0b26)) (q (w 0x1ee0668593035e 0xb8414884b5020d 0x165c1cb83cb0942 0x1ec05e85930762) (w 0x41e066810f0b36 0xa0c1e687ed078d 0x18542c781ad0536 0x165c05e8107090e))) (q (q (w 0x166c03d859f0762 0x1ee0668593021e 0x41e06683b10b25 0xb9c19a80550121) (w 0x75c0ee859f05ca 0x108c3f58177081e 0x1f5a048c4210586 0x1c2421d8091072e)) (q (w 0x100c1558031006e 0x33403d83b50802 0xfd43f581070b2e 0xe5c3ea40318942) (w 0x41c2cb807b076a 0x163a01bc031090a 0xc413f80370cc2 0x12841fa8423029e)))))) (q (q (q (q (q (w 0x165c25087ee8063 0x6ac0a54037820e 0xf9c18c846908be 0x1ec1da839707ca) (w 0xc4083859707ea 0xaac11d4031806e 0xb0c0a4840707ca 0xc41cb83890e62)) (q (w 0x15a40838597006e 0xc61fa807b076a 0x15443c384ab02a1 0xe5c0858730806f) (w 0xed42b480370942 0x10b42cf840d00f6 0x3342c981af0062 0xee41df87f28063))) (q (q (w 0xed4195809e806f 0x6ec0f6409180f6 0x165c225809108ce 0xc42cd807b006e) (w 0x29a01bc0cd0b26 0x92413f80f30012 0x57c25f840109c2 0xfc25781a909fe)) (q (w 0x11ec23c83ef0376 0x106417482ab055e 0x1e3c37c832f010e 0x10dc01b82ed0616) (w 0x118403d80cd0b26 0x26018859b0896 0xde14386030b35 0x412043c3310209)))) (q (q (q (w 0x2404385970122 0x12ba004c031006e 0x166c01bc455051a 0x53c37d40878062) (w 0x12ac32784190436 0x24607f82350506 0x1c5c11b830f08d9 0x1e3c1b48090813f)) (q (w 0xe7c04f82790616 0x164c00480870762 0xde403d83f7019a 0x164c00980310b36) (w 0x10c1bb4009819a 0x11042cc40138caa 0xd9c1fc40318012 0x1f9a021c63b0452))) (q (q (w 0x63400e874b0586 0x10c1d782ef09e2 0x164c1f88635058e 0x242cc80cd03b2) (w 0x1d2a03dc1070b2e 0x634000801d05aa 0xbbc28084f10a26 0x21e23c8767069a)) (q (w 0x24617583050e95 0x31c127862b01dd 0x12e401e803f072e 0x15400e813709d6) (w 0x1d9c0de80870122 0x164c23e8479069e 0x166406681d906f2 0x1ec08385970012))))) (q (q (q (q (w 0xb5400180b6803b 0x21e2c484cf0a2a 0xb52041c0810105 0x20c3a580870002) (w 0x14542928457066e 0x20e1d785890a02 0x21e0d9830705c9 0x164c00e814d0106)) (q (w 0x166406681d906f2 0x1ec08380310012 0x164c0218572803b 0x242cc80cd03b2) (w 0x2606680bd003a 0x83c001809b0c1d 0x95c05583268007 0x17e424081f4803b))) (q (q (w 0xa343e0403182fa 0x112c301868b08da 0x10fc21a40438886 0xf0c188407b8a36) (w 0x22041c30708a6 0x6c020409186da 0x1b6200dc2eb05ca 0xa2c0a8404181ea)) (q (w 0x2de1d885b4814f 0x9c205ec1010809 0x98c2db40cd836e 0x14640fe40ef81fa) (w 0x22079c113075a 0x50c00440f58346 0x30410f823e8203 0xf0c1838698820b)))) (q (q (q (w 0x18e0318008820f 0x1aa2085c21b0d79 0x67c004410d8192 0x4de0e58654821f) (w 0x189a0a1c28d0821 0xddc009814b8042 0x57e1d78342829b 0xaec09482950bb1)) (q (w 0x5de10d827f0682 0xd4c12d8723045d 0x98c10d83030902 0x5dc0048055018e) (w 0x15406380050012 0x14d20bbc2630702 0x60c07080070b0e 0xe5c1cc838102ee))) (q (q (w 0x2ac318826301d2 0x120415d40e1818e 0x3dc024829504b6 0xd4c11741778436) (w 0x344072802b0792 0x152a068c00504c6 0x39405581770c62 0x3840028263018e)) (q (w 0xa640c5418381a2 0x1a420b80090fc6 0x156a0c5c05500be 0x3440c585610302) (w 0x3a41ca80e50226 0xc5403e80770252 0x31c13180050436 0x18bc02d407d8306))))))) (q (q (q (q (q (q (w 0xe6c25282430506 0x394002821b00be 0x5a02dc2630156 0x1f402d81770c62) (w 0x44c06380e50156 0x38400282630306 0xb14083401781a2 0x1f600282a280b7)) (q (w 0x1bf409d82c902a5 0x1c0c1d6872481a3 0x41e1e9877a81c3 0x71a085c2630215) (w 0x14398413b81a6 0x46e228811a82ef 0x18ba0c1c3b10a2d 0xb3c041418b844a))) (q (q (w 0x6360ff80088107 0x220cfc2010011 0x10cc004413d827a 0x6a621780088347) (w 0x220d5c4310011 0x7ec00441ad840a 0x1a60348008835f 0x22033c0670011)) (q (w 0x504004406180c2 0x6f613280088283 0x220e3c2610011 0x59c004416582ca) (w 0x5a60b4800882cf 0x220b6c16d0011 0x644004418f831e 0x5ae0b580088323)))) (q (q (q (w 0x220e5c2670011 0x66c004419d833a 0x260d080088337 0x5ea0bcc17d02f1) (w 0x5f4035417b82fa 0x5f60be826880d7 0x1f42018c4610061 0xbcc15287e70762)) (q (w 0x68629a82f705f6 0xa9c03e839506e5 0x11fa0d0c1a10936 0x2842b141d587e2) (w 0x171c328813503aa 0xd941f8820f0872 0x4d637282308143 0x47424d81a30801))) (q (q (w 0xdd20eac2a900fa 0x14e20ebc07d0902 0x112408c84ad0242 0xa9c15481d70842) (w 0x4cc29c4121854a 0x2842a181bd0302 0x2860ea85330a92 0x2840d580c90241)) (q (w 0x49c2a540a1823a 0x28603e80050142 0x140d082730a65 0x4760508539072a) (w 0x84c01181b10ac5 0x197c2ba823108fa 0x4ce1b28121825e 0x126c09a81290811))))) (q (q (q (q (w 0x1415381330a66 0x47405082a900fa 0x47602c83e28143 0x28400282a70739) (w 0x1f9c33e407d80fa 0x1f429a83b10a96 0xbdc17d82f3054a 0x7340fc407d800a)) (q (w 0x19c254807c8143 0x6f412d4133837a 0x6b404b4135894a 0x686229838e812f) (w 0x6c60cf81af0369 0x19720eac2ad0ae9 0xa208ec679023a 0x30c03e402982da))) (q (q (w 0x5ac12a40c381a6 0x5ee3d6817a81a7 0x1d8a0a0c14100ed 0x13408841d78ea2) (w 0x8840d8404d8712 0x4460de81350012 0x75a0d8c2bd0571 0x12c3b141d786ae)) (q (w 0x4ce0b6813283b3 0x95412d81710011 0x7760cf80f482e3 0x21622580850c05) (w 0x1c0fcc3870765 0x4041a041fb8106 0x6f4363815083fb 0x7fe0fd85e902da)))) (q (q (q (w 0x15fc00380cf0ba5 0x33e0fd85e90946 0xb8c09482810bd9 0xfd424d82bd0812) (w 0x128c12f814f015a 0x17a40ff81510506 0x104c05740ad83f6 0x174c24d857706b6)) (q (w 0xfd4056807d000e 0x544141800f0946 0x342007c1fb0bd2 0x2b622084450f82) (w 0x1484003808b0171 0x1e74282812d09a2 0x8341b5822b045a 0x28c05685e7001e))) (q (q (w 0x7fc0678151050e 0x29c2dc400f83f6 0x3e0fd800f015b 0xfd4216833d00a1) (w 0x2be0fd80a680a3 0xf52067c7c10525 0xa6c20e815b026e 0xa2410781170026)) (q (w 0x4de00b86d681a3 0x43a030c0610119 0xbd4104408d82e2 0x1a4c257838f095a) (w 0x4f407a415b87e2 0x59e0b38049036a 0x2c008801500f9 0x460b3819c8017)))))) (q (q (q (q (q (w 0x18c00ac06700f9 0xa3a033c22300c7 0x5ac1e040c18182 0x3c2ee4167838e) (w 0x2cc1b4801a82e3 0x4400a80f48037 0x31c1178227035e 0x72c13f81050346)) (q (w 0x37c17e40118202 0x72c07e401580c6 0x1e603c800a81bf 0x77207ac4f5046d) (w 0x4cc04640fd827a 0xfd4054816d037a 0x1408440a98352 0x40413f84028213))) (q (q (w 0x220eec3f50352 0x260d581af02d2 0x2e40a6807f0999 0x18413d407f8042) (w 0x5a606380e880c3 0x6d40c28129044d 0x51a0d7c14f03b6 0x6220a3c27f04de)) (q (w 0x14bc2d141db8cb6 0x53432841ff8002 0x1c404b414d8b8e 0x25e0d3871680e3) (w 0x1d3a100c4d30a21 0xc8c21541038206 0x4d431c84950722 0xb5c25081bd02da)))) (q (q (q (w 0x81e1d885da840b 0x12a403141038206 0x4460d5816d0222 0xb9a104c1bd01c9) (w 0x3cc050420b807e 0x28615082d10e0a 0x1e63c680790129 0xefc04ac4610141)) (q (w 0xf7419680948143 0x2a04ac1030142 0x6b43c68079067a 0x1f4062820880f3) (w 0x34c12c822300c6 0x822050c1bd094a 0x1a4037818d00c2 0x140898559052a))) (q (q (w 0xa2c0a640618142 0xec404a80610b6a 0x113c06a813e80c3 0x176c037c3310f16) (w 0x14fc3218446812b 0x1674230828d0a0a 0xb4c25840c580c2 0x8b410880c501ab)) (q (w 0x31603083b1012a 0x40e1b5865f046d 0xf14291811d046d 0x83410986fb029e) (w 0x35414182870206 0x25423080c50146 0xc3204ac3b100c2 0x4b438b850f056a))))) (q (q (q (q (w 0x7140cb865f0a7a 0x3161d681a70422 0x100a06ac0050221 0x1d8403e41118352) (w 0x1224044411d89b2 0x1c2044c35d05c2 0xc9422d407180d2 0x53600281b4825b)) (q (w 0xbda0d3c005052d 0x1418a41ad800a 0xd60028034836b 0x8ba0e2c0050529) (w 0x1410c4211800a 0x70600281c0842f 0x6fa101c0050405 0x1401741bf800a))) (q (q (w 0x86600282fe805f 0x6ba008c0050021 0x2fc0314005800a 0x3560de80d4817f) (w 0x3b407480bb00c5 0xdec1af81be8177 0x5540e68188835f 0x41e08381ac82ab)) (q (w 0x442026c2830099 0x392088c3f50936 0xc8402741918322 0x18c072404f8c8e) (w 0xa60de8028835b 0x5b412d80670119 0x19e0de84a30356 0x3240de86330359)))) (q (q (q (w 0x6b634d804e811b 0x3b203cc06900f1 0xe640de80e9017e 0x3b60ef8370817f) (w 0x126c23281bf06e1 0xf9417883250a5a 0x87e06481270732 0xeda110c0a30b45)) (q (w 0xcd4018422387b2 0x2741d180f08063 0x24c37e84f30b8e 0x4c0a1874302c2) (w 0x83c322828b0d2a 0x24e0b6840a8027 0x62204ec3b10bad 0x54a078c1cd0af6))) (q (q (w 0xa2c0bf41438f82 0xb24111860082a7 0x88c26e4161800e 0x1c164822d02ff) (w 0x73613686528313 0x16426680f10985 0x84c01185630172 0x65c11582310aea)) (q (w 0xa1c11b4023825e 0x28c143814281e3 0x314281422382de 0x187a112c00704ee) (w 0x1ec04b805d02aa 0x4bc0cb815a812f 0x20c28c8225012e 0x25e1648007070e)))))))) (q (q (q (q (q (q (q (w 0xf440e6805d00f5 0xe1c0418097088a 0x1bea02ec2c9000e 0x3fc07a407b838a) (w 0x2a403385e4812f 0x19c2f040f58946 0x29c2db412f8bca 0xd2097c12f02ab)) (q (w 0x4bc01ac109037a 0xa0c1d2825882b7 0x65e0de8151094a 0x65e0cb81530b79) (w 0x2b20adc12f02b6 0x56c2f685e901aa 0x6f405d40ad825e 0x35622085de8177))) (q (q (w 0xd40cb412f815a 0x8220adc12f006b 0x13a409182dd082a 0x12a412a849500c6) (w 0x6f40b68205026a 0x4c2dc412388c2 0x17a409780ad0246 0x3d40aa40ad82b6)) (q (w 0x422091c0ad0bc2 0x3d609180ad01ea 0x3d607a81970245 0xa0c0de816d04a9) (w 0x178405381510b6e 0x5b415981c88213 0xfd40d481bd0946 0x48c00985b68247)))) (q (q (q (w 0x2b407a84610bc2 0x54c2dc4013806a 0x17a425080a9006b 0x4e00980ad02e2) (w 0x19c2dd84450445 0x2fc2e040a98026 0x2a6009800f0152 0x2a42ed80670d7d)) (q (w 0x29c009800706f2 0x3c05f86668153 0x2a405384610026 0x3d622085d4815b) (w 0x4c00380a9015a 0x1f14165820a8153 0x1944001802107f6 0x1f6c2e380d1039e))) (q (q (w 0xadc05880ec8007 0xa3417180970636 0x126c1fb81510506 0x4c00784610732) (w 0x14ac08f40ad8152 0x2b425a83990932 0x3c05483f50352 0x119403140ad8026)) (q (w 0x19c09140d181ce 0x2a405680a70d7e 0x3ea033c01306f2 0xde4033800f017e) (w 0x2fc2de40a78026 0x4c1bc800f01f6 0x83c00140a980ce 0x4c03385ef0152))))) (q (q (q (q (w 0x171c05880d08007 0xc24d80a70b7a 0xde403380fb0732 0x16da001c013001e) (w 0x4cc0754067811a 0x38c2aa40a7837a 0x29c1c583b50a0e 0xe541ab848b0186)) (q (w 0x103400180670942 0x10940c78402814f 0x1a40d680c901ca 0x141c08c85550892) (w 0xfd40d483bd0126 0xc1bc83d70936 0x88a049c0a7081a 0xa42dd84450882))) (q (q (w 0x10340018093077a 0x52c1164093814e 0x10340a840a78456 0x29a049c0930516) (w 0x11a054c20f01b2 0x83c116822b0042 0xc32681088043 0xc0498061081a)) (q (w 0xa405b4047881a 0xc1de8093008e 0x1842068109081a 0x11e20680030126) (w 0x236023808d0b79 0xf418482010171 0x29a000c09b0002 0x5840c4800102fe)))) (q (q (q (w 0xe1c30f40018592 0x1bf40008083088a 0xef413b864d011a 0x7ec001400186ca) (w 0x19a000c0010007 0x1e12000c00102a6 0x435f80070152 0x11c0c080f8807b)) (q (w 0xc01e81bd0002 0xf61d8815e8007 0x4033c5d10516 0x4c4031408d8006) (w 0x68400c80968127 0x28c1d882790366 0x26c0d980848137 0x6f41da809304f2))) (q (q (w 0x42e883b1075e 0xc2f0808d0b6e 0x2041734085808e 0xda400d82cd0306) (w 0xb4407f82ef0066 0x12b4345831f08a6 0x17442f083af010a 0x600180470002)) (q (w 0xdec031848f0081 0xd5c1ca80c901ce 0x2001c0470002 0x13200dc00300c2) (w 0xe5c1a18033879a 0x54c2da85b9075e 0xc0008379008e 0x6540cd40038036)))))) (q (q (q (q (q (w 0x6420a816b026a 0x2ec1cb81bd0412 0x200cc0010006 0x157200ac003002a) (w 0x67c0c685ed03ee 0xe5c0e280150032 0x4c00180a10176 0x600083790036)) (q (w 0xe2da83470ab1 0x2741d881250b69 0x5f40f740138002 0x3a2009c0130002) (w 0x5f41ab848b0186 0x9ea009c0130002 0xec400180e90eaa 0xe000817d0026))) (q (q (w 0x16d2009c3790069 0xc1ca83b103d2 0x1df2001c0010026 0x4e25281d703b2) (w 0x914319813b0709 0x4c1f58791002b 0xc2528357063a 0x6601d82208027)) (q (w 0x4e00180130129 0xd5c0ec831d0029 0xa6a00ac4a50f22 0xe340f884970bd6) (w 0x1b3c02580490aba 0x6e07384a50002 0x179c016802b0811 0x2034242849300d6)))) (q (q (q (w 0x12942f4837b035e 0x2f201ac0e70002 0x15740fa85ed085a 0x1d2c1f4802b0bce) (w 0xe3431882c3070a 0x1e441228001063a 0xee0738055094a 0x7d4203842d0bd9)) (q (w 0xb401581d50bce 0xd7c0df83850aba 0xd401d84850926 0x39c00a85d30036) (w 0x400184a5048a 0x79c31040158026 0x6420a401b8002 0x5400080b10b3a))) (q (q (w 0x25400140138026 0x8da00ac013072a 0x1b5c14381eb03aa 0x400d829d0542) (w 0x7b40ac82368033 0xebc1a182870532 0x6400d800103aa 0x1ea00cc3790ba6)) (q (w 0x8ac0c2820d029e 0x640db812b03d6 0x5400083950006 0xcfc25a40038026) (w 0x1dcc1f383e50016 0x2241e687e7072e 0x14e2001c003072e 0x1fc04c815d0072))))) (q (q (q (q (w 0x156c2ef812909b2 0x171c30586650ca2 0x17c41b280030192 0xeec2b840138002) (w 0xa2414280210a0a 0x5600085f1022e 0xd94000817d0026 0x11431685708027)) (q (w 0x84c30386530f9e 0xeb408d810308fa 0x1f8c08c83bd050e 0x200cc00104ee) (w 0x642db401b8242 0x432009c0030026 0x4c0b8800102fa 0x54c35f40138006))) (q (q (w 0x52010c0030026 0x1afc0b88021000e 0x8200ac0030026 0x541eb86bf015e) (w 0x158a009c0130006 0xf44109852f00b2 0x25c11b810303d6 0xfdc00080a3018a)) (q (w 0x1114011401586ca 0x41b280150bbe 0xec42e840158006 0x5c400180150043) (w 0x1bc00040158006 0x5600a800302e2 0xdc40ef83390f01 0xe64064849b0742)))) (q (q (q (w 0xae13980008047 0xdc40ef84b50a55 0x177c24d83a10046 0x5406483990056) (w 0xb1c0b140238006 0xfc262866309ee 0x2cc05a836908f6 0x4ac0f583d1078a)) (q (w 0x91411b80970206 0x28c1a1828703aa 0xf5c00085d1075e 0xc01180150026) (w 0x7cc0ac87f28057 0x28c1a182870056 0xf5c01185d1075e 0x560018001002a))) (q (q (w 0x8e34087330015 0xae24d81d10a51 0x6a016c33b043d 0x5c200dc015000e) (w 0x4c12280030032 0xc4c2b04019802a 0xa6c0f8856500ba 0x12c024825f0506)) (q (w 0xb4246849705be 0xaf4294837100fa 0x324093846503a2 0xe6400a80010026) (w 0x88a016c49b0032 0x3240e181b700ba 0x640008015024e 0x8dc02980cc806b))))))) (q (q (q (q (q (q (w 0xf941da80a30dfa 0x3242f98035068a 0x641cc8273005a 0x186416f402d8002) (w 0xdc403e848d092e 0xe6424d82bd08ca 0xb201ac1270192 0xe600c800109ca)) (q (w 0x157c36780db00d9 0x4c06480350072 0x118400c839904e6 0x4016846f0506) (w 0x1a5c1c38692805b 0xf140a78216806b 0x3ec111842d036e 0x4c000800300ba))) (q (q (w 0x54003802d0bb6 0x97c02b870e8073 0x11fc045820d098a 0x128c27f83510a3e) (w 0xa0c14383b3022a 0x5640ff84e701f6 0x10c221846f0dae 0x175401c81f3027e)) (q (w 0x28c00c83d70036 0xb400080130006 0x13ba000c015000e 0x76c25e4003876a) (w 0x3740c384d503d6 0x9441668215014a 0x55c31b84550c8a 0x4e14581a508a6)))) (q (q (q (w 0x12ea00ac00101bd 0x6e00a80198002 0x6a016c0010021 0x72c08640398c9a) (w 0xe40b8803b8002 0x5ba00dc01b06f2 0xa2c23080398026 0xfc23785e4807f)) (q (w 0x10600d828b0032 0x19c2022c00107e5 0x7941018425000a 0x974028812d05b6) (w 0x10b4047827f0046 0x6640b740058002 0x150402040238516 0x16c325401b8036))) (q (q (w 0x408081108083 0x13e417c864a808f 0x9ac13b8571075a 0x78a024c3bd0232) (w 0xb241748757003e 0x16f419881e1075a 0x5c401680470b82 0xd941fb803b00ee)) (q (w 0x6400a80010202 0xee00080ee803f 0xe5401582d9020d 0xec12b82b90362) (w 0x406b402b8002 0xae00d802a808f 0x195c0d3800502f1 0x17c03a83630b7e))))) (q (q (q (q (w 0x16000804f04ae 0x1702025c00100c9 0x12c03e80050326 0xa1c28380450aaa) (w 0x1f8c1de84b70506 0x5c412b811904ee 0x6c015801f06f2 0x940f140058002)) (q (w 0xccc0f886bb075a 0x154293811d0aaa 0x95c1b2804501ca 0xde40b880050002) (w 0xac1fb801b003e 0xb240b985bc800b 0x1542ff82e7005e 0xaac12b80e7037e))) (q (q (w 0x51c0008493091a 0xaf41938219092e 0x2c13f812708ca 0xea41cc82570742) (w 0xac00d80050002 0xeb409b8040800b 0x95c08c82770302 0x413f800104c6)) (q (w 0x141bc801f02e2 0x72005c02b0036 0x1c1430f401b8002 0xb240398083070e) (w 0x1400d800a803b 0x412685b6800b 0x43c0e080f68017 0x40b581c7033a)))) (q (q (q (w 0x9600081ca803f 0x1405b8027040d 0x12c2016c02d0057 0x175a001c28b0006) (w 0x1423083b10026 0x69422483aa8027 0x2dc0098001000a 0xe02009c02d000a)) (q (w 0x4c010402d8002 0x1afa009c02b000a 0x4c1bc80050c9a 0x8600081688027) (w 0x6642e883970005 0x174c00080050022 0x5ba008c0050026 0x176c008802b8516))) (q (q (w 0x40a24011800a 0x1060008242805f 0x9d2022c00104ad 0x413f404b8002) (w 0x146000821a809f 0x522029c0010439 0x431440578002 0x176000828e80b3)) (q (w 0x6d202fc00105b1 0x418b40618002 0x196000836080c7 0xdf2035c0010421) (w 0x409c406d8002 0x36000800c80df 0x2aa039c0010195 0x413140758002)))))) (q (q (q (q (q (w 0x1ee00080c680ef 0x40203fc0010791 0x408540818002 0x5e00080168107) (w 0xd4a042c0010279 0x408240898002 0x23600080908117 0x4da047c00103f9)) (q (w 0x406040918002 0x25600080fc8127 0x50204bc00102cd 0x40ee40998002) (w 0x6000827c8137 0x27611a83af013d 0xa2c25884af08aa 0x2f2008c01107ee))) (q (q (w 0xf343c8817700ae 0x12840e9842d072e 0x46008802a80af 0xcc015c09d0961) (w 0x16d41cb83f7006e 0x4400985b9000a 0x15c2de4037881a 0x4c2dc85c1006e)) (q (w 0x4400286bf0022 0x53201bc0270023 0x94010405380a6 0x36c0bb4021872e) (w 0x16f4019860280af 0x16e41cb80110136 0x180a019c013006e 0x16f2026c40d009a)))) (q (q (q (w 0xc42aa804d00ae 0x4401983cd072e 0x1afc00980370b72 0x7a008c005006e) (w 0x142ed827b0346 0x6f4047808d0102 0x22c03e40138022 0x6f4040804f00ca)) (q (w 0x7e00880970022 0x5600f80070029 0x10c2e840138026 0x4400685d7003e) (w 0x4e00a80050026 0x13c03b807b00b9 0x91401d8011094a 0x7ac07840158022))) (q (q (w 0xfdc150829d03ce 0x10c00880170026 0x4400680050bae 0x1600a8007002a) (w 0x362da828b0071 0x156402a835501e5 0x16402f811d01ca 0x3600c800d004a)) (q (w 0x1c411c86e900dd 0x1c4c079855b00f2 0xfc00280450516 0x342db85d10bca) (w 0x460ba8502801b 0x342e980190bb9 0x4141829c801b 0x34009c4a5002e))))) (q (q (q (q (w 0xa1c0dd8010802b 0x178414e81b90542 0x12c00b805d0946 0x1403b80450bbe) (w 0x4600680150ba2 0x442e980470bb9 0x1407a400d801a 0x352008c00d0032)) (q (w 0x360068011000a 0xa2c0af40118762 0x5600680110b72 0x96403e802f0389) (w 0x6f4252805100be 0x62c03e4019812e 0x1ec3b0807509b2 0x1294044800100ee))) (q (q (w 0x6414f81f10aba 0x5c25280010506 0x1772008c0150022 0x36008800d0762) (w 0x2404a805300c1 0x193400640098356 0x940c085ba8023 0x111401a4015800a)) (q (w 0x661de84b1050e 0x24c03e4015802a 0x7e04184a30132 0x1a42aa81130091) (w 0x2601285bd0012 0x2600480170091 0x242fb801f0b81 0x3e2004c0250096)))) (q (q (q (w 0x2435b83bd0052 0x26008800d002a 0x560de816507fd 0x38200fc1bd01a5) (w 0xa61de82770a3a 0x16ec00c84450285 0x9dc37e8029002e 0x1400683bd0c9a)) (q (w 0x16042f740098012 0x18c028868b00c2 0x110400283bd0b76 0x66004800d0022) (w 0x110400280910b75 0x4600480190022 0x110400283b10ba9 0x3400780090022))) (q (q (w 0x7bc01585d48013 0xc01284af08aa 0x242ef83970516 0x84004400d800a) (w 0xa2c006816e801f 0x3400985ba801b 0x3a2006c0050bbe 0x1140048399004a)) (q (w 0x1c2ea80230023 0x3a200cc005001a 0xe6400c85bb00ee 0x2400385d5008a) (w 0x42006c005001a 0x2a00cc28b0072 0x2e00480190036 0x954039819100fd))))))))) (q (q (q (q (w 0xf4141801f0082 0x19c35f85d1004a 0x5ba007c00b001e 0xf7a001c28b0006) (w 0xa1c282866d010e 0x11142da803d051a 0x10340bd4019800a 0xa0c258816f076a)) (q (w 0x1dc000808904b6 0x241cb8051094a 0x241cb80030032 0x6006800f0016) (w 0x1a4a001c00b00ce 0x17840a7868d075e 0xf4141806d04aa 0x1afc00b80770e0a))) (q (q (w 0x111400085d10006 0x5ba000c00b001a 0xa2c11a84af04a6 0x2141a540038002) (w 0x7400a80fb00d6 0xc35f8017088a 0x940048379021a 0x7e2001c001001a)) (q (w 0x4004800707ae 0x3e01180008017 0x111402d800b0445 0x4022804b001a) (w 0xd5400e80ce8017 0x14142a3802d00aa 0x40068705088a 0x1afc03b801708ea)))) (q (q (w 0xc1bc800b001e 0x1b4425840018002 0x241cb828b0012 0x3540008461096a) (w 0x199a001c0050002 0xc002800108c2 0x1406a80008007 0x1752001c0030026)) (q (w 0x1400180070022 0xc22080008007 0x199c01380008007 0x16002800108c2) (w 0x1400b86d70005 0x2 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  intro h14 h15 h28 h30 h32 h33 h36 h44 h52 h53 h58 h59 h60 h62 h63 h64 h75 h76 h78 h79 h96 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u124 := (R u60 Z3052 60)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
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
  have u54 := (R (R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u46 := (R (R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u38 := (R u54 (R u46 (R u37 Z1913 37) 46) 54)
  have u110 := (R u46 Z2329 46)
  have u118 := (R u54 Z2753 54)
  have good : Claims4 f s2689881 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1221,(R Z2588 u118 118),(R u1 Z3 1)⟩,⟨Z371,(R (R Z1548 u96 96) u126 126),(R u121 Z2930 121),Z371⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R u101 Z1932 101),Z3522,(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨Z992,(R (R (R Z2193 u44 44) u59 59) u171 171),Z4001,Z992⟩⟩,⟨⟨(R u1 Z43 1),(R u121 Z1274 121),Z2641,(R u1 Z43 1)⟩,⟨(R u1 Z415 1),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R u121 Z3039 121),(R u1 Z415 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1997 101),Z3670,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1040,(R u46 (R u37 Z2281 37) 46),Z4034,Z1040⟩⟩,⟨⟨(R u1 Z92 1),Z1339,(R u62 (R u54 Z2764 54) 62),(R u1 Z92 1)⟩,⟨(R u78 Z491 78),(R Z1761 u100 100),Z3322,(R u78 Z491 78)⟩,⟨Z923,Z2052,Z3820,Z923⟩,⟨(R u85 Z1104 85),(R u63 Z2394 63),Z4061,(R u85 Z1104 85)⟩⟩,⟨⟨Z173,Z1422,Z2859,Z173⟩,⟨(R u76 Z607 76),(R Z1814 u100 100),Z3446,(R u76 Z607 76)⟩,⟨Z959,(R u121 Z2109 121),Z3911,Z959⟩,⟨(R u85 Z1170 85),Z2478,Z4126,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1230 u96 96),(R Z2592 u118 118),(R u65 Z22 65)⟩,⟨Z391,(R u32 Z1558 32),(R u121 Z2935 121),Z391⟩,⟨(R u79 Z770 79),(R u37 Z1961 37),Z3613,(R u79 Z770 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z2218 u75 75),Z4008,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z63 65),Z1296,Z2645,(R u65 Z63 65)⟩,⟨(R u65 Z437 65),(R u101 (R u65 Z1704 65) 101),(R (R Z3155 u126 126) u127 127),(R u65 Z437 65)⟩,⟨Z883,Z2009,Z3697,Z883⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R Z2325 u110 110),Z4041,(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨(R u65 Z117 65),Z1358,Z2806,(R u65 Z117 65)⟩,⟨(R u78 (R u76 Z498 76) 78),(R u36 Z1773 36),Z3327,(R u78 (R u76 Z498 76) 78)⟩,⟨Z929,Z2064,Z3854,Z929⟩,⟨Z1129,(R u79 Z2412 79),Z4088,Z1129⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z1442 u96 96) u124 124),Z2893,(R u76 Z184 76)⟩,⟨(R (R u76 (R Z614 u75 75) 76) u80 80),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3475,(R (R u76 (R Z614 u75 75) 76) u80 80)⟩,⟨Z969,(R u46 Z2135 46),Z3982,Z969⟩,⟨(R u32 Z1191 32),(R (R Z2485 u80 80) u110 110),Z4134,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1242 57),Z2613,(R u65 Z27 65)⟩,⟨Z402,(R u63 Z1571 63),(R u121 Z2940 121),Z402⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R u37 Z1974 37),Z3641,(R (R u79 (R Z775 u75 75) 79) u80 80)⟩,⟨Z1018,(R Z2222 u75 75),Z4021,Z1018⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2680,(R u65 Z68 65)⟩,⟨Z459,(R u36 Z1728 36),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z459⟩,⟨Z899,(R u36 Z2028 36),Z3756,Z899⟩,⟨(R u85 Z1068 85),(R u62 (R u46 Z2341 46) 62),Z4046,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u63 Z2815 63),(R u65 Z130 65)⟩,⟨(R u78 Z502 78),Z1784,Z3418,(R u78 Z502 78)⟩,⟨Z941,(R u57 Z2076 57),Z3900,Z941⟩,⟨(R u21 Z1140 21),(R u79 Z2421 79),Z4114,(R u21 Z1140 21)⟩⟩,⟨⟨(R u78 Z288 78),(R u85 Z1481 85),(R Z2907 u118 118),(R u78 Z288 78)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 Z1889 101),Z3496,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z980,(R Z2166 u110 110),Z3986,Z980⟩,⟨(R u32 Z1199 32),(R u57 Z2490 57),Z4143,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1254 57),(R (R (R Z2619 u52 52) u59 59) u179 179),Z35⟩,⟨Z406,(R u32 Z1614 32),(R u121 Z2945 121),Z406⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1987 101),Z3663,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1033,(R u76 Z2262 76),Z4026,Z1033⟩⟩,⟨⟨Z87,Z1335,(R (R Z2699 u100 100) u124 124),Z87⟩,⟨(R (R Z481 u12 12) u14 14),Z1756,Z3317,(R (R Z481 u12 12) u14 14)⟩,⟨Z906,Z2045,Z3774,Z906⟩,⟨(R u21 Z1077 21),(R u63 Z2385 63),Z4056,(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 Z151 36),(R Z1390 u75 75),Z2838,(R u36 Z151 36)⟩,⟨Z532,Z1809,Z3427,Z532⟩,⟨Z946,(R u121 Z2096 121),Z3907,Z946⟩,⟨(R u85 Z1157 85),(R u46 Z2437 46),Z4119,(R u85 Z1157 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u85 Z1493 85),(R u57 Z2926 57),(R u79 Z335 79)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1896 101),Z3506,(R u79 (R u78 Z648 78) 79)⟩,⟨Z984,Z2170,Z3996,Z984⟩,⟨Z1205,(R u54 Z2548 54),Z4155,Z1205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1224,(R Z2589 u118 118),(R u1 Z9 1)⟩,⟨Z372,Z1553,(R u121 Z2932 121),Z372⟩,⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R u101 Z1938 101),Z3524,(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z995,(R (R (R Z2194 u44 44) u59 59) u171 171),Z4002,Z995⟩⟩,⟨⟨(R u1 Z44 1),(R u121 Z1277 121),Z2642,(R u1 Z44 1)⟩,⟨(R u1 Z417 1),(R u101 (R u65 Z1692 65) 101),(R u121 Z3040 121),(R u1 Z417 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1998 101),Z3689,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1041,(R u37 Z2291 37),Z4037,Z1041⟩⟩,⟨⟨(R u1 Z102 1),Z1340,(R u62 (R u54 Z2768 54) 62),(R u1 Z102 1)⟩,⟨(R u78 Z492 78),Z1765,Z3323,(R u78 Z492 78)⟩,⟨Z924,Z2053,Z3823,Z924⟩,⟨(R u85 Z1107 85),(R u63 Z2399 63),Z4082,(R u85 Z1107 85)⟩⟩,⟨⟨(R u76 Z175 76),(R u76 Z1423 76),(R u54 Z2862 54),(R u76 Z175 76)⟩,⟨(R u76 Z611 76),(R u36 Z1822 36),Z3449,(R u76 Z611 76)⟩,⟨Z962,Z2112,Z3913,Z962⟩,⟨Z1180,(R Z2482 u110 110),Z4128,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1232 u96 96),(R Z2593 u118 118),(R u65 Z23 65)⟩,⟨Z392,(R u63 (R u32 Z1560 32) 63),(R u121 Z2936 121),Z392⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R u37 Z1969 37),Z3632,(R (R u79 (R Z771 u75 75) 79) u80 80)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z2219 u75 75),Z4010,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2646,(R u65 Z64 65)⟩,⟨(R u65 Z441 65),Z1712,(R u63 Z3231 63),(R u65 Z441 65)⟩,⟨Z894,Z2011,Z3703,Z894⟩,⟨(R u85 Z1060 85),(R u46 Z2330 46),Z4042,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u63 Z2811 63),(R u65 Z118 65)⟩,⟨(R u76 Z499 76),(R u36 Z1774 36),Z3328,(R u76 Z499 76)⟩,⟨Z930,(R u57 Z2067 57),Z3866,Z930⟩,⟨(R u21 Z1130 21),Z2413,Z4090,(R u21 Z1130 21)⟩⟩,⟨⟨(R Z190 u100 100),(R (R (R Z1470 u30 30) u61 61) u157 157),Z2903,(R Z190 u100 100)⟩,⟨(R u76 (R Z615 u75 75) 76),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3488,(R u76 (R Z615 u75 75) 76)⟩,⟨Z970,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3983,Z970⟩,⟨(R u32 Z1193 32),(R Z2486 u80 80),Z4136,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1245 57),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u65 Z31 65)⟩,⟨(R Z403 u80 80),(R u79 Z1591 79),(R u121 Z2942 121),(R Z403 u80 80)⟩,⟨(R u32 Z797 32),(R Z1983 u167 167),Z3644,(R u32 Z797 32)⟩,⟨Z1020,Z2250,Z4023,Z1020⟩⟩,⟨⟨(R u65 Z69 65),Z1325,Z2686,(R u65 Z69 65)⟩,⟨Z469,Z1732,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z469⟩,⟨Z901,(R u36 Z2029 36),Z3765,Z901⟩,⟨(R u85 Z1073 85),(R u46 (R (R Z2351 u14 14) u38 38) 46),Z4052,(R u85 Z1073 85)⟩⟩,⟨⟨(R Z139 u75 75),Z1372,(R u63 Z2823 63),(R Z139 u75 75)⟩,⟨(R u78 Z503 78),Z1785,Z3420,(R u78 Z503 78)⟩,⟨Z942,(R u57 Z2080 57),Z3901,Z942⟩,⟨(R u21 Z1142 21),(R u79 Z2426 79),Z4115,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z296 u69 69),(R u85 Z1487 85),(R Z2908 u118 118),(R Z296 u69 69)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1890 101),Z3500,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z981,Z2167,Z3990,Z981⟩,⟨(R u32 Z1200 32),(R (R Z2511 u33 33) u53 53),Z4144,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1265 121),Z2625,(R u1 Z37 1)⟩,⟨(R u1 Z408 1),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R u121 Z2980 121),(R u1 Z408 1)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1988 101),Z3665,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1036,(R (R Z2270 u100 100) u124 124),Z4027,Z1036⟩⟩,⟨⟨Z88,Z1336,(R u101 (R u85 Z2742 85) 101),Z88⟩,⟨(R u78 (R u76 Z486 76) 78),Z1757,Z3318,(R u78 (R u76 Z486 76) 78)⟩,⟨Z908,Z2046,Z3810,Z908⟩,⟨(R u54 (R u21 Z1080 21) 54),Z2387,Z4057,(R u54 (R u21 Z1080 21) 54)⟩⟩,⟨⟨(R u36 Z157 36),(R Z1391 u75 75),Z2839,(R u36 Z157 36)⟩,⟨(R (R Z533 u12 12) u15 15),Z1810,Z3428,(R (R Z533 u12 12) u15 15)⟩,⟨Z954,(R u121 Z2100 121),Z3908,Z954⟩,⟨(R u85 Z1166 85),(R u46 Z2439 46),Z4120,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1496,(R u57 Z2927 57),(R Z349 u69 69)⟩,⟨(R u78 Z651 78),(R u101 Z1898 101),Z3517,(R u78 Z651 78)⟩,⟨Z985,Z2183,Z3997,Z985⟩,⟨Z1215,(R u54 Z2560 54),Z1215,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1227,(R Z2590 u118 118),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z373,(R u32 Z1554 32),(R u121 Z2933 121),Z373⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),(R u37 Z1959 37),Z3525,(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z2195 u44 44) u59 59) u171 171),Z4004,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z45 1),(R u121 Z1280 121),Z2643,(R u1 Z45 1)⟩,⟨(R u1 Z420 1),(R u101 (R u65 Z1698 65) 101),(R u121 Z3041 121),(R u1 Z420 1)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1999 101),Z3690,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1044 21),(R u101 Z2317 101),Z4039,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1341,(R u62 (R u54 Z2771 54) 62),(R u1 Z103 1)⟩,⟨(R u78 (R u76 Z496 76) 78),(R u36 Z1770 36),Z3325,(R u78 (R u76 Z496 76) 78)⟩,⟨Z926,Z2057,Z3824,Z926⟩,⟨(R u85 Z1108 85),(R Z2404 u15 15),Z4084,(R u85 Z1108 85)⟩⟩,⟨⟨(R u76 Z178 76),(R u76 Z1428 76),(R u54 Z2863 54),(R u76 Z178 76)⟩,⟨(R (R u76 (R Z612 u75 75) 76) u80 80),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3470,(R (R u76 (R Z612 u75 75) 76) u80 80)⟩,⟨Z967,Z2117,Z3914,Z967⟩,⟨Z1182,(R (R Z2483 u80 80) u110 110),Z4129,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1235,Z2594,(R u65 Z25 65)⟩,⟨(R Z400 u80 80),(R u63 (R u32 Z1562 32) 63),(R u121 Z2937 121),(R Z400 u80 80)⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R u37 Z1970 37),Z3635,(R (R u79 (R Z772 u75 75) 79) u80 80)⟩,⟨Z1016,(R Z2220 u75 75),Z4017,Z1016⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2674,(R u65 Z65 65)⟩,⟨(R u65 Z450 65),(R u36 Z1726 36),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z450 65)⟩,⟨Z897,(R u36 Z2016 36),Z3742,Z897⟩,⟨(R u85 Z1064 85),(R u62 (R u46 Z2332 46) 62),Z4043,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2812,(R u65 Z126 65)⟩,⟨(R u76 Z500 76),(R u36 Z1775 36),Z3412,(R u76 Z500 76)⟩,⟨Z932,(R u57 Z2070 57),Z3868,Z932⟩,⟨(R u21 Z1131 21),(R u79 Z2415 79),Z4094,(R u21 Z1131 21)⟩⟩,⟨⟨(R u78 Z284 78),(R u85 Z1475 85),Z2904,(R u78 Z284 78)⟩,⟨(R (R u76 (R Z616 u75 75) 76) u80 80),(R u37 Z1879 37),Z3491,(R (R u76 (R Z616 u75 75) 76) u80 80)⟩,⟨Z971,(R Z2164 u110 110),Z3984,Z971⟩,⟨(R u32 Z1196 32),(R (R Z2487 u80 80) u110 110),Z4137,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1248 57),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u65 Z32 65)⟩,⟨(R Z404 u80 80),(R u79 Z1596 79),(R u121 Z2943 121),(R Z404 u80 80)⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u101 Z1985 101),Z3645,(R (R (R Z799 u12 12) u14 14) u15 15)⟩,⟨Z1021,(R u76 Z2253 76),Z4024,Z1021⟩⟩,⟨⟨(R u65 Z70 65),Z1328,(R (R Z2697 u100 100) u124 124),(R u65 Z70 65)⟩,⟨Z479,(R (R Z1737 u33 33) u38 38),(R (R (R (R Z3312 u96 96) u124 124) u126 126) u127 127),Z479⟩,⟨Z903,(R u36 Z2030 36),Z3769,Z903⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2382,Z4054,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z141,(R Z1388 u75 75),(R u63 Z2824 63),Z141⟩,⟨(R u78 Z504 78),(R Z1791 u33 33),Z3424,(R u78 Z504 78)⟩,⟨Z943,(R Z2086 u33 33),Z3902,Z943⟩,⟨(R u21 Z1144 21),(R Z2429 u127 127),Z4116,(R u21 Z1144 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u85 Z1488 85),(R Z2909 u118 118),(R u79 Z331 79)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1892 101),Z3501,(R u79 (R u78 Z645 78) 79)⟩,⟨Z982,(R Z2168 u110 110),Z3992,Z982⟩,⟨Z1201,(R u121 Z2516 121),Z4149,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1268 121),Z2630,(R u1 Z38 1)⟩,⟨(R u1 Z411 1),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R u121 Z2981 121),(R u1 Z411 1)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1995 101),Z3666,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1037,Z2276,Z4029,Z1037⟩⟩,⟨⟨(R u1 Z90 1),Z1337,(R u101 (R u85 Z2745 85) 101),(R u1 Z90 1)⟩,⟨(R u76 Z488 76),Z1758,Z3319,(R u76 Z488 76)⟩,⟨Z920,Z2047,Z3816,Z920⟩,⟨(R u54 (R u21 Z1083 21) 54),(R u63 Z2388 63),Z4058,(R u54 (R u21 Z1083 21) 54)⟩⟩,⟨⟨(R u36 Z160 36),(R Z1392 u75 75),Z2851,(R u36 Z160 36)⟩,⟨(R (R Z534 u12 12) u15 15),Z1811,Z3430,(R (R Z534 u12 12) u15 15)⟩,⟨Z956,(R u121 Z2102 121),Z3909,Z956⟩,⟨(R u85 Z1167 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4124,(R u85 Z1167 85)⟩⟩,⟨⟨Z353,(R u78 Z1532 78),(R u57 Z2928 57),Z353⟩,⟨(R u78 Z705 78),(R u101 Z1901 101),Z3519,(R u78 Z705 78)⟩,⟨Z989,Z2188,Z3998,Z989⟩,⟨Z1218,(R (R (R Z2565 u52 52) u58 58) u178 178),Z1218,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1229 u96 96),Z2591,(R u65 Z19 65)⟩,⟨Z383,(R u63 (R u32 Z1557 32) 63),(R u121 Z2934 121),Z383⟩,⟨(R u79 Z764 79),(R u37 Z1960 37),Z3545,(R u79 Z764 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2217,Z4006,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z62 65),Z1288,Z2644,(R u65 Z62 65)⟩,⟨(R Z429 u137 137),(R u101 (R u65 Z1703 65) 101),(R u121 Z3150 121),(R Z429 u137 137)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z2000 101),Z3694,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1046 21),(R u101 Z2320 101),Z4040,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1355,(R u54 (R (R Z2776 u38 38) u53 53) 54),(R u1 Z104 1)⟩,⟨(R u78 (R u76 Z497 76) 78),(R u36 Z1771 36),Z3326,(R u78 (R u76 Z497 76) 78)⟩,⟨Z927,(R Z2059 u100 100),Z3825,Z927⟩,⟨(R u85 Z1110 85),Z2409,Z4086,(R u85 Z1110 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u76 Z1434 76),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u76 Z181 76)⟩,⟨(R (R u76 (R Z613 u75 75) 76) u80 80),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3473,(R (R u76 (R Z613 u75 75) 76) u80 80)⟩,⟨Z968,(R u46 Z2124 46),Z3981,Z968⟩,⟨(R u32 Z1187 32),(R (R Z2484 u80 80) u110 110),Z4133,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1239 57),Z2607,(R u65 Z26 65)⟩,⟨(R Z401 u80 80),(R u63 Z1566 63),(R u121 Z2938 121),(R Z401 u80 80)⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R u37 Z1972 37),Z3639,(R (R u79 (R Z773 u75 75) 79) u80 80)⟩,⟨Z1017,(R Z2221 u75 75),Z4018,Z1017⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2677,(R u65 Z67 65)⟩,⟨(R Z455 u75 75),(R u36 Z1727 36),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z455 u75 75)⟩,⟨Z898,(R u36 Z2017 36),Z3752,Z898⟩,⟨(R u85 Z1066 85),(R u62 (R u46 Z2335 46) 62),Z4045,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u63 Z2814 63),(R u65 Z127 65)⟩,⟨(R u76 Z501 76),Z1782,Z3415,(R u76 Z501 76)⟩,⟨Z936,(R u57 Z2074 57),Z3899,Z936⟩,⟨(R u21 Z1133 21),(R u79 Z2417 79),Z4096,(R u21 Z1133 21)⟩⟩,⟨⟨(R u78 Z287 78),(R u85 Z1478 85),(R Z2906 u118 118),(R u78 Z287 78)⟩,⟨(R (R u76 Z617 76) u80 80),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53),Z3495,(R (R u76 Z617 76) u80 80)⟩,⟨Z972,(R Z2165 u110 110),Z3985,Z972⟩,⟨(R u32 Z1197 32),Z2488,Z4141,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1251 57),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z405 u80 80),(R (R Z1601 u96 96) u127 127),(R u121 Z2944 121),(R Z405 u80 80)⟩,⟨Z830,(R u101 Z1986 101),Z3661,Z830⟩,⟨Z1022,(R u76 Z2256 76),Z4025,Z1022⟩⟩,⟨⟨(R u65 Z71 65),Z1331,(R (R Z2698 u100 100) u124 124),(R u65 Z71 65)⟩,⟨(R (R Z480 u12 12) u14 14),Z1755,(R (R (R (R Z3313 u96 96) u124 124) u126 126) u127 127),(R (R Z480 u12 12) u14 14)⟩,⟨Z904,(R Z2035 u38 38),Z3773,Z904⟩,⟨Z1076,Z2383,Z4055,Z1076⟩⟩,⟨⟨Z147,Z1389,(R Z2829 u53 53),Z147⟩,⟨Z528,Z1808,Z3425,Z528⟩,⟨Z945,(R u121 Z2093 121),Z3905,Z945⟩,⟨(R u85 Z1156 85),Z2435,Z4117,(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u85 Z1490 85),Z2910,(R u79 Z334 79)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1894 101),Z3505,(R u79 (R u78 Z647 78) 79)⟩,⟨Z983,(R Z2169 u110 110),Z3995,Z983⟩,⟨(R u32 Z1202 32),Z2541,Z4150,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1271 121),Z2639,(R u1 Z39 1)⟩,⟨(R u1 Z414 1),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u121 Z2982 121),(R u1 Z414 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1996 101),Z3668,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1039,(R u46 (R u37 Z2278 37) 46),Z4030,Z1039⟩⟩,⟨⟨(R u1 Z91 1),Z1338,(R u101 (R u85 Z2746 85) 101),(R u1 Z91 1)⟩,⟨(R u76 Z489 76),(R Z1760 u100 100),Z3321,(R u76 Z489 76)⟩,⟨Z922,Z2051,Z3817,Z922⟩,⟨(R u85 Z1103 85),(R u63 Z2390 63),Z4060,(R u85 Z1103 85)⟩⟩,⟨⟨(R u76 Z172 76),(R Z1393 u75 75),(R Z2856 u127 127),(R u76 Z172 76)⟩,⟨(R u76 Z606 76),(R Z1813 u100 100),Z3443,(R u76 Z606 76)⟩,⟨Z957,(R u121 Z2106 121),Z3910,Z957⟩,⟨(R u85 Z1169 85),Z2467,Z4125,(R u85 Z1169 85)⟩⟩,⟨⟨Z370,(R u78 Z1543 78),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z370⟩,⟨(R u78 Z714 78),(R u101 (R Z1904 u69 69) 101),Z3521,(R u78 Z714 78)⟩,⟨Z990,(R (R (R Z2191 u44 44) u59 59) u171 171),Z4000,Z990⟩,⟨Z1220,Z2583,Z1220,Z1220⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
