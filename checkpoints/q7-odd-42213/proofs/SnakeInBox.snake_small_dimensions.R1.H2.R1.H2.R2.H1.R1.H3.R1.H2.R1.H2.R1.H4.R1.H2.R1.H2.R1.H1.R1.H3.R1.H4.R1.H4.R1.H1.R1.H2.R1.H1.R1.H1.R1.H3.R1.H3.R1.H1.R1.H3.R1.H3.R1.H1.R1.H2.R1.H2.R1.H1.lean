import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2755655 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131956697071716) (lf 155653) (lf 155653)) (lf 15906218149) (lf 132505178595473) (lf 2056403)) (node (lf 9731940485) (lf 101716973625493) (lf 68725987057741) (lf 141304224686305)) (node (lf 155037179789339) (lf 1564847) (lf 55531981545509) (lf 3350935)) (node (lf 56627600613383) (lf 1925325) (lf 9298240007368015970476) (lf 15302156388))) (node (node (lf 4630814725) (lf 16040468655) (lf 14430134419) (lf 8523849851)) (node (lf 44533509529617) (lf 105015777091751) (lf 69825498701903) (lf 3195149)) (node (lf 12819062935) (lf 17181425840) (lf 61029808136231) (lf 3293533)) (node (lf 6715398561535624495238) (lf 14832771277) (lf 140203907735727) (lf 125355600674856))) (node (node (lf 4765048839) (lf 11879702697) (lf 119311441649815) (lf 68727664902236)) (node (lf 12013707411) (lf 1531963) (lf 14967070935) (lf 3195173)) (node (lf 1351843) (lf 125907840311429) (lf 132506789404841) (lf 3244399)) (node (lf 128105521225897) (lf 7449862223) (lf 62129655382064) (lf 13087719478))) (node (node (lf 2751537159) (lf 3557187603) (lf 4501428942933745877018) (lf 69827176546366)) (node (lf 10256777044238822162438) (lf 1423171021246464044) (lf 123709890961617) (lf 3211569)) (node (lf 99517413531813) (lf 1035941177349128326) (lf 68726792429645) (lf 15771762704)) (node (lf 1433763) (lf 5436465169) (lf 1007699) (lf 17047249022)))) (node (node (node (node (lf 1335429) (lf 131956831289446) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 132506252353681) (lf 1728691)) (node (lf 13758472325) (lf 9002839869819446395028) (lf 15101305051) (lf 1157564759124345056)) (node (lf 14698373275) (lf 140200551866551) (lf 55531914428452) (lf 3293511)) (node (lf 88858040197222780681601030) (lf 1794243) (lf 62129856897071) (lf 1925283))) (node (node (lf 10000375941) (lf 16040583343) (lf 753746) (lf 8523833403)) (node (lf 114910844559503) (lf 135801968320663) (lf 12913288357932669026382) (lf 3227927)) (node (lf 104463940632718) (lf 1630403) (lf 60480052314150) (lf 3293535)) (node (lf 22542605918217) (lf 15906480325) (lf 140203773255855) (lf 138549740404776))) (node (node (lf 10134610055) (lf 11879686313) (lf 9076770979996205891734) (lf 9445872513900345131228)) (node (lf 14161240211) (lf 8254890043) (lf 17114587351) (lf 3162407)) (node (lf 1351717) (lf 5839118407) (lf 131957033582760) (lf 3252619)) (node (lf 8560118005452542083208) (lf 16040730831) (lf 132507191877809) (lf 126456051843126))) (node (node (lf 73733) (lf 12282405043) (lf 14832853147) (lf 9445881521099734106334)) (node (lf 12282159239) (lf 69823216705591) (lf 1013431976714764496) (lf 3326257)) (node (lf 125905424130181) (lf 5436383241) (lf 13429788191944442740780) (lf 11274616867)) (node (lf 1925307) (lf 6510223437) (lf 679987) (lf 15772336214)))) (node (node (node (node (lf 1597575) (lf 16913358972) (lf 1597575) (lf 1597575)) (lf 3154436111) (lf 1728595) (lf 16443547829)) (node (lf 96216999387271) (lf 34638307680295) (lf 16980386013) (lf 3227907)) (node (lf 14832328853) (lf 17114325175) (lf 9003074085041039229092) (lf 3244363)) (node (lf 96218610196615) (lf 5436448837) (lf 69826438291535) (lf 16912769148))) (node (node (lf 13221666949) (lf 26941189333009) (lf 52232641372183) (lf 17114816731)) (node (lf 936845489248256140) (lf 9076626847213796245654) (lf 15101321435) (lf 3326235)) (node (lf 122058542596238) (lf 630853) (lf 9076870068535266394310) (lf 3228003)) (node (lf 22542538801160) (lf 15906480269) (lf 1974385) (lf 117659824472116))) (node (node (lf 13355901063) (lf 11879653521) (lf 1835225) (lf 1139548161054703836)) (node (lf 98966046916740) (lf 4501284810151336230938) (lf 53332690051105) (lf 3326247)) (node (lf 29139809902597) (lf 6912794631) (lf 1925347) (lf 92368640737296)) (node (lf 483373) (lf 13893165199) (lf 132506789224625) (lf 139650191573046))) (node (node (lf 2751602697) (lf 12282388627) (lf 16846119067) (lf 9445881518900173848766)) (node (lf 963870385950048390) (lf 1432213954964701230) (lf 1153045214430691536) (lf 3277117)) (node (lf 125906229436549) (lf 5369266184) (lf 139104396091597) (lf 12214255651)) (node (lf 4094042157) (lf 53331750395921) (lf 2007267) (lf 125359358771296)))) (node (node (node (node (lf 1089541) (lf 139654889193596) (lf 1089541) (lf 1089541)) (lf 4058562945784431820814) (lf 6107619411) (lf 16577781975)) (node (lf 927837190414786694) (lf 34088551858198) (lf 53332690034775) (lf 3293443)) (node (lf 14765211796) (lf 17248493745) (lf 9003074085041038983332) (lf 3178833)) (node (lf 127004935774343) (lf 7315497029) (lf 140203907735783) (lf 100066832859176))) (node (node (lf 2617319431) (lf 62125695639569) (lf 51682885550102) (lf 2072701)) (node (lf 5570224147) (lf 101717107974313) (lf 140202833862863) (lf 3277089)) (node (lf 303139) (lf 6778560517) (lf 9076870068535266164902) (lf 3195245)) (node (lf 128104984289447) (lf 6376005711) (lf 62129722499121) (lf 15772057652))) (node (node (lf 1140924423) (lf 8855234388183685070992) (lf 8255152219) (lf 69827243663423)) (node (lf 3691175943) (lf 16845856923) (lf 53332622934048) (lf 3260715)) (node (lf 55528894275589) (lf 118211393151111) (lf 62129722662989) (lf 117657408552976)) (node (lf 1433773) (lf 8781650092566125265038) (lf 9445818464107209818288) (lf 15436636262))) (node (node (lf 79174032212100) (lf 32988906012708) (lf 68725987057755) (lf 17249067261)) (node (lf 2147663880) (lf 17114325179) (lf 15504023779) (lf 3244351)) (node (lf 30239724216359) (lf 181425459019852) (lf 139104127590573) (lf 14362001443)) (node (lf 7315365933) (lf 62128917192721) (lf 2023651) (lf 138553498501216))))) (node (node (node (node (node (lf 155655) (lf 138553766936676) (lf 155655) (lf 155655)) (lf 15906218125) (lf 132506252353741) (lf 2056371)) (node (lf 11611021453) (lf 828761849185206420) (lf 8389369933) (lf 17249050865)) (node (lf 1269907) (lf 17114325167) (lf 59930162274341) (lf 3162439)) (node (lf 30239724199943) (lf 1695939) (lf 1957999) (lf 15435874339))) (node (node (lf 306264566675865605) (lf 12819226791) (lf 981902380672499858) (lf 8389615707)) (node (lf 2951623176328392572936) (lf 101717107859607) (lf 69825364451415) (lf 3211535)) (node (lf 14966546583) (lf 140750240546992) (lf 60480052543558) (lf 3342685)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 140203773452495) (lf 126455112319016))) (node (node (lf 10134560903) (lf 11879702673) (lf 9076798002144061571270) (lf 68727664902204)) (node (lf 14161191059) (lf 4228358203) (lf 17114587355) (lf 3227941)) (node (lf 1368227) (lf 112163408068740) (lf 132506789388457) (lf 3285391)) (node (lf 6789194545579406164104) (lf 7449731087) (lf 141303419363565) (lf 117659958689846))) (node (node (lf 1140924421) (lf 3959873587) (lf 14967087323) (lf 69827176415294)) (node (lf 12282159251) (lf 1423205656064114732) (lf 141302345474257) (lf 3244337)) (node (lf 125905692598437) (lf 5436399685) (lf 68726792429613) (lf 131951059927056)) (node (lf 1532079) (lf 62128917192783) (lf 1007667) (lf 123159664394326)))) (node (node (node (node (lf 1597573) (lf 138553901154406) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 1080987069898670284) (lf 9224480056518695862450)) (node (lf 13758734477) (lf 1098977826827436180) (lf 16980353243) (lf 3162371)) (node (lf 14698111123) (lf 17114325179) (lf 59380406452260) (lf 3342663)) (node (lf 88859811084653856798556166) (lf 1925339) (lf 69826572574799) (lf 16107044899))) (node (node (lf 11074117765) (lf 16040452239) (lf 671812) (lf 17114833147)) (node (lf 792713258540826760) (lf 7010591510958326464662) (lf 12913288357382577635406) (lf 3277079)) (node (lf 122056126677134) (lf 1728707) (lf 131407277777095) (lf 3318163)) (node (lf 26940786663433) (lf 13758931085) (lf 8855513644349823500462) (lf 139649252048936))) (node (node (lf 11208351879) (lf 11879686289) (lf 9076798002144061472918) (lf 1153060609606975724)) (node (lf 7748434236364146507923) (lf 4228341811) (lf 17114587343) (lf 3211559)) (node (lf 29140078370853) (lf 6912860231) (lf 131957033566376) (lf 3187075)) (node (lf 8560118009301034123400) (lf 14027448463) (lf 132507057856721) (lf 15772074038))) (node (node (lf 2751537157) (lf 12550840499) (lf 14967070931) (lf 9445881521099734106302)) (node (lf 14429642887) (lf 69823216672815) (lf 1153045214564942040) (lf 3309875)) (node (lf 99517413499013) (lf 5369282628) (lf 139104396091621) (lf 11275624488)) (node (lf 1053944579064430754) (lf 7583965261) (lf 67076786634802) (lf 131955757547606)))) (node (node (node (node (lf 1335443) (lf 17047576702) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 712787) (lf 17114783975)) (node (lf 113809185431687) (lf 30239992635415) (lf 16980353229) (lf 3252619)) (node (lf 14832328845) (lf 17114325167) (lf 8707908163813707907236) (lf 3260747)) (node (lf 127005338443943) (lf 6241787981) (lf 69826438291503) (lf 17046683683))) (node (node (lf 13221798021) (lf 62125695688745) (lf 51682885648454) (lf 17114816699)) (node (lf 936845489248256136) (lf 9076653869361651826838) (lf 123710025162959) (lf 3178785)) (node (lf 6509830161) (lf 6778626117) (lf 9076870068535266394278) (lf 3309923)) (node (lf 26391030841352) (lf 8707854109071898083468) (lf 62129856946257) (lf 123157382692916))) (node (node (lf 13356032135) (lf 16174686377) (lf 1794139) (lf 1153060609204256988)) (node (lf 1237015) (lf 12819325083) (lf 53332689952801) (lf 3162411)) (node (lf 55528894308389) (lf 56630687948871) (lf 2056427) (lf 98965710602256)) (node (lf 385059) (lf 16040845519) (lf 9445818464107210014928) (lf 14362894422))) (node (node (lf 335881) (lf 12550824083) (lf 9224371956933029675162) (lf 9408965512754617893054)) (node (lf 2214780937) (lf 1432213954964668462) (lf 1859683) (lf 3309885)) (node (lf 6641602578041397330052) (lf 647245) (lf 139104396091565) (lf 12215148598)) (node (lf 7315267629) (lf 7584096337) (lf 2007251) (lf 126458870415456)))) (node (node (node (lf 2483101701) (lf 11879702695) (lf 5839151123) (lf 16577781943)) (node (lf 1187857) (lf 30239925518358) (lf 69825498701915) (lf 3326211)) (node (lf 14765211788) (lf 12752191664) (lf 1892455) (lf 3178845)) (node (lf 127005875364007) (lf 7315628109) (lf 132507192058063) (lf 13087604776))) (node (node (lf 4764803079) (lf 11215841098488869093392) (lf 119311441748167) (lf 68727732019293)) (node (lf 369322658980085779) (lf 12416639145) (lf 15101321423) (lf 3293473)) (node (lf 319523) (lf 6778626117) (lf 9076870067985174806694) (lf 3309933)) (node (lf 128105521160359) (lf 7449747535) (lf 62129789829200) (lf 131953475846196))) (node (node (lf 1140924423) (lf 1466419) (lf 6241869851) (lf 69827243532351)) (node (lf 5838659591) (lf 1126004372998078618) (lf 53332622835744) (lf 3309867)) (node (lf 88253503491431971867082756) (lf 127007486173319) (lf 62129722662957) (lf 123154966773776)) (node (lf 1417379) (lf 1712209) (lf 9445818464106941382832) (lf 1925315))) (node (node (lf 92368171745412) (lf 4026966066) (lf 8389369947) (lf 141304358904033)) (node (lf 262152) (lf 12819292335) (lf 1876069) (lf 3277119)) (node (lf 56628003282983) (lf 1695949) (lf 139104127393965) (lf 14362632278)) (node (lf 11879686309) (lf 101553901350691461298487312) (lf 2023635) (lf 139653010145376))))) (node (node (node (node (node (lf 1161947396767268868) (lf 139653278580836) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1062946280693858444) (lf 123709085556881) (lf 1859795)) (node (lf 13758505101) (lf 1098979476296319140) (lf 12839492374438441861196) (lf 17249050849)) (node (lf 1532059) (lf 2089151) (lf 59380406698052) (lf 3211591)) (node (lf 56628540203047) (lf 1794255) (lf 69826572574823) (lf 15436374118))) (node (node (lf 10000343173) (lf 11745419407) (lf 6241804357) (lf 8389615675)) (node (lf 2951695233922430500872) (lf 100617327796375) (lf 69825364418639) (lf 3260687)) (node (lf 12819062927) (lf 17181376688) (lf 60480052543526) (lf 3211615)) (node (lf 1384489) (lf 14027432077) (lf 140203773452463) (lf 15771959336))) (node (node (lf 11208302727) (lf 16174686383) (lf 8191327264458147414166) (lf 68727664771132)) (node (lf 10403111059) (lf 4094124083) (lf 140202699579599) (lf 3309861)) (node (lf 1466531) (lf 125357547602052) (lf 131957033582820) (lf 3309935)) (node (lf 8560118009301034123428) (lf 14027448519) (lf 132507192107217) (lf 123157516910646))) (node (node (lf 1140924421) (lf 3691405331) (lf 14832853203) (lf 69826371108926)) (node (lf 14429642899) (lf 1423205656064065580) (lf 141302345441489) (lf 3260721)) (node (lf 99517145063557) (lf 4765294601) (lf 13429734148748914294828) (lf 138548129792016)) (node (lf 1925295) (lf 53331750412305) (lf 811091) (lf 125358687682646)))) (node (node (node (node (lf 1204359) (lf 139653412798566) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 1008921229322190992) (lf 16980549861)) (node (lf 1216014783430647814) (lf 1098979476296204436) (lf 139103322218701) (lf 3187075)) (node (lf 14698373275) (lf 12819292335) (lf 130307766132901) (lf 3162443)) (node (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 69826572574767) (lf 16107462768))) (node (node (lf 13221601413) (lf 8781505959783715618958) (lf 753732) (lf 16980599003)) (node (lf 936828446616682632) (lf 9076653869361651925158) (lf 123710025195735) (lf 3195163)) (node (lf 122058542629014) (lf 1859779) (lf 128108608413863) (lf 3342687)) (node (lf 26940786647049) (lf 15906611405) (lf 9372026984762365821102) (lf 100067638165556))) (node (node (lf 13355835527) (lf 16174686381) (lf 9076798001593970114710) (lf 1153060609606975708)) (node (lf 12147925139) (lf 4228341787) (lf 1843297) (lf 3227943)) (node (lf 24741763391493) (lf 6912925767) (lf 1941739) (lf 3219847)) (node (lf 8560118009301034107016) (lf 14966972615) (lf 132507057660081) (lf 131953610063926))) (node (node (lf 2751602697) (lf 12148170899) (lf 14967070875) (lf 9445881521099733975230)) (node (lf 14429905047) (lf 1432179320012849198) (lf 1153045214564942032) (lf 3178813)) (node (lf 125906229502117) (lf 4698177544) (lf 132507057823949) (lf 12080021539)) (node (lf 1417261) (lf 5436448785) (lf 2023669) (lf 138552827412566)))) (node (node (node (node (lf 1597587) (lf 138554572243056) (lf 1597587) (lf 1597587)) (lf 4228243471) (lf 745555) (lf 17114783959)) (node (lf 11745239183) (lf 34638307581975) (lf 1135030266232520908) (lf 3260675)) (node (lf 14832279693) (lf 12819308721) (lf 9003056068993060733092) (lf 3293515)) (node (lf 100616656707719) (lf 7315529805) (lf 13503521126143398363182) (lf 17046986878))) (node (node (lf 1105927) (lf 26941055115281) (lf 51682885648406) (lf 16846119099)) (node (lf 936845489248239752) (lf 9076653868811560468630) (lf 140202833862871) (lf 3211553)) (node (lf 158336117121040) (lf 827461) (lf 8781695141208057757862) (lf 3342691)) (node (lf 26391030824968) (lf 1695823) (lf 62129856946225) (lf 125356405981236))) (node (node (lf 7305658333200028598407) (lf 132503030800529) (lf 6376104027) (lf 2089087)) (node (lf 3691175955) (lf 16845889723) (lf 53332555735073) (lf 3195179)) (node (lf 55528088969221) (lf 12027736550504854511622) (lf 1941613) (lf 100065222246416)) (node (lf 483375) (lf 14966972559) (lf 9445818464107210014896) (lf 15033983072))) (node (node (lf 92918464454791) (lf 6863008549520194945170) (lf 1810525) (lf 141304359002353)) (node (lf 262166) (lf 12819325111) (lf 6913040483) (lf 3326269)) (node (lf 8412490009117514285188) (lf 745549) (lf 132507057627309) (lf 1597475)) (node (lf 4094009381) (lf 6510223377) (lf 2007219) (lf 15772418144)))) (node (node (node (lf 4630585349) (lf 12819243183) (lf 6107586579) (lf 16577650871)) (node (lf 26940249612297) (lf 34088551759894) (lf 53332690001999) (lf 3350935)) (node (lf 14765162636) (lf 140750240546992) (lf 61029808365639) (lf 3244381)) (node (lf 127005338427527) (lf 6241755149) (lf 132507192058031) (lf 117659019165736))) (node (node (lf 2617434119) (lf 11216124826914795126824) (lf 119311441748119) (lf 68727731888189)) (node (lf 10134659219) (lf 12416622761) (lf 17114603743) (lf 3326241)) (node (lf 417827) (lf 5167947781) (lf 132506789404901) (lf 3342701)) (node (lf 128104984289445) (lf 6375989319) (lf 62129789829168) (lf 138550545711156))) (node (node (lf 2751537159) (lf 3691421747) (lf 6376087635) (lf 69826438225983)) (node (lf 5838921751) (lf 68723570860085) (lf 53332488618016) (lf 3326251)) (node (lf 88255274378863047984037892) (lf 127008023044231) (lf 68727060930637) (lf 125353990062096)) (node (lf 1532077) (lf 6510223439) (lf 9445818463007429755056) (lf 16107724912))) (node (node (lf 1207006484530069517) (lf 3557179428) (lf 6510321741) (lf 17249067249)) (node (lf 1269787) (lf 1564855) (lf 59930162520133) (lf 3309887)) (node (lf 30239321546759) (lf 1679555) (lf 9298240007368016167084) (lf 15033720928)) (node (lf 15906250925) (lf 132506252353743) (lf 2023603) (lf 126459138850916))))) (node (node (node (node (node (lf 1106053) (lf 15772467302) (lf 1106053) (lf 1106053)) (lf 1433647) (lf 132505178579089) (lf 1859763)) (node (lf 11610988677) (lf 1098979476296319124) (lf 139103322218715) (lf 17248952545)) (node (lf 1794203) (lf 12819325111) (lf 59380406698020) (lf 3227975)) (node (lf 56628540137479) (lf 1925327) (lf 62129856897103) (lf 1925155))) (node (node (lf 11074084997) (lf 16040452263) (lf 6174687300) (lf 8523833435)) (node (lf 2951695242168969052168) (lf 105015642742935) (lf 12913153249393756520526) (lf 3162391)) (node (lf 14966546575) (lf 1614019) (lf 56631426072614) (lf 3277151)) (node (lf 26940786663461) (lf 14832738501) (lf 131407143362735) (lf 131952670539816))) (node (node (lf 13355786375) (lf 132503030849681) (lf 9076798002144061571222) (lf 68726725247036)) (node (lf 12013756563) (lf 4094124059) (lf 14967038159) (lf 3326245)) (node (lf 1859747) (lf 1630279) (lf 128108541542568) (lf 3342703)) (node (lf 8560081976655523119240) (lf 14966989007) (lf 132507192107185) (lf 125356540198966))) (node (node (lf 2751537157) (lf 92484965266054652776169490) (lf 16846135515) (lf 140204578824383)) (node (lf 118209782145171) (lf 1564735) (lf 9445746397716005191888) (lf 3309873)) (node (lf 125906229469349) (lf 5436399625) (lf 13429788193594314162220) (lf 139647641436176)) (node (lf 1532067) (lf 62127843434513) (lf 811059) (lf 126458199326806)))) (node (node (node (node (lf 1335431) (lf 16108052592) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 1080978823360118928) (lf 16980549813)) (node (lf 9731956871) (lf 1499191) (lf 15101305037) (lf 3195139)) (node (lf 10403094669) (lf 140200551833775) (lf 9003074085041039229124) (lf 3195211)) (node (lf 100617059377319) (lf 1679437) (lf 62129856700463) (lf 16912449571))) (node (node (lf 11074183301) (lf 1450033) (lf 1761367) (lf 16980598971)) (node (lf 7674638247921714299016) (lf 9076653869361651925142) (lf 140202833862875) (lf 3277083)) (node (lf 122058542629006) (lf 1613893) (lf 131407143297191) (lf 3195235)) (node (lf 26391030841380) (lf 14832738445) (lf 9372022478413690945710) (lf 13087703092))) (node (node (lf 11208417415) (lf 132503030833297) (lf 1777878) (lf 1153060609606910172)) (node (lf 12147925125) (lf 8254906427) (lf 53332690051153) (lf 3309863)) (node (lf 55528357437477) (lf 5839052807) (lf 1958123) (lf 10939924496)) (node (lf 385069) (lf 16040714439) (lf 141303419314353) (lf 138550679928886))) (node (node (lf 139273) (lf 12550856883) (lf 14698569883) (lf 9445881521099197104318)) (node (lf 118209782145159) (lf 1432213954964701238) (lf 1153045214564909264) (lf 3244349)) (node (lf 125905692565637) (lf 5369282568) (lf 132507057823917) (lf 12080930868)) (node (lf 3288703013) (lf 62128917192781) (lf 2056437) (lf 139652339056726)))) (node (node (node (node (lf 873787397950718084) (lf 139654083887216) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449600047) (lf 679955) (lf 17114783927)) (node (lf 13892722831) (lf 34088551858214) (lf 1826911) (lf 3285391)) (node (lf 10335977612) (lf 17248542897) (lf 9003074083391570215076) (lf 3342667)) (node (lf 127005875314855) (lf 6241755205) (lf 13503584176538181550126) (lf 98967321215016))) (node (node (lf 1543577607) (lf 62125695672361) (lf 47834259308566) (lf 9372081034554964132026)) (node (lf 3422740499) (lf 12416639157) (lf 15101321431) (lf 3244321)) (node (lf 1335331) (lf 565253) (lf 9076843046387410583718) (lf 3178861)) (node (lf 97318121824421) (lf 5436465223) (lf 62129856716849) (lf 126455917625396))) (node (node (lf 1122313) (lf 16174686353) (lf 6241869907) (lf 69827243663455)) (node (lf 5838659603) (lf 12550824091) (lf 53332622934096) (lf 3244331)) (node (lf 55528894341157) (lf 127008023109831) (lf 68727060930661) (lf 13087408144)) (node (lf 1342104577880981538) (lf 16040714383) (lf 8892402629997261095088) (lf 15302418532))) (node (node (lf 92918464454789) (lf 1482805) (lf 6510321755) (lf 141304359002337)) (node (lf 180232) (lf 1564859) (lf 1594330349893869602) (lf 3211583)) (node (lf 1368103) (lf 745551) (lf 139104127590605) (lf 1597603)) (node (lf 7315234853) (lf 7583965201) (lf 2056439) (lf 131956428636256)))) (node (node (node (lf 2483134469) (lf 11879702671) (lf 14698602707) (lf 2056315)) (node (lf 44532435656713) (lf 101717107957927) (lf 69825498701911) (lf 3178765)) (node (lf 10403111055) (lf 17181425848) (lf 61029808365607) (lf 3277149)) (node (lf 127005875298439) (lf 14027432133) (lf 140203907735759) (lf 123156577386536))) (node (node (lf 4764917767) (lf 11216124826914795126800) (lf 122610110881991) (lf 68726792364093)) (node (lf 10403094675) (lf 101717040857256) (lf 140202699612375) (lf 3178789)) (node (lf 811043) (lf 6778560517) (lf 128108608659625) (lf 3211631)) (node (lf 101716168319113) (lf 7449731143) (lf 62129789599792) (lf 139650057355316))) (node (node (lf 73735) (lf 3959857203) (lf 6376087579) (lf 69827176546398)) (node (lf 47832446984211) (lf 68723570810925) (lf 141302345490649) (lf 3178801)) (node (lf 88255274414894044026257412) (lf 963883583311200390) (lf 68727060930605) (lf 126453501706256)) (node (lf 1925293) (lf 7583965263) (lf 1007715) (lf 16913031292))) (node (node (lf 1207006484530044932) (lf 4026966052) (lf 8389402717) (lf 17249067233)) (node (lf 155037179535378) (lf 17114325175) (lf 59930162520101) (lf 3326271)) (node (lf 56628540153895) (lf 1794253) (lf 8855504637150434525356) (lf 15301640227)) (node (lf 11611185293) (lf 123709085573265) (lf 2056419) (lf 15772450916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaca40dc34d0865 0xa32155c2ab0bfa 0x5ac141c2830bea 0x9a415742b3819e) (w 0x207e0b28282903b 0x18843314821819e 0x209620984349047 0x209e32085e1084d)) (q (w 0xbe617c830303d5 0x13c2414c5e10cc5 0x17bc327482b8cfe 0x97413d464f8ca6) (w 0x185426284428ca7 0x20be1a68438905b 0x144e28985f10a31 0x75c1758179052d))) (q (q (w 0x1a4c35f86d702ba 0x1434586910d1a 0x20c611580988a33 0x20ce2fe86070a65) (w 0x198241ac0dd01e9 0x180433448378b0a 0x178c14c48398bf6 0x12ec258838c9077)) (q (w 0x20fe2f48434907b 0x10a2420c25d0531 0x185422348438826 0x211e3108644908b) (w 0x212608180cd022d 0x111622285fb0895 0x1eec3de856b0f69 0xbdc18081ea8897)))) (q (q (q (w 0x212e27a85228bf7 0x213631586790c99 0x1932427c74d0e1d 0x183c42648518c56) (w 0x12f433f84ea90a7 0x215e33b885090ab 0xaba42cc5e50a11 0xaba42dc6170622)) (q (w 0x188432f485d8c3a 0x218612e827c90bf 0x1982431c5e10cbd 0x18ac32548658c42) (w 0x59c3ff81ea90cf 0x1a92434c14102c2 0x18bc16d46978d2e 0x1ab63a686ac8d4b))) (q (q (w 0x7aa435c5fd050d 0x6c430486d8492 0x854108829690df 0x21c61298324842b) (w 0x11d4439c5550ca1 0x21de2b5864e90eb 0x21e62fa86030c95 0x1c5243dc5850b7d)) (q (w 0x75c1bc86db0e56 0x21fe0ca82b090fb 0xa0a440c26d050d 0x183c326488382c2) (w 0x221e1828322910b 0x1b760eb869d0db9 0xaaa444c5f30891 0x10aa445c2fd032a))))) (q (q (q (q (w 0xc14098488d8826 0x22462f38508911f 0x1aa2449c62f03d5 0x7ec0f546a98e92) (w 0x124c2b8864e912b 0x22660c782aa912f 0xaba184c30903d5 0x1824224489b85fa)) (q (w 0x227e27a8508913b 0x198a450c5550c9d 0x18b423948a38c4e 0x229e2f4842a914b) (w 0x199236dc6db03ad 0x124444248a98b0a 0x22b62fa86489157 0x22be27a85850a45))) (q (q (w 0xac2447c4bd111d 0x5143b988b18c3a 0x183c14348b38286 0x18d430548b584d2) (w 0x22e62f4827a916f 0x22ee1bc884f0e7d 0xcbc1b548bd8b2a 0x23063158668917f)) (q (w 0x1b5c461c7490d21 0x8042c048c5800a 0x1c42463c50f0a2a 0x230e1bc80051186) (w 0x141a464c25d04f1 0x122c23948cb8bbe 0x97414b48cd820e 0x1a6e34e869a919f)))) (q (q (q (w 0x141234ec26d0195 0x234e21388d18bca 0x18d446ac26f0c15 0x31407848d7883e) (w 0x2206066888081e3 0x6ba46cc0cd1169 0x9bc0f548db82a6 0x22d606788b491bb)) (q (w 0x190246fc4130865 0x179421548e18c42 0x2396316860a91c7 0xc7a473c1530a11) (w 0x17a421348e985ea 0x1f1c2ab87cc91d7 0x23be1f984dc91db 0x17541e285750719))) (q (q (w 0x7aa2bac3290bb6 0x37421c48f18c66 0x23d61fc84da91e7 0x190247bc335084d) (w 0x1a4400248f98aaa 0x86c18e46918d26 0x17a421446938446 0xc8247ec27d11f7)) (q (w 0x4b247fc2230436 0x107c45b4901820a 0x240e039836c916f 0x1d1a482c3350f69) (w 0x15542eb49078dba 0x242e19a87c69213 0xaba486c3990c81 0x23760a1819b11ba)))))) (q (q (q (q (q (w 0x1ee2487c2690509 0x64c0f5491184d2 0x245617386609227 0x245e11785b50636) (w 0x1cc48cc3f306dd 0x2476082811a9237 0x75a48fc2510635 0x5b448748c5918a)) (q (w 0x1b5e36b81d69243 0x1902491c5e7052d 0x1412492c4290bc2 0x1c441bc49278bbe) (w 0x24a62f086448e23 0xcd41b5492b884e 0x130c0838472925b 0xfcc496492f8c62))) (q (q (w 0x24ce453827c9263 0x9d249ac02700f5 0x20c10240c7818e 0x49e09380aa84eb) (w 0x24de039806f0ea1 0x198a49cc5790a21 0x11f4213493b8bc6 0x1a343458004927b)) (q (w 0x1a36081812c8d17 0xc6a49fc2fd0635 0xbfc3354941845e 0x23c62a988f09287) (w 0x251609c813d04f9 0x1d624a3c49709b1 0x36407c494980da 0x2536315866a9297)))) (q (q (q (w 0xa6a4a7c2e70539 0x155c320495184ba 0x2556188867292a7 0x111a4abc1530361) (w 0x20c0584959892e 0x257612780b092b7 0x255a4afc0d30261 0x127c3d5496180e6)) (q (w 0x3c409849638f3a 0xc2c33940f1825e 0x259e23a864092cb 0xb6616c82d70c15) (w 0x25a62af82df0c85 0x213e1bc884f0e49 0x18cc4b2496b8956 0x25b6112809892cb))) (q (q (w 0x25be28a83a90a21 0x25c613e85e70a0d 0x25ce2ed83a30ba9 0x148a4bac0730365) (w 0xa124bbc4370bca 0x7f4325860303f6 0x25ee1fb836e92f3 0x7aa4bec5850cbd)) (q (w 0x12cc221497f8b4a 0x39c21084489303 0x12d433649838c3a 0x19b24c2c61d05fe) (w 0xcbc28b4987897a 0x262e27a85249313 0x77413581750509 0x14402982b083bb))))) (q (q (q (q (w 0x263e1e785ac931b 0x26462c8859310f9 0x14ca4c9c5e50a4d 0x16144c5499589f2) (w 0x26662c28524932f 0x93412288e903d5 0x177c29148e9864a 0x26761b184269337)) (q (w 0x20f63d787b91079 0xc7c192824d0bf5 0xff425984ee933f 0x268e24784f09343) (w 0x14ea4d2c5570c85 0xf6c27849a7868e 0x5dc06982b09353 0x26b61fb83709357))) (q (q (w 0x92c2fd49af80e2 0x149a4d8c31f064a 0x124432649b3869a 0xbd40f549b58d0a) (w 0x26e608282da936f 0x26ee30b82ff0559 0xa0a47cc8f90409 0x14c24dec025004e)) (q (w 0x19fc4c249bf8b06 0x264e4c98432930b 0x88c153804f0341 0x270e2b5864a9383) (w 0x22524e2c6851155 0xa1c146826b043a 0xd1c1b7428d864a 0x208a4e3c53b112b)))) (q (q (q (w 0x161442f49c9892e 0x273629d85489397 0x273e2f886070509 0x13c24e8c6190a75) (w 0x1a6c00249d38746 0x14f430c85368d37 0x7f428b49d589f2 0x2766038837093af)) (q (w 0xac24edc3f70b81 0x8e43b349dd833e 0x25409849df902e 0xc26187830893c3) (w 0xa2630881710511 0x9a440e82230561 0x278e30d881c861f 0x27960bb82e70555))) (q (q (w 0x4c24f3c5850b79 0xac08e49e9844a 0x27b627a852693d7 0x27be2aa861f0ca1) (w 0x2aa4f8c8f10cd5 0x1d724f9c0450096 0xc8a4fac8010472 0x13e429849f78bf6)) (q (w 0x27ee17e82aa93f3 0x19c433685a111e1 0xa64173866c8b43 0xc924fec5e30c3e) (w 0x17fc28b49ff849a 0x7ac185866c9403 0x15343254a0391e2 0xc7c143828d0c06))))))) (q (q (q (q (q (q (w 0x19bc2fb8670851b 0x19c619a88028cdf 0x281601581ff02e9 0x25b2418c3d71061) (w 0x50c4e0496d8096 0x28160a08a049383 0x16ba31bc5530c6d 0x153c2d545af8a9e)) (q (w 0xd8619483608b57 0x108a1afc32906bd 0xc9c1a144238656 0xd1619383448687) (w 0x68a0d0c1430341 0x153c2d641a38286 0x15fe2a6857e8b5b 0x15f22c0c54d0b01))) (q (q (w 0x5040ba457d8a9a 0x5ce0a0817282eb 0x263a063c2d7018d 0x4ec0c442d78a9e) (w 0x63609d818c8313 0x99a0c5c13b0315 0x4e40ad4267827a 0x57609c815c82b7)) (q (w 0x215a0afc13902bd 0x3a444548578c1e 0x24e630689389117 0x15d246ec61b11b9) (w 0x79c0ee457583be 0x79e3e585fa83bb 0x1228cc1390a31 0x1a3c00246998d32)))) (q (q (q (w 0x1634a80048d1f 0x75a34ac6d303ad 0x1b640eb46d38daa 0x99e375826683af) (w 0xde236ac70d06f1 0x1c4c1bc46d98e1e 0x1c3638a83788dd7 0x13da1bcc71706f1)) (q (w 0x1cd427b470f8e62 0x1c5639784f68e27 0x1a9a27bc73309ed 0x1d2c36446a78e96) (w 0x1c0e3a587028d93 0x1b5234ac74b0d29 0x1d3435046d58e96 0x1b063a686c08d43))) (q (q (w 0x1a3a38bc74d0e71 0x1d34369468f8e9a 0x1b663a686d88da7 0x1b0a38ac74d0e29) (w 0x1d2436646c38e92 0x1c1e3a487068d9b 0x1b92387c7490e1d 0x1d0c00246e58e86)) (q (w 0x75e3a181d6800b 0x1aea375c7430dd5 0x1cac38446bb8e56 0x1c8639587208e13) (w 0x1a62394c72b0e51 0x1cac38646998e56 0x1bfe38086fe8e1b 0x1ac2363c7010d8d))))) (q (q (q (q (w 0x1c0436846b18e02 0x1bd638086f48da3 0x1ba235ec7010d79 0x1f6c00b46e98e02) (w 0xe0e1c180168e03 0x5a195c32b002d 0x1dd400b4327864e 0xca619480168e57)) (q (w 0x5a196c32d002d 0xe2400b437d86fa 0x1cbe3cd80168713 0x5a398c7d7002d) (w 0x1f8400b47338fbe 0x1ce63ee80168e6b 0x5a3a1c7d3002d 0x1f6400b47498f82))) (q (q (w 0x1d363ea80168e97 0x5a3bac7af002d 0x541c640178eae 0x1d5e3bb838c802b) (w 0xe32005c00b0719 0x1e243ab40118022 0x1c063c48700871b 0x1caa063c145018d)) (q (w 0x51c196472b826e 0x1d5e15d888a865b 0x13da389c13f0e25 0x4fc38a44f7827e) (w 0x1c3e09f870e8e2b 0x1cc2397c76b0e5d 0x1e4439947318f02 0x1cd63ca87348e67)))) (q (q (q (w 0x1d0a39cc78d0e71 0x1dcc3a447438ef6 0x1d2e3c2874a8e93 0x1dd23a6c77d0e99) (w 0x1d3c00b47758ede 0x1d3e3078978802f 0x79a3bbc8dd0555 0x179c13e41e78ee6)) (q (w 0x1ebe0a989708f37 0x9e23e0c5550a2d 0x23123e9c1531122 0x5443eac26104be) (w 0x14da3ebc27f04f6 0x1f6e0cb87d98c36 0x1f762b684030ba5 0x1a423efc55713b5))) (q (q (w 0x10d421c841b069e 0x1eec2c287b68fc3 0x237619a88049117 0x6d24b8c1970a65) (w 0xc1418f497980da 0x281e11c8978931f 0xc7c121824b136d 0x160c33049b7864a)) (q (w 0x28262ff861f0a76 0x9ac505c02f0509 0x8740f581dd83ba 0xa34192831f0e9e) (w 0x141c2ef8640941b 0x105c20a88c2941f 0x284e1f983709423 0x285e3388a1580e6)))))) (q (q (q (q (q (w 0x142250cc3ef09b9 0x229c13d4a1b8292 0x19340fe8892914f 0x178c13d48938c9e) (w 0x231250fc645143b 0x19b2462c17b0302 0x160c2de4a218c56 0x219c4a685551447)) (q (w 0x28363078a0c944b 0xa1c017820102e9 0x193c3268603050a 0x5240bb81ae944f) (w 0x28a6134890f055a 0x77613581dd050d 0x28ae125824303d5 0x28140da80570169))) (q (q (w 0x1a42516c1a50292 0xb9c18d4a2f81aa 0x28ce03980fa9463 0x13d42c2817f0a49) (w 0x6bc0a786da946b 0x28de175829505d2 0xde2451c49b1145 0xde251cc3e307de)) (q (w 0x136c2e084a10ab2 0x1a6451b88a31472 0x19c02e80d50d36 0x3da51bc0fb01ea) (w 0x28f60d98a3b852a 0x115c22d82650175 0x3cc26b83790d32 0x1b7436d806700ba)))) (q (q (q (w 0x116e1748a3d0cba 0x16dc51c86270cbd 0x180c3284a3f89a6 0x20c042828b0afe) (w 0x2816307811d140a 0x1c34520c5590b75 0x135c250849b0cba 0xba436e86db147e)) (q (w 0x290e3008448947f 0x291626985b70cc9 0x291e07b81ab0539 0x382524c17f1315) (w 0x1702355c0050d56 0x26e243ac4dd10ea 0x29363178a4b84d6 0x6ca527c3211456))) (q (q (w 0x230a528c0f9052a 0x18545124a5381aa 0x11d430f864c944b 0x136a52ac4d70cc6) (w 0x10a252bc5bf0cba 0xf8c1f78a599422 0x162c22d4a5b89aa 0x17042df855b0ab2)) (q (w 0x28f4033805d14b6 0x1054214445b85d6 0x1b7452fca3914bb 0x19c02e8a5a94c3) (w 0x299627b85ea94c7 0x152533ca631479 0x3ac1ae81eb033a 0x1cc40f68057011e))))) (q (q (q (q (w 0x33c06686dd147a 0x194450283790c5e 0x135c23a847d08ee 0x16142c5865d0ffa) (w 0x299c2e085bf0aaa 0x116c3c087ff0eba 0x4cc30785b1034a 0x6ba51ec2e905d6)) (q (w 0x28f4534c13b0272 0x130420f88cc947b 0x39406548cd8c5a 0x334081826d0842) (w 0x14ec08789f294d7 0x23c075835d0252 0x28142ff80cf0e92 0x135c30c84750ca2))) (q (q (w 0x160c2c2865d0f92 0xfcc2e085bf0aaa 0xc6451e875514d6 0x183c2d881a5056e) (w 0x28aa087c13305ce 0x28163aa87cb0ee6 0x29b6502861d1451 0x43c0ee831b147a)) (q (w 0xb9c30781a50266 0x28de5348a36821f 0x29be0408a6b0e61 0x1d7405a80b3011e) (w 0x295c1fc83db146e 0x28aa538ca5100ae 0x1d74539c31903ba 0x28dc53887810ffe)))) (q (q (q (w 0x295c1fc860f034a 0x23c3a44a71821e 0x15c05a80b30102 0x295c1ed8a6b01f6) (w 0x29d6173831b056e 0x69418c81dd14d9 0x29d415b875483bb 0x295c1fc82e70636)) (q (w 0x183c52b83f903ba 0x43e0878a7105ce 0x7760da850306e1 0x1c340bf87450b2d) (w 0x10a42818477035e 0x772536ca110856 0x201453385c100e6 0x1cd20eec6790f26))) (q (q (w 0x9ac13681eb0122 0x42048c8130f2a 0x194439a862d0126 0x2441458115019a) (w 0x20404280830afe 0x183c51680b50166 0x2462d883db1026 0x11f41e0821714d9)) (q (w 0x137426d85c10b7e 0x29cc3c988050122 0x19c02e806d0ece 0x6940ee8a5100ae) (w 0x19e440987950c1e 0x187415b8a288123 0x43c04887d10127 0x24633c860f05ce)))))))) (q (q (q (q (q (q (q (w 0x135426988290851 0x5542ac88c2821f 0x1c3439d8568822b 0x28a61cc842c83bb) (w 0x35408a81dd08fa 0x6cc0fb817d01ee 0x4565348639036a 0x17a433184d10851)) (q (w 0x45407982990bc6 0x43c2e085bf0b16 0x17452c41159146 0x35407a4a5980ce) (w 0x19c02e869a94db 0x29ce53680fb14e3 0x136c23e84a106f1 0x29cc53aca3909ba))) (q (q (w 0x29e653488a314ef 0x1a6c13180d50531 0x53c0be81790dba 0x29ee0da81b302aa) (w 0x29f606a82650531 0x29c653e8a7114f5 0xb4208ac11514f1 0x198c07f84d111d6)) (q (w 0x63417286290006 0x1ac436886f50dba 0x228c2ac850306f2 0xbf4049400383ee) (w 0x6ca475c7c70127 0x134452c81b50006 0xde436e86290cc6 0x163447585590ab6)))) (q (q (q (w 0x17042df85850b16 0x18e413b88a307e6 0x3b444d40038c1e 0x226e30e8269056e) (w 0x17aa001ca690005 0x16fc32b8a5989fa 0x10ac47584db0b82 0x3d405b83f30172)) (q (w 0x3ec033805d0d36 0xc30788a314ea 0x29a40488003822a 0x297e26a8a5e91d7) (w 0x178417280ff05a1 0x1b6c35783770bd2 0x142cb842b0de6 0x5fc0be81790d32))) (q (q (w 0x6d40d981550a06 0x1d1c53e863904ee 0x5e436b40ff94e2 0x1a4414c829d04c6) (w 0x3fc033805d01e6 0x297c2e085bf0ab6 0x29f433c880514e2 0x11dc1e0837881ff)) (q (w 0x137426d85bf08fa 0x201453880ff07e6 0x24c3e840ff8cf2 0x183c04888eb01fe) (w 0x28da048ca690cf2 0x7ec18d409388b6 0x243c143802f02ea 0x24c3e18269056e))))) (q (q (q (q (w 0x24e3f281a505ce 0xbc0ba81fb127d 0x9a415b890f050e 0x1fbc04981150f86) (w 0x183c0d28a690122 0x11dc21340918cf2 0x28f40398a5081ff 0xadc5268a0488b7)) (q (w 0x165e099831f0642 0x23ae23b849b09b1 0x116c2cb83f314ad 0x29a4048800305ce) (w 0x6bc4d580f48007 0x1f0c15b8a0c88b7 0x1fa43bd8093022a 0x24430781a50006))) (q (q (w 0x1324510400394d2 0x1d9a049c8050c2a 0x4563ca8813149e 0x299c2e0855510ce) (w 0x26ae173860f0266 0x454502c6151441 0x28e423b84d9092e 0x170423a88a0941b)) (q (w 0x29cc5064a3789ba 0xb9c4d58596947b 0xbbc0ea82f29357 0xfe45068a3d0dfe) (w 0xbbe17389ab146e 0x4563078a250229 0x296c179c0210859 0x298c0da81b302fa)))) (q (q (q (w 0x297425549ab89aa 0x29c426b872d0782 0x219c327880508ea 0x26ac2e085bf0aaa) (w 0x14042f549ab8c1e 0x26ac1f98a36941b 0xbf418287d09357 0x45251ec597144b)) (q (w 0x289451e8a3707f2 0x19ba08ac2ef1356 0x26ac1738a67128e 0x1704315864d08ea) (w 0x219c2aa85bd0b06 0xadc48742ef8c1e 0x80417787c3128f 0x219c32683ad0afe))) (q (q (w 0xc08a87ef0c56 0x24430785b114d2 0x2462f482988007 0x132433941158852) (w 0xbbe317864c8403 0x28624d5c08f0261 0xc145024a1988fa 0x28f633c84c9146f)) (q (w 0xadc487814908b5 0x149a22dc61d04d2 0x1cc0da4a5182fe 0x193252dc14914af) (w 0x140c2e04a5f875a 0xfcc1b881b514c7 0x28fc5224a7580e6 0x27bc32f4a7989aa)))))) (q (q (q (q (q (w 0x162c53dc5bb13df 0x11f423b84d106f2 0xba451f86dd08ea 0x20405a4a3f94f2) (w 0x2a062f1829694ff 0x162c314847d10f9 0x228c332866309ae 0xa6c07981b09507)) (q (w 0x2a1609d813d0272 0x1cc543c33506e1 0x8dc1198a791513 0xba45304a79950a) (w 0x16ea530c4d5148a 0xde42b48a8b8b16 0x2a3639e847d08ee 0x19743868a290b75))) (q (q (w 0x2a3426b849b0942 0x2a1417486dd0db6 0x2a3e2288446951b 0xa5c0bf87fd0c32) (w 0x34c21485e90822 0x2a0c24b84d1148e 0x133453c8a61151a 0x2a1411b82330c72)) (q (w 0x2a3633c8a2094f3 0xc82548c3f31511 0x2a5633c8a93860a 0x201433c83050125) (w 0x26aa049ca791522 0x226c3e34a7981d6 0x24e0498a91152f 0x284254cc2b7127d)))) (q (q (q (w 0x10a4216833b067e 0x291c26884a101b2 0x298451f8a9b9506 0x28fe11b82330c1e) (w 0x1f0c51f8a950fdd 0x24c3bc87e51532 0x2852049c003045e 0x28561178a991216)) (q (w 0x17aa51fc4510889 0xa5c284865b084a 0x4f409c813f0efe 0x137426d8a770276) (w 0x141c3bf4a6191d6 0x29dc54ac139027e 0x29864758a610b72 0x11d44268a891009))) (q (q (w 0x29841f9860f09ba 0xe0498003142a 0x3e2049c0d9145d 0xc145104a1580e6) (w 0x5f41aa4a2f8cf2 0x23b423f88e094ef 0x8cc54d48ed8f9e 0x1412522ca45046e)) (q (w 0x16d43304a9b8aae 0x200c23f86210c82 0xb9c4768a85148a 0x8bc1928321056e) (w 0x13342d886550d12 0x23b415b8324948b 0x2914530822f0b62 0x13342d886550d12))))) (q (q (q (q (w 0x291623f84dc91db 0x2692530c2fd0645 0x1bb41704a9d8c42 0xb24550c695153f) (w 0x11fc551c6470c82 0x1f1c3b88557154b 0x289418d82b70f9e 0x11fc5074aa784ee)) (q (w 0x1dfc3c78a0f8aae 0x8dc5534aa98272 0x23b4001822f0466 0x17842144aa78006) (w 0x2ab62ab89249557 0xb0c5504aaf88fe 0x291e5238aab0c8a 0x5ac558c3ad0409))) (q (q (w 0x7ac00580cf023a 0x41c082873114de 0x4b40478097012a 0x29ac3ff87810262) (w 0x2acc0698a469567 0x1d7440284c9060a 0x9dc50b847f155e 0x8dc1198239045e)) (q (w 0xc4768aa71552 0xb2436a8a9e91db 0x19041f183ef0c46 0x155c0a785c10c8e) (w 0x2a3a507c47f141e 0x17ac14c841101a6 0x186436d84f704c6 0x126c32e87fd0e1a)))) (q (q (q (w 0x16142c6858b092e 0x2a5c26685bf09ae 0x291c533810e948f 0x1884320855d0abe) (w 0x283c54b847f14d2 0x9c0554a4784ee 0x33c08b828b023e 0x2acc075873114de)) (q (w 0x19cc51585ef0c06 0x29ac3ff878112ca 0x47e18284c90c2a 0xb0c17881d70df5) (w 0x299e1f985be92cb 0x291c402811f0b06 0x4cc50b8a0f0eba 0x226c3e7411f84ee))) (q (q (w 0x16fc1e084da941f 0x297250bca3906f2 0x283c5398a1708ee 0x23ba507ca691432) (w 0x47c5078a1788fe 0x246a08fc8ed0006 0xb9c19048ed868e 0x291e13185ea941f)) (q (w 0x19ca537c6250c89 0x8dc5524aa78c2a 0x155c3bc82770466 0x1f943f68a750fca) (w 0x1492001c003023e 0x198208fc58902f6 0x1dc253ac20b041a 0x1992552ca851136))))))) (q (q (q (q (q (q (w 0x219a554c20b041a 0x160c2ec4ab38cf2 0x281255bc661156b 0x2816559857305f2) (w 0xf40d84ab98d06 0x2a4a55dc05d01f2 0x1c5c3704abd8cfa 0xe5438bc23f0ace)) (q (w 0xcd44694abf83e6 0x4cc5548abf1583 0x23742164ac389a6 0x2372559c5551566) (w 0x2b0c55988d3147a 0x10b2559c60f1512 0x159a559cab30ce2 0xe54561c6d50e6e))) (q (q (w 0x105447b4ac583e6 0x13641dc8ac5158f 0xc5598ac109ba 0x2b1603381b09567) (w 0x2b0a564c5fb0641 0x2a0453a4acb83e6 0x1b7a540c20b0412 0x1c62566c23f0d2a)) (q (w 0xba414b4acf8daa 0x2b4e0f9856695a3 0xa1a568c26315a1 0x288256ac269056e) (w 0x6ac14d4ad78622 0x2ae43e64ad981f2 0x2ae63e887cb0ee6 0x149a56dc3390d1d)))) (q (q (q (w 0x1ba41bc4add8bce 0x7c42b0823f15bf 0x126c250864114ea 0x1f32570c621108e) (w 0xc6c15b87d1157a 0x82414e4ae3944a 0x134c5444ae58416 0x2ba616285ea95cf)) (q (w 0x3cc06c80230d21 0xa6403e84fd09fe 0x1b8c16286a10bd6 0x8fc5668a7d0dc2) (w 0xa5a011c1f312ca 0x1a44377407d8416 0x6c4322815505c2 0xa5c07980d90bc6))) (q (q (w 0x82c1048a7d053a 0x1b407d46a183aa 0x6c2575cae10dc7 0x2baa576c13b0272) (w 0x7c43234aeb8006 0x25aa578c56315df 0x2bce26e83b9158e 0x2bd62b0833b11a5)) (q (w 0x1cc5764af395e6 0xe44493864095db 0x2bac5794af78ac2 0x2b32573cab315ce) (w 0x208c55482c3154a 0x10444224aeb908e 0x1a8657886a095e7 0x69c0be8adb0a11))))) (q (q (q (q (w 0x25942f2841d052e 0xf7432280230db2 0x2b34370862504c6 0x2bc4350823f1546) (w 0x2b8c5428af70266 0x136426b813315d6 0x9dc5598af115ce 0x149a011c22f0006)) (q (w 0x36456c46a1807e 0x2b3437082630d1e 0x19c07d4ab3847e 0x2b8e27a850695b7) (w 0x148a502c60f1409 0xdba573c3bd0782 0x1cc0d84af186aa 0x2be60d680fa95ef))) (q (q (w 0x1a8257dc60f15a9 0x2afc28346a1807a 0x2b6457281ad0bce 0x132440c4ae581f2) (w 0x1e544098ac895fb 0x74c55f8a9495ff 0x2c06173829683a7 0x14122edc5990bb5)) (q (w 0x63457b4b0389ea 0x1a2c57c8ac4960b 0x183c4874ac58e6e 0x543a44b07856e) (w 0xeb4262800b0022 0x21344338ab908c6 0x1f3c3e887cb0c1e 0x1f3c34187cc9573)))) (q (q (q (w 0xe5c1cd850a9613 0x74417686609617 0x1d1453a823f0b2a 0x1c342ef86fb0dd2) (w 0x2b8c28386eb06f2 0x134457c8b0b1596 0x134437184a108aa 0x2c3e15b881c961b)) (q (w 0x198c17380f701a6 0x7bc0d68acd0c52 0x2c46554861d0272 0xad238bc1f30e2d) (w 0x2c5630e8b1381da 0x5dc57b4b1784d2 0x177c33182e7162e 0x2c4458587170a0e))) (q (q (w 0x2c4655480030266 0x16543a386d11609 0x141c2ef865f0776 0x2afc57c8abb15c6) (w 0x1b8c582c4db1552 0x8c5848b0d1622 0x3543474b178006 0x3e43708b1981b2)) (q (w 0x7bc0d68155047e 0x294c56c4b1b8272 0x2a5428385e715b6 0x294e55d8b0b1596) (w 0x234051839d00fd 0x1a3c34586a30d3e 0x2c6c07c80d901aa 0x4e40f781ad02aa)))))) (q (q (q (q (q (w 0x133c22a84a114a6 0x6b407b40a389a2 0x55411f86e11632 0x1c2457841ad83de) (w 0xdba1cec5950e8a 0x6ac0be839d077e 0xa540d8439d8536 0x198c32f839d01e6)) (q (w 0x2b8c28385e70bbe 0x2a140d68b0b0e2e 0x6b6540813309aa 0x197c3a083bb0b29) (w 0x3542ef8adb0d22 0x2b9457185071576 0x2a0455f81d31636 0x6b426d83f503a7))) (q (q (w 0xc58b8a810146 0xb9c2cb439d8046 0x2c443e7860f14aa 0x13541ce8003035a) (w 0x17ea0d6c02309a2 0x2a04051439d8ae6 0x74c58240a3961a 0x180c32641d389b6)) (q (w 0x136c1fa81d28b2f 0x6b401180030146 0x6b631486628147 0x74e33c8683102d) (w 0x2062351c5e70a09 0x74e0e988150cfa 0x8c384c4d51511 0x74c44d8ab88e2f)))) (q (q (q (w 0x29561cd850494a7 0x2a1623b847d06f1 0x2aca55cc5990cdd 0xa5c10582f103a2) (w 0x1bec56985070bce 0x1b40d58005158a 0x285406a80fb00ce 0x2be45298abb1616)) (q (w 0xc01180a30e2e 0x1e3c4298792800b 0x28c0118475000a 0x28e039836e800b) (w 0xeec32f4717877e 0x190a529c4a109b6 0x190a55fc56303e2 0xcc1934927924e))) (q (q (w 0x2b2e1fa8370958b 0x232e2b188cb157d 0x16011847f0009 0x293a011c05d1295) (w 0xe76341864f073a 0x200c51981330eba 0x1ffc3c0847508fe 0x2afe00180051002)) (q (w 0x1a64361815f1575 0x1cc255dc6db0dae 0x2b4e00580150022 0xfc431285650c81) (w 0x2bba55dc23f1576 0x2af44024ad983e6 0x2aea572c22f1502 0x7b42fd4abb95b2))))) (q (q (q (q (w 0xde41f88ab30642 0x1a0c51b880511d6 0x9dc5728abb1006 0xee424b87ff0f02) (w 0x1b84539873d09ba 0x8c3bf8a6d0d1e 0x8bc40084d9152e 0x28a41bc402395b6)) (q (w 0x8fc250849b0dd2 0x4cc56c892515d6 0x8fc1988ade8dd3 0x198c0f683710782) (w 0x43c55586611146 0xc8403982e70bf6 0x2b9437488030d06 0x4cc54b8abd100a))) (q (q (w 0x1ffc4008abf0046 0xc11780050f02 0x8e1078974800b 0x1ba60aa80670369) (w 0x198a51bc1770365 0x1c245194ab385ce 0x2aee0a08ac48e13 0x2afe1c8839511a5)) (q (w 0x241e2ca82c3120d 0x2afc1ee80411185 0x2a241b68415082e 0xcd403981b3084e) (w 0x2b7e2508662958b 0x2b963b38257102d 0x2c2575c6290cc1 0x2b12577c0970802)))) (q (q (q (w 0x1c245198aa50dd2 0x19d44284709800a 0xe5441348518c1e 0x9341904aa58722) (w 0x2b1633e83050b42 0x1e0423f84d9092e 0x1854429880315e3 0x2bc630a8af095f3)) (q (w 0x125c5788a051005 0x19f457c847509b2 0x1592502c7ff0f02 0x7e4578c70d0e76) (w 0x211c3208aa515f3 0x1884475847f09ba 0x2814402862114a6 0x1d1c2ca4b059002))) (q (q (w 0x7ac1228ac88e8f 0x193c32685730c5e 0x200434187ff0f02 0x15cc1024ac98c1e) (w 0xc8451685fb0106 0xde41f8875d04ae 0xf6c1dc849b14e6 0x2b2423a84dd09b2)) (q (w 0x183c341845b0f8e 0x28144028b051006 0x20043bf87ff0f02 0xd54383871088b7) (w 0xdc41b78331140b 0x28b626984a10936 0x198c26b83bb120d 0x5e40be8a2d0cbe))))))))) (q (q (q (q (q (q (q (q (w 0x7d403981b302fe 0x6d4310847f108e 0xe74401490780e6 0x1dfc3ff8781120e) (w 0x95c55e8805152e 0x200422d81330eba 0x43c1738a4e873b 0x28b440184d70d06)) (q (w 0x5f41ce8475120e 0x201403981b302fe 0x1d7454b8257157a 0x1dfc400845b0266) (w 0x1438487810ffe 0x270422640058006 0xe7623f84d8821f 0x14ca22dc6230c89))) (q (q (w 0x1d0a384c59d0336 0x1fa400a800b0022 0x29c417482e0920f 0x2b8438683790de6) (w 0x158442384a10936 0x28b631086410ac6 0x208c17482eb1541 0x211c3208563145a)) (q (w 0x1de413b862108fe 0x2a643e18abd0fde 0x1fac099875904ae 0x100455a4a2d8fca) (w 0x122c30f89070cc2 0x15cc327864b0926 0x1a0c52782e70bf6 0x1fbc51687ed0c1e)))) (q (q (q (w 0x4cc3ac8257157a 0x1fac3f4877b1466 0x6c2001c003000a 0x1054213400582ee) (w 0x91417c89f0945b 0xdb24f8c67d049a 0x5240024a718672 0x29ce12b8320800b)) (q (w 0x2c254bc3470889 0x18bc3254aa18102 0x7ac2b9864a956b 0x168618985a09593) (w 0x2b86250849b0e19 0x2c16250849b0e21 0x216a07fc41501fd 0xfc426e4b0d81da))) (q (q (w 0x9140f543f188fa 0xfd426d4245849a 0x154c33488129623 0x5140a08284962f) (w 0x2c5e2a78b169633 0x113258dc70506a9 0x181429b4b1d868e 0x11fc3e74b1f889a)) (q (w 0x2c8e08381169643 0xca40a288e50719 0x89c0d04b25865a 0xa1a593c5370a62) (w 0x8a42d54a0b9416 0x2cae210832a9653 0x91e12380950161 0x241a596c08f0155))))) (q (q (q (q (w 0xf242d64b2f876a 0x2b2e0378aca9663 0xf741b583bd09b5 0xccc2b085049667) (w 0x2cde0c3829a966b 0x1b6c36b86990126 0xeec1db85229673 0x2cf61a3836a9677)) (q (w 0x56a59fc4bf0885 0xcfc2164b4183ee 0x19cc2c185249687 0x2d16322861f0bbe) (w 0x14ac5a3c3cf06c1 0x2c460998b109693 0xa36342860f0519 0x10b25a5c56b0c91))) (q (q (w 0x186c4ee4b4d866a 0xcd42ab892693bb 0x184c2cc89f0924f 0x2d3e19a836c93e3) (w 0x144a5a8c04706c1 0x15542824b538aaa 0x2d5e069843496ab 0x14c113852f0345)) (q (w 0x2d6e33c894c96b3 0x1ea25aec3f309b5 0xf341b04b5f88fe 0x148a5b0c449088e) (w 0x2d962c38b638696 0x19425b3c22104b1 0x92c18d4b698af2 0xaac0bb899296d7)))) (q (q (q (w 0x264e41782e701a6 0x14425b6c34d1046 0x135a5b7c56f02da 0x13e42884b7187e6) (w 0x2dd6066872e96e7 0x16f25bbc3f30b81 0x162c32f4b79845e 0x2df60fb8ac296f7)) (q (w 0x1f8406b80db0d35 0x1c423f0c71106f2 0xcd42844b7f8d86 0x2e0e515831a9703) (w 0x25ea5c2c06f1359 0x2344215497b80de 0x2dd60678b74970f 0x2e2622a845d0851))) (q (q (w 0x2e2e09d813d052d 0x21c25c6c0dd086d 0x18842f54b8f857a 0x2e4e12e85ea9723) (w 0x2e56337822b0261 0x1a045cbc40909d9 0x184c2cc86689733 0x12e625c866e9737)) (q (w 0xf2c098459f8b3e 0x2e7e30c8448973b 0x2e860b382bd0505 0x219a5d1c4bd0cdd) (w 0x19425d2c5790c1a 0xf342244ba78aee 0x14422343cd888e 0xd642224ba98886)))))) (q (q (q (q (q (w 0xf4c2d64bab81d6 0x2eb629b8531033a 0x14425d7c0eb0899 0xd0c28a4bb18ad6) (w 0x2ed602784489767 0x19b25dbc06f01f1 0x23d2594c6691652 0xd6422648f58266)) (q (w 0x2eee2fd831a9773 0x2ea25a5c60d1695 0x193a5dec5f70c02 0x161443249d393a6) (w 0x2f062e48320977f 0x2ad25e1c2530bb9 0x80c2c04ab58ad6 0x2f1e27c8514978b))) (q (q (w 0x1932452c4ad1149 0x18344e14bc98d0a 0xf1c1e4866e9387 0x2f361fb85be9797) (w 0x2d25e7c41f1751 0x2f4e2038bd1810a 0x144a5eac62b1385 0x6842994bd78292)) (q (w 0x2f6e069829a97b3 0x111a5eec41f088d 0x26125efc41f0982 0xc4415a4be18c56) (w 0x2f961ed84ec97c7 0xad25f3c68110ed 0x185c4aa4be98c3a 0x2fb612d827a97d7)))) (q (q (q (w 0x19a25f7c4750ca1 0x7fc0b94bf1896a 0x2f8e30b8be297e7 0x292a5fac83f0535) (w 0xd745954a4b8616 0x2cae30c8445088e 0xa125fbc2210b59 0x21b25fcc16704d6)) (q (w 0x186c156486d8482 0x2ff6209843697f7 0xd7a5ffc6130a61 0x300629985350c32) (w 0x300e1cd845506f1 0x21f246ac61b11a9 0x5ca602c2e905d6 0x84c0c44c078066))) (q (q (w 0x1f6a604c5230a4e 0x1bc41714c0b89f2 0x303610b82c303ae 0x303e1b780f309b5) (w 0x193a608c67f131d 0x11fc4954c138d06 0x121c20f88a49257 0x37441f8298914b)) (q (w 0x1f563ea827a907f 0x2cfe30a841f167d 0x2641ab83d50899 0x302e29f8c0a982b) (w 0x305e2f885ff0c95 0x16aa60cc1f70c8d 0x9e260dc22b07ae 0xc7a60cc2df1832))))) (q (q (q (q (w 0x1caa60ec2ff0cfe 0x4ec4d94c1f819e 0x155c54a49b3827e 0x26643c14a958efe) (w 0x1da429f85430f16 0x4ee09f813b15da 0x4e409d8b810efd 0x3bc43f413b827e)) (q (w 0x2666576876890ff 0x4e45c04c218572 0x2c343bc4139827e 0x1dfc29f87831366) (w 0x4ec3c982690272 0x307a09cc9991842 0x9a41588195019a 0x940e4413b8572))) (q (q (w 0x3a439541c982ca 0x4e415381c98392 0x307a153c0bd0572 0x2f415382ad009e) (w 0x4ee15c82690276 0x4e405e82a90391 0xa120e4c13b0572 0xae4134813b0bda)) (q (w 0x63c18682aa854f 0x65405f872a8553 0x7ac18382ab05b6 0xa9c01781610552) (w 0x4dc09d85f70392 0x4ee15c82690f0e 0x183c3c784131721 0x9a4143813f027a)))) (q (q (q (w 0x1caa09ec13b0572 0x216c07180e9103e 0xae4134813d0f26 0x5940e2413d8276) (w 0xab4073821d0e56 0x21fc09c818f061e 0x4e6134861d0572 0x4fe09e80ed0ef1)) (q (w 0x63e15c813b103d 0x32c169888303d5 0x20740c7872b0842 0x187443f8139027e) (w 0x1e1c09b813d0ef2 0x32e09d82b904d2 0x113209cc19b1329 0x218c21a413b81da))) (q (q (w 0x32e0658998827b 0x4fe246857f0c95 0xc820c7c16d1271 0x184c4a641c9845e) (w 0xf5c2d642a78b32 0x2662154c1310456 0xe641b542d3857a 0xc6c526886c861f)) (q (w 0x29a2395c787026e 0xb9c39587691282 0x32c3b882d31716 0xea61d4834285a7) (w 0x1cae33986010899 0x197a3bcc49712f9 0x190a3bfc621093e 0x94c18d47838aca))))))) (q (q (q (q (q (q (w 0x207e069844c8f27 0xb4e1698a950f1d 0x2fe23c7ca311715 0x1dc2431c2bd0c22) (w 0x21b415e80cb0f1e 0x26643c3813710c6 0x1da415e8792826f 0x1e2c5c58aed05ce)) (q (w 0x4dc065877105a6 0x4de20a85ea8197 0x14cc169c3cf06bd 0x9bc15647698fb6) (w 0x1e1e0b485128ee3 0x32e06589450ed9 0x1db61d882030afd 0x4e23c5c3c709e1))) (q (q (w 0xe4c2e041398c36 0x11fc50f478f8736 0x17741e485ae8f27 0xcc1a145af8baa) (w 0x220e17381c890ff 0x182a4a2c48d13a5 0xc6a31bc1070c6e 0x4cc477494d8576)) (q (w 0x26661d88bc4932b 0xa9a4d9c6791749 0x1a0c44b42a78cea 0x2486308892093a7) (w 0x2f22526c60d1569 0x19d45ea4a698c1e 0x2a562418af48ceb 0x289a55ac2b711d1)))) (q (q (q (w 0x1a144db4a278c1e 0x2bd630c8c1495db 0x2b22504c5f71411 0x7bc4654ac98c1e) (w 0x14d42fc85389197 0x14e61c98abe8a6b 0x2182552c4831549 0x13d44734abf82a6)) (q (w 0xb7416f8acc961b 0x56413e4b818196 0x2e4633b88c09717 0x22125d2c17f0535) (w 0x21fa5e2c62d0916 0x113c2754bd5874e 0x2b5e30b8ad697f3 0x305616182c5052d))) (q (q (w 0x83410589230a49 0x307e06e80f69247 0x2b4a610c2fd161d 0x185c3054ad38ffe) (w 0x15cc3274c238c56 0x309e33c864e984b 0x230a614c5e50851 0x209421980d706a6)) (q (w 0x1c9425448c38196 0x15642824c2b8db2 0xa6a616c5e50666 0x109a617c0df04ca) (w 0x57a618c483121a 0x3745fa4c3383de 0x30de3ef880e986b 0x184c29d854f12fd))))) (q (q (q (q (w 0x30e603480f692ff 0x37421c83490fc2 0x7dc2b34c3b8196 0x159e2f285090a0a) (w 0x440058015002d 0x1e2c2754c3d8ec2 0x30fe23f84d68f17 0x10a421683371421)) (q (w 0x3106065863f0aba 0x310e30a84b50899 0x3116201848f09d9 0x311e17e82bb0555) (w 0x312622b845d09ad 0x312e10482130b7d 0x261a5bdc5e116f5 0x155c3d74c4d860a))) (q (q (w 0x16fc0f981dc989f 0x14c2224c518b76 0x128c32f4c53809e 0x20ec3304c558c4e) (w 0xcf619e842a98af 0x2a62cc25f04f5 0x264262dc40507fe 0x32c54149918196)) (q (w 0x1f5e06587d69507 0x1a2a462c0cb1189 0x32c347468b8196 0x28460658a108d1f) (w 0x1a4234dc0cb0d35 0x32c34c46918196 0x1b6e06586da8d33 0x1b5a36ec0cb0db9)))) (q (q (q (w 0x32c34a46d78196 0x1b4e06586d28d2b 0x2a8a0ebc0cb03ad 0x32c3554aa38196) (w 0x21f6065887c8d57 0x2592566c0cb1599 0x32c04949658196 0x2ce60658b388127)) (q (w 0x30323f0c0cb0fc1 0x32c6024c0d8196 0x32e06587d4980b 0x1f5634c86cf0315) (w 0x149a62ec6990db5 0x14fc299452786a2 0x1b1262fc4f9032e 0x622630c15d0d32))) (q (q (w 0x1d32631c6d70d9a 0x1fd400a800b0022 0x319e34d837898cb 0x5fc14d85e70a49) (w 0x2de62aa8b7898d3 0x31ae0c282eb119d 0x22b2636c15304f9 0x80c08e48ad8c06)) (q (w 0x244e0a189128407 0x233a637c1fd0641 0x301443e88650426 0xb7c16e848308f6) (w 0x197c1dc85ba98e3 0xd242194c738b16 0x55c13c4c75894a 0x31de15c890e82af)))))) (q (q (q (q (q (w 0x18640cc835d0a6d 0x31ee1988c6698f3 0x31f62ff860705b5 0x269a63fca110855) (w 0x37414c49a782ee 0x193a641c25d1903 0x321e2a68c858922 0x1d8412b8c4f101d)) (q (w 0x54c11781b500e2 0xc5c6438811189f 0x32260cb853a990f 0x13c43ef84911021) (w 0x94c61e840f101e 0x8bc64387a504a2 0xc5c1c583870702 0x321e0a988fc8fbf))) (q (q (w 0x204a645c1a10a75 0x18343254c8d860a 0x241a647c54d0aa6 0x208c4098843096a) (w 0x13c42778475092e 0xe1c1c0840f1923 0x28dc2994c938716 0x144251bc5510a9e)) (q (w 0x17b443fc50f10fe 0x94c3d28071146e 0x8bc61e8c930a7a 0x15341c583870702) (w 0x323c40882e70aa2 0x324e18b87df0ffe 0x15442a6838110fd 0x28c4d38974992b)))) (q (q (q (w 0x325e3d285510a9e 0x18643e58c830fd1 0x8bc1ed8c970c36 0x324c1288c9105ce) (w 0x1f7c3ff8c8f1022 0xb9c1c583870702 0xb7443e47df862e 0xf042c688470936)) (q (w 0x204c3098b169923 0x157c26b84971922 0x14ca648c47f0aba 0x2b4c2a588db02ee) (w 0x20443258c8f0bda 0xfcc53385c11922 0x153c2a9822f101e 0x15341c583870702))) (q (q (w 0x236e3d283170aa2 0x174c29e8a8715a5 0x30f420683f500e2 0x153c3d288db04ae) (w 0xe1c63283170a9a 0x31fa46dc38b0702 0x16c03283bf0ab2 0xdc44968a670b82)) (q (w 0x204a543c33507ea 0x32444084c9385fe 0x1ffc53385c1191e 0x30f440783f5150e) (w 0x8bc46d825104a6 0xe041c38c65062e 0x186c62f48db8716 0x324623f8428950f))))) (q (q (q (q (w 0x208a3efc7df11b5 0x95c4074c97893e 0xfd41f98c998ec2 0x3276023835e9937) (w 0x272640989c9088d 0x1f2a64fc2fd0f95 0x14cc62f8177119e 0x1ffc29f8c950bda)) (q (w 0x15442a785c10aae 0xcbc59e4ca185ce 0x25c630d8970967b 0x30f41fb822f1941) (w 0xe041c5838704a2 0x236a650c253101e 0x2044651c64f0922 0x328618b854d1942))) (q (q (w 0x328e18b854d1945 0x325403885ed146d 0x8bc12b853d187a 0x28de1c583870702) (w 0x125c21f88df0fd1 0x13b246fc347162e 0x219424b85b312ce 0xf6c46f86211046)) (q (w 0x153c29d834706de 0x113a46fc2e70aa2 0x6cc0bb88df0c32 0x1ffc51b880f00e6) (w 0x1f7c11788db189e 0x204465087a5062e 0x14f429947df9946 0x259e64087ca91b7)))) (q (q (q (w 0x28de142890f04b6 0x14d403981bd0f49 0x5dc5c6834701ee 0x37414c829d0bd2) (w 0x1fa451bca370a9e 0x14cc0298530962f 0x32562a8854f189f 0x153c0cf898d0a75)) (q (w 0x104c5c6498d8aa2 0xd1c1ae87e91943 0x241c44482849947 0xa740d780dd0292) (w 0x5dc0dc89c10f4a 0x153c1178ca30a76 0x15441c583870702 0x26343e58c9505ce))) (q (q (w 0x140c17086429113 0x2b4c408842b029e 0x1a44308860f0dde 0x9940a4801b050a) (w 0x6cc2f185e904c6 0x6e43d28297035e 0xe1c1c0822f02ee 0x27063e587b90716)) (q (w 0x270429d835d089d 0xd464a898d1112 0x1ee417385510a9e 0x1fd45f2836a9113) (w 0xcd45a6847508fe 0x18443078ad31022 0xd7c21f843b0c16 0xe2c1c383810aa6)))))))) (q (q (q (q (q (q (q (w 0xdaa21dc3470aa2 0x11d423f87f51352 0xcd43078811169a 0xe041c5861115a6) (w 0x1c024c6c347070e 0x282c143860b0186 0x6824d4c5510aa6 0x263429d89c18372)) (q (w 0xa3c2a881e50a9e 0x2f944c6853097cb 0x1ee418b85510a9e 0x30dc61e498d8fbe) (w 0xe04117825104a6 0x14ea5f2c38b070e 0x10ee2a8854f0876 0x263421d8be50341))) (q (q (w 0x183c40881e5051e 0x22244d4861115a6 0x1f7c3dc8315062e 0x327c1c383810716) (w 0x186458b87ca8877 0xb9c21d85ed0c36 0x10ee3ef87b9062a 0x241c444c35d175d)) (q (w 0xe044118497146e 0x1f2c173838b070e 0x9a43048315191a 0x192c40887df0f72) (w 0x153418b85530bea 0x237a4c6c43b0bfa 0x84c0c5859500e6 0x208c43284510782)))) (q (q (q (w 0xc143a086cf1026 0x5dc01e80930d32 0xb9c14b829914fa 0x204412d85fd0a36) (w 0xc5c2a985f50c96 0x263438080190a9a 0x10ec13487cb04da 0x2722367c7df0f72)) (q (w 0xb9c14c80d3060a 0x182412d85fd0d9e 0x192c40882690f96 0x153418b85530bea) (w 0x1b3e3ef87b90876 0x1f2c3678c810fd1 0x1ee421d825b04d2 0x282a21dc2e70fbe))) (q (q (w 0x192a367c5ed0bfa 0x192e2a685530c1e 0x6ca3a0c17f052d 0x9743a047df82fe) (w 0x237e0a98ad28e83 0x323c23a8c8715a5 0xe2c1c383810c9e 0x1b464c498d8a9a)) (q (w 0x21940d985851353 0xc143e5881302fe 0x201c173822f05fa 0x203c12987a50876) (w 0x140c4f349c9977e 0xc14216880f1026 0x263447e87a504a6 0x192c23a8ad30f72))))) (q (q (q (q (w 0x1534117864f191e 0xe041c3838b062e 0x204a51bc43b100e 0x201c17383051392) (w 0x10ee51b88110876 0xdc44e4c1491311 0x28de2a8854d036a 0xfb40d9818118fd)) (q (w 0x1c400c8a3707c2 0x30f43d2832f0686 0xf861c0838b070e 0xf8428b814912f1) (w 0x30f43d285510a9a 0x8bc1c0838b070e 0x34c07b43e184ae 0x1f2c58bc2b512f3))) (q (q (w 0x1c40d9817702fe 0x5fc15687ca975f 0x17d45d74c3782ee 0x95c61e83e10bda) (w 0xe2c1c38381045e 0x2dc21f0c7a50876 0x1a2423f8673092e 0xd9c2944baf98ca)) (q (w 0x19fc40985850b7e 0xe042a78553175e 0x2044407838b070e 0x17d43068c370366) (w 0x1e9421d822f0bda 0x2ebe18c87ff07c2 0x524288851b0a91 0x323603987a49903)))) (q (q (q (w 0x2ebc6468c810369 0xf842a8854d045e 0x2e8a5d7c7a50ffe 0x6046204c818a9e) (w 0x13b423a864512ea 0x197c1ed84970772 0x161431089e70b7e 0x1e944078c811026)) (q (w 0x32562c28a669903 0x125c3f484131035 0x327e335866f0c2a 0x32046328c951026) (w 0x154c1178c8f1022 0xe2c1c383810a9e 0x1ffc1f0880f0876 0x157c43e43e1975e))) (q (q (w 0x32060bf8c34975f 0x185c24b87e90f96 0x1e94335866f0c2a 0x32562a9854f0876) (w 0x328e07481a30559 0x19e4408855716ed 0x19fc632867d101e 0x32541c58381070e)) (q (w 0x30da64ac22f07c2 0x1f2a61bc61d04d2 0x54c3dc8c370fbe 0x8bc64681b50366) (w 0xe2c48387a50876 0x30de1f08381070e 0x2636325898d0f71 0x32960a982b70f71)))))) (q (q (q (q (q (w 0x32343ef81b50f96 0x30dc1f087a5045e 0x329e03681b2986f 0x155c4d44ca982fe) (w 0xf841178ae3036a 0x52414249a98f4a 0x9a46518b0e9957 0x328e1348caa961f)) (q (w 0x204458386cf02e9 0x2c3c2f68ca31352 0x146c21d81e503be 0xa720bac3e109f6) (w 0x320406e8a490cba 0x1e940ba87cb02fe 0xf8461b8c951026 0x8bc64681b482eb))) (q (q (w 0x1b3e3d283e102a6 0x32620bac1750f72 0x1f2c654817f132e 0x5d436787b9056e) (w 0x1e941f08c951026 0x19fc5d14175845e 0x204433c864a87c3 0x26a606e882e8d9f)) (q (w 0x29262a9854f193d 0x80261bc2dd0ca5 0x153c2a98c818c2a 0x1f2c06e8bb6991b) (w 0x19cc30a86170fd2 0xfe409984db092e 0x30f4524867f18ca 0xe041c5838704a2)))) (q (q (q (w 0x10ec0ba8253101e 0x2f32524c5530a9e 0xe1c1288c3d045e 0x203c2c283810716) (w 0x2924409817504a6 0x54c4888bfa82eb 0x24460d981b502ee 0x3c2524c6130cd5)) (q (w 0x7940d082510132 0x4c2078c43b070e 0x3c464ac04b009e 0x127c61a40f1892e) (w 0x14c40bb86190fd2 0x30d62a8854f0a6a 0x1e9403782510ec1 0x1e9264cc0a306de))) (q (q (w 0xcd45694c9f92ea 0xdb40a4832f0a26 0x9443d28073036a 0x174c40783f70ec2) (w 0xe041178c9907b6 0x153c2a6838b070e 0x3c45fa45d3868e 0x18643e587e901ba)) (q (w 0x14d429881770c36 0x5d440385510ba6 0x3252078c54f0876 0x6e45fa81a1092e) (w 0x37421d81e502ee 0x37441245d38f96 0x328e217844e992b 0x327e0bb81b9193d))))) (q (q (q (q (w 0x328c48386190a76 0x5d44038551045e 0xe1c1c580f10a9e 0x8bc64f4ca38702) (w 0x2b4c19a89029957 0x32b6129853d0f4a 0x201c1c583870702 0xafc18f4caf82ea)) (q (w 0x52419785170c22 0x152c03981b506da 0xfdc3b082510f4a 0x32646578cb1901e) (w 0x15341178ca3068e 0x328e078843b0aa2 0x15442a6822f1961 0x32b4078843b1932))) (q (q (w 0xe2c0788175100e 0x32b61a38381070e 0x13bc06e84971049 0x28de0398a36995f) (w 0x103c12887a50a96 0x17b465783db0ba2 0xe0411785d30a76 0x5d44038551070e)) (q (w 0x27022e8c7cb0a9e 0x186425b853b18a6 0x79465685d1120e 0x153c0ba88070aa2) (w 0xe041c3838b01e2 0x326c64c45d19946 0x153c30c853b068e 0x174e0ba88070aa2)))) (q (q (q (w 0x11d424086491021 0x153464d84d71876 0x127c06e84350832 0x5d44038a491026) (w 0x17b42a9854f0876 0x127c21c83470a76 0x32ac2e987e901ba 0x15443e585d118ca)) (q (w 0x5d44038a491026 0xe2c2a9854f0876 0x17460788381070e 0xcbc28b85f5162d) (w 0x1cc0da836d0292 0xd1c2a6822f0a96 0x186c2a88cab0a76 0x153c21d8175100e))) (q (q (w 0x329448849c18f4a 0x14f45698073036a 0x10ec11787a51382 0xe1c1c58175100e) (w 0x24462e880f10702 0x203c4e0c3f71931 0x24441288253187a 0x3c4655853b068e)) (q (w 0x153c1c083870716 0x201c2e8861b0aa2 0x270461e40f182ea 0xe2c1c3838104a2) (w 0x6d44e4836c8ba3 0x15442a6854b00e6 0xd1c2fa85d10f4a 0x153c117853b17f6))))))) (q (q (q (q (q (q (w 0x173c40783190aa2 0x201c30d80f10876 0x10ee1178c9f02ea 0x319423a88430005) (w 0xe042a986850ca2 0x24462a6838b070e 0x145c4e0c0310685 0x15341c086110506)) (q (w 0x174c09a49c98aa2 0x3ec04989070d6e 0x1ee40a880f7183e 0x96404d83191392) (w 0x5dc2a581e503be 0x10ec3e585cf12ea 0x3c403981b50292 0x8bc1c083870716))) (q (q (w 0x127c588443b8f4a 0x204c34287e918ca 0x14ec4bf88110c32 0x30f4569834717ca) (w 0x94429f81b90ba2 0x77c2e7880f0876 0x15440f487890a9e 0xe041c3838b01e2)) (q (w 0x254221dc175100e 0xa143f487b901ba 0x17b42fe86190f96 0x14c43ed8177036e) (w 0xfdc64c83470a6a 0x9441298c3d101e 0x10ec18c85510a9e 0xe2c0ba880701e2)))) (q (q (q (w 0x1ee22e7c381070e 0x17b4142851111be 0x5dc0a485331066 0x1e9403981b3036a) (w 0x15342a7822f0b9e 0xe2c07883190aa2 0x5d44038381070e 0x54c3dc40f18876)) (q (w 0xa6c2f48b8c82eb 0x173e32588108877 0x17462888c070a1d 0x2d6a2e9c70f0bd5) (w 0x134098464b8c26 0x20ce02781a08fb7 0x153c2a9849712a9 0x25561ae8bd891bf))) (q (q (w 0x7943ff88690a21 0x27262a8854d03d2 0x25c62a8854f12e1 0x2e325ecc93b052d) (w 0x3222048c0dd0122 0x2f962a8854f0c36 0x2cee1a58b3b06d5 0x153c2a984b50ce5)) (q (w 0x30ee25e8672980f 0x27263ff86111391 0x30f60fa81f90a0d 0x153c2a9861517e1) (w 0x322607682aa97e3 0x326612f82611189 0x1c2a64dc0ed0889 0xcd4586470b8d36))))) (q (q (q (q (w 0xb9c06982b4961b 0x328e36186d6993f 0x11ec320415b82b6 0x2b7414b4ca58c46) (w 0x17f41424add82fe 0x14c5da4cab8bda 0x32b60298360976b 0x190a657c58910f9)) (q (w 0x303c21c4cb18c42 0x110a659c3f3069a 0xbf464448ed91da 0x32de161887c996b) (w 0x32e62ad855910f9 0x292265dc04d06c1 0x153c33e8553060a 0x32fe19a842a997b))) (q (q (w 0x330632784751699 0x250a661c0f10649 0x250e2a785530c2e 0x185424b89a90fd1) (w 0x154c182866b0cde 0x1f2c65e88070a9e 0x1e9265ec67d1286 0x14f42a087ff1512)) (q (w 0x153c2ec83db0baa 0x3316078854d101e 0x3302661c2bd1985 0x1a40494cc18a9a) (w 0xa642908b0506de 0x97446788651052 0x2cd42f58a0f198f 0x97466088110c42)))) (q (q (q (w 0x1ffc27a8cc30f72 0x32f440983db0a86 0x17642ea88070fea 0x3306078854d0a9e) (w 0x1b841748a7d0d1d 0x248c11f8021159a 0x6c41b8835103de 0x5fc03980a30366)) (q (w 0x103404d8cc10f4a 0x17641ed83870702 0x15342a780f1100e 0x8fe4078cbd1026) (w 0xc82530c2bb14c1 0x8fc660c7cb05fa 0x52428b423f81e2 0x151c0bf86110362))) (q (q (w 0x201c2a88cc30f4a 0x1bc1ed8371065e 0x17642ea84090ec2 0x330e078854d0a9e) (w 0xba40a880930dad 0x6c414d8923046a 0x1e940bf87df0e82 0x97419a87ff0a86)) (q (w 0x204c1b88cc30f72 0x201c1ed85d5197a 0x1764204876100de 0x3304078854d0a9e) (w 0x203c0788cc5047e 0xf6c49689c8847f 0x127c4794cc1868e 0x330e0a4886091e7)))))) (q (q (q (q (q (w 0x1b5a662c54d0a26 0x24c430827b03ea 0xdbc664c25d00d2 0x233c14d82eb05d2) (w 0x97463c8c0102ee 0xe1c2a78cc10f72 0x25541a383db0aa2 0xd1c47987e90c32)) (q (w 0x175c2a881e5186a 0xa3c2a6854f01e2 0x26a24aaccbd1026 0x11e426b49a9893e) (w 0x3da61acb050e22 0xdc419c8cc18126 0xd9450d81cc9997 0xd2c61a8ccb00ae))) (q (q (w 0x286e27a8b3501e2 0xdbc0bb80570395 0xaf44e48a1b13da 0x153c07885d707b6) (w 0x201c65e88130a9a 0xb7c0ab49c992aa 0x21f44c88b6282af 0x312466382e902ae)) (q (w 0x97427a85eb166a 0x33220abc62118d6 0x330c0e349ed986e 0x15c4f6829b02ee) (w 0x1ffc662832f06e2 0x1ee412e8c6b02ae 0x3c42eb83db1392 0x32f4409854d0a9e)))) (q (q (q (w 0x5d20abc955100e 0x52428987ff0006 0x1cc1b881b1065e 0x55c3d2817f1352) (w 0x32f44098955100e 0x153c07885d707b6 0x1cc44a41578a9a 0x25c430d87a50a62)) (q (w 0x2d320bac5510a9e 0x127c5b6489588fe 0x25c6281827e92ab 0xbf44d4c0f11299) (w 0x5ec5c089709393 0x54c4ab8ae3036a 0x4724abc07306e2 0x5cc24a8081005e))) (q (q (w 0x1ee44ab87ff0a26 0xcbc04d838b03be 0x27243d2807306e2 0x201c1c08387081a) (w 0x3c42eb83db02ea 0x55c3e5854d0a9e 0x1a1c3fa86831022 0xadc5874381901e)) (q (w 0xd343f4861d0702 0xbf44e487a50146 0x55c3e58175100e 0x7942a785d707b6) (w 0x1a1c3fa80f10a9a 0x55e40786831022 0x14120bac0f10635 0x1ffa1c0c5091682))))) (q (q (q (w 0x1a0c4088543112a 0x10a21c5c6870fea 0x103619883371422 0xdc41a8834b08fe) (w 0x255e3d280730146 0x133c23c89910cbd 0x164c32f44798c42 0x1cdc39d869515c2)) (q (w 0xb7c23c86410aca 0x211a23cc62105ba 0x255c1f4847908fe 0x204c34188110f72) (w 0x203c34387f5197a 0xe2c28d854709f6 0x97c13c4479901e 0xd524abcb81159a))) (q (q (w 0x127c582803f0e0e 0x28c52980f90666 0xfd40998acb1622 0x6d453a88cb12ae) (w 0x201c29e87ff02a6 0x204431087b908f2 0x1fd465e88130d06 0xe2c3d280730d0e)) (w 0x199c80f02ae 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051177),(2,91820294217736),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,657604719426961424),(17,34637837885481),(62,247725470584791078),(72,47833453936695),(73,218256749289476),(81,5369282601),(99,100067639189659),(101,2213848004917117108228),(120,1925297),(127,6510305348),(135,609133602644441523650890629287),(138,50581696077846),(143,508963389318750249),(147,8228040575630760312968),(155,67076786708530),(156,8781695141208258961583),(157,9076798001593970114743),(158,572017632124526614),(159,5192923331761572848961158962192556),(171,141303016652912),(173,17531343052985563626119172),(174,10773348923201055662084),(175,10773348927599370608644),(185,810742502202318980),(186,15772139704),(196,10846928735012546469894),(197,10847144907794660253702),(198,10847144912193109417990),(199,9335097462319832539309),(208,819750800968704134),(209,1035923583082487942),(214,69825297104955),(228,17181425713),(233,141295700902000),(235,220455974060076),(238,37480722248671019093557292),(243,105015575674934),(256,9408965512754617835710),(257,130306893258900),(266,30239925592079),(287,17181794416),(290,1085496165540438178),(291,1085481871150817420),(307,14905230450026009223186),(314,1062946280693858449),(321,101167217803412),(324,8449437547608159715461),(326,9335065912380409266324),(339,1148557009375518910),(340,9372026984761560383638),(341,855785096552431766),(345,101167217877125),(361,131406002446470),(363,1144046262788087982),(364,9076897086833086128283),(375,1153060609204125883),(377,6174318597),(380,1148546560659128482),(388,9408893424920318804130),(391,59928753053766),(403,887298196832829572),(404,896305396087570564),(405,950348591616016516),(406,124804368744580),(409,141303016226928),(414,5503557637),(417,13691822212),(418,15302434948),(431,117661570228358),(432,126457663250566),(444,224306412503116),(446,923326993851793540),(448,88255311515560969450618884),(449,932334193106534532),(452,986377388634980484),(453,1157557611157856425),(454,119860593524899),(462,68725987065888),(468,15906414724),(486,9076770979996205965462),(496,140203706294462),(504,53331481591825),(518,50582769934342),(529,119861130453138),(541,391851654179504150),(546,999917878962077846),(549,8744567407048492089396),(557,68725651497020),(604,9445881514501254799550),(635,222108194734179),(649,1062977070777794724),(652,21103522817663573781386730943262277636),(659,56631425810439),(666,1071984270166769830),(668,6778658893),(691,110016824881920224040419396),(698,633898146676441616215547707565),(702,1135039063399366828),(703,1080994217999302828),(704,1135039063399170220),(715,1153060609204125875),(719,9445881516150522241214),(720,633902378211998707191070949538),(725,1080995317645164718),(726,1144046262788145326),(727,633902075796053850299794063534),(743,140753260421244),(744,604186074354943536044875022504),(745,14647264289761727758386),(749,77380661380308928101482672),(765,128655679652002),(795,5152356035465265054677792481231003),(805,1148557009174192318),(807,140754468831452),(809,4026982453),(823,1153061708313116862),(824,138553766936645),(826,140204713058533),(837,213856219611140),(838,122058542596243),(839,216055242866692),(840,218254266122244),(841,140749837820071),(842,213858904293420),(843,3285263),(844,222652312633348),(845,224851335888900),(846,7748447747163028619411),(848,56631425687559),(849,59380406452275),(850,1139515171880190106),(851,3186967),(852,3252503),(853,3173083187703512612868),(854,3219739),(856,3350811),(861,3318049),(862,3350817),(864,3219749),(865,3252517),(867,3350821),(868,3186983),(870,3252519),(871,140203504607356),(872,3350823),(873,216057927548972),(874,213861052039244),(875,217707194990636),(876,216060075294796),(877,222105241501740),(878,224854020571180),(881,2751725585),(882,3285297),(884,55528558764037),(885,220458121805900),(890,3350845),(895,3350847),(896,129202415255684),(897,3187015),(899,3252551),(900,74357830281905344559374511),(901,179771359150084),(902,222657145061452),(903,218259904036963),(904,217709342736460),(905,224307217989731),(906,216060880781411),(907,61028264697897),(912,3318109),(916,3318111),(917,631423777755100336306609701014),(919,756685010740740136),(920,1026900988382969956),(921,1134987379439861884),(922,1143994578694602878),(924,1080944183911415920),(928,463904850171043881),(929,963850593599782998),(931,15053047628335000698926),(932,819735405523927094),(933,1035908187637710950),(934,1008886589873487968),(935,9445872477612233072813),(939,12282306695),(948,4990047236500344315675665480597638),(950,131957302001805),(952,9076653871010986516646),(954,810728206269186100),(955,70730683699002957085638806),(956,1004372544080191591),(959,572025879535558743),(961,901258132033129809412350246956),(963,8707908163811694420101),(965,1153045214430691535),(967,62128648724528),(969,68725986787381),(973,6644211748),(983,59380406329385),(992,9003042556542897651821),(1001,454900949786730537),(1002,30829305680793252013326340),(1003,2213848004917117394950),(1004,8560329705973257527462),(1005,999908531435126919),(1006,77380144857964065217847501),(1007,463901001410486280),(1008,3468393257657849970692),(1037,56631157776466),(1038,9076653869361651949718),(1039,9076798001593970114583),(1040,101167217844357),(1041,69827377741886),(1042,6308945942),(1043,68726725247044),(1044,69825297276990),(1045,1148541614803321040),(1046,9408812373322977894598),(1047,56631157776406),(1048,131401304367238),(1049,819750800968704151),(1050,5838921760),(1051,572024230469492798),(1052,1153061708313116883),(1053,67624126308374),(1054,1013432525396541492),(1055,51682885484599),(1056,34088551882774),(1057,753751),(1058,9408839395470833500310),(1059,69827377725500),(1060,12147908748),(1061,60480052568134),(1062,140204713083100),(1063,192970331111500),(1064,1148557009375428789),(1065,140204712886453),(1066,140202833838296),(1067,1148557008301686965),(1068,55530907795492),(1069,1148519072331612310),(1070,7932955736791659724950),(1071,69827377872990),(1072,3691421732),(1073,125906632220841),(1074,69827377872958),(1075,1153061709319930092),(1076,6863004042621361627236),(1077,1112523260728615060),(1078,1053944579265732770),(1079,30240126607365),(1080,140753663099049),(1081,1139548161054572653),(1082,626473226744648401482213097504),(1083,1153060609002873052),(1084,140754468831411),(1085,572019281995890736),(1086,3320765255823988736044),(1087,9003074085041039229132),(1088,134152768102547),(1089,17180385329),(1090,1153060609606779061),(1091,140754602623152),(1092,9076838537839242788999),(1093,8855473082259450224692),(1094,712772),(1095,140202833264782),(1096,55529901023268),(1097,633901773675270397284876402850),(1098,8389435489),(1099,140754468872397),(1100,7010591510958125162646),(1101,14429905077),(1102,9076770979995400429718),(1103,56631627382820),(1104,140754468700269),(1105,69825498669118),(1106,1139534415481462938),(1107,4563894325),(1108,572019281996005438),(1109,1153060609606820021),(1110,1153060608667254963),(1111,572019281996062790),(1112,7932928714643804045462),(1113,968375085894385718),(1114,1139511873076895877),(1115,74357940935341591244529842),(1116,5570527285),(1117,201766424133708),(1118,33854018585810625662386222),(1119,13221101638),(1120,9445881522749001547998),(1121,255044061170355071935202770948),(1122,31131979875570177766735876),(1123,5111771407403575510474127448834244),(1124,32989040255012),(1126,16980336855),(1127,34088551882790),(1128,59380406575172),(1129,59380406648900),(1130,75566866777478066511241399),(1131,74357940935341591244529847),(1132,1139511873076895891),(1133,74357830308926942525276326),(1134,139653278580805),(1135,1148553160681775199),(1136,69827377856604),(1137,811076),(1138,76473634987712128990462130),(1139,454917442998018089),(1140,9445818461904696696994),(1141,69825498669088),(1142,609133602681357536388281278505),(1143,62128917282848),(1144,1148555905367113890),(1145,572010484829044791),(1146,62128917299217),(1147,6778749010),(1148,53199119375160500284244060),(1149,753715),(1150,6174449700),(1151,17181302951),(1152,122058542899350),(1153,4698177577),(1154,125356405727284),(1155,981902380337037398),(1156,8892402627796626964589),(1157,125356539945014),(1158,563017029805252677),(1159,1098979476430561444),(1160,77682819061748738504957993),(1161,8634116660276118233255),(1162,105011884277870),(1163,6788973843355584536625),(1164,62128917102600),(1165,62128917102633),(1166,14765482124),(1167,104465954054289),(1168,1031425482020004013),(1169,463901001477644326),(1170,8389492828),(1171,68727060865084),(1172,68725651431484),(1173,68725986852924),(1174,6778650694),(1175,140202498285778),(1176,62129185759302),(1177,4563836964),(1178,92370050818182),(1179,11275468809),(1180,9335097462319832473764),(1181,69825297104947),(1182,53331817504836),(1183,12349530288),(1184,12752191537),(1185,140754603040951),(1186,1153060607929024717),(1187,134152700993700),(1188,963849490866184201),(1189,30238717313031),(1190,104465887002793),(1191,105007051751446),(1192,30240126844950),(1193,563017031214735452),(1194,55617339782629798798172247),(1196,9076770979996205498463),(1197,936845491127328910),(1198,8892267487367984693388),(1199,122058542530583),(1200,55528894308390),(1201,9371909852130196578344),(1202,567488191758975020),(1203,1058445973829173298),(1204,563017031214342189),(1205,4649007398023202455628),(1206,113260906021007),(1207,9003056068993060806820),(1209,9445818464106941358256),(1210,3221561382),(1211,495452589698629654),(1212,1237000),(1213,7583875089),(1214,572024230469492830),(1215,631419243840446821342454792354),(1216,74357239914028594649227462),(1217,972895730301067411),(1218,1148555359034204343),(1219,9445881521099733999806),(1220,9003074083391569952837),(1221,60480052568102),(1222,140754468823081),(1223,17181958328),(1224,38387490413869084560539692),(1225,55617339674526364237086783),(1226,62128917282833),(1227,572019281996062758),(1228,138554573168781),(1229,67627347927110),(1230,50583038468167),(1231,1153054011462975650),(1232,9445818456959042117839),(1233,1153045214162190541),(1234,563017031214735420),(1235,9076870067985173766183),(1236,129205368447145),(1237,999903580948406407),(1238,62126970511368),(1239,62126970707985),(1240,1153050159816654993),(1241,140204712960173),(1242,139105000128737),(1243,9445786909219447128209),(1244,137451705688242),(1245,1148519072331612326),(1246,101167217582213),(1247,9076843046387410583663),(1248,13691822229),(1249,1153060609606951141),(1250,139104999973045),(1251,74357719596934549868249096),(1252,15772082345),(1253,572025879736934494),(1254,609139043659283615057878253734),(1255,124806919266468),(1256,8781690634858913120422),(1257,16980517069),(1258,8892371100950437871782),(1259,73752924623199418436657316),(1260,43985028849681),(1261,62129655119889),(1262,8523224525002509566087),(1263,9372026932528314458153),(1264,999903582626168977),(1265,8523251547150365401238),(1266,828762946816958503),(1267,572019282331623472),(1268,999903582626308246),(1269,120957353230469),(1270,4611933745547038613513),(1271,76473561092595009954095198),(1272,9408924973760431661218),(1273,792725353370058887),(1274,8855464055267173736489),(1275,9445786909218977448098),(1276,9076870068535266418886),(1277,101167352037526),(1278,77380661402821421431185430),(1279,140753663099053),(1280,9261364533069014925476),(1281,633902378211967181993612247202),(1282,30830929201458765682499590),(1283,62125158727697),(1284,9261305965378909757502),(1285,1098979476296319109),(1286,4501460462632102674469),(1287,17181311039),(1288,373841655125557252),(1289,62128917086216),(1290,2751725590),(1291,68727060832288),(1292,62128917159968),(1294,8254881845),(1295,68725651243061),(1296,9445881522749001416894),(1297,131399223705648),(1298,12818825270),(1299,77380587534779237883355304),(1300,7315619917),(1301,1053944579265675409),(1302,6174761028),(1303,140204713099486),(1304,12349472831),(1305,335904),(1306,4685981958111746252841),(1307,9003069579782143737897),(1308,1837530776884428881),(1309,34638307581960),(1310,17114833111),(1311,1008928376751702166),(1312,508967237811044429),(1313,9261373529272213880982),(1314,68725986951200),(1315,549493036112371767),(1316,9445881521099197178046),(1317,140204511289525),(1318,1153060609002873019),(1319,77380587561784342771679377),(1320,463924642386993193),(1321,572024229395554336),(1322,454917444675936324),(1323,3221561380),(1324,4501496501875354673202),(1325,11073355817),(1326,753755),(1327,9445872513900345139405),(1328,140749770719401),(1329,4169419068205819101221),(1330,14905518706793661481010),(1331,62129789739056),(1332,1139548159779504309),(1333,14429888659),(1334,3691249683),(1335,68725651243067),(1336,55530034888709),(1337,140753663148177),(1338,69827176046639),(1339,807167736395659412763515887655),(1340,999917327528108167),(1341,626471412470538323193282412624),(1342,4161200147),(1343,936845489248206981),(1344,69822679752751),(1345,314470925711982435747815079980),(1346,224306882388046),(1347,1071983720276615337),(1348,6778650665),(1349,572019282331435087),(1350,1148557009710989502),(1351,9076807012641851195542),(1352,62129185759273),(1353,17181958320),(1354,8389435469),(1355,999917878961684551),(1356,12282405040),(1357,563012082607079492),(1358,572025879736918076),(1359,1747430194417139756),(1360,936845489248256133),(1361,4612172457768168833068),(1362,8389271629),(1363,9408965508355497582782),(1364,69825296998447),(1365,1007708),(1366,68727060865116),(1367,68727060865121),(1368,8154384215271867187340),(1369,105011884277854),(1370,9445818461904629571746),(1371,633898146602546530435076145214),(1372,9445881516150925017278),(1373,108312969494662),(1374,17114734768),(1375,55529028624425),(1376,7248584796),(1377,37480832969667857997201452),(1378,1148553161084747938),(1379,6778749019),(1380,5192923331761462141452026243301538),(1381,6510116881),(1382,4132331908230449299472),(1383,185273749717068),(1384,69822948237350),(1385,1026940575633997924),(1386,134152700993684),(1387,1153061709319749815),(1388,68725651152941),(1389,2751725573),(1390,463909248687333417),(1391,572024229395554366),(1392,1824027674583752780),(1393,59380540940324),(1394,1144011620587798544),(1395,56631426277455),(1396,549493036112388155),(1397,69826370846779),(1398,76473192180262874880688273),(1399,1085481321462112396),(1400,33853944789827131569438764),(1401,9408839395470833008723),(1402,571993285661066193087746924678),(1403,2751774756),(1404,33853944789827131569438781),(1405,139100503318676),(1406,1135029716073300092),(1407,1153061154396143742),(1408,105007051849766),(1409,59380540940356),(1410,1783495277937418316),(1411,139100503318692),(1412,1157525168114761782),(1413,55531578957860),(1414,56631627259945),(1415,609136019573626447386442580136),(1416,6510329873),(1417,9076766462650871070886),(1418,968378385771675814),(1419,9076653868811560468488),(1420,134152768102563),(1421,14462706768234515324934),(1422,9076798001593969721415),(1423,609136625549340423124380074134),(1424,1135007168165814326),(1425,14698053772),(1426,42041825443638678169279933591151755396),(1427,609136625549358428175966994566),(1428,633902378359595187678180262094),(1429,69823657410009289765077124),(1430,792713258406576263),(1431,981902380201853007),(1432,1144046262788169902),(1433,53331616104480),(1434,68726255534157),(1435,463901001544548359),(1436,255033179546539802133392408580),(1437,56631426146372),(1438,13356277840),(1439,1148538315999994054),(1441,6778748933),(1442,5172623582532897679568312717508646),(1443,131407076188294),(1444,131407277514886),(1445,9445872513900143747292),(1446,827484),(1447,6778568712),(1448,126457663250569),(1449,1044961020786016365),(1450,130298906689604),(1451,83019436843090),(1452,131404995559591),(1453,1148557009711120574),(1454,62128917299232),(1455,1134999471584419880),(1456,74357424381469331744276614),(1458,62129319985231),(1459,8855513613009849483408),(1460,9335178535359664062637),(1461,104465954087057),(1463,73753367372096930460377261),(1464,62128917299292),(1465,9003074085041173471396),(1466,815243901531111464),(1467,62129655521328),(1468,130304007086190),(1469,572019281391935567),(1470,37480832969667857997201445),(1471,161084493905996),(1473,8633932012692201291921),(1474,7583858705),(1475,7248584772),(1476,778331),(1477,55528894382085),(1478,47834259308599),(1479,140753663074473),(1480,9408979023553500029150),(1481,549493036112338997),(1482,9445881505702812704918),(1483,9445818456959444811921),(1484,9335137992517187502225),(1485,9445881521099398504670),(1486,999914030134444182),(1487,8523368657784919343254),(1488,125906229469332),(1489,1153061708313141438),(1490,463901001544704022),(1491,9335178535359664062669),(1492,9076798002144061571207),(1493,999917878962151559),(1494,5152341178370962201361577613508743),(1495,309519165997544756920166334510),(1496,76473561187228334476247204),(1497,73753035317191154062360708),(1498,9076770979996205637767),(1499,2147663889),(1500,74357129229057803783684231),(1501,1053943479687020706),(1502,1130525566757953671),(1503,572025879736934462),(1504,1153054011798724798),(1505,9445818463007429755049),(1506,140754468692149),(1507,9003056070092773687460),(1508,1139548161054613724),(1509,1153061706366836926),(1510,62129789337617),(1511,9076798003793396162695),(1512,936861434247258248),(1513,1085480221950484616),(1514,14832672933),(1515,1062977070777794597),(1516,572008833883758630),(1517,83016819294246),(1518,9076798003793396162710),(1519,1108005919353659542),(1520,1148557008301646007),(1521,1148518522240155798),(1522,1058472919314129065),(1523,1139543212245655772),(1524,7932955736241568268438),(1525,1148555359906676919),(1526,12012978229),(1527,1139548161054703709),(1528,1153061708111814871),(1529,810740302977540228),(1530,423386197419933718),(1531,1144046262788145329),(1532,1153045214564942038),(1533,8523251547150365376678),(1534,5839044630),(1535,9408911461862038323398),(1536,71939646596776409689276550),(1537,1837528577726980174),(1538,38386715538020300621275180),(1539,9408947492307921985726),(1540,88859848212345678522023942),(1541,1040457421293019305),(1542,558507380917641260),(1543,436900846270726167),(1544,17114603704),(1545,139104396083420),(1546,33539064520742),(1547,140754468831459),(1548,563000534513369133),(1549,131957436235919),(1550,140202833543351),(1551,5838921736),(1552,135252212621462),(1553,77078356151936474907336882),(1554,1153060609002799277),(1555,140204713017564),(1556,811100),(1557,4649011904371877331020),(1558,62129185644621),(1559,47832447107091),(1560,68727664689229),(1561,10773348927599706152964),(1563,68723436609589),(1564,180229),(1565,9408965512754617917630),(1566,55531914371117),(1567,68725987065936),(1568,4612194985113899474950),(1569,9408852905719624155286),(1570,1153054010859307213),(1571,100616656699542),(1573,62127776063527),(1574,1153061709118619873),(1575,9076870068535266394247),(1576,307043285955912527111399260236),(1577,999917878961823879),(1578,69826371084375),(1579,572017629976780822),(1580,4027015221),(1581,8634089656273022886021),(1582,2140029502323630850052),(1583,9076870067985376010409),(1584,30224768984008543076139012),(1585,17531416839961858464342022),(1586,1008926177124515936),(1587,3320765255821304053764),(1588,495452587550908438),(1590,55528894382121),(1591,140753394712749),(1592,38388006877660554077855797),(1593,572024230469533775),(1594,69824827506767),(1595,1098978926540431524),(1596,8560329705974398263431),(1597,3320765251973013356548),(1598,124807321968794),(1599,351322556940206084),(1600,1148555359906619582),(1601,47832917008437),(1602,140754468831457),(1603,55531511652393),(1604,968378385838825638),(1605,4990062091780815668180820811907206),(1606,140203504885950),(1607,140754468823269),(1608,8389402706),(1609,129205435555966),(1610,6308945975),(1611,572025878663061566),(1612,31131795439656287464644612),(1613,999917878962077879),(1614,117661570228361),(1615,9076622340864583655447),(1616,5839044663),(1617,161082346160172),(1618,8389492827),(1619,26391030841361),(1620,463901001410486289),(1621,135802035544228),(1622,126457663250599),(1623,279808000370424894123485380652),(1624,69827377856572),(1625,508963389252026455),(1626,118209849516198),(1627,27203708975712865511391276),(1628,34156176249234388490338350),(1629,126457663250575),(1630,17114734827),(1631,827474),(1632,218256749166596),(1633,11073413173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755655,get4 s2755655 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755655 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c3c4aa861d0fd1 0x146c0f282fd056e 0x232e5688acc88f3 0x7bc28b832f1596) (w 0x1f7c49181b10292 0x184423c87cb02fe 0x15442a6851b0a8e 0x1cc4078cbd1026)) (q (w 0x104c5ab44798f4a 0xadc134861b055e 0x165459a88ba8a8f 0x10d41a485e50832) (w 0x151c3e580dd11e6 0x1dfc41182e7042e 0x14f43ff8003093e 0x1e941998479100e))) (q (q (w 0x1a0c40881570716 0x1a1c3fa8cbd1026 0x164432f4157901e 0x55c11f43338942) (w 0x8fe19a88a682af 0xcd41c5c47b1459 0x151e34a873688f3 0xfea3bfc2610d55)) (q (w 0x54c13f480f959e 0x55419f85089177 0x3d405b869082ab 0x2b6c475827d0e22) (w 0xdc41cb84dc91e7 0x24c07a495587d2 0x25c6342898c92af 0x4d24c6c06d0269)))) (q (q (q (w 0x219250dc6db0d76 0x2b8a567c87d0586 0x16144f3898b034e 0x1f2c54c87b895a3) (w 0x11ec43e8c0518b2 0x18843228b0f81e2 0x55c2c5858d1683 0x18fc52e887c96af)) (q (w 0x7d452b4b638586 0xe4c23d887d16db 0x30d616e8c589703 0x18443dc8b8910fa) (w 0x15742c6858b146e 0x55c2e085bf0abe 0x31ae5c4887c9893 0x129a65ec07301ed))) (q (q (w 0x13dc39285eb0826 0x331e13285ea998b 0x190c23d8483196d 0x197c2c585b50c82) (w 0x28a65bc6211046 0x120c3204cc9877a 0x1ee2666c55d1997 0x2bda667c7cb1136)) (q (w 0x2d5c4114cd182fe 0x25c440886210cbe 0x1634411855f16c6 0x2044310865f0b16) (w 0x2e025abc15712e2 0x190432185c10586 0x15745ab4b6382ae 0x197c2c6858b16c6))))) (q (q (q (q (w 0x25c440886211046 0x98c3e54b5782ae 0x1ee42098a990bd6 0x13dc3928c59094e) (w 0x115438686d910fa 0x204431080f1108e 0x33125b1c7f512e2 0xb145c4870d0db2)) (q (w 0x2d8c662c62118d6 0x155c2af85850b1a 0x25c440885c10b7e 0x2d8e3fa8b5702ae) (w 0x157c4238023161d 0x25c440885b310ca 0x31aa587c1570fea 0x219458782c30046))) (q (q (w 0x25c4408855f0b66 0x259a011c1570fea 0xb7425387b91532 0x1b645c08725058a) (w 0x16f422a858d0cba 0x2d8c01186410c86 0x25c4408862101e2 0x8e3fa8b5702ae)) (q (w 0xee44b3c58b0b7d 0x2c3c6668022961f 0x25c4408862116ae 0x8e3d281570fea) (w 0x2c3e5a082c318d5 0x16e42ae88651992 0x8dc1198cb70b6a 0x2d060ab89711022)))) (q (q (q (w 0x219466285b71511 0x190c2418b0f177e 0x32dc5a08c730c82 0x8cc4b888110c42) (w 0x25c63fa8157046e 0x2c3e15f828f05d9 0x8a5a0c07306e1 0x1ee2011c7a512e2)) (q (w 0x194443e860f18b2 0x16cc26b847508ee 0x156c2a685530b1a 0x2aaa4b8c1570ab2) (w 0x2aae2df865f09aa 0x55c555858b12e1 0x1ee462c887c92e3 0x127c2df80030b1a))) (q (q (w 0x25c4269849b0942 0x55c27d855b0ab2 0x2d5e5b8815692e3 0x11d45ab84d3146d) (w 0x25c43ff860d0ca2 0x6ca4b8c54d0aa6 0x2d740ab4b63841e 0xc45d87b89703)) (q (w 0x22ee27d8b81093e 0x18341f9855310e9 0x55c4b888bb0ffe 0x303454148759022) (w 0x55c555858d0b66 0x1ee245dc87503f2 0x134424f8003190e 0x23ca45dc4fb1176)))))) (q (q (q (q (q (w 0x1ee40a980fb00ba 0x2e04250849f0006 0x55c27d85591176 0x7741f78a369177) (w 0x11d45ab849b0942 0x22ec3ff860d0ca2 0x15342a9887503f2 0x2c3a43ac81102ae)) (q (w 0x1b4c32886f70c1e 0xb9c31484750636 0x154c541865f09ae 0x8c0ab80f10a9a) (w 0x1ee41618c589177 0x127c43e800315d6 0x13ec2ac849b0942 0x5f434848f382ae))) (q (q (w 0x134421649718dae 0x28dc1cd84dc946f 0x12844798c510732 0x16d42dc88bb0936) (w 0x8c43a8233046e 0x21d640881570f4a 0x1ee42e7860f1221 0x173e40884fb0f5e)) (q (w 0x22ee00187af0f71 0x21f2479cb7702ad 0x16dc32f86270c52 0x19421f1c3ef07c6) (w 0x173c23a87ff0c1a 0x15342a983e309ae 0x23cc11b82331022 0x13ec45d43e382ae)))) (q (q (q (w 0x14ec00285168b9f 0x28c5a08347065e 0x1614403861900e6 0x15442a6854f0b76) (w 0x3164667400582ae 0x21f457582c305d2 0x183400283ef0b6e 0x127c3f485cf0ffe)) (q (w 0x8dc1f1849b0942 0x20440ab88f30466 0x163d2802310ea 0x16cc1f1ca0f10c9) (w 0x18e434480f11892 0x1ffc2d884cd0caa 0x55c2ab847f16ae 0x8cc2da8ace8b9f))) (q (q (w 0x2d5c24d84a10b9e 0x15742af847f108e 0x11fc32045cf82ae 0x8c00286210b9e) (w 0xc4461d40058f4a 0x173e33f8bf08047 0x201a43ac615180d 0x2fd4173817f1492)) (q (w 0x1f2c06e88bb907e 0x19fc5f889430fd2 0x204c3d2854f0aa6 0x154c45d48f3800a) (w 0x201a45dc0dd0a9e 0x1f2a488c29d02fe 0x1fd245dc7e91176 0x19fc33748f391e6))))) (q (q (q (q (w 0x204c2a782e7141f 0x1fd44798497000a 0x188c22a8640946f 0x184c06e89109507) (w 0x19a43f489118f96 0x28dc33f8bf11286 0x14409854f0aa6 0x1fd43d288f3092e)) (q (w 0x250c30a88ba91e7 0x204c2a7867916b6 0x22ee17387a5000a 0x11fc4218c810fd1) (w 0x204451bc54f0aa6 0x204c47982e71176 0xafc44348bb800a 0x204436786791286))) (q (q (w 0x1b3e002881301e2 0x20fc3e582ff146d 0x204c47988bb0d9e 0x36c34d4887800a) (w 0xbfc10048bb81ae 0x28de1828c8c8403 0x1440988870fd2 0x85c0fb86da910f)) (q (w 0x98c51c85250b82 0xa6c34c869b0bce 0x19c02e81af185e 0x126406e87df02fe) (w 0x184c3f487cb100e 0xb9c33986150c2e 0x14409854f0aa6 0x125c0ab88f30f4a)))) (q (q (q (w 0x185c4884aab910e 0x153c2a983050ce6 0xc143394911892e 0x2444567c7e90c2a) (w 0x154c44384971556 0x1e9400288130a9e 0x189416e86429557 0x1914240887c961f)) (q (w 0x5fc14d85e304c6 0x184c3e5880701ba 0x259417386730c2e 0x154c24e84991222) (w 0x2b3c24b88130a9e 0x8dc44384970d9e 0x204c4798aab0466 0x153c2a987a5000a))) (q (q (w 0x17b4157400582ae 0x192445682bb05fa 0x34c06e84750f96 0x1a1420988250852) (w 0x1fd4002854d0aa6 0xaec18e46499022 0x1e9634283208d9f 0x221e40880f105ce)) (q (w 0x10a4456c4750c9d 0x1a145f888131052 0x153432487e9110e 0x2072324c8110fea) (w 0x7c443e481d8572 0x153c2a98022910f 0x1441af40238c2e 0x65c5f282ab11e7))))))) (q (q (q (q (q (q (w 0x8c4094387870e 0xe1c40389cb0047 0x19243fa80050576 0x1ffa488c42f02ae) (w 0x1b2c29f86d9185a 0x2dec403818b0a6a 0x6940ab854f12fa 0x2aae2f08177000a)) (q (w 0x204c4bf882f100d 0x1041a384191556 0x10e421a8177041e 0x24443e580dd17ea) (w 0x7a43c481df05ce 0x208c64941df8aa2 0x10660ef86491222 0x77c20c883f0f95))) (q (q (w 0xb9c4d4800483bf 0x1fd441180228833 0x3012011c4190c92 0x190c241847b0abe) (w 0xde23c4c621108e 0x190436e84150aba 0x1ee463882df0852 0x3c43c4831b057a)) (q (w 0x18840ab82e7000a 0x162c3c4c2e905d6 0x19240ab86210cbe 0x21d440980230f96) (w 0x77c3f487f505ce 0x13d419a8a9a8047 0x21a43088516907f 0x173c40948698ffe)))) (q (q (q (w 0x19243fa88230b9f 0x8e01181df0fd2 0x10e40efc3f3181d 0x8c0028be5068e) (w 0x5dc623443982ae 0x177c09e852501a6 0x10e4403897d0b0a 0x1ffa09ec157000a)) (q (w 0x2f9462f83471262 0x8c324c0050a9e 0x7cc2dd487582ae 0x1b4451c89118b7e) (w 0x83c0208c630312 0x189c31485250a46 0x201c4be85850bbe 0x4f43f4861d10ea))) (q (q (w 0x8c1478005034a 0x185c5ad413d82ae 0xb9c2a7813d1026 0x2dec43e41899022) (w 0x8fc430842b03ea 0x183c3ff87b9066a 0x11f423b86510c1a 0xba41f984d708ea)) (q (w 0x154c325881305d6 0x8c173854d0a9e 0x11f443e464b82ae 0x194c26b81f11263) (w 0x1ee41f98a6716ca 0x177c313831b057a 0xbac174858512fa 0x55c173800501e2))))) (q (q (q (q (w 0x1f2c011864b100e 0x19aa325c8110312 0x153c2a986150cf2 0x25fc325881292ff) (w 0x6243e58c950fd2 0x250a0c4c81105ce 0x22a4409864b8cf2 0x32543e58439100e)) (q (w 0x55c0c488110fd2 0x22a443a88069287 0x55a43ac18902ae 0x21d440946498c92) (w 0x250c408861d0c96 0x14ec1a381de90eb 0x20ec0bb88070c32 0x153c3318bd91152))) (q (q (w 0x77e0ab80230aa2 0x25fe409830512fd 0x250c43a87cb03be 0x201a0c4c1891022) (w 0x1fa41c381df9966 0x8c0ab82e70576 0x185c33984c9000a 0x154c173813d1026)) (q (w 0x10e40ef413d8a9e 0x8040ab80230fd2 0x4f441188130c2e 0x4f60c4854f0aa6) (w 0x4f609e8c950f95 0x3c432a86890641 0x62431c84cd0b62 0x8e17381570046)))) (q (q (q (w 0xb9c0118c811025 0x4f43f4854f0aa6 0x208c51b88128047 0x62409e87e90046) (w 0x1bac38f84848047 0x1ffa0c4c397027b 0x193c6478475169a 0x1fd4408854d0d0a)) (q (w 0x204c30b88de83bf 0x11f426e4201893e 0x182458e8528870f 0x311c2c282af02ee) (w 0x192440380ed05fa 0x192c3f488130c3a 0x125c00282010576 0x4aa100c1570046))) (q (q (w 0x1d407580ab0226 0x19444108701011e 0x154c30782bd14d6 0x125c00280f10a9a) (w 0x24c14c41138046 0x8c2508b05180a 0x153430685168873 0xf044b546498aa2)) (q (w 0xcec28184390b76 0xcbc01086490ffe 0x2e24216814903ea 0x1ee4329886104ba) (w 0x1d8442187e90226 0x8c09984d309a2 0x77c10087cb02ae 0x44c3b046499022)))))) (q (q (q (q (q (w 0x194423a84dd07f2 0x20442a685530c1e 0x10e44bf411382ae 0x2e2407d81f50036) (w 0x1ee4329886104ba 0x286441a87e90226 0x8c10087cb0c92 0x44e0ab81df1022)) (q (w 0x37401d80390875 0x8060788a9883bf 0x28b42ab832f10d1 0x7a40f284551506) (w 0x8c00285510a9a 0x4020f2c1570226 0x29f413280bb059a 0x741bc86b10d36))) (q (q (w 0x210c60f848303be 0x3745c683bd111a 0x104c01182010f96 0x1ee43f4811303ca) (w 0x7a636986ca83bf 0x16ea100c9c90009 0x10e62ae86410726 0x197421c89691809)) (q (w 0x8c31084a50946 0x10ee64181570226 0xb9c21d8a0f1025 0x153c10087cb1906) (w 0x1fa43fa8023092e 0x333436c41df83be 0x19842c584a70e4a 0x3c40f2831b05ce)))) (q (q (q (w 0x1415e81570046 0xdaa0f2c1130c42 0x10bc0f24201877a 0x77c3fa85cf03be) (w 0x8061dc820083cb 0x269416f82dd18d5 0x201c62f87ff152a 0x19845df858d0b16)) (q (w 0x8c002854f0832 0x44c31081e50f72 0x10660ef861d02ae 0x155c31f82f302b9) (w 0x1e2434a8c730d7e 0x55c00281a505d6 0x62a21dc1130c42 0xf42c681e983d2))) (q (q (w 0x233c3308bbf0532 0x218416f82dd0876 0x188400281a50ca6 0x1f2c12e81570226) (w 0x173c0f287b90832 0xc920efc7f503be 0x3c432a8689057a 0x133431c80050b62)) (q (w 0x7960ab811303be 0xc1400282bd02e9 0x1f2a0bac1e51026 0x25a421c8c050d9e) (w 0x126c250865d0d12 0x16c407886550c42 0x44c31c8023000a 0x79617384cd02ae))))) (q (q (q (q (w 0x83c4b489650ca5 0x1fa406e825d0536 0x19cc30b87cb0c2a 0x154c011849705ce) (w 0x1ee40f288130a9e 0x77c0ab811302ea 0x1b4c2408c188833 0x189417886f70db2)) (q (w 0x126414d820f0832 0x1fa412e80dd093a 0x19cc30b86150f96 0x154c17381e51026) (w 0x77c01184970a9e 0x7960ba87b90226 0xa640bb89ed138d 0x29843e5825d119e))) (q (q (w 0x1634403861907e6 0x19845df86890fd2 0x153c32a8621093e 0x142d880f10aa2) (w 0x79426686390046 0x55c08981750f72 0x154c5f5400583be 0x320c56740f18a9e)) (q (w 0x1440980f10f96 0x154c0ba87b903ca 0x1601184970a9e 0x30c2011c96d0261) (w 0x18a441b40f18826 0x55e3428c848227 0x206a0bac1770a51 0x177c29241df9052)))) (q (q (q (w 0x10662c2897d03cb 0x10ee34a86ed05c5 0x149224cc5ed0a75 0x19122a6c20f042e) (w 0x1e6c473454f88fe 0x10b22a8c153066a 0x7e42e04553866e 0x192619a88588b9f)) (q (w 0x192e02e80db01ed 0x1ac61e083b90b7d 0x2882367c0210369 0x115451647018cee) (w 0x1d8622c85ea8e3f 0x32fa3c4c3bf10bd 0x155c09e479b8826 0x16144f3835318aa))) (q (q (w 0x11ec22d4353915e 0x1f2e5548b628f73 0x202c3e7861b1841 0x6d4104818c8fd3) (w 0x18ac4e2418d8362 0x22ec54247f58f8a 0x10a4268849d01ea 0x17407b47ff8826)) (q (w 0x20461dc80a2900f 0x2fe2409c685144d 0x121240dc6850922 0x74413348358e36) (w 0x11640c685eb02be 0xd243f086cb0d8a 0x1a3c34c871300e6 0x36c06b80dd1176)))))))) (q (q (q (q (q (q (q (w 0x197a133c3970866 0x99a362c6510c3e 0x1e0a41bc34d066e 0x1b5443e87370c4a) (w 0x1894321478388f6 0x10a441b842a90b3 0x2094209843304ee 0x2a643e848378f36)) (q (w 0x10cc1a6826690d3 0x19fc15b87c484cf 0x2894190831b10d2 0x1f3c15b89fa90eb) (w 0x28c1dc837891bf 0x17aa4a1c4311176 0x1e0c41a497f8a3e 0x129436a47838daa))) (q (q (w 0x214c24288690e36 0x219241ac4750c72 0x1e0c16182c512fe 0x8e411a862110fa) (w 0x1c9c0c681350952 0xde437586d10d7a 0x6c410484d10826 0x237c43a84a5036a)) (q (w 0x6c40bb84d1106a 0x8456d81b5045e 0x34c06e8943003a 0x192c41b8b890f36) (w 0x104c214842b072e 0x214c3e844a9997a 0x30cc0d9464b8f9e 0x7d40da47838362)))) (q (q (q (w 0x10dc1b280f6906b 0x134400e80fa906f 0x104c21584290ffe 0x21a608281288fff) (w 0x2dd410d804b03d6 0xbf454c82ab1242 0x3743cc82b715aa 0x14308876b01a6)) (q (w 0x104c41b842a90eb 0x1e6c3d08875106f 0x2d9c19044a98952 0x19d44d98a4f0cde) (w 0x19d600283050cf2 0x29243ac63f04fd 0x1b6c11881b30422 0x4d422c85eb04be))) (q (q (w 0x6340a5848500fe 0x3ec1a6836309ee 0x3743cd826706ca 0x1ad445d87230d32) (w 0x1a2c34f868f0d96 0x209406d843301ae 0x104c214842b072e 0x11ec1a487e080ff)) (q (w 0x10a4215839700fe 0xde203fc4130866 0x85c17642118692 0x116642f88230586) (w 0x10aa34fc5210319 0x104c03f88df866e 0x2e244a1883680ff 0x104c214842b072e))))) (q (q (q (q (w 0x3c41bc407f80fe 0x248625184a50c42 0x1fe03f841311bd 0x10ac412833504cd) (w 0x1a7a133c4130852 0x6c41bc8c510da2 0x1a7c1df8a7a8d3f 0xc843df86830f76)) (q (w 0x183411782fd109a 0x8426a87b5036a 0x99c0338adb067e 0x11dc23e847f0f7a) (w 0x10cc214842b08ea 0x3743d680db0826 0x22ec1084267904a 0x7c4104843a8423))) (q (q (w 0x9fc0d881b504be 0xd94108802104fa 0x10ac23b847d08fe 0x209421982670852) (w 0x1fc25487ff0826 0x25142b5840e80ff 0x26c34284f10f16 0x4d43d4844f02ae)) (q (w 0x844347847b0d6a 0x35c1cb8475085e 0x99e3d0879f01b6 0x17dc44988ff0569) (w 0x1834342864d0642 0xcdc133469f800a 0x10cc3cd836501f6 0x104c214842b104a)))) (q (q (q (w 0x12c15a426780fe 0x1e8c081861b0e5e 0x9f412d85e71812 0x1b4445d80190042) (w 0x3743cc80db01a6 0x25fe33f8bf89287 0x250c1bc84a50f56 0x1e6417e812d0262)) (q (w 0x20dc06980dd0862 0x1e7c13384971712 0x10ac1cb8475085e 0x104c03f87970852) (w 0x1bfc17642678952 0x10c61df821706f2 0x21343d5865f1276 0x8413e85e304be))) (q (q (w 0x1e6c3d082110c1a 0x209421987a901ba 0x99c3ff847708fe 0x10a42158475072e) (w 0x104c254807f0f2e 0x84633d8bf880ff 0x10ac133c1890851 0x19ee13186da8953)) (q (w 0x2fe23cdc6c70e25 0x6c24a1c67f097a 0xd2463349a98042 0x1a0c43b49c7866e) (w 0x27b634283249393 0x1b3a4fdc2c90bd5 0x279445446cf803a 0x67c29b49e58832)))))) (q (q (q (q (q (w 0x187c55982ae941f 0x50c0f54a378bee 0xabc15882f505f6 0x1b2c0c642fb800a) (w 0x2ace3088ad49557 0x2b3e1db83bf0b75 0x198c1df862706f1 0x7cc0da4b1d8cca)) (q (w 0x1a7c306859696af 0x6b617481ac8b2f 0x1a7e12e814b0a31 0x1a7a5adc5790a2d) (w 0x23c02a469f82a6 0x18a4161866280ab 0x2a1437a82e296cf 0x13e45ff4b7788fe))) (q (q (w 0x1b525c0c53d0b32 0xe5c242871b0692 0x2e3638684f68e37 0xd262f58349069a) (w 0x1c6e1cb871b0c7a 0x2f9611b82330dad 0x2fc6241847b0e21 0x21825fac4910fe1)) (q (w 0x184c6264c0782a2 0x178c3204c098cfe 0x303e61387be981b 0x271a610c04b0345) (w 0x1f121a7c331069e 0x305c28b4ad795ae 0x1e3e3c7813c982f 0x2fca56bcad70ff5)))) (q (q (q (w 0x1e3a5f9c5170056 0x2a323c7c6b108aa 0x1492617c61705fe 0x1a143fd4c3b918a) (w 0x289418f4c498cf2 0x31ae06f80ba98cf 0x184c27c859911b5 0x185c17f866c91b7)) (q (w 0x32360bf85289903 0x1eca325c64b0f59 0x323e3fc87c5160e 0x12943fc8c4915ad) (w 0x299224ec497093a 0x99a32bc6570b0a 0x1f32133c42b1712 0x1eb2532c7c50d02))) (q (q (w 0x143a56bc7bf185e 0x5f434d4c2f8a7a 0x30be27c8c2e9927 0x1edc22587bb0c1a) (w 0x1417c4cb78f6a 0x7ae00281ea85f3 0x1dda2fdc0050bf5 0x144634777800a)) (q (w 0x267e002899e918f 0xc2255ac0051569 0x144d84309800a 0x27de00289f69363) (w 0x2a501c0051405 0x144db400b800a 0x293e0028a4e936f 0x28aa449c0051125))))) (q (q (q (q (w 0x140084a2b800a 0x5600280148023 0x912564c0051591 0x144f84245800a) (w 0x23a600288e893e3 0x2bb25c1c0051705 0x144364aed800a 0x316e0028c5a90db)) (q (w 0x244a5ddc0051775 0xe4c1b54005800a 0x33160fb815e9227 0x1e543c688db0f09) (w 0x1592666c1430f02 0x33140d74ccf83f2 0x291e3128a46998b 0x267a55ac6871569))) (q (q (w 0x2c3ba4cd38d0e 0x335e0d2807e99ab 0x3366109820f10c9 0x2a7a52cc63b14b1) (w 0x30146154cdb8d2a 0x2b5e56b87bc99bb 0x1d2a66fc0150e65 0x338600580150022)) (q (w 0x2982671c2bd1821 0x338c3fc4a6184a6 0x19fc33e87f699cb 0x33a615d8c1099cf) (w 0x1a1c12989ff13ed 0x92417c831e93ef 0x21c43fb49ff864a 0x94c55e487199ce)))) (q (q (q (w 0x33560088cd499d7 0x16c1b74ced802a 0x33be11786b080b7 0x144a4ffc67f13fd) (w 0x33c62a181630ade 0xc6a679c81b0f65 0x33de2fd8cf590da 0x33e600580150e5d)) (q (w 0x224c431862f027d 0x2e3c120874f10da 0x21b209fc60f13da 0x2e3e192831f05ea) (w 0x1fa435c5ed10d5 0x14fc5e34cfb8572 0x2c0088cde978f 0x38c410873299bf))) (q (q (w 0x2086134885b01d2 0xc2c3378c1b0261 0x33f650181eb0c26 0x33f45cac3131729) (w 0xdf40ca82ac99fb 0x5840b3857f0612 0x214463b86511632 0x185c13488d9116a)) (q (w 0x2084428c60f0c56 0x328467187c49043 0x115461583bd00fe 0x1fc67288430906) (w 0x10aa3fac7f511b3 0xef409e8ce5872e 0x210c22a84131942 0x23643fa86390ffe))))))) (q (q (q (q (q (q (w 0x59c5e347f58ffe 0x14a43f948d98c22 0xf041568177032e 0x185c6158311077a) (w 0x210c22a848319ff 0x1e7c3fa8cfb04d2 0x1fe2680c7ff19ae 0x210c23a8d0110a2)) (q (w 0x335c3cf87f519f6 0xef45fe48518ffe 0x115442d80d31856 0x9a467d88430906) (w 0x1ea242dc7f50ffe 0x208242bccd710ae 0x214442d885719f6 0x1fd63fa884308ea))) (q (q (w 0x115423f84831855 0x32841de88431043 0x1ecc33b8bf890a3 0x10bc42887bd0ffe) (w 0x1fd44218475092e 0x216e0cb8c1a90af 0x210c24b847f15ad 0x27fa615c7f510ae)) (q (w 0x1dbc66b87970576 0x30ac3d988570f5a 0x18fc5f647f58fea 0xaec43885bb19fe) (w 0x20841dc83c108aa 0x120c3fa88510f8a 0x210c23f8cd70f3e 0x20de06e88368feb)))) (q (q (q (w 0xe5c22a849d0279 0x1ffc41b84130856 0x7aa24ec7f51086 0x46404187f5820a) (w 0x1d5c3994857823a 0x10bc4bf48718f52 0x12744218475092e 0x19bc3098c1a893b)) (q (w 0xc1433b888f151a 0x216c337497f8f9e 0xc4433f8c47111e 0x31da108c21112fe) (w 0x7aa42dc61102ce 0x2032447c30d060e 0xaac0bb81970a52 0xf0421b8a2501a6))) (q (q (w 0x210c2098821077a 0x12743d587d10576 0x2e3a410c85119ae 0x312463348518576) (w 0x27fe0828cf492ff 0x10bc3ff881b0ff5 0x12744108819092e 0xaf415d87ac893b)) (q (w 0x206e124831a8fff 0x104c21980db138d 0x104c412842b01ae 0x1274421847d08ee) (w 0x271e2fa89b89043 0x233a5f6c08f0ea5 0x35c1a74c2b85ce 0x188e31184609893))))) (q (q (q (q (w 0xcd43f98c0b0fe1 0x10ac2198347069a 0x12742098c950f8a 0x20864108cd70f3e) (w 0x9ec13e863d1419 0x312238dc27b0e36 0x2094215842908f6 0x842624c413093a)) (q (w 0x3124069842f097a 0x2094209842908ea 0x10cc410807f093a 0xc82108c49d0826) (w 0x842624c10510da 0x33e2108c49d192a 0x6dc54c4c678022 0x311c40e85ed050a))) (q (q (w 0x9a441280d3144a 0x32543e882bb0f7e 0x145240eccd70f56 0x17b42fc81b9036e) (w 0xcfc157831b100a 0x11ec38d88c304b6 0x10cc06d84cd0576 0x10ac1cb832f144a)) (q (w 0x65c40684130852 0x207441280d3188e 0x127464a87d11042 0x6de1088cd70f56) (w 0x13340db897f1031 0x32543e882bb1042 0x84466b87ab093a 0x8462c485be836f)))) (q (q (q (w 0xdb224ec20f0315 0xcdc3f045f9866e 0x10ac1cb849f18ea 0x6dc209842908ee) (w 0x37e06f834e8e37 0x24823f0c19717f5 0x46221bc4371176 0x79c4ff481d93fe)) (q (w 0x4144368a989043 0x4640a081611042 0x10a423a807f0506 0x12409648c38826) (w 0x1dcc41081e7025e 0xd6c64e81c28093 0x1f242c181990a76 0xc6c1738bbf0cc2))) (q (q (w 0x58412489cf1956 0x1d244fb87cd0092 0x125c21787730f8a 0x1f843a540498c42) (w 0x8bc129873906a6 0x1d5c17e8a990e62 0x33c024885b04d2 0x1884078807f019a)) (q (w 0x104c21488c3036e 0x41467b40498e36 0x12641b804883cf 0x4b401480bd0ee9) (w 0x207412481e70236 0x1eb43ab82fd0636 0x1dbc214883708ea 0x125c03f84130092)))))) (q (q (q (q (q (w 0xa441b87fe8053 0x1a1409f402980fe 0x1f1457d87f88093 0xbec0718870827f) (w 0x59414687cf04d2 0xa0c435814102c2 0x4fe66b8837027e 0x1d3443680bf0d49)) (q (w 0xbf41348a9902ca 0x1f143fc8c8f0eae 0x1243e741e78efa 0x8bc3c7428d8ee6) (w 0x2ad440a8a991086 0x2c1c3c843538092 0xa341a986a58282 0x1c6c014813f03ce))) (q (q (w 0x1ef21a9c83700fe 0x10bc1a9878f99e6 0xd4e01484970e36 0xa41a982bd0f1d) (w 0x1c6c03f842f092e 0x17ac28e84f68053 0x2d9c42c82cb14b2 0x197a1a9c6210cbe)) (q (w 0x37c20984330862 0x197c1df870d06a6 0x120c23d842b0866 0x18844118843104a) (w 0x106206fc1b70826 0x34c3f48c4702ee 0x2ad40248815104a 0x4fc0f3828d0d4a)))) (q (q (q (w 0x1fc15e871b036e 0xa464a802901be 0x79e16d81ea827f 0x2e3a146c68510a1) (w 0x1eb406f87bd0d0a 0x1dbc3d98c950ffe 0x1fc38d8029027e 0x183c58c80488053)) (q (w 0x1fe19b8c7a8093 0x10aa06fc6d10315 0x1634330413f80fe 0x188423d834886a7) (w 0xb5c62f43498826 0x13b2218c61b1816 0x23a238dc68107fa 0x24040f5478f8d0e))) (q (q (w 0x128c0c447e1911e 0x6260db849f094a 0xcd41a782610691 0x3c42518337086e) (w 0x16f2078c4130c42 0x3c444643498b1a 0x3c642181b70052 0x3c607881891119)) (q (w 0x29820c4c4130852 0x1bdc17644378d0e 0x97c17644a38da6 0x1c4c37c85eb042e) (w 0x1a443138c55163a 0xcd41a7834d1176 0x36c06b8413066e 0x20944468397036e))))) (q (q (q (q (w 0x62420980290866 0x7d40ae40299086 0x3c464a802881af 0xc82014c4130852) (w 0xcd428240db848a 0x62616b853281e3 0x85c0dbc1f919b5 0x10ce0b18938869f)) (q (w 0x292a252c59d0a65 0x13b237cc1eb11e2 0x127c41247e98746 0x37e06f8a848fff) (w 0x266a40ec6811695 0x15e40f548218b0a 0x20de1d38342904b 0xa6242cc5830a65))) (q (q (w 0x29d41a446a38d46 0x144401883a88693 0x61429243a98a2a 0x15745d745898b12) (w 0x1224247801490d7 0x64c2d6853090e3 0x22ee62587d4911b 0x13aa461c343118d)) (q (w 0x168450148e98922 0x2e844e783a88b43 0x24e60b38caa9243 0x25fe244887119a9) (w 0x266e243848d19d9 0x14d24fbc05f01ed 0xcbc5a949ff8b06 0x292e2d1835e9407)))) (q (q (q (w 0x29660988c1b0ce5 0x2986241847b10f9 0x2592280c5010855 0x2bee14d8a99841e) (w 0x151c2b24b4b9906 0x15a4314854696a7 0x21b418b87708a8f 0xc2e18589008ee3)) (q (w 0x4ba5c7c30d0569 0x18f42144ba19892 0x31260c38c5c975f 0xaaa4ffc34713fd) (w 0x65c54384310452 0x3156651815c950f 0x181c13784a503d5 0x317630d888f056a))) (q (q (w 0xb0c62fc1f50875 0x33ac60d8ba098eb 0xc1454686130cde 0x31de1fa836e9743) (w 0x145263dc3eb0279 0x54434f4c8f8292 0x87610e88928d3f 0xbe264ac5fb0259)) (q (w 0x1c448c49b39366 0x19ac1e98a209943 0x1d3c2fd43d38c56 0xc823a7c9ed063e) (w 0x4cc37149ed9456 0x288645087ae8dc7 0x912651c57305f1 0x175266ac3211372))))))))) (q (q (q (q (q (q (q (q (w 0x27c42cc82a71946 0x328e0278536854f 0x16aa5d8c60d1761 0x62429b4cd78442) (w 0x218406b86528313 0x1dcc15d89ba99e7 0x33de526824499eb 0x248615e81671241)) (q (w 0x11ca67cc57303d5 0x17cc2f78cfb8212 0x17440fd851099ff 0x27fe0bb89fe9a03) (w 0x340e2c181770a69 0x17fc317870903d5 0x341e44781309a0b 0x2dca684c62d18cd))) (q (q (w 0x223c3bb4b738a7a 0xf961f284da9a17 0x1934327862f1049 0x2e3e0cd8b8e904b) (w 0x2092686c0611231 0x161c6574d0f8922 0x34460a58278995f 0x2e3a689c17b0365)) (q (w 0x11bc2114b8f8c36 0x235416d80c98192 0x1840d942db84de 0x235633f8c4c88df) (w 0x2c7a384c61b0e11 0x18e465b4b1f8c32 0x31ae1328c6a989b 0xa9a024c2bd0091)))) (q (q (q (w 0x183441242a78cfa 0x32de3068d0e904b 0x2e823b8c3190ee1 0x18444904ba18cf2) (w 0x248e0c289229243 0x19d251bc603146d 0x183c44046759742 0x2e8620d8c6a9103)) (q (w 0x14c2513c491144d 0x18bc67c4c6b878a 0x3ea67cc64d0c9e 0x180c15a4d0f80de) (w 0x7e42de4d158bee 0x223c4f087e09a2f 0x219e52f886693c3 0x9f252fc1070259))) (q (q (w 0xe7c1a14d1982a2 0x121c25884ea9a37 0x1a042b58c849a3b 0x183c17781ea990b) (w 0x17fc2f8864c85df 0x3486130827c9a3f 0xf4a691c62d0c99 0x90c4494d2585fe)) (q (w 0x34c65e42438642 0x5140a182b09a4f 0x34ae04b81309a53 0x7bc2e04d2d8976) (w 0x8741924d2f83ee 0x1da210ec685063e 0x1da602881970c36 0x5645c583391121))))) (q (q (q (q (w 0x21443b8893e8673 0x1ab408047718576 0xad221ac43508be 0x10d4365445f84de) (w 0x1f540c5841b1742 0x83c02f80690586 0x320c14d8c1f0ca6 0x4ba20dc0dd04ba)) (q (w 0xf241e3822d0fea 0x10d63478aaa845b 0x1ab618a895b0bf5 0x16a448c10b0ee9) (w 0x5e4467405b87ee 0x1b743a34aab85d6 0x26262aa89888e8f 0x34925d0c60d16e5))) (q (q (w 0x9745d24c1f8c2e 0xc0e18184b8974b 0x5040a282bd0509 0x24e615e89388973) (w 0xc0a692ca211001 0xd6c29d43038b52 0x33d20cec5a7033a 0x204a2d4c1450286)) (q (w 0x2bc3a84813856e 0x4a42368130815f 0x33d6109887c88db 0xbb2637cc6f0afd) (w 0x34c6454897d059e 0x10625fdc19f17f5 0x2c643b74d3382fe 0x34d62c28c689633)))) (q (q (q (w 0x165632f82170b29 0x145c28984f90a91 0x6d419785550292 0x8e403889d90b82) (w 0x34de34187a693b3 0x2f0a4a7c177129d 0xd1c2944bc38d06 0xe8c1cf850e9a73)) (q (w 0x1eea69ec40b1a77 0x3a415a4d259a4a 0x350625c876e9a7f 0x25da538c06914e1) (w 0x374048882f0cba 0x25de0cf8d3e905f 0x16aa36fc6950dbd 0x1134113852f079e))) (q (q (w 0x19b433786011a2a 0x15d40f545ab8c2e 0x18c431987090a62 0x16644f88a490bfe) (w 0x4c22bac2ff0cfa 0x166c4fc470987a2 0x34fe34384ec8b37 0x11326a1c5f30885)) (q (w 0x22e42144d458822 0x25c60bc89709173 0x2e7625d8b9d09d1 0x271a6a3c3990ac9) (w 0x14c0d049c78bde 0x15fa6a4c5330a62 0x23345fc457f8c1a 0x9743bf4d4b890e)))))) (q (q (q (q (q (w 0x3ec13d803700d2 0x185446a477f81ea 0x24145c387b49a9b 0xc344f482b49a9f) (w 0x27a602982b4861b 0x354634284ad1a95 0x32026a9c0290f61 0x1ebc3ce44af895e)) (q (w 0xa43bd87e510a2 0x18344428d530aaa 0x55c31684870c9a 0x55a640c6851aa2) (w 0x17dc4da4d518aaa 0x33dc12c8693055a 0x1a140b6888f063a 0xadc5768b0704d2))) (q (q (w 0xadc51386390d4a 0x1a963bd828c84b3 0x22ca4dac3351605 0xaec147828d01da) (w 0xa3401486a4851b 0x1a143078258851b 0x1b407b4259851a 0x90c2cb875901a6)) (q (w 0x18342bc888f0922 0x1e743bd87af0fca 0x9640ab85550f62 0x966342828d0052) (w 0x1a961a385831399 0x2342459c4b709d9 0xcd4327842b0aaa 0x27d44ed49cd8f42)))) (q (q (q (w 0x13b469283ff0eba 0x27d634284b30e36 0x2fdc29889e70ff9 0x13b4190843f045e) (w 0x2514692854b111e 0x2b4c44b857b0746 0x32043c0880513ea 0x55c2aa8d1f0c3a)) (q (w 0x2f842488813139a 0x10fe342828d04b2 0x273421f8a211a9d 0xa3424888130d0a) (w 0x165a146c1570aaa 0x32041c6888f01da 0x55c2bc857704b2 0xf1409d443f8d0a))) (q (q (w 0x180421f84b309da 0x96430e86850c9a 0x4ee248828d0c1a 0x14ea12cc029120d) (w 0xa3630c84430c0a 0xd8221fc6151721 0x350a2cbc3c50022 0x17dc52148138bda)) (q (w 0x12842c58664912f 0x168c1ab8bfe939b 0x185425a870093eb 0x217617e885c8e03) (w 0x14e5c0805311b5 0x21f2513c2df1a21 0x745084a4383ea 0x3ec2168429006e))))) (q (q (q (q (w 0x1824221403781ea 0xcac2214aed8bfa 0xa43e14b918652 0x2ffe1fb89d897c3) (w 0x320636e873d0ad1 0x1d6a1f7c3ef1481 0x2d043cb4a4187ee 0x179465f4d11920a)) (q (w 0x50c0a385369a4b 0x3556244838c9a87 0x53c57181f3035d 0x35662c2874a9aaf) (w 0x27460a3814313a1 0x35525d0c56b1741 0x280c3c04d55891e 0xfcc55785bb06d6))) (q (q (w 0xe5c4894a038282 0x213e42784a69227 0xe3221fc4b5087d 0x15ac28b4d5b883e) (w 0x35760a381410c1a 0x1caa6afc3bd10f9 0x4c430a83d107ae 0x61c1a885288e57)) (q (w 0x358e20b84289ac3 0x179420a854d10f9 0x35945bb84289acb 0x194c13e82c303ea) (w 0xf441b04b7784ba 0xf141b04d65888a 0x35a649484289acf 0x35ae3b7860f1631)))) (q (q (q (w 0x25ba517c497145d 0x2c924b7c1470282 0x4c29d83571ab6 0x51c0a1800f0012) (w 0x50c0a28b149ab7 0x35be014877a9adb 0x4c3a482fd1ada 0x145a6b6c00f0012)) (q (w 0x22fe2bb8347117e 0x1e1430c8d5b13a2 0x1e5453d85850b06 0x11fc3c8860d109a) (w 0x51c0a084d708ea 0x24014874307e6 0x1e126b8c00f0026 0x29ec2c2858313a2))) (q (q (w 0x233a6b9c84d0f2a 0x14ec3a5852116ee 0x240098583077e 0xd1c0a38143001e) (w 0x1b84473823a96ef 0x197c54086d30bbe 0x2746138795035a 0x16ec53385550ab6)) (q (w 0x17b4307877516ee 0x284c3c883471ae6 0xcd4557892d08fa 0x11d45ae80290e86) (w 0x4c6b8873109ae 0xfcc6b6800f0012 0x1b7e36f823a91cf 0x32e25bbc2e915d5))))))) (q (q (q (q (q (q (w 0x19842dd82e905d6 0x35c65a68730984f 0x35ce00780090026 0x11f4388806912ad) (w 0x8041b88d7309a2 0x4c398833501fe 0x35b41f9800f0012 0x195c6284d7391ce)) (q (w 0x14ec45f8d5a8caf 0x16143c28619117f 0x1e542508c510b06 0xa43068743109a) (w 0x115423e847f0f22 0x3c004801308ea 0xfcc0a381430282 0x35d66b984fb11ce))) (q (q (w 0x51c0a18141117d 0x161425548bf8c1a 0x160c39288bf0e96 0x239c1f98c510db2) (w 0x243a18d7309f6 0x12ae3c8800f0026 0x12ac45fc3310859 0x1e52255cd750052)) (q (w 0x1e52517c4a1145e 0x12aa6bbc49b147a 0x1d0c3c88d77145e 0x3c00980090052) (w 0x28a462844ab91ce 0x1e5425085850b76 0x12ac30c86150e96 0x13ec47387911aee)))) (q (q (q (w 0x1d0c1f98d751ae6 0x3c00980090052 0xba4175886a8957 0x2efc24d84a111c2) (w 0x186430a874b0f2a 0x28be00780090026 0x105c030807f06d5 0x14ec523872f068e)) (q (w 0x160c43585330a7e 0x19841a987850e1e 0x15743888c05177e 0x4c47086210abe) (w 0x51c0a1800f0012 0x15744134d7989f6 0x35e44b548278662 0x110a6bcc8270052))) (q (q (w 0x19cc5a48d7b88a2 0xc1428b85ef0be6 0x280c3ca832f0aaa 0xef425082010b76) (w 0x13340a381410782 0x35cc473849707e6 0x4c00480290e86 0x2e246bc4a03801e)) (q (w 0x1d0c2558a2f1406 0x3c00480130052 0x35cc4738d6d07e6 0x2a0c4b544ab9aea) (w 0x11444094a0391c2 0x11fc50185550a2e 0x125c26681470282 0xcbc01487431ae6))))) (q (q (q (q (w 0xef41a383710662 0x4c00484ab06de 0x280e47383f3001e 0x15240d28cf31a81) (w 0x3144361858313a2 0x18346bb85150e22 0xd1c1de8a030f22 0xdbc1978331066e)) (q (w 0x51c0a085b106e2 0x13ec4738d6d07e6 0xa43a184ab1ae6 0x12ae00780130012) (w 0x9ea473c0d501ed 0x24924e8c5e30c7a 0x7d46024a0388fe 0xeac1cf80b4945f))) (q (q (w 0xe8c05a439f8686 0xe7c28b85811332 0x2a605484ec873f 0xc6406984b70262) (w 0xe7c23a80f7062a 0x1cbc03d8d6900e6 0x1e043088b19057a 0x5040ed85b1124e)) (q (w 0x1df431c8277028e 0x4c00780090956 0xaf45ff872e9693 0x249c3c086111632) (w 0x9dc2d88b49002e 0x2d2600780130012 0x350603682390fbd 0x34b40988d550151)))) (q (q (q (w 0x34c18a8319096e 0x1cc00b80f7073e 0xaf4397807b17fe 0x1df40a381db0b62) (w 0x2c640a086390956 0x4c00482770c22 0x179454d40a9801e 0x30f20edc335197e)) (q (w 0x129c4118c051a4a 0x1e5463986d90e4a 0x11ec44d87491a9a 0x2c642f789250c7a) (w 0x2a542ab842f04ee 0x3c00980090e62 0x208a1cfc4ab0efa 0x4d42538a07145e))) (q (q (w 0x31cc36c86b50e4a 0xf6c5444a2f8956 0x28bc3ca867f09da 0x10bc255877d096e) (w 0x18f423a8a33152a 0x1d242ab892508f6 0xe7c15e82b70e5e 0x3c00480130e62)) (q (w 0x2c92054cb490152 0x13b422683a3078a 0x1cc07b80d3096e 0x55c39785f70c02) (w 0x4c25c8685138a 0x183c248800f0012 0x18f620280b4873f 0x1df4054839f0f21)))))) (q (q (q (q (q (w 0x5a054cd6f0956 0xafc2df825107ee 0xc8418f8583045e 0x12d414783050cde) (w 0x2a4255877d0cfe 0x4c00480290e86 0x349c397439f801e 0xe7c3a485a917c6)) (q (w 0x240078143028a 0x31cc638439f8026 0x1dd42ab89530b53 0x3c00980090152) (w 0x28be1cf87950c42 0x2a43ba863f0b51 0x188400780130012 0x3da2d4c39f0f2a))) (q (q (w 0x146406c829b0072 0x10a421684170042 0x218416e8a2f0b52 0x18844b4825d0ca6) (w 0xe7c05487750f2a 0x2a600780130012 0x179423a88a10a09 0x16a619a8cbf085a)) (q (w 0x193c28b848d0685 0x356c6ac4a2f8c1a 0xf6c59885f70b76 0x15dc24884ed0c9a) (w 0x51c0a08a2f0aaa 0x1e0430684b703c2 0x1d0c1cf87950b52 0x3c00980090052)))) (q (q (q (w 0x1a142d884ab0efa 0x12ac3be80a90f22 0x51e4cc811c8153 0x187407682fd0569) (w 0x2a41cfc74903c3 0xa43a18143028a 0x2a600780130012 0x1d2a255c0ed13c1)) (q (w 0x160c2c281770a76 0x3b43a48c57053a 0xca4196844d01a6 0x1d2a2d4c0a90656) (w 0x26662d48bbf0c32 0x2786134860f1845 0x21f2413c483104d 0x177c16781f316ca))) (q (q (w 0x16fc4be85bb041e 0x8ea517c5850832 0x1b8460181a5132a 0x143c36986dd0a92) (w 0x16ec569855503e6 0x16c41f98a67184e 0xe0c1938389065a 0x1d2c2c280a906fa)) (q (w 0xba42f684a10936 0x18743a4865b05d6 0x1bc11d4a9b8c32 0x1b84051836f164b) (w 0x7cc66e86d3077a 0xba42dd85bf0736 0x2d2622a858505d6 0x2f8e1f583df109d))))) (q (q (q (q (w 0x213a5a4c4551692 0x33761ef8c279712 0x129a6acc42f07d6 0x1ca45c48c2916ca) (w 0x16ec2df81f30db6 0x10bc54d8b491ab2 0x1d2c2c282eb05d2 0x2a6e30e87490c32)) (q (w 0x30a407b83650a45 0xe6c26b4365885a 0x12a41f985bb145e 0x177c2f0862716ca) (w 0x161454d89cb12fa 0x300a517c6190e96 0x2a6e58889950942 0x1cc5a089a90125))) (q (q (w 0x2a6c11d8d3502fe 0x1b5c36986dd0dc2 0xfcc53385bb03e6 0x2d9425449a98b0a) (w 0x12a62ef85e10c4e 0xd945a489cb12fa 0x319425b844d01a6 0xcac19485851352)) (q (w 0xdf41c48383085e 0xbac1748a2f0152 0xc845fb853a86cb 0x1dd412e829b02ee) (w 0x2d2619686850092 0x142a446c88d0a6d 0xcd454a8c731486 0x1cc42ab892708f2)))) (q (q (q (w 0x1ccc44686210a7e 0xca419685b11692 0x223632a80a90706 0x1cba493c17d0f05) (w 0x34c4468a43997a 0xca463284b7089a 0xdf41c483830656 0xba451782e70152)) (q (w 0x1144224488d85d6 0x2a4195832901a6 0x1cc51780f7099a 0x34c25b844c9693) (w 0x2d2463280f71807 0xca429f872f00e6 0xdf41c483830656 0x16b25a4ca2f0152))) (q (q (w 0x356629b8531044e 0x35645a481930a95 0xca41c18655145e 0x356e2d8832d0152) (w 0x6840dd81b90635 0x19545178d5905ce 0xcb405483290706 0x152a0dccd5b0b62)) (q (w 0x19545178d591692 0xcb405483290706 0x6e40cb8d5b8b62 0xaec07688988373) (w 0x14ec2d682e71ab6 0xcb451783290372 0x16c405483830caa 0x1b8454d823a9133)))))))) (q (q (q (q (q (q (w 0x16ec0f986d30dba 0x69444683f314ce 0x14ec2d682070b06 0x195451782e90372) (w 0xcb405483290706 0x152c44c87490b62 0xcb42d88d591692 0x195405483830652)) (q (w 0x125c42f41b9945e 0x22661b28748911b 0x1d2254dc62112a5 0x125c226836501da) (w 0x2a4195832910be 0x6e43a58585145e 0x1d2c09d889886cb 0xd961b287330372))) (q (q (w 0x3b40dc88990e95 0x28bc1958329089a 0x8dc2df4a2f8152 0x1bfc39786d31472) (w 0x3b46988c470dee 0x25f43138585051e 0x5dc10782cf1132 0x28bc24b841912fa)) (q (w 0xe0c1c4836518ca 0x6e43a580a906fa 0x1d2c30c85a88373 0x208c24b8998859f) (w 0x16a21b2c1b90e66 0x17dc30f8663092e 0x10661b289c50372 0x198424b8585059d)))) (q (q (q (w 0x2b8a167c1b90cc6 0x32ac39881491972 0x5fc39782bd1272 0x186414b874b030a) (w 0x125c44d85a90e92 0x178c0dc88a3139a 0x106463282cf0c52 0x2a41c4838306fa)) (q (w 0x9a45ec87488833 0x186429d860b02ee 0x22a4332874b0b06 0xcb4167861f0832) (w 0x183c0dc832b0652 0x24c2167c0a906ca 0x29f409f436583ea 0x233c2918187077a))) (q (q (w 0x1dd42ef85e10c4e 0x161416788a90cc2 0x187430c87490e96 0x300c14c413f8372) (w 0x65c521441984ba 0x1d2c226853b01a6 0x21945df84970b06 0x1d2409d87331046)) (q (w 0xcac194832d0832 0x1dd409f81b90152 0x6e42d44419859e 0xd9413d413f827e) (w 0x18a4214858d04fa 0x198c41486651276 0xb3c3ba813f092e 0x106463288a3139a))))) (q (q (q (q (w 0x2a41c4837d0706 0x132439a413f8372 0xcac1948d7b027e 0x4fc39a86150152) (w 0x70419041b9899a 0x27b400b41c18cfe 0x16c40e0872f17fe 0xc1446a86330bde)) (q (w 0x6e4632867f131e 0x2a41c4838306fa 0x5e09f87350c2a 0x17bc00b8a3d118d) (w 0x16c40dc8c6511aa 0xe241c18327065a 0x1cd430a80a906fa 0xcd45c34017827e))) (q (q (w 0x155c51e87328373 0x1cc409f87350372 0x20c08b4017802e 0x7060fd89d6827f) (w 0x14ec29881970a95 0xe0c00b8258859f 0x5e054838906fa 0x170456c820d1545)) (q (w 0x162c42f43658b76 0xec50244198d62 0xfcc4968a13159e 0x16a619a847d08ee) (w 0x109a37bc47f1031 0xd5c2cd46498c92 0x2d41e580aa8b37 0x24c657d88409133)))) (q (q (q (w 0x24e607280eb0e69 0xbee17d826f03d5 0x26024c7cca3164d 0x252a4c0c61906ae) (w 0xb9c420494b80be 0x275e27c87d89333 0x31605e80c5022d 0x31ea4f6c2dd12e1)) (q (w 0x7bc13f4a2f87be 0x3041944a3983e2 0xe846764a43805e 0x33b21e3c463078e) (w 0x33b2567c40507fe 0x227415a4afb8916 0x14942918177068e 0x3ac0728b90913b))) (q (q (w 0x100c6764b499656 0x39c3ba4b8787fa 0x25fc2754c0381de 0x13ba4d0c9a1188a) (w 0x155c5684c7b87b6 0x34c62c183e29947 0x179442784550851 0x5fc6468525077a)) (q (w 0x272c3108439099a 0xf4465d4d5b8f2e 0xad41868c2087a3 0x4c41e8844d0c12) (w 0x356c3d6861d01da 0x222c43282e70f62 0x1eec3db89cb092e 0x26c43a9430d8052)))))) (q (q (q (q (q (w 0xafc3cb876f1a82 0x1ef409d86850f5a 0xc363db87bb061a 0xc8466d822f1a25) (w 0x191432082c303f2 0xef44274c2185ce 0x13b41ed80a31977 0x308423a847b0906)) (q (w 0x1334432885f092e 0x1e5c03986210d0e 0x13b40838b869843 0x3dc06984b7025a) (w 0x344e173879700e6 0x120c689884f1045 0x1ec4266847508f6 0x336c16082449a27))) (q (q (w 0x19042aa81f90baa 0x164c2c88d130c8a 0x1a1c3b78c210b06 0x1edc014830d0c42) (w 0x177667b85dc9843 0x112c43b899b07fa 0x16c43438c210f7a 0xc363b784fb061a)) (q (w 0x8bc12b8ca90ea5 0xc943cb813b0f5a 0x3086343813b057e 0x160c2ea85551369) (w 0x1a1c19082e710ca 0xc3461087bd0f6a 0x5dc58b4c218f6e 0x223c137806d0366)))) (q (q (q (w 0x2c5e3cb876f0c3a 0x1d4c58b8ca90f59 0x8bc12b824d048a 0xa43d8876f1842) (w 0x1eb258bc7b70f2e 0x328c3de8a350276 0xc343da8b170f76 0x2b8a186c7b70f2e)) (q (w 0x2c5e2ad89e703de 0xc763358cd70639 0x2b12335c26312e1 0x8e46534c218992) (w 0xba41758cda9947 0x32a61f985ba994f 0x29cc66bc1330ea5 0x350611b85c09a27))) (q (q (w 0x308231bc2d90c6d 0x1ec43df86150ede 0xbd422f4d5b8052 0x18642cd42f58c3a) (w 0x3b430e844c88bf 0x1a402f86908b37 0xf1c33c88c09adb 0x10442144d6f8792)) (q (w 0xf1c22884431ae7 0x2aa6bac475078a 0xafc040807704a2 0x39407580ed0706) (w 0x1d4c4d88451088a 0x1ecc1e3876f0266 0x35ba6bbc3cb078a 0x35da6b7cd530c2a))))) (q (q (q (q (w 0x26a26bbcd53099a 0x222c5bb85bf1502 0x1eb46bb86830f76 0xf6c30c861d0f6e) (w 0x35bc3df8d751aa6 0x133423a83db09ba 0x12443d94d6f9aa6 0x2bee1d08afb1ade)) (q (w 0x2f726b7c0ed0259 0x14c1af4bdd88a2 0x12245c340539702 0x35de1c284949aeb) (w 0x2bec1d08d798816 0x25fe4c0897e9af7 0x3b441982bf0d25 0x14c422287b50a7e))) (q (q (w 0xf241e288f7051a 0x1044302841f19da 0x35ec27184e112fe 0xe841e384750c32) (w 0x25c414d428d9aa6 0x2ffa349c5e9082e 0x140c3da84f90932 0x6d44d685c102ee)) (q (w 0x1e5c11c80710366 0x35d414644998f76 0x25fe33e8b9a9067 0x24143cb853d0f0d) (w 0x28c5a48555065e 0x25fc3df88e106d6 0x18643b78443068e 0xa34233846508a2)))) (q (q (q (w 0xf6c23a83c70f7a 0x20cc57d83a1092a 0x1efc3098ac488cf 0x119c3d884d7093e) (w 0xf1c23a83db0ede 0xa3641987b3051a 0x359c028808f0255 0x7e4653811488cf)) (q (w 0x1efc3d6884711c2 0x111459f859b01a6 0x11a4232845108ce 0x4cc3a9840119da) (w 0x137426683a1078e 0xf6c57d87bd051a 0x13844d0411588ea 0xf1c08a87b309c6))) (q (w 0x119e41c882c822b 0x222c5df88830b7d 0x165c1e484670f7e 0xf6c271848919da) (w 0x4543dd83a1078e 0x2bec3de828d0f6e 0x51b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1026920227353051177),(2,1040433780048076967),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,80273342496881),(17,8191282214715092287632),(20,87),(27,50582769991712),(36,139103321890985),(41,9408924972111030304974),(42,7305658333200229924999),(45,62127104729095),(62,247725470584791078),(63,405366852047486982),(72,47833453936695),(73,218256749289476),(81,5369282601),(84,1335409),(87,515036255277526834930159779856),(98,10134642828),(99,100067639189659),(100,14363025563),(101,2213848004917117108228),(107,10773348932546904498180),(109,1153054008510202018),(111,252569087896788934609271578630),(120,7248584802),(127,6510305348),(135,609133602644441523650890629287),(137,572019281995743291),(138,8892326057257179971636),(143,508963389318750249),(147,8228040575630760312968),(155,67076786708530),(156,8781695141208258961583),(157,16980385975),(158,4575224926977527496780),(159,95118091780241),(163,1135039063399301268),(170,55531914207237),(171,16980476129),(173,17531343052985563626119172),(174,10773348923201055662084),(175,10773348927599370608644),(185,810742502202318980),(186,91816603738182),(196,628947897750361596845895303334),(197,10847144907794660253702),(198,88859811120683203371794438),(199,9335097462319832539309),(206,9076838540037728886919),(208,819750800968704134),(209,1035923583082487942),(214,69825297080375),(219,490925898380771374),(220,884837),(224,9003042556542897758381),(228,17181425713),(233,141295700902000),(235,220455974060076),(237,8389533797),(238,37480722248671019093557292),(239,572013783833829438),(240,118209782366374),(242,67627347927078),(243,75564874290398735776366746),(244,30829748429675369062522886),(245,102266259734690),(256,6375989316),(257,130306893258900),(264,508963388110798895),(266,30239925592079),(270,9335151503315935101090),(278,517521505343009488080813179022),(287,6778486837),(289,77380587606836832323780753),(290,132503634845858),(291,1085481871150817420),(300,119861130412236),(307,558499136728088654),(314,1062946280693858449),(321,101167217803412),(324,8449437547608159715461),(326,68010231787099201738276916),(339,9408979020804318355618),(340,9372026984761560383638),(341,855785096552431766),(345,101167217877125),(359,609139043659274608960014434487),(361,131406002446470),(363,1144046262788087982),(364,9076897086833086128283),(365,619043772641100323059314155703),(375,77380587498728999716487330),(377,6174318597),(378,968376736504135830),(380,140200551743650),(381,74355727132373220223893654),(385,1153061707440578735),(388,1148522920622260386),(389,140202632241302),(390,70126184053331282006892596),(391,59928753053766),(398,5192928283521803777459651633201336),(403,887298196832829572),(404,896305396087570564),(405,950348591616016516),(406,124804368744580),(409,572024229798355023),(412,6778429445),(414,5503557637),(417,13691822212),(418,15302434948),(420,572024230469533743),(423,4095668111361614233652),(425,572024230469156911),(431,117661570228358),(432,126457663250566),(434,4612194984565083340852),(444,224306412503116),(446,923326993851793540),(448,88255311515560969450618884),(449,932334193106534532),(451,53331683287072),(452,986377388634980484),(453,8389353540),(454,119860593524899),(462,68725987065888),(463,64986330592854370226831414),(468,9003056068993060470933),(486,9076770979996205965462),(488,15436669071),(489,9445881522749001294014),(496,140203706294462),(497,1153018270153941102),(498,436900846203306001),(503,508967237811183693),(504,53331481591825),(518,50582769934342),(524,572025879736737840),(525,459414994439020584),(529,119861130453138),(536,76775645023141753464930473),(537,9335097462319832473769),(538,252556090025577527100190015492),(539,132506252140713),(540,563017031214809165),(541,558479892791279660),(543,1148557009174143191),(546,999917878962077846),(549,8744567407048492089396),(556,11732701256757736349750),(557,68725651497020),(559,8892375605650516533455),(566,120409275154574),(567,26391030841351),(572,8389435483),(588,4868367634157872546896513386053649),(590,10847144917140509089798),(593,283758665985802284),(594,74357830281905344559308966),(596,4686031508703569305696),(597,8191322743263783567505),(599,9445881521098324664503),(604,134152566677667),(635,222108194734179),(640,55531981652005),(649,1062977070777794724),(652,21103522817663573781386730943262277636),(659,56631425810439),(666,1071984270166769830),(668,6778658893),(675,314474251217284632801408565292),(678,56631426015279),(679,68727664812092),(680,6778429481),(681,753669),(691,110016824881920224040419396),(698,77078097884011944035672226),(702,1135039063399366828),(703,9335156015163040694444),(704,1135039063399170220),(708,508963389318815791),(714,906210496653181138927253831743),(715,1035947775090065607),(717,999917328870719671),(719,9445881516150522241214),(720,77380661402831873436385442),(724,34156139360255889287913558),(725,633902377990552206066352316566),(726,1144046262788145326),(727,633902075796053850299794063534),(743,508950742452011053),(744,604186074354943536044875022504),(745,14647264289761727758386),(749,77380661380308928101482672),(750,633901773564598946642433540258),(764,4697686021),(765,12819202210),(785,4612109407376003186714),(795,628949711360505988119847649435),(798,8301958167859664355464),(804,55531511775268),(805,8117387116841938632756),(807,140754468831452),(809,4026982453),(811,4504923414150907805897786320217634681788137522),(821,16624611785777595736539140),(823,1153061708313116862),(824,138553766936645),(826,9408979014206577090722),(829,1819484489450373164),(837,213856219611140),(838,122058542596243),(839,216055242866692),(840,218254266122244),(841,25087350827038277195972612),(842,213858904293420),(843,3285263),(844,222652312633348),(845,224851335888900),(846,7748447747163028619411),(847,314454301432251563378183651334),(848,56631425687559),(849,3984951620871184113686),(850,609139043474784617235405987911),(851,3186967),(852,3252503),(853,3173083187703512612868),(854,7674705823907699630222),(856,62128782958640),(861,3318049),(862,3350817),(864,3219749),(865,3252517),(866,76473561164703732423573598),(867,3350821),(868,3186983),(870,3252519),(871,37936372719621),(872,3350823),(873,216057927548972),(874,213861052039244),(875,217707194990636),(876,216060075294796),(877,222105241501740),(878,224854020571180),(879,2140043014223769698320),(881,6509895697),(882,3285297),(884,55528558764037),(885,220458121805900),(890,3350845),(891,1144052852273717341),(892,1148517422460141730),(895,3350847),(896,1148557008301646014),(897,3187015),(899,3252551),(900,999912930085945494),(901,179771359150084),(902,222657145061452),(903,218259904036963),(904,217709342736460),(905,224307217989731),(906,216060880781411),(907,61028264697897),(909,9335137992517187502287),(911,6376087620),(912,3318109),(916,3318111),(917,9408839394920540651670),(919,756685010740740136),(920,1026900988382969956),(921,1134987379439861884),(922,1143994578694602878),(924,1080944183911415920),(928,463904850171043881),(929,963850593599782998),(931,33854018585804027250196524),(932,819735405523927094),(933,1035908187637710950),(934,1008886589873487968),(935,9445872500152422801570),(939,12282306695),(944,441403896880578610),(948,574474002033391393438696808599),(950,131957302001805),(952,1107986124989841570),(954,810728206269186100),(955,8523251547150365327510),(956,1004372544080191591),(959,47283026960416),(961,88255274414892394825711620),(964,572025878461669447),(965,1153045214430691535),(967,1085491217603944610),(969,68725986787381),(973,161085299392611),(978,139103321964720),(983,59380406329385),(988,8389353532),(992,9003042556542897651821),(997,4685896367724969664520),(1001,454900949786730537),(1002,30829305680793252013326340),(1003,2213848004917117394950),(1004,8560329705973257527462),(1005,999908531435126919),(1006,77380144857964065217847501),(1007,463901001410486280),(1008,8191178623127905386646),(1012,9445800442560935329997),(1018,95669055668379),(1023,69825498636310),(1027,2751643655),(1031,33853465129440271045066768),(1032,52232104493097),(1033,1103503968993730758),(1037,104465954087081),(1038,9335178533710396661980),(1039,9076798001593970114583),(1040,572024780225306694),(1041,69827377741886),(1042,9445872502353861918882),(1043,8389533773),(1044,69825297276990),(1045,1148541614803321040),(1047,572013783363928119),(1048,131401304367238),(1050,274745968568901640),(1051,14832672900),(1052,1153061708313116883),(1053,67624126308374),(1054,1013432525396541492),(1055,68727060881509),(1056,34088551882774),(1057,753751),(1058,9408839395470833500310),(1059,69827377725500),(1060,12147908748),(1061,60480052568134),(1062,140204713083100),(1063,3542202753600629358668),(1064,140749770662050),(1065,140204712886453),(1066,140202833838296),(1067,990887586405974161),(1068,9076843046387410321519),(1069,125906363785385),(1070,968375087236792470),(1071,69827377872990),(1072,3691421732),(1073,125906632220841),(1074,69827377872958),(1075,9445881522749270032589),(1076,104466155225230),(1077,37783101318059662709833774),(1078,102266461036706),(1079,30240126607365),(1080,123709890871443),(1081,1139548161054572653),(1082,563009883046584356),(1083,1153060609002873052),(1084,140754468831411),(1085,572019281995890736),(1086,3320765255823988736044),(1087,9003074085041039229132),(1088,139100570427539),(1089,17180385329),(1090,1153060609606779061),(1091,27203708975711765798461486),(1092,9076838537839242788999),(1093,8855473082259450224692),(1094,122604070346862),(1095,105015642783906),(1096,8080484637438855118900),(1097,77380587606836831451463842),(1098,8389435489),(1099,1130522268155822230),(1100,932341889620869256),(1101,14429905077),(1102,4990007617582055599845310571798626),(1103,56631627382820),(1104,140754468700269),(1105,69825498669118),(1106,1139534415481462938),(1107,4563894325),(1108,572019281996005438),(1109,1153060609606820021),(1110,140754468831325),(1111,572019281996062790),(1112,7932928714643804045462),(1113,1153045214430683344),(1114,1139511873076895877),(1115,74357940935341591244529842),(1116,6174507061),(1117,279805279438555332391464910852),(1118,33854018585810625662386222),(1119,753741),(1120,9445881522749001547998),(1121,623995533130310267332200071300),(1122,31131979875570177766735876),(1123,623995533130310267332200071364),(1124,32989040255012),(1125,314470621930798349222781698064),(1126,16980336855),(1127,34088551882790),(1128,59380406575172),(1129,59380406648900),(1130,140204511772897),(1131,74357940935341591244529847),(1132,1040457421158785193),(1133,1148550411634647206),(1134,139653278580805),(1135,671749),(1136,69827377856604),(1137,811076),(1138,76473634987712128990462130),(1139,3691143176),(1140,1153060607929073880),(1141,69825498669088),(1142,609133602681357536388281278505),(1143,62128917282848),(1144,1148555905367113890),(1145,117661570228375),(1146,62128917299217),(1147,6778749010),(1148,53199119375160500284244060),(1149,753715),(1150,6174449700),(1151,17181302951),(1152,122058542899350),(1153,4698177577),(1154,125356405727284),(1155,981902380337037398),(1156,8892402627796626964589),(1157,125356539945014),(1158,563017029805252677),(1159,1098979476430561444),(1160,62129789599789),(1161,6241755206),(1162,105011884277870),(1163,6788973843355584536625),(1164,62128917102600),(1165,62128917102633),(1166,14765482124),(1167,104465954054289),(1168,127558718234793),(1169,56628540219439),(1170,8389492828),(1171,722987208117528504099655442436),(1172,68725651431484),(1173,68725986852924),(1174,6778650694),(1175,140202498285778),(1176,38083414068364931487858710),(1177,4563836964),(1178,92370050818182),(1179,11275468809),(1180,1144032512986611838),(1181,69825297104947),(1182,53331817504836),(1183,12349530288),(1184,12752191537),(1185,140202833838294),(1186,1153060607929024717),(1187,134152700993700),(1188,963849490866184201),(1189,3691249671),(1190,104465887002793),(1191,105014568083478),(1192,30240126844950),(1193,563017031214735452),(1194,53331481591816),(1195,218256749363204),(1196,9076770979996205498463),(1197,936845491127328910),(1198,8892267487367984693388),(1199,122058542530583),(1200,55528894308390),(1201,9371909852130196578344),(1202,567488191758975020),(1203,572019280452378672),(1204,563017031214342189),(1205,4649007398023202455628),(1206,113260906021007),(1207,1099005867796832419),(1208,17531453724441157293981700),(1209,9445818464106941358256),(1210,3221561382),(1211,9076838520244908998791),(1212,1237000),(1213,7583875089),(1214,572024230469492830),(1215,1148555360108077278),(1217,972895730301067411),(1218,1148555359034204343),(1219,9445881521099733999806),(1220,9003042556540749717573),(1221,60480052568102),(1222,1297089471992569865),(1223,609136625549358428175966994583),(1224,38387490413869084560539692),(1225,55617339674526364237086783),(1226,62128917282833),(1227,572019281996062758),(1228,105007051874326),(1229,9335065932723052249140),(1230,50583038468167),(1231,140753663099042),(1233,1153045214162190541),(1234,563017031214735420),(1235,9076870067985173766183),(1236,38387564200849226481459246),(1237,999903580948406407),(1238,62126970511368),(1239,62126970707985),(1240,140749837713553),(1241,1148557008569884834),(1242,7248601189),(1243,1153022671958851729),(1244,137451705688242),(1245,1148519072331612326),(1246,101167217582213),(1247,9076843046387410583663),(1248,13691822229),(1249,1153060609606951141),(1250,139104999973045),(1251,16443228347),(1252,139104396026076),(1253,572025879736934494),(1254,572019281593229374),(1255,124806919266468),(1256,68727731888181),(1257,16980517069),(1258,8892371100950437871782),(1259,8560329707622524969126),(1260,604187283169807904525403889681),(1261,62129655119889),(1262,8523224525002509566087),(1263,9372026932528314458153),(1264,9408979012556504359093),(1265,8523251547150365401238),(1266,55617339886213690410459230),(1267,572019282331623472),(1268,74356280566225577106915463),(1269,120957353230469),(1270,2535452245765937192140834678652932),(1271,76473561092595009954095198),(1272,1148550411634221218),(1273,792725353370058887),(1274,9408884439714182652111),(1275,180231),(1276,9076870068535266418886),(1277,441397847553171506),(1278,77380661402821421431185430),(1279,1044962114592628775),(1280,9261364533069014925476),(1281,8389492833),(1282,30830929201458765682499590),(1283,62125158727697),(1284,9261305965378909757502),(1285,1098979476296319109),(1286,4501460462632102674469),(1287,74357498236005667501957255),(1288,373841655125557252),(1289,62128917086216),(1290,2751725590),(1291,68727060832288),(1292,62128917159968),(1293,3542036096222341898256),(1294,8254881845),(1295,68725651243061),(1296,9445872497398072647721),(1297,131399223705648),(1298,12818825270),(1299,562979093835259945),(1300,7315619917),(1301,102266460979345),(1302,6174761028),(1303,4575301489820661661777),(1304,12349472831),(1305,335904),(1306,4685981958111746252841),(1307,9261094287949012394078),(1308,3557171245),(1309,34638307581960),(1310,17114833111),(1311,1008928376751702166),(1312,1008885488952279121),(1313,7342610376390283010182),(1314,68725986951200),(1315,563003834994483255),(1316,9445881521099197178046),(1317,9408915964910768808070),(1318,1153060609002873019),(1319,9445872480910767833233),(1320,463924642386993193),(1321,572024229395554336),(1322,454917444675936324),(1323,3221561380),(1324,631424986976148929156377723030),(1325,11073355817),(1326,753755),(1327,122060489080982),(1328,4612104896077579534380),(1329,4169419068205819101221),(1330,9482765964655509372982),(1331,62129789739056),(1332,1139548159779504309),(1333,14429888659),(1334,3691249683),(1335,68725651243067),(1336,6778568709),(1337,140753663148177),(1338,69827176046639),(1339,807167736395659412763515887655),(1340,999917327528108167),(1341,626471412470538323193282412624),(1342,4161200147),(1343,936845489248206981),(1344,69822679752751),(1345,68726725271643),(1346,224306882388046),(1347,628946084029577244935070228630),(1348,6778650665),(1349,572019282331435087),(1350,1148557009710989502),(1351,9076807012641851195542),(1352,62129185759273),(1353,17181958320),(1354,8389435469),(1355,999917878961684551),(1356,567488191758958631),(1357,572025879736918108),(1358,572025879736918076),(1359,1747430194417139756),(1360,936845489248256133),(1361,4612172457768168833068),(1362,8389271629),(1363,9408965508355497582782),(1364,69825296998447),(1365,571987392802971689),(1366,68727060865116),(1367,68727060865121),(1368,8154384215271867187340),(1369,125906363785364),(1370,1085491217536819362),(1371,633898146602546530435076145214),(1372,9445881516150925017278),(1373,108312969494662),(1374,17114734768),(1375,55529028624425),(1376,7248584796),(1377,37480832969667857997201452),(1378,1148553161084747938),(1379,6778749019),(1380,633901773896662832675353378978),(1381,6510116881),(1382,4132331908230449299472),(1383,8302016732799110881332),(1384,4685981960860659916841),(1385,1026940575633997924),(1386,134152700993684),(1387,8191165085937522098228),(1388,68725651152941),(1389,2751725573),(1390,463909248687333417),(1391,572024229395554366),(1392,1824027674583752780),(1393,59380540940324),(1394,1144011620587798544),(1395,56631426277455),(1396,549493036112388155),(1397,69826370846779),(1398,999917878962077875),(1399,1085481321462112396),(1400,33853944789827131569438764),(1401,9408839395470833008723),(1402,571993285661066193087746924678),(1403,2751774756),(1404,33853944789827131569438781),(1405,1139532215786831924),(1406,1135029716073300092),(1407,1153061154396143742),(1408,105007051849766),(1409,59380540940356),(1410,1783495277937418316),(1411,139100503318692),(1412,1157525168114761782),(1413,55531578957860),(1414,56631627259945),(1415,68726724976693),(1416,6510329873),(1417,9076766462650871070886),(1418,968378385771675814),(1419,572019281996062765),(1420,134152767954996),(1421,14462706768234515324934),(1422,15053115172981817532478),(1423,70126220933327874010955926),(1424,1135007168165814326),(1425,14698053772),(1426,11215841098488869093385),(1427,609136625549358428175966994566),(1428,633902378359595187678180262094),(1429,69823657410009289765077124),(1430,792713258406576263),(1431,981902380201853007),(1432,1144046262788169902),(1433,53331616104480),(1434,68726255534157),(1435,463901001544548359),(1436,255033179546539802133392408580),(1437,56631426146372),(1438,13356277840),(1440,5369266217),(1441,6778748933),(1442,5172623582532897679568312717508646),(1443,131407076188294),(1444,74357461301979627019059332),(1445,311987186287242951571613777942),(1446,827484),(1447,6778568712),(1448,126457663250569),(1449,33853944789819433645621292),(1450,130298906689604),(1451,490917101146767368),(1452,131404995559591),(1453,76473561133181838197891236),(1454,62128917299232),(1455,1134999471584419880),(1456,74357424381469331744276614),(1457,283753167957860360),(1458,62129319985231),(1459,69825297096763),(1460,9335178535359664062637),(1461,104465954087057),(1462,33538326241321),(1463,73753367372096930460377261),(1464,62128917299292),(1465,9003096605238333579428),(1466,815243901531111464),(1467,69826370822199),(1468,130304007086190),(1469,572019281391935567),(1470,37480832969667857997201445),(1471,161084493905996),(1472,1148550411634647238),(1473,855786196131135633),(1474,7583858705),(1475,8892344073304956895284),(1476,778331),(1477,55528894382085),(1478,3763586205431351590988),(1479,1040432131183337622),(1480,609133602681357510002217107588),(1481,549493036112338997),(1482,1153061707238989974),(1483,9445818456959444811921),(1484,9335137992517187502225),(1486,8302025743848468627606),(1487,8523368657784919343254),(1488,1139543212379906212),(1489,1153061708313141438),(1490,463901001746030614),(1491,9335178535359664062669),(1492,9076798002144061571207),(1493,999917878962151559),(1494,5152341178370962201361577613508743),(1495,68727731798077),(1496,9335137996365948010660),(1497,73753035317191154062360708),(1498,9076770979996205637767),(1499,2147663889),(1500,74357129229057803783684231),(1501,101166882324642),(1502,1130525566757953671),(1503,572025879736934462),(1504,1153054011798724798),(1505,9335137998565172445353),(1506,140754468692149),(1507,9003051565391419875492),(1508,1139548161054613724),(1509,1153061706366836926),(1510,62129789337617),(1511,9076798003793396162695),(1512,936861434247258248),(1513,1085480221950484616),(1514,14832672933),(1515,1062977070777794597),(1516,572008833883758630),(1517,83016819294246),(1518,9076807012642119671958),(1519,1108005919353659542),(1520,14362787894),(1521,4169396558455429054545),(1522,1783487578738401321),(1523,1139543212245655772),(1524,7932955736241568268438),(1525,1148555359906676919),(1526,810726557068197904),(1527,1139548161054703709),(1528,217711691669582),(1529,604186074244249544311061151885),(1530,1139536064882180192),(1531,1144046262788145329),(1532,1153045214564942038),(1533,8523251547150365376647),(1534,5839044630),(1535,73753330465064441470066705),(1536,71939646596776409689276550),(1537,7932924209393097015348),(1538,38386715538020300621275180),(1539,30240126869509),(1540,140204511650017),(1541,1040457421293019305),(1542,68726725247027),(1543,9335115471767452237876),(1544,17114603704),(1545,139104396083420),(1546,33539064520742),(1547,77380587606845631034327204),(1548,563000534513369133),(1549,131957436235919),(1550,140202833543351),(1551,1153061709319626935),(1552,1148553161084690594),(1553,77078356151936474907336882),(1554,1153060609002799277),(1555,432397796801888332),(1556,811100),(1557,105007051874342),(1558,62129185644621),(1559,9003096605238333579460),(1560,68727664689229),(1561,10773348927599706152964),(1562,8389091381),(1563,68723436609589),(1564,180229),(1565,272377942098461808596523040772),(1566,55531914371117),(1567,68725987065936),(1568,4612194985113899474950),(1569,9408852905719624155286),(1570,1153054010859307213),(1571,100616656699542),(1572,255033179546521786635035754500),(1573,62127776063527),(1574,76471790025011701868167220),(1575,9076870068535266394247),(1576,307043285955912527111399260236),(1577,999917878961823879),(1578,30225285519868054475153412),(1579,572017629976780822),(1580,4027015221),(1581,1013429776952729733),(1582,596757225156310956348273868950),(1583,558479892791279653),(1584,30224768984008543076139012),(1585,17531416839961858464342022),(1586,1008926177124515936),(1587,981897982156013608),(1588,495452587550908438),(1589,74357719601440902302277839),(1590,55528894382121),(1591,9445813959957289730238),(1592,38388006877660554077855797),(1593,572024230469533775),(1594,558480992504234021),(1595,53331011706888),(1596,8560329705974398263431),(1597,1153045214564909137),(1598,124807321968794),(1599,351322556940206084),(1600,37480722248663321169739820),(1601,47832917008437),(1602,139104396026081),(1603,55531511652393),(1604,968378385838825638),(1605,4990062091780815668180820811907206),(1606,495452588557656105),(1607,9003056068993060732965),(1608,8389402706),(1609,15089684372816524361732),(1610,999893686149136534),(1611,572025878663061566),(1612,31131795439656287464644612),(1613,999917878962077879),(1614,117661570228361),(1615,9076622340864583655447),(1616,508960088904769553),(1617,62125158744081),(1618,8389492827),(1619,4685756755037546512428),(1620,62129789829217),(1621,135802035544228),(1622,126457663250599),(1623,34156250045217882449068076),(1624,69827377856572),(1625,508963389252026455),(1626,118209849516198),(1627,9445872502354197463202),(1628,34156176249234388490338350),(1629,3542202753600629342279),(1630,335894),(1631,827474),(1632,218256749166596),(1633,11073413173),(1634,722989929860829607499663720452),(1635,549493036112338963),(1636,52232171675689),(1637,68727664902221),(1638,734156016010969188),(1639,13429734148748914294845),(1640,56628540153892),(1641,132506252148898),(1642,9445858998150036340898),(1643,810727104273874977),(1644,69827377356839),(1645,274751466596843564),(1646,4169396558455160578124),(1647,1135026966690889852),(1648,1035947774888738918),(1649,140202833518761),(1650,6241796173),(1651,141304357847136),(1652,140202833535145),(1653,17114734761),(1654,981897982156111924),(1655,97314363138127),(1656,1085493417432424617),(1657,10773348929249242054660),(1658,33551012259561783586816039),(1659,9445872508951535689890),(1660,77380587606848379209236642),(1661,9224371956933029675195),(1662,77380661375799826956173462),(1663,1103503969262198971),(1664,604186074354943536044875063464),(1665,1044962120431427623),(1666,5132071149981424160061995609325730),(1667,8191178622027722571918),(1668,9335183018066892357672),(1669,8523224525002107011222),(1670,508960088904769543),(1671,262161),(1672,1026919682361917492),(1673,77380144641762686941954081),(1674,1130507972356915350),(1675,508967235126427693),(1676,29140413915141),(1677,14027366532),(1678,1153060607929049304),(1679,140754468757724),(1680,3557064723),(1681,1153060609204125915),(1682,827491),(1683,1237033),(1684,1107986675685154966),(1685,999912929481638033),(1686,1013423728363749521),(1687,62127776047141),(1688,1153052908058566781),(1689,4685981958111276490793),(1690,4685981958108659130390),(1691,1157564203730337832),(1692,109408789782566),(1693,9003056068993060839629),(1694,604187283280763150677002821838),(1695,1085491220154384592),(1696,508966136889843753),(1697,1108013067185733795),(1698,9076798001593164415059),(1699,13429734148748914237484),(1700,609138438975003871658447847592),(1701,1153060607929073883),(1702,140204511600855),(1703,125356406046772),(1704,16980385901),(1705,14362771508),(1706,123709890871459),(1707,463926289976598566),(1708,628947897750361596845895565510),(1709,132503231774772),(1710,1139543212245418147),(1711,28715308972093318854197292),(1712,60480052191239),(1713,753683),(1714,69521425955105631666036870),(1715,126457864577158),(1716,8389361724),(1717,139100570279988),(1718,26642366473),(1719,999917327528419482),(1720,1026900988382969948),(1721,1728604),(1723,1135030266232430796),(1724,9298240000220318015692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755655 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35e21e3c1f9194d 0x2bec08a83a1051a 0xa342708d78851b 0x354c57d83a1022a) (w 0xa362b78c2e822b 0x1932233c6a1166d 0x33b2234c6510b86 0x1dd2270c4c1098e)) (q (w 0x1a0c67b44e381ca 0x18544d983d28f0f 0x20ce51e87be905b 0x20b24c0c4971935) (w 0xa94226482d8cf2 0xd1c29142a58c12 0x268620885e50886 0x1dda168c26305a1))) (q (q (w 0x274c3dd49b396d6 0x237e46f815e95f7 0x117a49ec3311279 0x1654331445f8a7a) (w 0x197c1df836a8b2b 0x3e259bc4a107ba 0xd5259fc03f09aa 0x2dae1b583710076)) (q (w 0x2e6e25083dd09ad 0xb0c320834f10bd 0xd3e3108823108e 0x31e253fc07714fd) (w 0x284263cc4f90a7e 0x2ddc43e4cf7966e 0x13d458b858907de 0xc144d54d758b0a)))) (q (q (q (w 0x4cc3a984c901d6 0x19f447787ba9357 0x18545de866d08fe 0x35e651e87bd060a) (w 0x26ac6bc84cd08a1 0x2e6c03f84269af3 0x29f4045811d08ea 0x4c417385fb1146)) (q (w 0x10440f080d10f5a 0x2f3c2238ced0c12 0x35e43df8035001a 0xd64003876f18a6) (w 0x2e7a045c445009a 0x34408e435986ba 0x9c407382b0884f 0x3ac27142718c3a))) (q (q (w 0x2e7e0fa850a89c7 0xa6414e826319e9 0xd3c24d8c0510ca 0x1c3437e8458979f) (w 0x65c384836088b3 0x1c2662382fd0eae 0x2e0a3abc133176d 0x35d46284bb7820a)) (q (w 0x222c1f98bbf139a 0x314e45187b70f76 0x1ef267ac08f0161 0x35e61a78d7593a6) (w 0x2ca248ec91d1455 0x19f455c4b298c62 0x2ee60758bb89573 0x16b26bdcd6d0e21))))) (q (q (q (q (w 0x14fc2194d7d8452 0xeac1a1443389f2 0x155c6a7402d805a 0x2d442244d7f8f6a) (w 0x21bc07d4b51879a 0x28ac17b88689b03 0x14ec27c854a90d3 0xd1c0d981770a6a)) (q (w 0x6945a0836d0b6e 0x5dc42c453580e6 0x197a42cc1b30b7a 0x4a22a3c85f0a8e) (w 0x9bc08282b512da 0x2fce5f983b29b07 0x2c4a6c2c93701ed 0x1114304834702ea))) (q (q (w 0x1fb20bac0ed088e 0xa8c34e4b138052 0xad2151c269050e 0x186c0cd81390452) (w 0x13e416987d88d3b 0xa1a169c421001a 0xb6a6c3c2690542 0x1084300861109f2)) (q (w 0x361c169853285b7 0x13e430d80c305b6 0x39c1af42d38c22 0x1f6429982b5079e) (w 0xb4c30582d5001a 0x184430d84f904d2 0x278c14083a8801b 0xb5400682a3017a)))) (q (q (q (w 0x186c169860b05b2 0x36308826909f2 0x7ac0b680cd0515 0x4c30882690336) (w 0x15bc6be42a3801a 0x7ac14086670a22 0x1a7415a82b10c16 0x184413480bd0186)) (q (w 0x1f641e7800d0026 0x186c27c82a30a66 0x18440b6828a8187 0x7ac071869c8503) (w 0x4c00680c30502 0xea4144400d84d2 0xa2a061c61102e2 0x143a144c1710752))) (q (q (w 0x15ac6828469106e 0x1441ad869d0b5a 0x186c0cf87d90a66 0x13e40c7861104d2) (w 0xac601487428547 0x1e32151c00d0546 0xb4e0a080a91742 0x1cd43a680d30ffd)) (q (w 0x2fec4f180c30e86 0x9a427c82fd056e 0xa43f740c3801a 0xb4e169879085b3) (w 0x9a427c82890545 0xa2419442a38c22 0x14c40a1819f05b7 0x9a427c861b0a66)))))) (q (q (q (q (q (w 0x79a1adc00d0c22 0x18ac2d283090192 0x13e40c782a31846 0x3261ad861104d2) (w 0x231c28881710685 0x182c211837f0b02 0x9a427c861b11e2 0x1664064800d0c22)) (q (w 0xea414040c986b6 0x184413484f902da 0x170c2e284e683cf 0x11941bf83430a1e) (w 0xb54305842308d6 0xb5c15a844f0186 0x186c0cf87d900a2 0x34308826909f2))) (q (q (w 0x7ac00682b106b6 0x13e414481e70192 0x1f62061c61104d2 0x66c2d3869d11e6) (w 0xd6c13484f90186 0x219464f8bfc8187 0x1dec6a182d3068e 0x30c0a180a9199a)) (q (w 0x146c27d835b0b06 0x2dba061c2690c36 0x2bdc39740c98c22 0x1ce20f3c14902e2) (w 0xd745074281802e 0x2aec14542898c36 0xc630883270062 0x5dc01881e70a29)))) (q (q (q (w 0x186c29b8c0b1a86 0xa24006861104d2 0xb6a018c4f90186 0xa24006861104d2) (w 0x36061803109f2 0x240a0896f1765 0x3630884f9001a 0x2392018c0a90f19)) (q (w 0xd0428b40c3883e 0x1faa0f3c61102e2 0x186c4bb42a38052 0x223c0b6894685a7) (w 0x14f401882d58c22 0xb4e13482d3001a 0x14f401882d513c5 0xa0216bc2b7001a))) (q (q (w 0xb4c16b80bd1416 0x184413482b71566 0xa02006c00d0a7a 0x3bc4ee40bd819e) (w 0x2f606680bc85a7 0x1e7216bc02d0a2d 0x5b45ad42db8052 0xe945f943098c22)) (q (w 0xd6e1d783b10756 0xdfe20a847b0c45 0x19141d2c2c3036d 0xebe342874e8757) (w 0x15ac6178bd51741 0xa1c13680168763 0xa1e141861102e2 0x108e14c849d0535))))) (q (q (q (q (w 0x1afc3458417197d 0x190a232c05f00d2 0xdbc19885b308b2 0x25d2234c58b06da) (w 0x5dc3cb8ca50b6a 0xb3c29d8431109e 0x10443028b8f1862 0x16c4076859b0c12)) (q (w 0x125c2c1861d099a 0x1b6420a842a859f 0x213c4be44318e0a 0x3dc0698c430f7e) (w 0x178420884570f66 0xd1c6a980290856 0xd8c1b383eb0696 0x11ae1b1842d07e6))) (q (q (w 0x244c4708395061d 0x127610b885e861f 0x2d2273c105025d 0x2a46664581923a) (w 0x170e6ae80308153 0xc0a2e2c679183d 0x183c25c43038cfe 0x188e0a08a428973)) (q (w 0x2172257c631095d 0x1a0c67c466781da 0x1ce6248821c8d3b 0x1caa2bac6170ae9) (w 0x18645a4472b8996 0x1e3617e8d6e8e9f 0x19223ecc03119f9 0xf2c1164649866a)))) (q (q (q (w 0xf2e30e889c845b 0x35223ffc1a517fd 0x175e2eb85330436 0x32c241bc4891a7d) (w 0x19fc276485d8aaa 0x19bc4a78532913b 0x2c14048c78c26 0x23ce5c685ea91cb)) (q (w 0xb7c65881f71191 0xe1e1f483869193 0x1a402f8a6d0d35 0x24d4145491381f6) (w 0x223c1564935817a 0x1f40d742ad856e 0x16cc1dd874680fb 0x217c26b8991042e))) (q (q (w 0xb0c14c494f9046 0x28044e14977858a 0x277630686830ad6 0x17ec4f1c0830235) (w 0x59c68d85d69417 0x2dcc27c861902e2 0x283e308853d185e 0x3382033c06701ed)) (q (w 0x18743e44a43880a 0x290e1ff8a4294db 0x1f9c24886851165 0x1f9c4668a430052) (w 0xa43f34a438052 0x1a1447484b71567 0xcd441287fc91d3 0x8bc3d28b850602))))))) (q (q (q (q (q (q (w 0x338438d880913b6 0x13940ab85550746 0x290c3af84910f0a 0x13b455988cd11d2) (w 0x2acc25b86850922 0x1e261de87888f0b 0x20961dd83b910bd 0x23a610782170a51)) (q (w 0x23c2261c4c314bd 0x122423945a58b4a 0x4cc3b24473820e 0xdec00388c291e3) (w 0x230e27c8d59164e 0x263a2edc67d0bb5 0x1864260844d0b36 0x264c0ef498f883e))) (q (q (w 0x10b20efc34d093e 0x9a4458440d881a 0x264e1fb87649163 0x10b465f839b1421) (w 0x554508439b866a 0x1e2c4a289069487 0x1a142168d1d08ea 0x1ec400187e3066a)) (q (w 0x13ec3f6844f0aa2 0xd544e587ea94bf 0x10c434387ef092e 0xfc278882b09d2) (w 0x2a2448183db076e 0x120c07b8a5f066a 0x1cc19a842d08ea 0x13ec00187e314be)))) (q (q (q (w 0x10c622785510f62 0x13a62f28b351485 0x290e2b18c3d1961 0x353a52fca2b1541) (w 0x2bde3de8d5109f6 0x11d42f08b37181d 0xcd42168cbf0736 0x2a443d94b278aaa)) (q (w 0x2a4627d8d7f15ee 0x35da57bc3ad0929 0x15946524b4986f6 0x23825adc73d06f2) (w 0x25721d5c6210756 0x1dbc3b8495d8106 0xa323b8c1970c36 0x3b40f08c5d0bea))) (q (q (w 0xd1c039836d065e 0x14f43cb876f13ae 0x5bc5b9428d8f6a 0x10842b687750ba2) (w 0x263c2cd8ced0be6 0x13e429e828908be 0x260a2e8c85f092e 0xec455d8be708a2)) (q (w 0x146c3068c4d1742 0x13e429e82890b62 0x17443de49838f6a 0x1ed4146852f1306) (w 0x26042a3428d8b06 0xd1c1988233046e 0x246c5098a670b76 0x1cc3d9845107e6))))) (q (q (q (q (w 0x125c07682a88a8f 0x1ef4432885f05ce 0xa343dd85470276 0x1efc01487b10b06) (w 0x2fca146c7710f2e 0x32946768555091e 0xf6c1ef884f08a6 0x17d448180a3065e)) (q (w 0x14ec0f0834706ae 0x1ec43cb84f90c36 0x329442742a9899a 0x16e61ef85b90ba3) (w 0x15542cd85f30a2d 0x2d042dd8347065e 0x6c40a485b906de 0x125c154817712ea))) (q (q (w 0x13e42a3885f099a 0x1ed4413879700e6 0x16cc05142a98f62 0x213c1678ca5068e) (w 0x1ec441386210f2e 0x1dc414682a90b16 0xb3e26687bf0052 0xd8c35e84990269)) (q (w 0xdfc2348379068e 0x3b425b812d01fa 0x3ec167882305ce 0x209c3108073099a) (w 0x1e5c15485350b16 0xa3430d828f0f76 0x1dc43df80290f62 0xd3c1a389808553)))) (q (q (q (w 0x1ecc228847f1236 0xa43d887970552 0xaa63dd87710f7e 0x135c3c186c71509) (w 0xcdc29d898102ee 0x246c509858b068e 0x1ecc228854707e6 0x1eec15487bd0276)) (q (w 0x1e5c03984f90c36 0xa43d887b5051a 0x2d6a154c7710f7e 0x57c3de86c7104a) (w 0x7bc19883371742 0x6cc051836d0292 0x14c40bb83470362 0xaa42d8853d0a66))) (q (q (w 0x1ed427c828d00e6 0x1dc43cb87bf0c36 0x134c05083fa851b 0xfc02080f90366) (w 0x1c1c38c859506aa 0x1c3438886d50e8a 0x2a2423c8903076e 0x2a54310833500e6)) (q (w 0x23da154ca910a36 0x1c1c2b38355167e 0x3fc38687110e76 0x1eca167c539076e) (w 0x1cc48182cf0276 0xaa43de89051a22 0x1e5c14684fb1522 0x1efc28d80290ee2)))))) (q (q (q (q (q (w 0xaa63068b68851b 0x31ea167c0250239 0x12d433f85ab0882 0xd1c48d80a30f66) (w 0x1e5c1468d530f76 0x3b42d543638ee2 0x354c25a867f06ff 0x132464d43fb851a)) (q (w 0x354c1b183fb08a2 0xd8e1468ab9051a 0xd8a1fdc6551ab5 0xc446a9828d0992) (w 0xb4102428d851a 0xd8e2b78cf102c6 0x120426b83950c81 0x36e34180da88d3))) (q (q (w 0x36c445845102e9 0x41423f87bd15ae 0xa3c3b7861d0f1a 0xa343db82fd099a) (w 0x2d7457d87bc82eb 0x5d424b84e108fe 0xd8451f41759aa6 0x4c404b808f0903)) (q (w 0x1d4c01487b101da 0x136426e849707ea 0xbf4266828d02ea 0x11440458d6482eb) (w 0xbf4266828d0262 0x1eea045c0ed0c3a 0x135c3df83f31af2 0x22c24b84c909c2)))) (q (q (q (w 0x32cc3db45479aa6 0x5d42a384d1051a 0x177c22883ca8acf 0x13243df897d0b0a) (w 0x159c3d880ed0116 0xa343db82fd099a 0x5d60ba854709a2 0x22c270847f1ae9)) (q (w 0x151c0ba87bb1aa6 0x2b408a891c8117 0x295a056c76f0156 0xcc45a04175845e) (w 0x6cc0bb82f48797 0x1cc190822f048a 0xbf421b80ed0f2e 0x1ec43d986870ede))) (q (q (w 0xf8217ac08b0052 0x160c44587bf05fe 0xa3417a808b0f66 0x2efc1738c8887c3) (w 0x14a40bb8c1d0f7e 0x22c3d9813b0f7a 0x1edc17a8d530f76 0x16fa21bc3e1051a)) (q (w 0x10dc23584e19282 0xbd43dd83e10f6e 0x21943df4437851a 0x1ef421b82e705fe) (w 0xf8404587b30276 0x10de62d8a5e87c3 0x306c60187ff0ea6 0x19bc2d585ef0c66))))) (q (q (q (q (w 0x19fc25784bd130a 0x152418687bf05fe 0x1ed41f082bb0f2e 0x1edc3b78d53107e) (w 0x22c3d9813b0f7a 0x22e14682f50f76 0x22c3b782bf133d 0x24c5e7428d8d06)) (q (w 0x126c04587ad0e22 0xfa41e542f5869e 0x2bc45a182f4861b 0x11fc1a784a10936) (w 0xbd423f8a2885eb 0x1884322864103f2 0x16c414687bd08fe 0xa363d983fb0f7e))) (q (q (w 0x18e434489b119ad 0xbd63d986550ede 0x2d041aa8337124d 0x1c1c2c2891b00e6) (w 0x1eb45828c510d86 0x126c5cd80291522 0xc3404583f309ae 0x35040fb8a568797)) (q (w 0x16342c5887d046e 0x11dc26881ad14f6 0x18341e5847508fa 0x1ed43d682f50f7a) (w 0x1eec1f9808b1522 0xbd63d98797051a 0xb4631482e905a1 0xbd604582bf05e9)))) (q (q (q (w 0x137425089131509 0x1eb41f982f516ba 0x22c3d9828d0f76 0xf2e119897485eb) (w 0xfcc23f8b8909ad 0xfee4b584d687c3 0xf841fd83bd1235 0xfcc23f84d70052)) (q (w 0xfee2af8d4087c3 0x28f43de882707c1 0x1eec6a982f50f7e 0xa363cb87b3051a) (w 0xeaa17ac17f1aad 0x22c3d6847f05d6 0x14c459e850e87c3 0x160c445861909f2))) (q (q (w 0x19842f0893c88d7 0x13ec306846b18a2 0x1eec1f987bd1146 0xa6401e840c8a8f) (w 0x2e6c21485e9052e 0x159e04587ad0f66 0x1b84509809d0475 0x32e464086d30662)) (q (w 0x197453385bb03e6 0xfcc26e84d70936 0x344c26e45ab9736 0x112c2a18bc307b6) (w 0x1eec34187b30f6a 0x56a225c28d0f7a 0x2b043248b4303ee 0xa340d285ab0896)))))))) (q (q (q (q (q (q (q (w 0x1eb417582e905ce 0x159c3d983e10116 0xf8624d886a82b7 0x1ef42aa856b1a9d) (w 0x11fc3de8c1308fe 0x112e3d9815b08ea 0x16a43de8069164d 0x24b4509803b085e)) (q (w 0x11fc22587bb07e6 0x146c2b3c7b302b6 0x112c3da8545120a 0xbac0f98c808b53) (w 0x314c2df8b770b76 0x13ec29f85ab9116 0x56c23f847d0b52 0xfcc04587ad051a))) (q (q (w 0x16a63d9844b0f76 0x22c3d6851b0b55 0x299a2d5c7bb07e6 0x1554640846b03e6) (w 0x183427d87bb07e6 0x1eb417582e90f7a 0xd5c67645b98116 0x160c23585310aee)) (q (w 0xfcc46685b90b76 0x18643de860d0f76 0x13ec2d587b709f2 0x2f1c311811888d7) (w 0x33b419780c30212 0xd1c1ab800506d6 0x15dc2c185310a66 0x11ac4e6854718a2)))) (q (q (q (w 0x186463c84f90866 0x13ec30685ab0f6e 0x11fc3de847708fa 0xfcc146815b08ea) (w 0x16a43d9844b0f76 0x273428d8a04800b 0x1eec04587ad18a6 0xbac4d485668213)) (q (w 0x284c01d810905d2 0x143da8905125a 0x11dc22587bb07e6 0x1eb4217815b08fa) (w 0x166a987b30116 0x143df8ceb0519 0x1a343ba41098f76 0x1ec4002883282b7))) (q (q (w 0x138c0ad44338052 0xc141288a7f02b7 0x4cc4d583db0ea6 0x11fc1ce84c909ae) (w 0xa343d984330f7a 0xa43d880050f7e 0x10cc50b87bc8897 0x11fc1b2446b8f66)) (q (w 0x11ac26984330f7a 0x1ec21b2c7b30896 0x112c24b802902b6 0x8143fa811a82b7) (w 0x20408a80ad012a 0x56c03b816914fe 0xd942aa85570f6a 0x94423589ab060a))))) (q (q (q (q (w 0xa343b789950ea6 0x1ef423f80050f7e 0x1ecc01487b10866 0xd1c6a240058212) (w 0x4264968cbf015b 0x56e002843f1aa5 0x12146c06906e1 0x354c00284b71a7e)) (q (w 0x10ce41e800486cb 0x10fe00286871a95 0xcc419b8cc10e21 0x1e2404587ad00de) (w 0xdc41b7843f0f7a 0x1d4c229806f0866 0xf6c2048403170e 0xd966ad800506ca))) (q (q (w 0x1034219c0d913ed 0xd942488004887f 0x94c69885d88897 0x267c47082bf0aaa) (w 0x1a1c3b7844b0f7a 0x11d46ad808b000a 0x121b2c365022a 0x21b415f444b90aa)) (q (w 0x2354190831f0c66 0x112c3df446b860a 0x1dbc2354115822a 0x1854002811509ca) (w 0x45604587bf1aa6 0x10321c2c3851651 0x33b41da80f700be 0x4542768475091e)))) (q (q (q (w 0x354c25a8615070a 0x112e1b287bf000a 0x19bc41c853f021d 0x168c1ab88c70a76) (w 0x2272087c4f90c2a 0x1efc6a984b5022a 0x43c2254115800a 0x1ed4247848919da)) (q (w 0x185425a89fd12a6 0x1efc0028d530cfe 0x45423a808b0f5a 0x1a8a087c3650f76) (w 0x193c3da8555066a 0xb9c1148491196e 0x1ef4380867702b6 0x22c3d6876f021e))) (q (q (w 0x43e6a987bf000a 0x26208ac3050f7d 0x13b40988acf009a 0xf3c676848f172a) (w 0x19bc3008631089a 0x1425a81150cda 0x34c3df8d530c2a 0x143df867f021e)) (q (w 0x16fc0f986de8133 0x2de43d2410f8b76 0x1462b82e702ae 0x22c3d680990f76) (w 0x6ec192411586ca 0x126430c85310a76 0x1d4c2c1888b045e 0xf6c56785bb0b82)))))) (q (q (q (q (q (w 0x155425b88cd09da 0x124434281571a3e 0x26400287bd1aa6 0x35fa0adc3650f76) (w 0x6ee1b287bb0a7e 0x25d403f85b51949 0x5dc0dd87970a6a 0x113430285310a76)) (q (w 0x160c06980d901aa 0x22c3d686190b16 0x2640ad83650f76 0x6ec4fc87b48453) (w 0x8a465e879703b6 0x160c0ad83650f76 0x354c00284b70c32 0xd940ed87ba8377))) (q (q (w 0x15541da85d08453 0x14fc0b485111ab2 0x112c65e87968897 0x1d3c22180d30c0a) (w 0x13343b784451026 0xa431084390caa 0x125c11487b50c32 0x354c1b287bb10be)) (q (w 0x56c04c81bb000a 0x2542d68c8a8897 0x1ffc0988753012e 0x22c32a85f3087a) (w 0x18641b287bb0132 0x113221ec1a509f2 0xb9c003843d1a4e 0x112c11487b50c32)))) (q (q (q (w 0x219442f84971aa6 0x126604c815b0376 0x17cc21e87ff17d9 0x1264271844d0262) (w 0x8a43da861905ce 0xd943dd885f092e 0x2640dd88651aa6 0xeaa21ec44b02b6)) (q (w 0xed4427844b88f6 0x10f43cb853f1ab2 0x186411487b509f2 0x195426680291aa6) (w 0x219417586210872 0xd943dd885f000a 0x1eb40dd815b0132 0xbac22541bb8116))) (q (q (w 0x26404587ad0453 0x3dc04e80f4887b 0xa5436986e10476 0x1ac464685290abe) (w 0x10f4427878918e6 0xba4175885f0052 0x1edc44588650872 0x133404587ad0376)) (q (w 0x18841b287bb000a 0x1ec20adc09902b6 0x1eb40ad83470122 0x133461340918116) (w 0xd943dd858b000a 0x264187842f1046 0x246048815b068e 0x16342af8a61069d))))) (q (q (q (q (w 0xd943dd80990b16 0x10f609a89128377 0x112e35e81f113b6 0x32c4652837910fa) (w 0x162c2c684cd0376 0xd943dd808b0f5a 0xd1c04c830f000a 0x24432e82e902b6)) (q (w 0x24604c808b0f5a 0x22c3d6822910c9 0x2c920ddc0910132 0x157c36986e100e6) (w 0x209463986b106de 0x217c01481bb109e 0x219421c82e905d6 0x22c3d686210122))) (q (q (w 0x1eec04c8005099a 0x2460ad834706ca 0x2b3c0b488911149 0x1e5c3a9860d178e) (w 0x28c037832f120a 0x13b41ed836f06d6 0x266c1ae8347096e 0x1a146a9815b06ae)) (q (w 0x1604887bd000a 0xa5404881150f79 0x14a429185df0cc2 0xd1c00287b71116) (w 0x1eb41b2809902b6 0x2edc08b40058116 0x1f60bc807c8117 0x1f7a048cc090fcd)))) (q (q (q (w 0x26611782571292 0x243208ac8630009 0x14f4064415b872e 0x92c19041bb89f2) (w 0xd9601487e48453 0x2b4a1cbc7810bf5 0x2b4a24cc4b10976 0x2ca271c4c70982)) (q (w 0x1cc4021804f045a 0x13962718364809f 0x13c5694547810a 0x4c408381031456) (w 0x204042812f09ce 0x1e0404185fb0a8e 0x18d413989b8809f 0x23c56981eb0e62))) (q (q (w 0x17ec0278097012a 0x20404280830f02 0x9ce0ad887c809f 0x1884430814911f1) (w 0xc1417e88050f8e 0x11d424588030496 0x151e0668005009e 0xf0443e835315e1)) (q (w 0x282a2b3c8230cc2 0x1e0456983970a8e 0x8121cbc0970206 0x28ac1d687c71986) (w 0x17ec17b8a0b05fa 0x151e002804f0f02 0x45c08180cd072e 0x4aa1cbc103009e))))))) (q (q (q (q (q (q (w 0x45c066854709ca 0x314081804f072e 0x210c3f2412b809e 0x2bc441284d6872f) (w 0x105434489250b62 0xe5c26488050852 0x125c1908a1f05be 0x200c3f88ad3071e)) (q (w 0xb7c4a78924872f 0x3012272c415143e 0x10a22a3c82916f6 0x26e4319880509ca) (w 0x200c1cb8a2b0582 0x21c41c784930fe2 0x30424b809715a6 0x4a423a8463000a))) (q (q (w 0x46c4248117025a 0x1e04081812b018a 0xfcc61f40c1809e 0x15f2095c497018b) (w 0x10141d980d10406 0xd1409587f1091e 0x18e413b80c1009e 0x32443f842038b62)) (q (w 0x2c2101c2030932 0x1fc4204839784ae 0x13c10188011922 0x80e0608731011e) (w 0x124c13b804f084d 0xa43f280c109c6 0x80e1018803084f 0x4ac4008407072d)))) (q (q (q (w 0x12dc3f8808f009e 0x80c20987e509c6 0x109c40180c10e62 0x92c2fd84e68183) (w 0x20844be412b9456 0xe5e132866a8407 0x33521c2c4bf0709 0x16ba209c5f50bde)) (q (w 0xc542fd83010ade 0x12662e38d00884f 0x2182271c0931609 0xba406a80d90d3e) (w 0x13960bf88cf174a 0x862239c4b108e5 0x8542c981851246 0x3604049418585d6))) (q (q (w 0x86654082188afb 0x32422d4c2dd14dd 0x83c62f45ab8822 0x16be14d829912ee) (w 0x210414d820f1891 0x130409845b984ba 0x4b41ea81288b8f 0xade15b80048253)) (q (w 0x39e07780e70501 0x2f5a077ca610851 0x2bc21eac555065e 0x10a4216815b082a) (w 0x191447e81f902a6 0x122e8c621124a 0x2c3c43e45d99136 0x18d656480048c47))))) (q (q (q (q (w 0x1a0c29e856b0bb9 0x19ae07687088bbb 0xb7c65881f704fd 0x1a8e01487e28cef) (w 0x256a36ac4a31045 0x76459885ad07ae 0x1c0602881308dbf 0x2a384c3bd12d5)) (q (w 0x242c21543418682 0x1c663e3890b11a2 0x1d243a2c0eb06b1 0xd5c263844c8ea7) (w 0xe00180048edf 0x1dc624784890015 0x1d3a3bac0d30845 0x25a431147818992))) (q (q (w 0x1e5e3478b1a8c47 0xa723d2c8830b81 0x27b21cbc299072e 0xc4c09747ad85be) (w 0x4fc37c4313812a 0x21c4194413f8626 0x4447243138ee2 0x123c43884890ee3)) (q (w 0x10c621887e48f63 0x213a3b8c0150ee1 0x131446047b38c4e 0x162c43545a38b46) (w 0x1ede56d89568f6b 0x1eee24584930ee1 0x32ba3dec4b70fc9 0x1efe2de85c10726)))) (q (q (q (w 0x31da3fac3fd18cd 0x33ea409c751126e 0x1932410c41f0982 0xdc22bfc64f0afe) (w 0xbdc4dc4833926e 0x126c62842f784d6 0x20e61f98b9b09ae 0x2b1241eca3d05b5)) (q (w 0x1e9c41fc6150ed6 0x212612b8bd09087 0x1a32421c4c91085 0x1a3618284c901ca) (w 0xc6c08e80bd057d 0x33bc4b54863923a 0x21c60128b89016a 0xa2c1d6860703cd))) (q (q (w 0x22c15f861102e2 0x1e8443183a110e2 0x10bc147876b155e 0xc1423f84d70112) (w 0x16c41c7868d0e5e 0x210c1f9883d0f52 0x26543a840898f56 0x20f43d4847f0112)) (q (w 0x28fa044c7ab1086 0x13240758131009a 0x1eac2668089060a 0x2e0c49a82be809b) (w 0xf2433985ef0c06 0x139c09588990162 0x1d5c3a880970102 0x34c26286150ed6)))))) (q (q (q (q (q (w 0x1cac075868d0e5e 0x319c2d8828f060a 0x24c432940899086 0x249400285e90abe) (w 0x20408b80bd1922 0x3ac097872f1062 0x19cc23a868d01a6 0xc1449784c3020e)) (q (w 0x22420f8631097e 0x185441e87a9009a 0xb6c3d588430b62 0x2261228abc809b) (w 0x2112045c965119d 0x132407684510b56 0x1ea2058c799099a 0x13416d80b1107a))) (q (q (w 0x166c3ce404d8f56 0x13b43d88029079e 0x4ae0e485be8163 0x19bc2c180b107b6) (w 0x19fc4c384bd0c02 0x16c43d5861705fe 0x1ec2058c04d0f3e 0x19fc27788551796)) (q (w 0x4aa0e4c305097a 0x19fc182866f0b06 0x1eac026879f097a 0x180c0fd828a8257) (w 0x11ac0f581110bde 0x4bc6a686151526 0xc0c1eb879d09ce 0xf6c27687b10052)))) (q (q (q (w 0x12f4182866f0256 0x1e7c33f876b0162 0x2c62d887ab009a 0xa43ce84b5107d) (w 0x1e9c3d5804d0f3e 0x2334633404d8162 0x16c469b88ad0ae2 0x44660a8cda8163)) (q (w 0x140c37888fd05c1 0x7e40ad8af10dd6 0x301422c412b885a 0x140413e41e79046) (w 0x120fdc5e70bca 0xb2c3d48b0704f6 0x18a45b38663153a 0x1e6413c8149009a))) (q (q (w 0x32e46028b6704be 0x162c2d984d708ee 0x134331865f0b1a 0x2874181c55b0ab2) (w 0x163455485be875b 0x156c1d6843b08b3 0xfcc02683030c52 0xc0c0ab879e8607)) (q (w 0xc0e2ab85550f52 0x11fc24b81090cad 0x126c25083f309ba 0x2dc05c80d315c2) (w 0x24c3cc861d1ada 0x3d458280fb00d2 0x319a1d6c65512c6 0x2bbc05a840717ba))))) (q (q (q (q (w 0x20c1d687a7049e 0x24c3cc861d0956 0x15c034893701a6 0x13343b580fb01ea) (w 0x2c1432a8963092e 0x2cc550807a849f 0x2ac0238d66875b 0x11ae1e8808312b6)) (q (w 0xeb61e88d670759 0x101c2cb85fb08d9 0xeb402380510166 0xf44409825708d6) (w 0xeb2059c3470ed6 0xf44117813100a2 0x80c24b881314ce 0x148c2ef866105ce))) (q (q (w 0x2cc3d38585068e 0x1cba059c04d0f46 0x47408d80bf005e 0x319c2bb80850a2e) (w 0x11fc3d488cd0c1a 0xbe1f984d708ea 0x284421484d1049d 0x1e8427c802f0942)) (q (w 0xcbc198833700be 0xfcc1b5836f125a 0x134014879d1026 0x153c57c88e0805f) (w 0x126c310847f061e 0xec44e440bf8942 0x1e8405f87a90c1a 0x10b2101c7a7009a)))) (q (q (q (w 0x80c19a836b099e 0x93e5088cbe8407 0xdac02f83dd07d2 0xeb619a8a71169e) (w 0x2422058c0b116bd 0x1ea442f88e10b06 0x2c426b83db0bba 0x80c1d687a10a7a)) (q (w 0xd7401787a704ae 0x1dac014879d06ae 0xd1c02680b31026 0x78c18080da805f) (w 0x1cfc2ca40b18d3a 0x2ce1ee84cf0db2 0x12cc1fe84911a7d 0xeb626485a08407))) (q (q (w 0x118c235c4c718cd 0x9b6136800488c7 0x1fd2236c5ef1401 0x130e3438d3f188a) (w 0x139e2c68a750b7d 0x20ba277c6831849 0x7dc4f34501869a 0x168629f89208b2f)) (q (w 0x16ae0ad83eb06e1 0x120b5c16b0009 0xa14002416182c2 0xace1598004850b) (w 0x12145c28b0009 0x9dc06842838506 0x33e067800481a3 0x12066c0cd0009))))))))) (q (q (q (q (q (q (q (q (w 0x184400245dd8c1e 0xaf615e80048c1f 0x120b2c1650009 0x9a400242b98572) (w 0x9ae135800484d3 0x120b3c1670009 0x5c4002416d82da 0xafe13b82be82e3)) (q (w 0x120b9c27702e5 0x22d40024611921e 0x31e13b80c68caf 0x12346c9c50009) (w 0x273c002469d937a 0x1fd653580048de3 0x12409ca4f0009 0x2b54002482f928e))) (q (q (w 0x20f642980049063 0x1241fc8ab0009 0x2214002484396ea 0x2156534800490a7) (w 0x12438cbc50009 0x19d400248839956 0x221646c80048ceb 0x1237cc6f90009)) (q (w 0x338c002485b90b6 0x12602480049117 0x12448cab50009 0x2204002418f831e) (w 0xbbe17780049103 0x1225cc4b90009 0xb54002489b93c2 0xebe1d7800485ab)))) (q (q (q (w 0x121adc27706b5 0x2f400240c98192 0xa1e1438004817b 0x12184c3090009) (w 0xab4002400d801a 0x22765078004855b 0x1262455c8b10009 0x6ec002427784ee)) (q (w 0x4fe09f80048377 0x1217bc2f70009 0x6c49940058b42 0x8e40da401d803a) (w 0x126606c8806836b 0x13ac2d0c4b1120d 0x113c24886850f16 0x201c2278944900f))) (q (q (w 0xd2431148078d0a 0x18842ab8c73194a 0xd243c787ea8693 0x201c589877b152a) (w 0x2094545434985b2 0x159a456cc710c7e 0x2a5443e45679712 0x84c1e08b890fca)) (q (w 0x233c330882306c6 0x94c19082e70bf6 0xd8e310877b0d0e 0xd4c5df80d903d1) (w 0x22c63108841119e 0x27404f887b0845 0x3d407b813500b2 0x84456842c80b3))))) (q (q (q (q (w 0x1acc36680590126 0x22c417586950dae 0x69426683630fd6 0x194c16f82dd04ba) (w 0x1f0c43088071626 0x34c25e87d880b3 0x94c1248931013b 0xb6433f83050642)) (q (w 0x97432982df00b2 0x1663e188071626 0x183c0b386f10a2d 0x10b43f28555065e) (w 0x213a04fca9b11c2 0x198441183638782 0x7c44ed46cd8c42 0x247c3ac863f194e))) (q (q (w 0x11ec24186cd05ce 0x334c3f584cd013e 0x2c4c3bd888b05b2 0x16415e87c3100e) (w 0x21b408a87e5134a 0x120c36682e70636 0x334c3f5809f08f6 0x222c15e82d90c42)) (q (w 0x2c4c3bd84cd00b2 0x281c09a4059900e 0x1ae432181f50f6e 0x30145f886eb10d6) (w 0xbac241847b0c42 0x1e24051409f85d2 0x27e04f8115904a 0x241c201844f1345)))) (q (q (q (w 0x1a1c5fc84bb0962 0x1e74266809f0fd6 0x201c589847500b2 0x11ec24186cd0f86) (w 0x27e4038b13099a 0x1b32258c15b0859 0x27c26684b11712 0x201c58986211046)) (q (w 0x12ee15f831e8963 0x12c41738ca70d0e 0x7e402c87c30fd6 0x188404f864511c2) (w 0x2382258c8071626 0x188404f8645078e 0xf1e3e188071626 0x218420b80610d3d))) (q (q (w 0x1e241b740618852 0x544660469f904a 0x1b5c1e3806110c2 0x7e43e182eb05d2) (w 0x1643ce86210c8a 0x201c589809f11c2 0x188416e856680c3 0x31021e3c82303f2)) (q (w 0xf1c0db8c1502fa 0x18433083530b16 0x23842588a9b0aba 0x2c4c310809f0c8a) (w 0x1643ce87c3100e 0x145c0b6809c80c3 0x19fc30788db09f2 0x27c19a87e4813f)))))) (q (q (q (q (q (w 0x155403082d9065e 0x5dc0bf87e7085a 0xb744bb8c151546 0x201c58981d103aa) (w 0x27e02c879d0f86 0x1f0c0bc81f919b6 0x24a0dbc0590f3a 0x1b5c0db886102a2)) (q (w 0x1f0c02c879d02f2 0x336a0dbc09f03f2 0x1f0c0bc81b71082 0x7e404f80590f3a) (w 0x27c47d8296813f 0x5fc048409f8f86 0x1904606861f052e 0x1f0c4038b13013e))) (q (q (w 0x18416c80590f3a 0x1844a182d88123 0x1ec2048c09108ea 0xc2c4a183d70112) (w 0x12f418281310cde 0x18416c867f0ef6 0xed4029408981a6 0x158c1bc87eb0fca)) (q (w 0x19c1cb869b0abe 0x5fc23d84830fce 0x1914321826502fa 0x22441d8299053a) (w 0x1f0c4038b130122 0x18416c80590f3a 0x3d435b898c80a7 0x19c20b869101ee)))) (q (q (q (w 0x1b7416680ba8113 0x2242f587130d36 0x19c32189a50abe 0x18ec5118a488113) (w 0x27c43f580890c3e 0x5fc10782910fce 0x8bc173877b02fa 0x2464d28cc48113)) (q (w 0x91404fc6331371 0x1afc02e868a836f 0x6dc3f580910366 0x96c2f182650c86) (w 0x8bc03380890536 0x2c4c3bd84cd0642 0x1643ce87c3100e 0xb9c03082d90cfe))) (q (q (w 0x201c5898d6900a6 0x2e4a044c7c30ca6 0x1c3c0a88693175e 0xb7c36b8abf10c2) (w 0x2db466d409182fe 0x1e74190822f0586 0x19fc02982e700b2 0x83c048806105b2)) (q (w 0x1e743e188071626 0x14c04482c300b2 0x7d43458a9e8123 0x19c0d981af00ba) (w 0x24414d825d04ca 0x2241618321045e 0x19fc02c879d0f86 0x14c173806105b2))))) (q (q (q (q (w 0x6cc114894880bb 0x1643ce85b1013a 0x8bc3e1805d052a 0x19fc02982e70642) (w 0x1f9a02ec06105b2 0x1fac033c9f10132 0x1f0c3bd832100ba 0xb6433f80590f3a)) (q (w 0x14e02982e700c2 0xf441584750819 0x16fc1ed8975089e 0xbfc33f8ba30b06) (w 0x1761ef85be80b3 0x16402e83bb0e2d 0x14c674879d045e 0x14c17f867f0642))) (q (q (w 0x123c201882a80b3 0x1fac2cf8907089e 0x19fc17f84af00b2 0x100c2d0405980a6) (w 0x1a1c5fc84f10f16 0x122459785d080bb 0x1e7402e8475091e 0x1fac3438851089e)) (q (w 0x201c58980530ef6 0x105442781e680c3 0x1ec43228429076a 0x16c431084cd08ea) (w 0x11ec0f34089904e 0x1e2401f840d0fae 0xf6c24b84e706de 0x113c04484f109d6)))) (q (q (q (w 0x1e74310882700e6 0x2c4c029877b10a2 0x16416c8061100e 0x24661389ca80b3) (w 0xc6c15785f50381 0x26627c861b1a16 0x1d6464e835b0c79 0x11cc3ff853b120e)) (q (w 0x180c2fa8609053e 0x13e430d81a50b62 0x16d46528622813b 0x27415a81770366) (w 0xcbc5ce80990632 0xb9c2c1858d0a6a 0x186c613882310be 0x16404480910fce))) (q (q (w 0x13340398cbd01a6 0x113c2d880530ef6 0x18840ed87e5104e 0x1664038b130cee) (w 0x13e454387691815 0x2443f340898a7e 0x1643ce82bb0112 0x209c2d88053099a)) (q (w 0x201c58981db0fca 0xb9c4a640598caa 0x28c432822f0f3a 0x20943c4858b0832) (w 0x14c4038b1300b2 0x1640e482d880b3 0x144a02cc44f0b62 0xdbc2f881770d4a))))))) (q (q (q (q (q (q (w 0xcbc0a485550b7e 0x276c1fb87ff0366 0x8e403889ad036a 0xdba048c1a50b62) (w 0x188a04cc1b3134e 0x2763108ca518e6 0x2742da8a3110c9 0xa120dac22f14ea)) (q (w 0xadc134860f14b6 0x1f9416a894100a6 0x1dec02c82b703b6 0x16602988071626) (w 0x2c4c0ed885b0fc9 0x14c02c879d100e 0x188415d81b4836f 0xfdc48f8758836b))) (q (q (w 0x16145df85bf05ce 0x1f9404487e7036a 0x6dc67482d90692 0x209c02c879d0576) (w 0x16c402988071626 0x2260a5827e80b3 0x38e07480e30e85 0x12bc2cf848f120d)) (q (w 0x18416c805d05fe 0x1fac3438891089e 0x14e3bd805300b2 0x2a0c1618a75110d) (w 0x21946588c730b7a 0x166310843910be 0x30ea02ec26b0515 0x19a2030ccaf02a2)))) (q (q (q (w 0x3a630a8631097e 0xe9c30189c10515 0x1a0c43b89c313ba 0x6c1b641b58c1e) (w 0x21840fa8b390042 0x18a42c9825d0ca6 0x10b41c980a4836f 0x7c0468135047a)) (q (w 0x1af46c080210036 0x1cb434786e50d2e 0x129c0fa87250e4e 0x194c13e8415109e) (w 0x147c0db85eb0cc6 0x320c3a081870a42 0x16442c2825d119e 0x19ac152401f8b26))) (q (q (w 0x187415d8c470cce 0x1ea2046c4b701da 0x1fe43e7808d12ea 0x25d43cc408d9626) (w 0x25d43cf40a58276 0x206c17d40a5814a 0x1f1430e80ed0576 0x1d520c3c77d0fc6)) (q (w 0x94c12887cd179a 0x61c09d86850642 0x85c0468029014a 0x81c175820b041e) (w 0xf7c6bd408d85ce 0xdb41b5847b082e 0x1132052c42d0856 0x2d5a0c3c44909be))))) (q (q (q (q (w 0x14c3f141b78296 0x139c1f041c188fe 0x23845cd84d70393 0x18841f9884705ba) (w 0x83e341899e83cf 0x84e1098217119d 0x85e0eb86fb05e1 0x8a611982130b7d)) (q (w 0x2af211ec67d063d 0x33ac3f5429193e2 0x1f0c3bd80668537 0x1fac14d8abd0f3a) (w 0x914137809e80cf 0x1fac17f877b157a 0x47c065406780ce 0x9ec0a581510bce))) (q (q (w 0x8cc108409f84fe 0x84643087ce8197 0x27a2137c1330eb1 0x5ac145429b80a2) (w 0xad632a804c853f 0x1a54570849d1145 0x2e6c39b873b15e2 0x19821a4c63f0aca)) (q (w 0x1304235435b8426 0xeee01783d88727 0x1e7c43985851951 0x18344be861f1792) (w 0x34221e3c9cb0f52 0x80e40e89d30406 0xb6c25983fd1a7d 0x17ac05b8d8487af)))) (q (q (q (w 0xd4428e8a1100fe 0xdc41b783370662 0x1024633893708a6 0x34fa1ecc3db0806) (w 0x16441eb83d9096e 0x80c3d4862110be 0x80e1e387a705b6 0xd221ecc9c90f4d)) (q (w 0x238423482c303f2 0x1884411854f08fe 0xd244e487a88693 0xf1c3d382030f3e) (w 0x319a101c04d09f6 0x298422d43c78aee 0x10e662c83e190fa 0x2d9c31f8a5d0f69))) (q (q (w 0x16342c5809d0872 0x10e642f88270cee 0x3421c813b0f51 0x183410e444f8f46) (w 0x1dac15f84390f52 0x1e9210ec203089e 0x13b4331855507b6 0x2f24342861f0c9e)) (q (w 0x17040f88a608873 0x1af421e445b91c2 0x329422d837907ee 0x209c175858b074a) (w 0x10e43d4882310be 0xb6c25b81ad099a 0x1ea430f8bc8874b 0x1ea221ec8230cc6)))))) (q (q (q (q (q (w 0x116e30f86211792 0xf86658855f07c1 0x162c21c87a9104e 0x10f4175845b0cbe) (w 0x12dc10e860f074a 0x1eac2278799035a 0x80c3d382db056a 0x204067811c843b)) (q (w 0xe4c44b8ba6874b 0xe94397874f01d6 0x10e6306876b0fea 0x194408d8123112d) (w 0x18341c98577010a 0xe4e4cc88628247 0x3b407580810f32 0x48c222874f01a6))) (q (q (w 0x1d4423f87a90872 0xfcc47a802f09ae 0xb6c10e879f08a2 0x80c3d1876b0f4e) (w 0x13210ec9c90247 0x1e7221ec4fb0692 0x8a227c029096e 0x160c29885330882)) (q (w 0x1024411885f05ce 0x13434384eb09da 0x117c227861909f2 0x10f43cf80290f3a) (w 0x14f410e87a90b62 0x8e10187a30246 0x24f42f48bdb0261 0x8943cc8c1510fa)))) (q (q (q (w 0x7e410381390602 0x11fc47086210a9e 0x4aa091c177009a 0x238400681e705ba) (w 0x134310854f08fe 0x14cc0918d488257 0x3012091c12b09f2 0x48c2c18865117e)) (q (w 0x153c0fc812b0f32 0x188424d84a111c2 0x125c3d4847f009a 0x21fa091c6190046) (w 0x16ec6288555071e 0x126c25087a707e6 0x8c27d804d1392 0x13e42c1860d0c72))) (q (q (w 0x11443a7412b8246 0x1dac28785110066 0x8c27c860d092e 0x1e62101c4cd0246) (w 0x7ac32e8139052e 0x18b44108ca904b6 0x15ac63387a70186 0x80c2aa85790aee)) (q (w 0x14cc1ab8177009a 0x48c306812b0a62 0x186427c80230ed6 0x319c3168bc88247) (w 0x32941b1412b8aee 0x4ac3d4830f00b2 0x15543cf842f0046 0x272095c04d0f4e))))) (q (q (q (q (w 0x27618780590b1a 0x4aa101c3df0b75 0x14c41ab83470246 0x7aa095c61909f2) (w 0x186427c813911ae 0x87630184728273 0x8743058471025d 0x4e40d08223044a)) (q (w 0x15bc2b68c67083e 0x8c24b876b0256 0xd5c62781230f3e 0x186427c85330a62) (w 0xfdc02b80ae8257 0x8943d3836b06da 0x313c0d085d70436 0x2be29883470a66))) (q (q (w 0x346c05789330019 0xcbc01681490066 0x13e4095850f0a22 0x21d447e40af8c32) (w 0x4ac1ea80a48257 0x209c15a87ab013a 0x33fc12240a58f4e 0x1f741508c670642)) (q (w 0x1dac05286870f1e 0x48c3cf8023092e 0x14c41ab83470a66 0x18343d4861909f2) (w 0x254209cc0af0c1e 0x684111822512be 0x2bc30781390f32 0x125c627853302ee)))) (q (q (q (w 0x2be30c84f90046 0x105405283bd094d 0x1c942398b930986 0xbac36b86d30e1e) (w 0x13ec3cc8b771192 0x146c2178023092e 0x17cc2f781230f3e 0x160c43286210c1e)) (q (w 0x4e630687a9015e 0x4e42cd8b591629 0x8c24b886505ce 0x17d42f980af0b06) (w 0x4e6026860d0f52 0x1e9c05288271975 0xc82052c0231712 0xb9c052868704ee))) (q (q (w 0x13e4217804d10ca 0x2bc2c181230f3e 0x52449940a58272 0x86e2878511065e) (w 0x86c2aa8be30b75 0x1ea45f387a71712 0x13e42178023014a 0x2bc2c181230f3e)) (q (w 0x169c1e340a58272 0x2f24177864f0c5a 0x13e43b5818f0d0a 0x4e405781230f3e) (w 0xd5c461418f814a 0x2aea10ec61908be 0x4c4287851101ca 0x1641ae822b0aaa)))))))) (q (q (q (q (q (q (w 0x13e43d388c30b5a 0x160c43282e70c32 0x87632a821d0f52 0x8743438bc109d9) (w 0x8c24b886505ce 0x2bc2c181230f3e 0x1ea4052800d0272 0x166a052c04d031e)) (q (w 0x2be0f08609005e 0x1e7c057852d147d 0x155463940af892e 0x2e24197884f0a2e) (w 0x17cc208816f0856 0x66c226832b0fc2 0x125c3b5852d033e 0x1e9c30c84f9085e))) (q (q (w 0x1f02091c4cd0a7a 0xd5c04e872f0682 0x166c0a4834706ba 0x96c2fa860904fa) (w 0x40c083812303c2 0x209c27c84970f1a 0x1ea4310853d0f4e 0x3b4057800d0276)) (q (w 0x3602680a50046 0x13b43168c5b1b09 0x8c24b86851792 0xe4c21c409d8c1a) (w 0xbc3ab87510102 0x1dac04e879f08a2 0x343cc80a50a7a 0x4740a382d6813b)))) (q (q (q (w 0x48e0b8860f019e 0x7a209cc9890859 0x232417582e90866 0x1ea4091884112a2) (w 0x394075872f013a 0x29429e84f90a36 0x34c0068799009a 0x238423f86cc813b)) (q (w 0x10bc66d855f194a 0x98c3108353104e 0x343cc826307c2 0xd4c01188650782) (w 0x1e9c02688270c42 0x1b62072c0a50a7a 0x62c3658715026e 0x4de14b8299007a))) (q (q (w 0xf0409b825d01c9 0x209c310886506a6 0x1e9c28d802309f6 0x1e6402680a50a7a) (w 0x2e2401140e5801a 0x2cac3428450828f 0xa2c28681710c9e 0xd405e416f8c1a)) (q (w 0x51c0b7842b00fe 0x17a413286610782 0x125c3b5825b0bc6 0x134052853d0046) (w 0x1ea404e800d0f32 0x37c206416f81ca 0x37e1f984a11896 0x28242bb835718cd))))) (q (q (q (q (w 0x1e7c3428bc90c9e 0x146c01180c301be 0x14f43d3861909f2 0x5dc07287a90c1a) (w 0x5bc14b8299007a 0x2940068799009a 0x182442a8a8e82df 0x8c24b816f0c06)) (q (w 0x3943d4809d0c32 0x37e06f88ce82df 0xf04633838f026d 0x2824330835306ae) (w 0x1e7c5e4845b0c5a 0x233c01e817701be 0x18340b7825d1082 0x8c27d80e50f52))) (q (q (w 0x29429e87a70a36 0x37e0068799009a 0x802072c6850975 0x21846208519066e) (w 0x10cc464825d0ca6 0x1b5c3878b93082e 0x3943d480591192 0x16c11d40e58f32)) (q (w 0x113443583470832 0x16e2af8411082a 0x18dc21081230655 0xd402d85eb04b6) (w 0x4b432a84f90ed6 0x394307809d092e 0x1b8430c82e70cb6 0x157c36b870f0da6)))) (q (q (q (w 0x1ea4011865d00b2 0xbac052853d0f4e 0x343cc80df05d2 0x16e28d84fb009a) (w 0x48e100838b1809 0xcdc3488417198d 0x1b5c387805b0246 0x1ea441380590abe)) (q (w 0x14f43d3851b09f6 0x8c32d865d014a 0x1e6406f82e905d6 0x224a02dc04d001a) (w 0x16c3428321043e 0x1dac09880e50c1e 0x1e9c28d849709f6 0xb9c04e80a50a7a))) (q (q (w 0xbac011865b0cba 0x1e6402680df05d2 0x1c145b5405b801a 0x31443698331013b) (w 0x32a4533886b03e6 0x1e7c1f9849b0942 0x197417582e900b6 0x134006879901be)) (q (w 0x146c052853d0f4e 0x36217802309f6 0x21ac628847d117d 0xfcc24d84a11952) (w 0x1b4a02dc7a30b0a 0x1c942df85bb03e6 0x10bc42784a707d6 0x8c02d8b890b0a)))))) (q (q (w 0x16e00687a309f6 0x1abc14a81010175 0x75c36b8c630d22 0x16ec0f980390cc2) (w 0xcdc2f385df0bca 0xf7c358852906de 0xddc1de820115ce 0x1e8c2c2802300b6)) (w 0x5b801a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1026874047126208553),(2,127008962322484),(5,119860593524869),(6,8523427207329189527592),(8,119860593524871),(10,119860593524883),(11,80273342496881),(14,3556843525),(15,314470321470442554620922732562),(17,1031445272221958184),(20,87),(22,1613965),(23,109412682047528),(24,1966243),(27,50582769991712),(36,139103321792564),(38,11275321384),(39,125354057506916),(41,15101247574),(42,7305658333200229924999),(44,572025879736991852),(45,4645216557839479576719239684669480),(46,1098981124422664244),(48,153824745646608909613974662776849695023122),(51,140202094755926),(62,247725470450524196),(63,405366852047486982),(68,32988905971753),(69,38083414068364931219423270),(70,572025328839942191),(72,1108011409998159889),(73,218256749289476),(76,609138438938087785239549386760),(78,14462706768234649600068),(79,4169428064408883765254),(81,5369282601),(84,89618654216292),(86,9076798001589942640711),(87,4726373433656767877088742688415784),(88,1139544862318362786),(89,2576168110887034298529327126028364),(94,131951395651636),(95,38388006963241044042047558),(96,8412719680051911360565),(97,76473634987712128990503090),(98,68727060832350),(99,100067571884085),(100,8892375604550803234868),(101,508963388110790697),(102,10000425012),(103,10000310324),(104,81923415244853),(107,10773348932546904498180),(109,1139543209628090530),(113,963870935705747542),(115,1080982120351064196),(116,1153061708313092311),(119,4612055356481678458924),(120,7248584802),(127,6510305348),(132,9076798001589942788176),(135,34156213048129349400985616),(136,2250750503562460364838),(137,572019281995743291),(138,69827377618985),(143,508963389318750249),(147,8228040575630760312968),(148,113812205420694),(149,68726792036388),(156,9003042556540749717596),(157,16980385975),(158,4575224926977527496780),(159,77077212084469148891095092),(163,1031445272221933608),(170,55531914207237),(171,16980476129),(173,68727664648261),(174,10773348923201055662084),(175,10773348927599370608644),(176,95119098552372),(178,92919806599220),(179,125905424130100),(181,95118829854772),(182,125905692565556),(184,125905155432500),(185,774711505958502453),(186,11878604836),(194,572013781216280623),(195,77682560721752317327098006),(196,628947897750361596845895303334),(197,10847144907794660253702),(198,88859811120683203371794438),(206,9076838540037728886919),(208,819750800968704134),(209,1035923583082487942),(214,69825297080375),(218,1139543212245155892),(219,490921499461754888),(220,884837),(221,1085494519158644788),(224,117656133541974),(228,21104030036377521703014940302641840186),(233,141295700902000),(235,220455974060076),(237,8389533797),(238,37480722248671019093557292),(239,6789226047682825166935),(240,118209782366374),(242,67627347927078),(243,4686036006804564705333),(244,30829748429675369062522886),(245,102266259734690),(253,6778806325),(257,62129789829199),(263,139104395657378),(264,1135007169977425956),(265,61026586763311),(266,30239925592079),(267,567488191557648428),(268,38387453335714109019439118),(269,9003074085041039228981),(276,4169324478868675223593),(278,63174011882691587900489890),(286,140203907334328),(287,6778486837),(289,77380587606836832323780753),(290,132503634845858),(291,1085481871150817420),(295,454906448418226180),(300,119861130412236),(307,558499136728088654),(308,12282388532),(309,12550823988),(310,12013690932),(311,963849491604750369),(312,968375087236694163),(313,309521885379608566890307633196),(314,1062946280693858449),(320,131951194325124),(321,101166076821556),(322,1098979476094877748),(323,8449437529463264780340),(324,8560329705974398378119),(325,1098976176620339252),(326,5369266181),(328,140203907670178),(333,9076694405056833142919),(335,9002812843821622140980),(337,16107880560),(338,74357129229051205103542439),(339,9408979020804318355618),(340,1139548160047939757),(341,855785096552431766),(342,74355690216365974753656884),(344,117657543164036),(345,101166680678452),(346,17114136616),(347,12416639028),(348,101717107875892),(350,12416524340),(351,101717040758837),(359,120955675418757),(360,571990141984759834),(361,8523364137141049639047),(362,1031429330310545460),(364,17047404670),(365,14362673192),(377,6174318597),(378,463926290647719977),(379,16778747956),(380,140200551743650),(381,74355727132373220223893654),(385,50779053878922974725578792),(388,9335083949869669654580),(389,140202632241302),(390,6510190633),(393,8302030241950000758918),(398,5192928283521803777459651633201336),(403,887298196832829572),(404,896305396087570564),(405,950348591616016516),(406,124804368744580),(409,572024229798355023),(412,6778429445),(414,5503557637),(416,1031444175261311109),(417,13691822212),(418,15302434948),(420,4686036006255010259038),(423,572025878461775924),(425,572024230469156911),(428,8523368657784918950023),(429,4686022467965317193775),(431,117661570228358),(432,126457663250566),(434,15302574180),(444,224306412503116),(446,923326993851793540),(447,77380661375799829842084023),(448,88255311515560969450618884),(449,932334193106534532),(450,77380661402831324217827543),(451,6510190624),(452,986377388634980484),(453,8389353540),(454,119860593524899),(459,2287643987311497232388),(461,490947889955127300),(462,68725987065888),(463,64986330592854370226831414),(466,120956010930228),(468,9003056068993060470933),(469,4686035995257410584622),(470,77380661402831872966623394),(471,1139534413132218420),(472,9335151512112766689501),(477,589326561757607494925725474856),(485,62125561421862),(486,9076770979996205965462),(488,15436669071),(489,9445881522749001294014),(491,8892344074404334207016),(492,9335083946569255223336),(496,314474553079665030200849547310),(497,1153018270153941102),(498,436900846203306001),(503,508967237811183693),(504,53331481591825),(509,563012081197359145),(518,6174654470),(521,1153056210956042402),(524,572025879736737840),(525,459414994439020584),(529,88859811125191751070040070),(531,5192925804921125558695575288225954),(536,125358687567913),(537,450567),(538,252556090025577527100190015492),(539,68010120971497629306437765),(541,558479892791279660),(543,6174654519),(546,999917878962077846),(549,123616834506198031880609837),(556,572019281391910959),(559,1085494519158989007),(561,8228243270603300470824),(562,19663724553),(563,463924641380319239),(566,1130533264211607716),(567,26391030841351),(572,8389435483),(576,69521499769103528026620038),(588,3691323399),(593,283758665985802284),(594,74357830281905344559308966),(596,4686031508703569305696),(597,8191322743263783567505),(604,139099563647028),(624,855785091854352464),(625,38386973868998525683163140),(626,572013781216305193),(627,572024230469304367),(628,4612140927624719704070),(631,139104395952301),(635,222108194734179),(640,69825901289527),(649,1062977070777794724),(659,56631425810439),(668,6778658893),(675,314470925601283958557255327788),(678,56631426015279),(679,68727664812092),(680,6778429481),(681,753669),(698,9408924972660920082594),(702,1787959292192882711),(703,77380587633869427217891500),(704,8117504230224869556360),(708,508963389318815791),(714,110621398517234025747955790),(715,4685981958108189401125),(717,999917328870719671),(721,77380661434359820211380431),(722,9408970012505484394658),(724,68725651234869),(725,563017031214538760),(727,4575067280097163911190),(732,255033179546553311831286497284),(737,139103590449315),(738,140204712779959),(739,986406528646037646),(743,508950742452011053),(744,38388006963236644720123945),(745,14647264289761727758386),(748,14429904948),(749,9408924972660920287408),(750,16980549684),(764,4697686021),(765,12819202210),(775,16443547700),(776,1098979476430422068),(794,633901773896662832674883518516),(804,6778748964),(805,8117387116841938632756),(807,140754468831452),(809,4026982453),(811,1139511873076502580),(819,118209849516210),(823,1153061708313116862),(824,138553766936645),(826,9408979014206576934964),(827,69827377405997),(829,1819484489450373164),(837,213856219611140),(838,139104999972916),(839,216055242866692),(840,218254266122244),(842,213858904293420),(844,222652312633348),(846,101164264759348),(847,69827377618952),(848,56631425687559),(849,15034138720),(851,3186967),(852,3252503),(853,3173083187703512612868),(854,7674705823907699630222),(856,62128782958640),(861,3318049),(862,3350817),(864,3219749),(865,3252517),(866,76473561164703732423573598),(867,3350821),(868,3186983),(870,38388006891177951707627582),(871,37936372719621),(872,3350823),(873,216057927548972),(874,38388006882153158119112748),(875,217707194990636),(876,216060075294796),(877,222105241501740),(878,224854020571180),(879,9372026984758473236625),(881,6509895697),(884,55528558764037),(888,124806919127092),(890,3350845),(891,1144052852273717341),(892,1148513574035144756),(895,3350847),(896,999908531435061383),(897,3187015),(899,3252551),(900,4649007398023202439239),(901,179771359150084),(902,222657145061452),(903,218259904036963),(904,217709342736460),(905,224307217989731),(908,125356540264502),(909,9335137992517187502287),(911,6376087620),(912,3318109),(916,3318111),(917,1148536116372553878),(919,756685010740740136),(920,1026900988382969956),(921,1134987379439861884),(922,1143994578694602878),(924,1139544861244326050),(928,463904850171043881),(929,963850593599782998),(930,1040450275608510599),(931,33854018585804027250196524),(932,819735405523927094),(933,1035908187637710950),(934,1008886589873487968),(935,8523395679932774629508),(937,571993588077150684661041627190),(939,6509740049),(944,441403896880578610),(950,131957302001805),(951,9076838533990616522902),(952,131956026753228),(954,88861619117782906542817286),(955,8523251547150365327510),(956,1004372544080191591),(959,47283026960416),(960,9408879927867479441540),(961,88255274414892394825711620),(962,139103657795686),(963,1139543212245262498),(964,69827377619015),(966,122060220588186),(967,1085491217603944610),(969,68725986787381),(971,30830781591473526803578884),(973,161085299392611),(982,309503447969474753250602401796),(983,59380406329385),(984,131956496638158),(985,38387933104204405648506956),(986,314474553079813667132507897902),(987,218256749436960),(988,8389353532),(989,139104328851662),(990,1026944425064693846),(991,279807093676073700546348187692),(997,4685896367724969664520),(1001,454900949786730537),(1002,30829305680793252013326340),(1003,2213848004917117394950),(1005,999908531435126919),(1007,463901001410486280),(1008,8191178623127905386646),(1012,9445800442560935329997),(1018,14429610036),(1023,9003092097782495125521),(1027,139103322161238),(1031,33853465129440271045066768),(1032,52232104493097),(1033,9445872480909492625460),(1039,9076798001593970114583),(1041,69827377741886),(1042,69827377635407),(1043,8389533773),(1044,69825297276990),(1046,9408979014206107541666),(1047,134152700854324),(1048,134152700723252),(1049,92368641065028),(1050,274745968568901640),(1051,1085491220154376400),(1052,314474250848354254928254566476),(1054,140204712886324),(1055,1153060609606819892),(1056,34088551882774),(1057,756686660007526440),(1058,9408839395470833500310),(1059,69827377725500),(1060,1085481873164083336),(1061,60480052568134),(1062,140204713083100),(1063,3542202753600629358668),(1065,1153060609606778932),(1067,990887586405974161),(1068,4990047236500343860770863308939272),(1069,125906363686964),(1070,130300651741244),(1071,69827377872990),(1072,3691421732),(1074,69827377872958),(1075,9445881522749270032589),(1076,797226204553945230),(1078,102266461036706),(1079,30240126607365),(1080,140754468692020),(1083,1153060609002873052),(1084,140754468831411),(1086,3320765255823988736044),(1088,139100570148916),(1089,135802035404852),(1090,1040457421158686772),(1092,9076838537839242788999),(1094,122604070346862),(1095,105015642783906),(1098,8389435489),(1099,1130522268155822230),(1100,932341889620869256),(1101,9408979012556504358964),(1102,596759038729724023150615117876),(1103,56631627382820),(1104,140754468700269),(1105,69825498669118),(1106,1139534415481462938),(1107,4563894325),(1108,572019281996005438),(1109,7932928714642998607924),(1111,572019281996062790),(1113,1153045214430683344),(1115,74357940935341591244529842),(1116,6174507061),(1117,279805279438555332391464910852),(1118,33854018585810625662386222),(1119,753741),(1122,31131979875570177766735876),(1124,572025875844210733),(1125,314470621930798349222781698064),(1126,16980336855),(1127,34088551882790),(1129,59380406648900),(1134,139653278580805),(1135,10773348944092581953573),(1136,69827377856604),(1137,811076),(1139,3691143176),(1140,56629546967087),(1141,69825498669088),(1142,609133602681357536388281278505),(1143,62128917282848),(1144,1134986279256858657),(1145,302088200883787143912926838834),(1146,62128917299217),(1150,6174449700),(1151,17181302951),(1152,122058542899350),(1153,4698177577),(1157,125356539945014),(1160,62129789599789),(1161,27447975968),(1162,105011884277870),(1163,6788973843355584536625),(1164,62128917102600),(1165,62128917102633),(1166,990889235673391244),(1169,56628540219439),(1170,8389492828),(1172,68725651431484),(1173,68725986852924),(1177,4563836964),(1179,11275468809),(1180,1144032512986611838),(1181,69825297104947),(1183,12349530288),(1184,12752191537),(1189,3691249671),(1192,30240126844950),(1193,563017031214735452),(1194,53331481591816),(1195,218256749363204),(1196,9076770979996205498463),(1198,1085481871016599694),(1200,55528894308390),(1202,567488191758975020),(1203,572019280452378672),(1204,563017031214342189),(1205,4649007398023202455628),(1206,113260906021007),(1207,1099005867796832419),(1208,17531453724441157293981700),(1209,9445818464106941358256),(1210,3221561382),(1211,33539064520726),(1212,1237000),(1213,7583875089),(1214,572024230469492830),(1215,1148555360108077278),(1220,9003042556540749717573),(1221,60480052568102),(1224,38387490413869084560539692),(1225,1134986279256989777),(1226,62128917282833),(1227,572019281996062758),(1230,50583038468167),(1231,140753663099042),(1232,74357129233564145680179283),(1238,62126970511368),(1239,62126970707985),(1240,140749837713553),(1241,8523251547150365147281),(1242,7248601189),(1243,1153022671958851729),(1245,1148519072331612326),(1247,9076843046387410583663),(1251,16443228347),(1252,139104396026076),(1253,572025879736934494),(1254,572019281593229374),(1256,68727731888181),(1257,16980517069),(1258,8892371100950437871782),(1260,604187283169807904525403889681),(1261,62129655119889),(1262,1139543212245418148),(1263,9372026932528314458153),(1265,120957890150545),(1266,55617339886213690410459230),(1267,572019282331623472),(1269,120957353230469),(1271,76473561092595009954095198),(1273,792725353370058887),(1274,9408884439714182652111),(1277,441397847553171506),(1279,1044962114592628775),(1281,8389492833),(1286,4501460462632102674469),(1288,373841655125557252),(1289,62128917086216),(1290,2751725590),(1292,62128917159968),(1293,3542036096222341898256),(1294,8254881845),(1296,9445872497398072647721),(1298,12818825270),(1299,562979093835259945),(1300,7315619917),(1301,102266460979345),(1302,6174761028),(1303,4575301489820661661777),(1304,12349472831),(1305,335904),(1306,4685981958111746252841),(1307,9261094287949012394078),(1308,3557171245),(1309,34638307581960),(1310,17114833111),(1311,1008928376751702166),(1312,1008885488952279121),(1313,572025878931587117),(1314,68725986951200),(1315,563003834994483255),(1317,9408915964910768808070),(1318,1153060609002873019),(1320,463924642386993193),(1321,572024229395554336),(1322,454917444675936324),(1323,3221561380),(1324,631424986976148929156377723030),(1328,4612104896077579534380),(1329,4169419068205819101221),(1330,9482765964655509372982),(1331,62129789739056),(1334,1112515566226948150),(1337,140753663148177),(1338,69827176046639),(1339,807167736395659412763515887655),(1340,999917327528108167),(1342,4161200147),(1344,69822679752751),(1345,68726725271643),(1346,224306882388046),(1348,6778650665),(1350,1148557009710989502),(1353,17181958320),(1354,8389435469),(1355,999917878961684551),(1356,567488191758958631),(1360,936845489248256133),(1362,8389271629),(1363,9408965508355497582782),(1365,571987392802971689),(1366,68727060865116),(1367,68727060865121),(1368,8154384215271867187340),(1369,15436791910),(1371,633898146602546530435076145214),(1375,55529028624425),(1376,7248584796),(1377,37480832969667857997201452),(1379,6778749019),(1381,6510116881),(1382,4132331908230449299472),(1384,4685981960860659916841),(1385,1026940575633997924),(1388,68725651152941),(1390,463909248687333417),(1391,572024229395554366),(1393,59380540940324),(1394,1144011620587798544),(1395,56631426277455),(1396,549493036112388155),(1397,69826370846779),(1398,999917878962077875),(1400,33853944789827131569438764),(1401,9408839395470833008723),(1402,571993285661066193087746924678),(1403,1135037413259452634),(1406,1135029716073300092),(1407,1153061154396143742),(1408,105007051849766),(1409,59380540940356),(1410,1783495277937418316),(1412,1157525168114761782),(1413,55531578957860),(1414,56631627259945),(1416,6510329873),(1417,16913186940),(1419,572019281996062765),(1420,134152767954996),(1421,14462706768234515324934),(1422,15053115172981817532478),(1423,70126220933327874010955926),(1424,1135007168165814326),(1425,14698053772),(1429,69823657410009289765077124),(1430,792713258406576263),(1433,53331616104480),(1434,68726255534157),(1435,572024229395554372),(1437,56631426146372),(1440,5369266217),(1441,6778748933),(1442,5172623582532897679568312717508646),(1443,131407076188294),(1444,138553499295951),(1445,311987186287242951571613777942),(1446,827484),(1447,6778568712),(1448,74357424381469331744276617),(1449,33853944789819433645621292),(1450,130298906689604),(1453,123315045791168742289932332),(1454,62128917299232),(1456,74357424381469331744276614),(1457,283753167957860360),(1458,62129319985231),(1459,69825297096763),(1461,12027736550504988786756),(1464,62128917299292),(1467,69826370822199),(1470,37480832969667857997201445),(1471,161084493905996),(1472,1148550411634647238),(1473,855786196131135633),(1474,7583858705),(1476,778331),(1477,55528894382085),(1479,1040432131183337622),(1480,609133602681357510002217107588),(1483,9445818456959444811921),(1484,9335137992517187502225),(1485,69825498677327),(1487,486444289657118765),(1488,1139543212379906212),(1490,463901001746030614),(1491,9335178535359664062669),(1492,9076798002144061571207),(1493,999917878962151559),(1494,5152341178370962201361577613508743),(1496,9335137996365948010660),(1498,9076770979996205637767),(1500,9076798001593970188423),(1501,101166882324642),(1502,1130525566757953671),(1503,572025879736934462),(1513,1085480221950484616),(1516,572008833883758630),(1519,1108005919353659542),(1520,14362787894),(1522,1783487578738401321),(1523,1139543212245655772),(1524,7932955736241568268438),(1525,1148555359906676919),(1527,1139548161054703709),(1528,217711691669582),(1530,1139536064882180192),(1531,1144046262788145329),(1536,71939646596776409689276550),(1538,38386715538020300621275180),(1539,30240126869509),(1544,17114603704),(1545,139104396083420),(1546,33539064520742),(1547,77380587606845631034327204),(1548,563000534513369133),(1552,1148553161084690594),(1555,432397796801888332),(1556,811100),(1557,105007051874342),(1558,62129185644621),(1559,9003096605238333579460),(1561,10773348927599706152964),(1562,8389091381),(1563,68723436609589),(1564,180229),(1568,4612194985113899474950),(1569,9408852905719624155286),(1570,1153054010859307213),(1573,62127776063527),(1575,9076870068535266394247),(1576,307043285955912527111399260236),(1578,30225285519868054475153412),(1579,572017629976780822),(1580,4027015221),(1583,558479892791279653),(1584,30224768984008543076139012),(1586,1008926177124515936),(1587,981897982156013608),(1588,495452587550908438),(1589,74357719601440902302277839),(1590,55528894382121),(1591,9445813959957289730238),(1592,38388006877660554077855797),(1593,572024230469533775),(1594,558480992504234021),(1595,53331011706888),(1598,124807321968794),(1599,351322556940206084),(1600,37480722248663321169739820),(1602,139104396026081),(1603,55531511652393),(1604,968378385838825638),(1606,495452588557656105),(1607,9003056068993060732965),(1608,8389402706),(1609,15089684372816524361732),(1610,999893686149136534),(1611,572025878663061566),(1612,31131795439656287464644612),(1616,508960088904769553),(1617,62125158744081),(1618,8389492827),(1619,4685756755037546512428),(1620,62129789829217),(1622,126457663250599),(1624,69827377856572),(1626,118209849516198),(1627,9445872502354197463202),(1630,335894),(1631,827474),(1632,218256749166596),(1633,11073413173),(1636,52232171675689),(1637,68727664902221),(1639,13429734148748914294845),(1640,56628540153892),(1641,132506252148898),(1644,69827377356839),(1645,274751466596843564),(1646,4169396558455160578124),(1647,1135026966690889852),(1650,6241796173),(1651,141304357847136),(1657,10773348929249242054660),(1658,936845489248239751),(1659,314473645795027026868936163332),(1665,1044962120431427623),(1667,8191178622027722571918),(1670,508960088904769543),(1671,262161),(1674,1130507972356915350),(1675,508967235126427693),(1676,29140413915141),(1680,3557064723),(1681,1153060609204125915),(1682,827491),(1683,1237033),(1684,1107986675685154966),(1685,999912929481638033),(1686,1013423728363749521),(1687,62127776047141),(1689,4685981958111276490793),(1690,4685981958108659130390),(1692,109408789782566),(1693,9003056068993060839629),(1694,604187283280763150677002821838),(1695,1085491220154384592),(1697,1108013067185733795),(1699,13429734148748914237484),(1702,140204511600855),(1704,16980385901),(1706,123709890871459),(1711,28715308972093318854197292),(1712,60480052191239),(1713,753683),(1717,139100570279988),(1718,26642366473),(1720,1026900988382969948),(1721,1728604),(1728,30240126795781),(1729,74356538820644808399437968),(1730,11275468822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755655 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1762052c1130f45 0xb0c165879904f6 0x792052c0a505d2 0xfcc06fc4e71896) (w 0x37a072c7a30b0a 0x51c42740df8b0a 0x10bc06f83b907d6 0x29402d80e50f46)) (q (w 0xf6402dc023001a 0xef4198884e814b 0x24dc229836f06e2 0xf6c201840918ce) (w 0x8c24b83d71a7e 0x133402d87a7085e 0x44e1a8840c81cb 0x48e250847f017e))) (q (q (w 0x1ea409180e50f3d 0x8c27d805b014a 0x792006c00d0f46 0x132011ca750412) (w 0xa2a006c2db001a 0xd4206405b82e2 0x183c41880a59086 0x2dfa072c00d08ea)) (q (w 0x840ae84150662 0x48e47e8429085a 0x25dc14e818319b5 0x10fc3cc413781b2) (w 0x13ec09180e5028f 0x2384310864503f2 0x396026800d08ea 0x5be467803d1081)))) (q (q (q (w 0x1ea463383b501c9 0x34248848f0912 0x2e6c418814681cb 0x2e6c091860f014a) (w 0x13ec42388e103f2 0x3943cf800d08ea 0x7cc0914147809a 0x1e8c2c285bb14ce)) (q (w 0xfcc006847509f6 0x3943cf82b50f56 0x1e6407680ae8307 0x14c429d8177119e) (w 0x22fc41c85830cba 0x60c27c83570c32 0x11d427d83f309ae 0xa43ce80e50f3e))) (q (q (w 0x319c1da82b50f56 0x1ea4006848b0926 0x28fc3ce40af828e 0x11d426b84970052) (w 0x60e072879f001a 0x145c0c7c14911f9 0x60c1a3836b065e 0x2bc3d3856b0c1a)) (q (w 0x3423a81470f52 0x1814017844c8307 0x125c014879d0306 0x1e7c006847509ae) (w 0x1e6430e80ed01ca 0x319c1da840d02de 0x1e743d4848b0926 0x3423a81470052))))) (q (q (q (q (w 0x1e7c23a84d70cba 0x3415a87ab01ca 0xed426980368307 0x25c1dd419b87d2) (w 0xf6c1fa8751098e 0xa43ce85830306 0x34245849318ce 0x3943cf81470f52)) (q (w 0x17844ce85228307 0x66e0cd865f0bbe 0x124c63383b50225 0x1032089c4750916) (w 0x44c1b785290072 0x1e7c23a81830336 0x117c3d183b501ca 0x124c63380af0f4e))) (q (q (w 0x1e743d4800d0916 0xad43d581470052 0xa2c0178aec815f 0x118c5d5872f02e2) (w 0xa43ce84510fea 0x2e6c05780a50c1a 0xad43d580e50f3e 0x122c2498c6708ea)) (q (w 0x360a387a9001a 0xbe2168391006d 0x16142f087791341 0x2be31782f6814b) (w 0x272072c347169d 0xfcc517409d8db2 0x340dc87a08227 0xc0c250839a828f)))) (q (q (q (w 0x24cc00687a10036 0xfcc1b58a130076 0x60e00687a1066a 0x1e8419a8d250a11) (w 0x11941c0419b801a 0x60c0cd84ff0036 0x1ea40ab879f1426 0xcd40a385550aae)) (q (w 0x136026800d0f42 0x1ea40a3c47f0859 0x60e00687a1066a 0x187c2ef8b550ca1) (w 0x67e0fc8b9e8337 0x142456185df166d 0x2b0c28241f38a16 0x10ac2f085e5166e))) (q (q (w 0x18e40cf842d08fa 0x2cc5b5419f81fe 0x26d428287050bbe 0x80623e8ac30db2) (w 0x11d4100819b166d 0x177407f8639085a 0x2cdc059809c8403 0x2b042ef847d0167)) (q (w 0x82607f89b50a0a 0x2ca100c1f70401 0x227c3248b0b0bbe 0x229c10482010a12) (w 0xcd421780ff033e 0x60c026800d0f42 0x2d3a059c2b50f56 0x10b20c1c371076e)))))) (q (q (q (q (q (w 0x12dc62242018c7e 0x1e7c02687a70d0e 0xf6c41942098166 0x319c2568837172e) (w 0x343d0833507ae 0x1e7c02687a70d0e 0x10b2026c2090166 0xcd402680b388ea)) (q (w 0x3616d800d0f42 0x17742bc816d182d 0x1e1c19085c30bf6 0x8260148052809b) (w 0x8b210ec49109d9 0xc0447f82bf10da 0x1ce4276857903c6 0x1a142488157196e))) (q (q (w 0x824259828f0c1a 0x241a185c282af 0x55e1bd815703c7 0x5642168a55049d) (w 0x1f520acc33503f6 0x163400f81a7066e 0x17044678a7d170a 0x1554173875d0b76)) (q (w 0x200463783db07fe 0x11d438d84ed0c9e 0x10cc0ac8805087e 0xdec34284cd10c2) (w 0xed40ab8a3d0966 0x31c061401f8412 0x277439840c3914a 0x54008832f066a)))) (q (q (q (w 0x11d4243842d0016 0x50c03c81c6818f 0xafc2fd8009001e 0x172c2e683250642) (w 0x13bc32784ed1732 0x21840a484b7018e 0x82400f8685051e 0x1dc1c440c793a6)) (q (w 0x49422680ab008e 0x107c3b68c6f0242 0x42c018810d1456 0xc9420782bf0157) (w 0x15e40fe85ed09da 0x18b4327857f0c9a 0x1dc424384ad114a 0x31c00f8685051e))) (q (q (w 0xe8c3de84ec8217 0x42c246864f0aee 0x193a085c42f0d0a 0x103a086c48d0fd2) (w 0x193c27685ed0156 0x1dc424388a51a46 0x3434284b7021a 0x97408584fb18da)) (q (w 0x43200fc0c7003e 0x7c10440ab896e 0x1340b88342803f 0xf24635404d836a) (w 0x12600f80488217 0x2f9c2b881b915a5 0x193c2aa88530c5a 0x2ac3b8410d8d0a))))) (q (q (q (q (w 0x1244429862d021a 0x3612055c685003e 0x13b41ff83c5103e 0x124442986010bee) (w 0x12cc0248685003e 0x56200fc2090156 0x119c19a88611676 0x2d3a024c25d09ea)) (q (w 0xd6a055c0390082 0x17b4048410d85d6 0x32090c1a513b2 0x2314293412590b6) (w 0x97c1308151013e 0x27e13d827f0bce 0x55e06a80d90d15 0x254407b80390845))) (q (q (w 0x33cc35f86c902ae 0x14cc52585368073 0xe612e803882b3 0x47c0bf8c150875) (w 0xf4c2f286131566 0x213423a87bb0852 0xc141b2814b0c1a 0x18e455f865310c2)) (q (w 0x47e03385b10cf2 0x2134510860d06c9 0x47c3e141b98cf2 0x16c40dc87bb0b8a) (w 0xb24574411f80ce 0x7360e6800c8373 0x1fc20fec1670019 0x8e404889db0aae)))) (q (q (q (w 0x88e3be8290843f 0x13144fa85ff12fd 0x8b61618aea8457 0x9de26384c118c9) (w 0xc82126c24d0409 0x1d1a148c67d05f2 0x2341a942a18782 0x15840ad8b02856b)) (q (w 0xb2e194859a8593 0x46608180cd0231 0x16a16bc62b10cd 0x2bb43a782db819e) (w 0xdbc26b8347092e 0x183c002800d00e6 0x110c2958672800b 0x1f44512846d0a26))) (q (q (w 0x79c208832f092e 0x524214842d09ae 0x1449288fd0aaa 0x1dcc30c8aaf0f8e) (w 0x2c8401487c307e6 0x1a8465e40058c72 0x7d45b28123081a 0x23f445c8b4d1852)) (q (w 0x35b435080f683cf 0x105c1988711081a 0x10a42168b8916ca 0xfcc26b82ef9852) (w 0x17c4bc844685f3 0x2e6c214840d0822 0x28f426b87d1092e 0x1f3c01487c30c32))))))) (q (q (q (q (q (q (w 0xfcc17c87c9000a 0x7e412f843a800b 0x139c0a4827f04fa 0x1834328861f08da) (w 0xbe62aa832f1216 0x178402f806919ed 0x3162181c42b1426 0x1c4443e870f0372)) (q (w 0x162c2c2858d1472 0x109417c8ca90b82 0x28f43e88303066a 0x11d401487c307e6) (w 0x6e623b847d08fe 0x246c0c680410f05 0x2214619800d00e6 0xcbc4858335066e))) (q (q (w 0x1b1c368870716d6 0x161454287110f92 0xfcc65485c10b16 0x10623b847d0052) (w 0x59c0b887530a91 0xcbc485846d0a1e 0x177432886010bfe 0x59c2aa804082cf)) (q (w 0x11d401487c30b62 0x6e432587f50606 0x11d423f847d1642 0x1f0c2668451000a) (w 0x11b432840058052 0x59e0b7840c8083 0x63625684b30719 0xde440780a11225)))) (q (q (q (w 0x1f7c1a1838b071e 0xd1c1a289d50e96 0x1cc5a0836d076e 0xcbc00680170502) (w 0x6e626683270286 0xbe6193896f0685 0xd0c06883a70239 0x34617c860f005a)) (q (w 0xbe609d801f0e91 0x1ccc0dc81e10ee5 0xa04068854305f2 0xd141938143028a) (w 0xe9c60940d18562 0xa043c8856b03c6 0xcbc0a38327068a 0x32068c0d10e9a))) (q (q (w 0x15440014147857a 0xcd40cf823e8373 0xa40dc800d0972 0x3442e18731002e) (w 0x67e39982f90e9a 0x1e540148a3d0e85 0x145a0cfc733033e 0xcb4140856b1986)) (q (w 0xda426d41b981a2 0x18542648b90857b 0x21842d786528607 0x34c076874904ba) (w 0xe0c1be838904b2 0x124398430f833e 0x18643a4874b0372 0xc3c22485ed0c3a))))) (q (q (q (q (w 0xe2412c832b0652 0x67c1c1837d0e66 0x1d320dcc4cd08a2 0x6e639981b905f2) (w 0x2eaa0cfc013033d 0x3b407142f9898e 0x9de25b827681c7 0xeba152c5fd0549)) (q (w 0x18541c2430f9ad6 0xd1630985a2864f 0x2122189cd550625 0x18341d8435b880e) (w 0xab613482ac86c7 0xeb217dcd2905f5 0x83401143658c2a 0x8362c687b48047))) (q (q (w 0x360a0acc61302b1 0x9240064307860e 0x5860b0800c8493 0x32120c2410019) (w 0x94c006425184a2 0xdde2a1800c84a7 0x321bdc53f0019 0xaec00643818a82)) (q (w 0x95612a800c8577 0x320dec1bd0019 0x1d4006407780ee 0x5960b2800c80eb) (w 0x3215cc2b90019 0x64c00641918322 0x6660cc800c8327 0x320cbc1970019)))) (q (q (q (w 0x5a4006416382c6 0x6fe0df800c82d3 0x320cac1950019 0x70c00641c5838a) (w 0x72e0e5800c8387 0x682006c1c70019 0x6940d141a1834a 0x5ce0d281728347)) (q (w 0x15220e3c1a50a95 0x69403d4385834a 0x6960d282be80f7 0x1ffa026c1e30099) (w 0x16c409041e38b62 0x51c12983248243 0xc1408683057f 0xe360dc87330052))) (q (q (w 0x1ccc1c6801f0e99 0xe241658258871b 0x67c195837d0706 0x28da165c38d0e92) (w 0x9dc07180030572 0x182c01482cb092e 0xe0c1c482590c3a 0x1cd42ee826906fa)) (q (w 0xcb41c687491136 0x1ccc0dc819f0656 0xdf4341804c84b3 0xa040dc8733033e) (w 0xd2413b404d84b2 0x349c222419f892e 0x5c1818735033e 0x6e6026837d0652)))))) (q (q (q (q (q (w 0xd9423a88e10e69 0x334a12cc56f09da 0x9a61408451034a 0x145c2aa85cb04b1) (w 0x334425b86870292 0x1d24134860f08a2 0xddc0dc80d1065a 0x13429e874b09f6)) (q (w 0x67c39a41b98502 0x5c0dc859b0992 0x13ec1be832b0652 0x6dc6584017809a) (w 0x1394045419f85be 0x248c28a860f0ca6 0x33443ef814903de 0x1cc068832d02fe))) (q (q (w 0x112425b84508117 0x1d2430e80e30b36 0x10bc19583290116 0x22342cd408b802e) (w 0x1cd42c182270342 0x2e0430c85370a62 0xca40268281065a 0x1d2a0dbc0170656)) (q (w 0x1452045c1b70116 0x1cd20dbc60f03fa 0x15542b788e10522 0x11fc129818f0a26) (w 0xcb406881b70502 0x104a0c7c017009a 0x1a1c2b781b98bf6 0x21840a485150a26)))) (q (q (q (w 0x1d3413b859b0e92 0xcb404581b7031e 0xcac194828101a2 0x72a00bc01706fa) (w 0x65c29b408b84a6 0x4ac571418f8c36 0xe7a0dbc04d02a6 0x8f2113c143028a)) (q (w 0x1d040d2873505ce 0xa04113828f09ca 0x6de0db8731002e 0x504054885d0a25) (w 0x13427d80170a7a 0x8f63a580d10502 0x1340a9812b0f5d 0x89c4088c7084b3))) (q (q (w 0x15542c188e110be 0x350c2898c01068e 0x8f40a081430152 0x1cc400b853d08be) (w 0x6dc3a5861904b2 0x13419680d10502 0x6345cb80788153 0x94c3a6800d0d0e)) (q (w 0x50c492847508fe 0x50428985550ada 0x2a41bb80d1002e 0x8fa03cc04d0502) (w 0x2a619a89b50402 0x4ac2818201114d 0x3c60fd80f10287 0x1e603c8731009a))))) (q (q (q (q (w 0xc8a0c6c2bb127d 0x6de17e82530576 0x13a203cc0790561 0x32fc41188650782) (w 0x183c39a87310866 0xa14173830504a6 0xa04026831f064a 0x1d240a2814100f2)) (q (w 0xa0434385d919a6 0xed4206414580f2 0x34fc21984751aaa 0x183c28a85170b96) (w 0x2cc69f41fb8282 0x2ce19a8a8907b6 0x2cc39881fb002d 0x51c19680d10502))) (q (q (w 0x51403c82b70e92 0x155450140b3896e 0x5c0a08517028b 0xcb406880030c1e) (w 0x2cc3a6842f00f2 0x34603c8147009a 0x2cc3a6847f1ae1 0x2c6400b404d809a)) (q (w 0x1e4068804d0c1e 0xc8a026c2b1002f 0x9c400b4079828e 0x22a00bc027037e) (w 0x9440c6408b8576 0x5060ab85ae81a3 0x180c2f780cf053d 0x7ee6b18698837f)))) (q (q (q (w 0x2a12097c095025d 0x80626e84db0942 0x89e0cb82bb1375 0xaec1af80510eed) (w 0x68a11ec18f111e 0x161c101423f811e 0x19bc2d2866c8407 0x7fc015817284b3)) (q (w 0x1ea015c5170766 0x12dc64a4173804a 0x9a661a86d283ff 0x2d820b4c1690389) (w 0xf421a4291976a 0xce407b82611932 0x2584039815318da 0xec01f80f6853f))) (q (q (w 0x179c5808aa68077 0x5fc6468a510b06 0xb2e2638d2a8563 0x7aa181c3d10261) (w 0x94418d43238482 0xcae01088608653 0x20c196c0751659 0x217c2a68d5e86bf)) (q (w 0x13d44c886611096 0x28f435143658c42 0xe0e30a8c2086fb 0x26d444f8b3b16f9) (w 0xcdc630438989ea 0x7ac0b081cc871b 0x21da022c191008a 0x64c25241cd86c6)))))))) (q (q (q (q (q (q (q (w 0x130422641938702 0x1c621c9c41f01a6 0x9321cdc8771142 0x58c2b78513005a) (w 0x11602281c4805b 0x54008800b0099 0x8fa008c3fd0017 0xaec3c74015812a)) (q (w 0x8fe0b0861082c7 0xe7e3e280050f99 0x185c264831114b1 0xf3c14d8480875b) (w 0x111c5f584450c12 0xa6e30b84c90622 0x8fe2ee82b9047d 0xae6264831106fd))) (q (q (w 0xdc2188c1f10b9d 0x10ac00d84150226 0x6e1958861085a 0x70c0e581fd0a89) (w 0x33cc0a086be8227 0x2ef45a384428397 0x1854336866f0c02 0xcd407f838886ff)) (q (w 0xebe197842c8713 0x115c3b043b188fe 0x34c54b8c768767 0x2c443ab806f092e) (w 0xeee3c2880a876f 0x2d94101863f1851 0x18041e88c428407 0x185425a8a590262)))) (q (q (q (w 0x32943df43c581d6 0x10cc1018c41081a 0x2400780b2878f 0x171418e40b38026) (w 0xc7617f86790c56 0x199c07686030535 0xf26228839f0576 0x2bf422283050605)) (q (w 0x16bc0698a3d0caa 0xf3e51e87f88607 0x974329830310c1 0x92412086f88607) (w 0xf4e0a383050636 0x11441e480310606 0xf5617780c48607 0x30a41ee8ae709ad))) (q (q (w 0x11fc44a8c190246 0x248c53043d784ba 0x80c16f840d078e 0x80e3298c350866) (w 0xf4a1e3c3d70fee 0xf1e1e383d78062 0x51c01c832b0859 0x1d7c12883050636)) (q (w 0x202423f8aaf132a 0xc0c1e483c70fe6 0xc14264837e8607 0xc0e181867d08a2) (w 0x2184329825d0395 0xc8a00dc01b0397 0x19b419086330492 0x19603289ac8647))))) (q (q (q (q (w 0x19fc191c3050645 0xc0c05984b50c2a 0xc0e2c18aa68167 0xdfe195886f1425) (w 0xf5215cc67f0571 0xc7458941c18382 0x1f9c30b82bb0382 0xc7605980290fd6)) (q (w 0xdfc02481c10395 0x1fac3f3831d17c2 0xc7605980290fc6 0xf1e2d8802900cd) (w 0xc9218ec0b3063a 0x82418e43c98576 0x2cc1e383d70166 0xc760698a588167))) (q (q (w 0x2ea1e3c57d01e9 0x15ec00543d5882e 0xebe1d7851287af 0x4c004800f0099) (w 0xc9c16b800a8013 0xc433c882d0c1a 0x30d416f8c54801f 0x102a009c65310c2)) (q (w 0x2d444c82050746 0x643c040318106 0xaec0cb8c8885af 0xc9e059839f05fe) (w 0xe8e1bf83f31175 0xd1c2088afd0885 0xfcc338836b0856 0xfd651e881487b3)))) (q (q (q (w 0xd1430687bb1099 0x13ec0e543458cf2 0x19541bf8a3d07b2 0x114419380b30c26) (w 0xdfc01c43d987ea 0xbcc01c43fd955e 0x97428d889504fa 0xf6419380b308fe)) (q (w 0x114416b803885e7 0x1fdc1be87f903b6 0x146c004832705e6 0x181c0c742d78166) (w 0x9443ac42f3844e 0x2a3424b8a9311ea 0x1f8c3f58679060a 0x2cc30980291626))) (q (q (w 0x2ab43f2432785ae 0x5621ecc37b0052 0xbfc15582f300a2 0x89c30382bb032e) (w 0x1441ec82a280a3 0x1a8c23f80b317c2 0x1faa028c32705ae 0x89e014815987fa)) (q (w 0x144113841b0fc5 0x2cc28d82d7064e 0x3a4115800a80a3 0x25fa074c5990cfa) (w 0x190426b861f092e 0x15540748b1308fe 0x17544b982a707b6 0x16641c082230bb6)))))) (q (q (q (q (q (w 0x2402882530cfa 0x1dd408440518166 0x284434783df0d96 0x10ac5c58417185a) (w 0x3a612e86711006 0x10cc07484fb0035 0x12d4191401b902a 0x82400486130cfe)) (q (w 0xa0a028c0b300a2 0xdec0fe860f0752 0x9ac14240b389f2 0x426466877081d3) (w 0x88e17086c30ddd 0x146028800907a5 0x152059c1470165 0xd740cc807501d6))) (q (q (w 0x666004857480ab 0x34320c0c18108dd 0x28f408f422786a2 0x2bf2115c0510052) (w 0x2112153c497018a 0x1144076829b0c02 0x8ac32a82a7073e 0x179420a80608537)) (q (w 0x544b640618aba 0xeb439581311a2a 0xb7c030401581da 0x23f461a8c911ac6) (w 0x2c4c23f87931406 0x186028822b0536 0x5617f84c90029 0xa403087c90fce)))) (q (q (q (w 0xd1c158406180a2 0x185422384450c02 0x1954153829b88a2 0x8ac5d280d300a2) (w 0x299a153c06100a2 0x284411786db0b1e 0x324418d855d03f6 0x280c68c8c350932)) (q (w 0x11fc5138305034a 0x14411582a71016 0x186030825d051e 0x2c4c3f3847f03cd) (w 0x186115802900c2 0x30a40a886a10d55 0x358c01488fd197a 0x2024115881508fe))) (q (q (w 0xa6a0f3c06100a2 0x79c5d280d30992 0x184404802900ce 0x54028406180a2) (w 0x259200ac0610d46 0xf3c51386530796 0x1f1412e817f0e82 0x1fcc3fb86a3002a)) (q (w 0x56028865500c2 0x52030c1a51821 0x5402880610572 0x68e11281a283cf) (w 0x5600a81e70411 0x79e16e86250a9d 0x358c34885a90dad 0x19cc29781e0844b))))) (q (q (q (q (w 0x111422386010c12 0x184c228839f01da 0x5432a8a250992 0xc141858b82802b) (w 0x1b8c2d7876501a6 0x28f457e82110ca6 0x69412e80090caa 0x8460288015051e)) (q (w 0x84c115c23314cd 0x358c4b888cf042e 0x84423f81e7144e 0x54603825d0caa) (w 0x3543d6421180a2 0x8bc14dccbd12ea 0xdf43fc83050636 0x301c0d282110ca6))) (q (q (w 0x560288015051e 0x34c579421187ea 0x114465e8c910992 0x14400a87f70422) (w 0x5415c8060802b 0x24c5f2401580a2 0x47a030ccbd0536 0x47e0288029002a)) (q (w 0x105406287091235 0x2c4c5018c910aba 0x19543f1811f0423 0x82400a80510052) (w 0x5600a82a3002a 0xa7463482e70605 0x3c001411f82fe 0xdf400a8051085e)))) (q (q (q (w 0x185418e811e801f 0xa6e0bf8974823f 0xa9e3fc845111d9 0xc143e7811f0c02) (w 0x14400a86150bb2 0x3c57e800f1016 0xd14001400f8caa 0x3c217801500a2)) (q (w 0x182416d42b186fa 0x2422882a70f02 0xc264860f0c2a 0x5400782b10ff2) (w 0x148a007c051085e 0x17944b58587077a 0x280c6488b890aba 0x1574664896a854f))) (q (q (w 0x135c2178a031712 0x144007865508fe 0x4e450142b187e6 0x2624652413988fe) (w 0x17643e242b98716 0x33c4f5828a85af 0xa042288ba885b7 0x5c44a987f085e7)) (q (w 0x33c16d828b08ea 0x1804301861f05e6 0xc1408f87f50bde 0x543f982d70c2a) (w 0x47e158800f00a2 0x1dc216bc0150bb1 0x2c8c08e83191562 0x5ac04380cf0566))))))) (q (q (q (q (q (q (w 0x21c04a86f8810f 0xe845158a931542 0x41c0828b49092a 0x33c3ad813f074a) (w 0x242288781043e 0x5431c861500a2 0x132400782b1023e 0x26bc048890a801f)) (q (w 0x47e1828258810f 0x1be209fc29b1015 0x19bc110804d037e 0x35341828a93078a) (w 0x54004867f0fea 0xa1a0b5c00f096a 0x9ac45b4221817a 0x16fc0e389fe84b3))) (q (q (w 0xfdc04889750146 0x3ac62142878472 0x18040df828106ba 0x47e08f87f51a9a) (w 0x5ac25a86150cfe 0x3e0048015001e 0x9d202dc0bd00b5 0x4420b5c16d0af2)) (q (w 0x33445a2892303de 0x446039817f0fbe 0xe9428b8b2315ed 0x1e0406781710102) (w 0xec4088880909f2 0x205423f83b70ec6 0x17641828a3d0f9a 0xc228860f0992)))) (q (q (q (w 0x5402880090fee 0x4460078615085e 0x1cc3ef822f1525 0x9d408f880884eb) (w 0x12d416b87cd19ce 0x18540078111099a 0x3e00a80510012 0x20f433a84cb0f75)) (q (w 0x6bc0a481388223 0xc0888210823f 0x5400486550fc6 0x82400780510052) (w 0x3e00782a3001e 0x562288a971235 0x191a025c04b0345 0x14623f892b1a8e))) (q (q (w 0xa403380090705 0x25d2088c00f0b62 0x79c6b18a2712e2 0x68e23f8c0704ba) (w 0x1a5436388df00f9 0x178c31287370e7a 0x11fc32280511252 0x6bc111815e80a3)) (q (w 0x14602882c31532 0x68c02884fb0005 0x1bf2028c47f0aa6 0x6bc0be82f103f6) (w 0x11fc2a9864703ee 0x280a03ec1cf03a2 0x146028807d03f2 0x233c0f38d6312e1))))) (q (q (q (q (w 0x974513407d88fe 0x19140fc864082bf 0x1f410582168347 0x11fc56c8c0703ce) (w 0x73e66086d6835f 0x1d603a80770501 0x1de1e8870106c1 0xd8465680470225)) (q (w 0x44e0998d0e808f 0x29f4467816f0745 0x8bc02b81c283ef 0x82e049895083f7) (w 0x422108c8cd1031 0x11dc4b58819076a 0x23bc5ae8a19148a 0x444217881707e6))) (q (q (w 0x93c0ae8d208213 0x7402f83111ada 0x3ec3bf8b050d8e 0x12841f98a190402) (w 0x88e217820196ba 0x1b0c6b680d71a41 0x742508b05049e 0xda463f40d780be)) (q (w 0x35c13ac4db07ba 0x3ec3bf801d00be 0x10bc0848387003b 0x21840c687d08213) (w 0x15a439e86c702ba 0xcdc19a85bb1222 0x1ac459983c1045e 0x11dc1c7842f12d6)))) (q (q (q (w 0x4441f984dd08fe 0x88e111810916ba 0x10bc111801d102d 0x76084838f0222) (w 0x4264308c5f0ca5 0xf740058a450421 0x25ac15e4211876a 0xdc50884770856)) (q (w 0x1d9c12a8bd30422 0x15c1c38111085e 0xde02f806f00d2 0xe1c21780d70efd) (w 0x17c01b827501f6 0xde1c380fb00d2 0x7206bc68314e5 0x84c332401d806e))) (q (q (w 0xbea01bc10905d6 0xc6c124824101da 0x1382108c61d05fa 0x1f42111c2e70cba) (w 0x316212ac76701a2 0x24ec13d427596ce 0x1bfc43e82ed0622 0x9d423e8477150a)) (q (w 0x43c140c58b08b2 0x48a14dc27508b2 0x23f445c8b4d03ea 0x3441cf42b19736) (w 0x2c241cd40d18ec6 0x344129818d0f9e 0x1354268847f0536 0x4cc12a84cd08ea)))))) (q (q (q (q (q (w 0x9541588111003a 0x34600e81330222 0xdc419b83350395 0x135423f85af01e6) (w 0x636430865304ba 0x358c2168b4d0719 0x10cc0fa818d0397 0x74068865310c2)) (q (w 0x11fc0d68036803b 0x16140fb403789a2 0x32d2068cb7705d2 0x131c255418d832e) (w 0xd2c0358c7e84ab 0xd0c1b58371071e 0x323c690406b865e 0xcdc22486ab0c0a))) (q (q (w 0x34c14dc347065e 0x114465e891b1682 0x89c1f98385099a 0x1f4430e8817101a) (w 0xac6088801d085e 0x183440c82a70189 0x10bc40b880d0562 0xcc03542a78222)) (q (w 0x1182019c5110a1e 0x2bac166849b08ee 0x32040ee8a110c52 0x6ac1b88331066e) (w 0xcc2798b650a4a 0x299c65489110aaa 0x13ec11385850196 0xfc14d403387e6)))) (q (q (q (w 0x3b465e891b1682 0xcc3e4861d08a2 0x10bc00e84cd07e6 0x9543b8406b8c1a) (w 0x6ae2bb8579119a 0x1834371821b0ec6 0xa440f042278012 0x114465e80d304ab)) (q (w 0x187411386070c0a 0xe14266806b0f9a 0x6aa035c2a7003a 0x3b412a41ab8012) (w 0xcc2f985f508a2 0x1f3c40588150c3a 0x741c284cd00d6 0x7240624033854e))) (q (q (w 0x1744035c62107e6 0x11fc0f388e11736 0x7415380330393 0x203458688048067) (w 0x89e116843a83cf 0x16140658911013e 0x95631c809f87e6 0x95612a85510ff9)) (q (w 0x7244058b0d1005 0x202458688008523 0xcc0f3829104aa 0x3482019c111003a) (w 0x6ac28b86ab0292 0x2d0401f832f066e 0x78c3b38cbd1236 0xfcc3e8842f0c1a))))) (q (q (q (q (w 0x79e27c8111102e 0x31424b80ed0029 0x1f4400e84cd1032 0x201200ac111102e) (w 0x540f380c58aa2 0x56019801d0222 0xde20f3c9ef1951 0xfc20642558d7a)) (q (w 0xa465cd8cbd1236 0x215c04281730169 0x2e3c296800b1a7a 0x225c68a8359079a) (w 0x194418c86010c06 0x18640d589b30486 0xbf4466860d09f2 0xa040f3429b8012))) (q (q (w 0x183423a8a3309a2 0x7400a829107e6 0x116462f827a8503 0x125c05b8d2104ea) (w 0xd1c19b84450d56 0x32f448d8b41007e 0x7243e7845101da 0x7426683f30502)) (q (w 0xf3205bc015085e 0x11d43dd84290822 0x1b8c3b180ed0536 0x186400e84cd08a2) (w 0xa040e488148503 0xcc00e80b70f9a 0x15443e340b7802a 0xd1c68181b28503)))) (q (q (q (w 0x8e4650807114ce 0x304012812680e3 0x154408e811b123a 0x24263800b010a) (w 0xd5c1eb8650804b 0x111425586010be6 0x233430c8025088e 0x15443ae40258012)) (q (w 0x9623a80248183 0x111420683471a19 0x945cd84d7092e 0x114406080ed07e6) (w 0x1c400a8281099a 0x7401980b7038e 0x7242a88802804b 0x2dc00a801d004a))) (q (q (w 0x1f4c0fc81f2804b 0x1924585850b01fe 0x200444a8153066a 0x2dc00a801d004a) (w 0x25742638d06802b 0x240768401012e 0x144c29e8b60804b 0x324467a81490822)) (q (w 0x101c1d88a030256 0x2c40c856d010a 0x2b940128bdf01ae 0x289407688050ece) (w 0x187422885510dc6 0x7426681110fa2 0x1742012c0150b62 0x83c3e78b211736))))))))) (q (q (q (q (q (q (q (q (w 0x542d8801d034a 0xb8a019c009004a 0x1c613d827d0296 0x1bd462f87cb1639) (w 0x984690807104f6 0x9d401d83370d56 0x135426880a31682 0x11f40398cbd1466)) (q (w 0x35cc223407188fe 0x2de30e849701da 0x178462f8a750365 0x10a445c840d007a) (w 0x1cc65e88fd04ea 0x2e6c64380b70692 0x94019845100e2 0x16c4217801d099a))) (q (q (w 0xefc0ee4015802a 0x69c48c8a670b82 0x4241888c150352 0xfcc114865310c2) (w 0x11fc23e8477004b 0x540888817157e 0x28444794033803a 0xba4529874102de)) (q (w 0x97408480370c52 0x11f423b847f180e 0xcc01bcabf1556 0x2012019c015003a) (w 0x20640e9855110ee 0x11fc01980370b62 0x5400e811108ea 0x2e2419880248067)))) (q (q (q (w 0xfcc26b8c87085a 0xde0888817004b 0x16a40af821700f9 0x205c1f98229006e) (w 0x83a01bc111180e 0x241478819034a 0x6bc028807c80e3 0xdc2d8807102be)) (q (w 0xde6038111085e 0x9447085a900d5 0x5f460a40259736 0x2e6c3298109081a) (w 0x2542028c0371556 0x2fc11287ad007e 0x14442388c90692 0x321c6b18c07004a))) (q (q (w 0x7401980371556 0x4140944015802a 0x23344e980db0016 0x163411540258012) (w 0x9ec63a827c8067 0xfe0bb81e0806f 0x13e429e856b0435 0xffc202800a80a3)) (q (w 0x311438d800a80d7 0x2c2038c681096e 0x11fc40a407d8012 0x2de23f880a8163) (w 0x43a044c2df0111 0xc8205fc36f00de 0x6e403e40c18602 0x222203ec00909de))))) (q (q (q (q (w 0x1f6c2cd40d78c32 0x43e15d818c81ff 0xd5c0268bf702d1 0x63c14482710a66) (w 0x46e30e84f9032e 0x46a08ec3370519 0x240b1411b86f6 0x41c3c681a4824f)) (q (w 0x862095c009133e 0x54e17582151896 0x1b5a0afc2bb0421 0x2bc20b1c2dd05be) (w 0x10b432084150662 0x9340f541698852 0x1ec08b8027020a 0x15b467a824702e6))) (q (q (w 0x95c1ad8407010a 0x3b401240278012 0x12c5f4402585fa 0x12e1e8859b0c12) (w 0x1ee09880ff15e9 0x17ea07fc00903d5 0x244cf41178012 0x63600489b082e7)) (q (w 0x28aa0c7c0091025 0x2431a41a78012 0x6be00482448353 0x2caa0dcc0091705) (w 0x245dd41d38012 0x7ae004888e83c3 0x1f820f9c009136d 0x2465b41f98012)))) (q (q (q (w 0x85600486ac8423 0x1d3a10cc0090485 0x2416a42298012 0x90e00485808457) (w 0x1e1a122c00910d1 0x2415642478012 0x36e00480da849b 0x83a138c009084d)) (q (w 0x2411e420f8012 0x1160048044847b 0x10da0ffc00903fd 0x12c09840098012) (w 0x9d608b831e8097 0x9d20fdc17703f5 0x12a13ac3250492 0xa3617e804b81da))) (q (q (w 0x5ee0bd80230365 0x3fa148c5510fe1 0x169c11e412f825e 0x65c0c4853303b2) (w 0x62627c837b0c36 0x37606e825d1695 0x6bc0828129060d 0x4a619082fd04ae)) (q (w 0xaaa0ecc24901fd 0xc544804195832a 0x25a43eb41af835e 0xd441f980cb0c42) (w 0x7540c58c14847b 0x1bb434782e30d96 0x7d42d7815701aa 0x62e0f4820a82af)))))) (q (q (q (q (q (w 0x188416e810d02c6 0x9f45c581f502ae 0x1b5a0eac25d0866 0x84c0a9418b8316) (w 0x7dc0ac803704ba 0x97420d87eb07e6 0xde00e82d9003a 0xfac24b84150a8d)) (q (w 0xcac08e82290856 0x1f8c0fa80390032 0xa4329827d03aa 0xdc3fb87fb0fe6) (w 0x2c1201bc45104ba 0x317a0a9c09312aa 0x1fac068827d0382 0x6142808653003a))) (q (q (w 0x743f740d184ba 0xfcc329831101ba 0x422068c0d1102e 0x16145bb825d030a) (w 0x16431f82ee81bb 0x161432980dd1396 0x5660f88d1681bb 0x3443fb80dd0ff5)) (q (w 0xec0704037806e 0x35b424f80f706de 0xfcc13d82611276 0x34636b84a30d52) (w 0x140c3ab823b0b81 0x1b841f98b6b0d56 0x3420e0c68f0e0a 0x128432f40d198b2)))) (q (q (q (w 0x287427341f18b16 0x1f920fbc3f301a2 0x743f387c30312 0x82c2ad85068417) (w 0x34bc13c85e70052 0x284a0fbc3f303ee 0x2832109c0690042 0x95e07b8a130172)) (q (w 0x1c1c11d8a6316d5 0x30b438687110dce 0x4cc12b80f30176 0x16341f981c10402) (w 0x2ee13e82130b16 0xee02f803b06dd 0xb1c45180bb0415 0x10ec31482c3058a))) (q (q (w 0xec0fb83110052 0x2daa05dc58d07e6 0x1c1c4518c9704e6 0x188416e81630946) (w 0xc442c6858b0176 0x2daa05dc3f303ee 0x5741cc86bf0e06 0x140c04e416383ba)) (q (w 0x9f4109816307de 0x139c24d84a10bc6 0xc44014843b08b2 0x2761168ca907e6) (w 0x188443284e70945 0xc4405d822d013a 0x1faa04ec3f303ee 0x20243e68029021e))))) (q (q (q (q (w 0x46a04ec037013a 0x1fba05dc1890576 0x1f444068029021e 0x34204ec09d006e) (w 0xfcc2c2891101be 0x10ec2518bbe81a3 0x37c48880d1045a 0x1faa068c3f30b0a)) (q (w 0x1f3415d81df02be 0x57c16c40d181a2 0xdc04e80d10fa2 0x1fcc08786a2813b) (w 0x34604e80370f8a 0x125c0bb8d390549 0x199c07689e50556 0x1fdc351858505fa))) (q (q (w 0x1f143fd80d10576 0x2d7201bc037013a 0x2760398a1502a6 0x1e5a068c1ad0211) (w 0x1284111816f14fa 0xfcc48d802901a2 0x34601b837f0066 0x34432982dd00c1)) (q (w 0x694002803706fe 0x3b451f4005806e 0x4265b3843a81a3 0x358c13d814b09a2) (w 0xec35582611a42 0xfcc0148cbd023a 0xdc519828f0066 0x1601b81c9000a)))) (q (q (q (w 0xa408dc0150fdd 0x543f54005800a 0x1600281538052 0x246c1a6809f0235) (w 0x128c161823c813f 0x32c48d84e5177e 0x27c08d83f307f6 0xdc002891b069a)) (q (w 0xcc466e400582a6 0x3441a389030146 0x27e3518029092e 0xf6c2bb84750055) (w 0x1044051800b0852 0x111c1a383570682 0x183427c80d103a6 0x3dc069861917be))) (q (q (w 0x504430402b80e6 0x32e12e8c070ca6 0xac14d849304ed 0x4d435980cb0f8a) (w 0x11441488cbd01a6 0x1a8c30c82870eb6 0x1fe451987f70fe6 0x1b12015c005006e)) (q (w 0x10a423a81ab013e 0x2443ad8451014a 0x154430e87f10c1a 0xac27285850f8a) (w 0x1fdc01b87f90d46 0x632015c0050ff6 0x48204fc28f034a 0x1fc43ad80d187ee))))))) (q (q (q (q (q (q (w 0xd4a04fcabf013e 0x286a090c23316c6 0x18840908969186a 0x186c10f814180e6) (w 0x1fcc519809f0f8a 0x12c351409f8fee 0x272c3e282e7092e 0x27c28d84e5177e)) (q (w 0x1fec01586390d12 0x1601b80050fee 0x30e2015c4c71771 0x12000c00101c2) (w 0x18645364005801e 0x186425b801a806f 0x6e002801f1016 0x30c69d810b0015))) (q (q (w 0x27e30684f906f6 0x38609d8d510e31 0x15dc00584b30439 0xdec04f821b0186) (w 0x1f24070860d09f2 0x27e01b86850276 0x27c405810f0f9d 0x1fb200dc0050036)) (q (w 0x1400d809f900e 0x21c0c687548037 0xdc09d8685034a 0x6c4038005003e) (w 0x1acc09a40c3800a 0x90a065ca330196 0x20c026806b059e 0x1ec40fc8103020e)))) (q (q (q (w 0x4b40988095011e 0x32c3e782fd1a5a 0x133465e80d3096e 0x1fb430c82870eca) (w 0x30c002801b1016 0x43461a818a8037 0x18844b4894b1b02 0x10cc16f818a8187)) (q (w 0x1e6c2f540cb8ca6 0x984690841702ba 0x3ec02f80690d56 0x18844b481db01ea) (w 0x1f4202fc01b0186 0x201403480390176 0x17c40681db01f6 0x2984112405f8036))) (q (q (w 0x474273803b0f12 0x18844b483f712f6 0x309c42f403b986a 0x9a453a858d0832) (w 0x209c01d81350d6a 0x133402f862112d2 0x952034c01b000a 0x4741c5813507be)) (q (w 0x1f4401c832b00ca 0x209c0ed88050176 0x133402f8069101a 0x73a01cc0050036) (w 0x97468c805f986a 0xee01d814080cb 0x194a034c005099a 0x18661a8c0700c2))))) (q (q (q (q (w 0x28444e882610ba5 0xf7c20686ab17e2 0x25d40a88c4b007a 0xa1c50d823314ae) (w 0x30d404481db104e 0x203407b861900c2 0x142668a3300d2 0xf601c80730036)) (q (w 0x1fbc01dc03b1465 0x142668039007a 0x1ecc454401b8036 0x23415a83df07d6) (w 0x165c13f403981be 0x128c330403d9472 0x89c13d85e304be 0x133401c858501ba))) (q (q (w 0xe40ac803c8073 0xe600d80050b0a 0xf600f813b0fa1 0xe600280391032) (w 0x128c06f836711d1 0x2efc61a80fb01ba 0x572030c62112d2 0x1acc36086a70002)) (q (w 0xd4409a827d0d6a 0x153447483f70bce 0x2efc06e84a301be 0x1642ab862112d2) (w 0x661a80610b0a 0xaac15783d10549 0x187415d80ed0262 0x146c10187d1144a)))) (q (q (q (w 0xe400087ef096e 0x600d8005099a 0x289425b804b0fa1 0xec3f7851b0406) (w 0x1426680010072 0x6014800f0036 0x1f3200dc24103b1 0x205401cc01f0276)) (q (w 0x13201dc001000a 0x4b4208810301ae 0x233c06985eb05ce 0x6461c8b8b0e26) (w 0x62c36e81e9096e 0x202412e8433021a 0x2002030c111102e 0x4443e680bb01e2))) (q (q (w 0x188461a806080d3 0x205c40480691192 0x4002803b0222 0x18655580648077) (w 0x128c41182a110c9 0x6cc304803e80cb 0xbf43b1823100f6 0xb3c026403f840e)) (q (w 0x34b404780b50f62 0xfc125808300d6 0x40c032820703f2 0xbf43c68131020e) (w 0x44440b8809096e 0x1843e68039102a 0x30d404480f701a6 0x20540398111102e)))))) (q (q (q (q (q (w 0x4002803b0072 0x2d6a01dc0010546 0xdb41b8834b154a 0x1bc02f832b1716) (w 0x1b741e386bb026a 0x9740c286d70db6 0x205433b8c35099a 0xfe08888170072)) (q (w 0x1fac01f815f0f99 0xa401d8001000a 0x1f3425b828c80bf 0x17c151851b007e) (w 0x600280010076 0x2e2c3fc8ba10fe1 0x1bc07d81570266 0x524219865304ba))) (q (q (w 0x743f3400590c2 0x743ac403b8fe6 0x2e843f2403f8eb6 0x17e00e81d50fda) (w 0x45c5a6847509dd 0x1a0c5d08a730fe2 0xec000805f0ff2 0x21840028149007e)) (q (w 0x16000803b0ca6 0xfe3e2801d0f85 0x7c3f64005800a 0x1a6063880a80bf) (w 0x3458f805701c9 0xb406981771006 0xb9c08b8299119e 0x218425b81490642)))) (q (q (q (w 0x9743438253018e 0x2334038407b8702 0x17c03d806880e3 0x10b202fc0050002) (w 0xe6c23a83631216 0x17c3e787c914ca 0x42d88005099a 0x17e088880c800b)) (q (w 0x1fea033c0670fdd 0x1f42034c1110236 0x31c40c407b8222 0x14034807b0222) (w 0x1a0c1e440058002 0x2d6405808d84a6 0x5c144860705a5 0x94c15d808b038a))) (q (q (w 0x2d400bc1970702 0x1fb2045c0050002 0x14000808b011a 0x1463068050800b) (w 0x12045c1111031 0x543f340058052 0x2341dd87f2811b 0x5dc1a389d4811b)) (q (w 0x52419781b11206 0x18342b58ba1185e 0x2afc3e240b580e6 0x2ee00280150fe2) (w 0x2d405d80250001 0x9604680050002 0x401280510861 0xa02012c08d000a))))) (q (q (q (q (w 0x27c05a80c70276 0x14000808d004a 0x1fb400a87f8804b 0x1a1c0b94051804a) (w 0x4a205ac1a5011b 0x32f4069868705fa 0x43f680b50c32 0x14012880b00a2)) (q (w 0x9605a8000800b 0x72a002c0290009 0x2324430847f0866 0x2d619c80ca80a3) (w 0x3fc2b689c70435 0xb417382770326 0x1fc4467822909f2 0x32c05a81e90032))) (q (q (w 0x18642288c350866 0x232408680510fc6 0x1401d83810c42 0x5a200cc03f0002) (w 0x11fc33b8b9b169a 0x1f8a01dc6210b62 0x6401d87f3002e 0x18200cc0050002)) (q (w 0x1f0a01dc073033e 0x64002803b002a 0xec03087c48077 0x640028073033e) (w 0x29d466c81b28077 0x30d4032403f8c42 0x16c4039803f033e 0x4002828f007f)))) (q (q (q (w 0x30aa00cc0190076 0x30d4219832103d2 0x434464868704a6 0x400280190c42) (w 0x1f1c0a187188077 0xe041908117005a 0x412986870f92 0xee00c803b000a)) (q (w 0xec00c81270001 0xec01280188077 0x1401f80008033 0xa400c828f0076) (w 0x66400b87ee800b 0x7403340178702 0x2d3c40240198b62 0x34016834700ae))) (q (q (w 0x5dc25b8117163e 0xb9c14c829701a6 0x1a1c43081490642 0x1ec12e80190ff6) (w 0x4441c08253002e 0x19a006c5b100ce 0x5e2d88015802a 0x117c622812b0015)) (q (w 0x44400284b7018a 0x5c3fd80010d0e 0x16c40338111001a 0x16002805f0002) (w 0x12006c1110ff5 0x7b409140058052 0x11d408b80491736 0x1a0c129807d0642)))))))) (q (q (q (q (q (q (w 0x14000801d0fda 0x961bb8270802f 0x11d41da82e702cd 0x274c03e800b0642) (w 0x1f8c3418253119a 0x5e00080170ff2 0x1a0c15d81f30eb1 0x743f68be10226)) (q (w 0x1f1200ec0170002 0x743fc8683036e 0xc9200bc001002e 0x200c1bb832104e2) (w 0x195428d80c70092 0xe6a00ec2530d0e 0x4343813b0922 0xb409387ce805b))) (q (q (w 0x5c0028001003a 0x44401e8068802f 0x5e00b808b003b 0x2cd42f5841d06c9) (w 0x30e42dc801309ea 0x9740c288c90c42 0x13545a988e08027 0xcac5c5837107d2)) (q (w 0xf1c009809301e6 0x232412e81850dae 0x14741d9402d986e 0x2d4c54188e110be) (w 0xdc41a583ed0e1a 0x4d41958b8b06da 0x1aec1e3809301e6 0x30d436d86d70026)))) (q (q (q (w 0x4e464825d030a 0x11fc0b4402d805a 0xccc00085b10152 0x5c00286770c42) (w 0x1f8c0af87c48077 0x142d8802d0076 0x4a016c001002e 0x42009c4cd0b62)) (q (w 0x2a0c2aa8ab70806 0x1ca42c884a708a6 0x128c36d88651046 0xf8a008c4cd0c42) (w 0x30d434380110b26 0xb400982530cee 0x4600b80050002 0xc9405480251009))) (q (q (w 0x643fd86870642 0x4408882530a36 0xa40028001002e 0x8c51c843a8023) (w 0x346452b827f04be 0x14744fd401382a2 0x9ec0a582270876 0x1aac1308d210172)) (q (w 0x5ec27280f70026 0x2192009c35100e6 0x2b3425181b30a42 0x13940098c350112) (w 0x5e089807302f6 0x2b342f38b6704f5 0x1f5a00cc1810d42 0x295a00cc0190212))))) (q (q (q (q (w 0x1b52011c14b1472 0x28c2698019186a 0x3dc5198113002e 0x1cc0bd84e50046) (w 0x6631384a6802f 0x1f5c13d85e70d41 0x16446138b66804b 0x9400b82270876)) (q (w 0x1cc07b802302f6 0x4c48180a30722 0xdd45a98a828027 0x19843948591094e) (w 0x188436d84a30cc6 0x5c012801305ba 0x3dc272817b053e 0x85a009c02300e6))) (q (q (w 0x5e3a087df1246 0x562d880130029 0x1ec51284b70095 0x30d400a87fb002e) (w 0x19c088801d0116 0x4c01180730a36 0x4400280010b62 0x4ec40140018052)) (q (w 0xf43fd40058fe2 0x205a008c08b0222 0x44416c40138222 0x8e41fc80a6802b) (w 0xdaa00bc06d0266 0x96200ec789104a 0x138c69940238002 0x18643b740259a6a)))) (q (q (q (w 0xa640bc867a805b 0x51c13a403b853a 0x5ec0f788ca807f 0x1cc0bf8cd10fbe) (w 0x334410980248093 0xe540ad8b40804b 0x188447081a315e2 0x1a7c1a7849b0097)) (q (w 0xeba028c00100e6 0x17fc000860f17de 0xa5a030c56b1762 0x1962f181e50cb2) (w 0x34cc25084cf18a1 0x7f403040678b0a 0x3fa030c00106ee 0x1a0c526816d0182))) (q (q (w 0x45a034c1b5048e 0x94c18d86f10192 0x41bb81fd028e 0x2dc30c8bde80fb) (w 0x3ac17c80490016 0xe940268451004e 0x1fd4519813311e2 0x11d42d884cd1626)) (q (w 0x11d44e4800108fe 0x1284017408980fa 0x4ba051c4d909ba 0x45c26081070046) (w 0x186422f81bb0016 0x9c024880b09f2 0x2c4c051813311e2 0x1f404485b10c1e)))))) (q (q (q (q (w 0x28a457840a38002 0x238465388a315be 0x28c310854f0346 0x404485b109f6) (w 0x1bda044c00100d2 0x4e2051c4751392 0x183c0fe81470de2 0xee401740a78002)) (q (w 0x2d6a017c39d09ba 0x30cc1a583310d8e 0x2944216802103de 0x17c2798cd10fbe) (w 0x1cc0a28c2f0a2e 0x28c30784fb0762 0x44440c80a70b62 0x171c00540218002))) (q (q (w 0x1341658027011e 0xb6400087f51272 0x840b68171022e 0x29c01781330ece) (w 0x408880a31032 0x734668805e8043 0x1840da86830292 0x8600080890042)) (q (w 0x1f3c590805100f9 0x4443e885b109f6 0x8600080690042 0xb2c44b8ba70015) (w 0x9140b5811708a2 0x183c46680eb06ba 0x4641d2804d011e 0x405740278002)))) (q (q (q (w 0x1a24000803e805f 0x44401084cd007f 0x11fc371876480c3 0x20c4f9853a80d3) (w 0x91419081170dbe 0x13404780eb06ba 0x13e430c8069074a 0x2c4c3fa8067016e)) (q (w 0x11fc23b847d0162 0x408884fb08ea 0x19c24c840c80cf 0x2732044c37300d3) (w 0x2054190806905ce 0x126c697887c80d3 0xfcc5b8803314ae 0xb0417b861f03e2))) (w 0x224034822f034e 0x19c40a89950eca 0x8403084cd0d12 0x19c0010222))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,1026874047126208553),(2,1026921328676733024),(4,8302016720152378327173),(5,14631420108),(6,15033417824),(7,2089200),(8,8456732768),(9,16107159664),(10,1753214),(11,508960086958415886),(12,105785695243270312113651790),(13,12483698728),(14,69827377619012),(15,16980385847),(16,132506520567905),(17,9076897086833690337467),(18,38387564200849227689418793),(19,76473081517834823848878225),(20,87),(21,1108003719927685255),(22,1040449725517127830),(23,2072763),(24,72543814110951425541546120),(25,76170776064232356473217079),(27,135804115271734),(28,139104328884336),(29,14905248464973737566230),(30,139654957113470),(31,1144052859925168168),(32,76473561164708686467727524),(34,574460400068223070638363279400),(35,594280739692565248990188568616),(36,4685977454509031759888),(37,314474553042870630043339046953),(38,9798992004),(39,125354057506916),(40,38388006963241044042022953),(41,15101247574),(42,1040449721154461736),(44,572025879736991852),(45,73753330465069940438245428),(46,1098981124422664244),(47,15436071014),(48,1135033012393353256),(50,572024779553824806),(51,5192920852858625817863040176414761),(53,123709689569425),(56,1139543211977179351),(58,1080944184649654312),(59,1035949973911953598),(60,1153025970023071784),(61,12214845494),(62,16175112232),(63,405366852047486982),(67,9076617801523312009233),(69,16912466044),(70,16175079608),(72,1108011409998159889),(73,218256749289476),(76,609138438938087785239549386760),(78,38387564173804537832013828),(79,123709420437590),(82,74356907868083283227893843),(85,6778314759),(86,9076798001589942640711),(89,127008961364008),(94,131951395651636),(95,34156213048135947276107816),(102,10000425012),(103,10000310324),(104,125901665017873),(107,1040453574143393927),(109,139104395706554),(113,100615448461398),(115,1080982120351064196),(116,1098981125764972596),(119,4612055356481678458924),(127,12483674284),(136,255),(138,69827377618985),(139,1564844),(142,655365),(143,604183958512929836270698700838),(144,4686022496002326732808),(146,125906362728488),(155,2287671014957313785863),(157,16980385975),(158,4575224926977527496780),(159,9298194909237321531433),(162,15905824865),(163,12415565864),(170,55531914207237),(176,95118829191208),(178,90718635196456),(181,9335083922380335226932),(182,125905692565556),(184,125905155432500),(186,11878604836),(189,572013780679335944),(193,55530639360008),(195,77682560721752317327098006),(198,17181376657),(199,1153060605579632692),(200,96218475716648),(202,7010591510956447162408),(203,127005875298344),(205,9335151500560645791812),(206,9076838540037728886919),(208,819750800901324841),(209,68727664771117),(211,12483698833),(212,77380587633869974691758132),(214,69825297080375),(215,1085489568403562646),(218,1139543212245155892),(220,104466088394897),(221,1085494519158644788),(222,128104984256552),(223,138000320208948),(225,6789194543930004275240),(227,131957033566249),(235,220455974060076),(237,8389533797),(240,12349472940),(241,1099004210743418897),(243,626471412470538323193282437214),(245,12819292332),(248,572024230469443663),(253,6789140436404723310601),(254,125905154768936),(255,1013428125202333846),(260,1843414),(262,38388006967750691788636218),(263,16980517048),(264,1153060608197533870),(266,936853738269843598),(268,9445872510600199258257),(272,8855468580859315888180),(273,6788973838406574014527),(276,1040453574210543748),(277,125906900672564),(287,1139511322648936488),(288,11879702568),(292,11879686184),(294,1107986125191168052),(295,454906448418226180),(296,11879456808),(297,16174686248),(307,558499136728088654),(309,12550823988),(310,12013690932),(311,963849491604750369),(314,17181376552),(321,101166076821556),(322,1098979476094877748),(323,9076879075176844959761),(325,1098976176620339252),(337,16107880560),(340,1139548160047939757),(345,101166680678452),(346,4686031508153813434415),(347,12416639028),(348,9003042556540749848667),(349,12416639016),(351,140753662017576),(356,563017030543646797),(360,571990141984759834),(365,1098999267303923764),(375,62129319960668),(378,463926290647719977),(379,16778747956),(380,118761685901447),(388,9335083949869669654580),(390,6510190633),(391,139103321915444),(393,1013431426019287174),(404,104465953857576),(406,792713258406567976),(414,5503557637),(431,792728651904901160),(434,314474552710833739215743172652),(444,224306412503116),(445,128108608659496),(452,4575296990069861916748),(457,1108005919286411287),(459,2287643987311497232388),(463,131956429209654),(466,120956010930228),(469,4686035995257410584622),(490,27489535705107),(496,314474553079665030200849547310),(498,436900846203306001),(504,53331481591825),(518,6174654470),(524,572025879736737840),(549,123616834506198031880609837),(559,1085494519158989007),(572,8389435483),(588,3691323399),(593,283758665985802284),(596,4686031508703569305696),(635,222108194734179),(668,6778658893),(679,68727664812092),(708,508963389318815791),(714,110621398517234025747955790),(725,563017031214538760),(748,14429904948),(750,16980549684),(764,4697686021),(775,16443547700),(804,6778748964),(811,1139511873076502580),(824,138553766936645),(838,139104999972916),(839,216055242866692),(840,218254266122244),(844,222652312633348),(846,101164264759348),(847,69827377618952),(849,15034138720),(861,3318049),(862,3350817),(865,3252517),(870,38388006891177951707627582),(871,37936372719621),(875,217707194990636),(876,216060075294796),(877,222105241501740),(878,224854020571180),(881,6509895697),(884,55528558764037),(888,124806919127092),(891,1144052852273717341),(899,3252551),(901,179771359150084),(904,217709342736460),(911,6376087620),(912,3318109),(916,3318111),(930,1040450275608510599),(961,88255274414892394825711620),(964,69827377619015),(984,131956496638158),(987,218256749436960),(988,8389353532),(989,139104328851662),(990,1026944425064693846),(1007,463901001410486280),(1018,14429610036),(1031,33853465129440271045066768),(1041,69827377741886),(1042,69827377635407),(1043,8389533773),(1044,69825297276990),(1047,134152700854324),(1050,274745968568901640),(1051,1085491220154376400),(1055,1153060609606819892),(1059,69827377725500),(1063,3542202753600629358668),(1068,4990047236500343860770863308939272),(1071,69827377872990),(1074,69827377872958),(1080,140754468692020),(1084,140754468831411),(1088,139100570148916),(1089,135802035404852),(1092,9076838537839242788999),(1098,8389435489),(1099,1130522268155822230),(1102,596759038729724023150615117876),(1105,69825498669118),(1108,572019281996005438),(1109,7932928714642998607924),(1111,572019281996062790),(1113,1153045214430683344),(1118,33854018585810625662386222),(1126,16980336855),(1129,59380406648900),(1134,139653278580805),(1136,69827377856604),(1137,811076),(1139,3691143176),(1141,69825498669088),(1146,62128917299217),(1151,17181302951),(1153,4698177577),(1157,125356539945014),(1161,27447975968),(1162,105011884277870),(1163,6788973843355584536625),(1164,62128917102600),(1169,56628540219439),(1184,12752191537),(1195,218256749363204),(1196,9076770979996205498463),(1203,572019280452378672),(1205,4649007398023202455628),(1210,3221561382),(1212,1237000),(1213,7583875089),(1214,572024230469492830),(1221,60480052568102),(1225,1134986279256989777),(1226,62128917282833),(1227,572019281996062758),(1247,9076843046387410583663),(1253,572025879736934494),(1257,16980517069),(1263,9372026932528314458153),(1265,120957890150545),(1267,572019282331623472),(1288,373841655125557252),(1292,62128917159968),(1302,6174761028),(1304,12349472831),(1305,335904),(1306,4685981958111746252841),(1309,34638307581960),(1312,1008885488952279121),(1313,572025878931587117),(1315,563003834994483255),(1323,3221561380),(1328,4612104896077579534380),(1339,807167736395659412763515887655),(1340,999917327528108167),(1342,4161200147),(1344,69822679752751),(1345,68726725271643),(1348,6778650665),(1354,8389435469),(1376,7248584796),(1379,6778749019),(1381,6510116881),(1384,4685981960860659916841),(1390,463909248687333417),(1391,572024229395554366),(1398,999917878962077875),(1407,1153061154396143742),(1410,1783495277937418316),(1417,16913186940),(1419,572019281996062765),(1421,14462706768234515324934),(1425,14698053772),(1440,5369266217),(1441,6778748933),(1446,827484),(1448,74357424381469331744276617),(1464,62128917299292),(1467,69826370822199),(1470,37480832969667857997201445),(1474,7583858705),(1476,778331),(1485,69825498677327),(1494,5152341178370962201361577613508743),(1500,9076798001593970188423),(1503,572025879736934462),(1516,572008833883758630),(1520,14362787894),(1530,1139536064882180192),(1538,38386715538020300621275180),(1546,33539064520742),(1555,432397796801888332),(1559,9003096605238333579460),(1570,1153054010859307213),(1575,9076870068535266394247),(1576,307043285955912527111399260236),(1579,572017629976780822),(1593,572024230469533775),(1598,124807321968794),(1602,139104396026081),(1606,495452588557656105),(1608,8389402706),(1609,15089684372816524361732),(1617,62125158744081),(1618,8389492827),(1619,4685756755037546512428),(1624,69827377856572),(1637,68727664902221),(1639,13429734148748914294845),(1640,56628540153892),(1645,274751466596843564),(1647,1135026966690889852),(1650,6241796173),(1687,62127776047141),(1689,4685981958111276490793),(1704,16980385901),(1712,60480052191239),(1718,26642366473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755655 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1c4421686cf0d21 0x4dc028855d0b6a 0x29f4451886515be 0x211c47081a3194e) (w 0x13ec03380330c42 0x44401084cd0d12 0x812019c00100c2 0x2bfc0b68083028a)) (q (w 0x14600081110ece 0x19140d1817919b5 0xbdc63e861f023e 0x69c18a82c1020a) (w 0x1d9c0c68051045e 0x205c40c86f7132a 0x183c34480610066 0x40888021099a))) (q (q (w 0x2d4413780fa8067 0x114402b80750086 0x1140c8837b0386 0x2f400081fd099a) (w 0xaa4021c0ff0482 0x180c304826d04d6 0x51c14182851106 0x7f4014860f08ea)) (q (w 0xc2402140458002 0x9b4135842d065e 0xa1444186f10c12 0x183c02281470506) (w 0x10e00081fd0052 0x2022022c6e30ec5 0x11404d80270092 0x133423a80290fd6)))) (q (q (q (w 0x79c2c5807e808b 0x126407b84d101aa 0xfcc5a0811d013a 0x183c23b847500e6) (w 0xde2022c0450002 0x16a028c8eb1226 0x6741ab822915da 0x186407f87bb098e)) (q (w 0x20240b584f9004e 0x4cc3b18049034e 0xbc228830d00a2 0x133430787eb1736) (w 0x10a028c0010052 0x15e0198021061a 0x1b0c3838a770f05 0x2e6c012811d160a))) (q (q (w 0x1cc1f98b711232 0x14401484fb00ae 0x840198043008a 0xf0c4b540258002) (w 0xfe400b88f50b7e 0x5e40b876713be 0xd41a588e700fd 0x1cc1f989191682)) (q (w 0xe94013804d00be 0x11d423b847d002e 0x543fa8029099a 0x5e0008111102e) (w 0x25424b89790261 0x45c07f807316e2 0x26543b381a702d6 0x9440b802f002e))))) (q (q (q (q (w 0x8408880330086 0x841cf40178002 0x191200bc017099a 0x3a2010c641199e) (w 0x414240258002 0x10e00082b28067 0xa2a022c001056d 0x414140518002)) (q (w 0x16e00082e080af 0x177202fc00105c9 0x430740618002 0x1a6000826a80cf) (w 0x5c203fc00102d9 0x432b40838002 0x256000868c8113 0x1bc204dc0010d39))) (q (q (w 0x43fa409d8002 0x29e000818e8147 0x6a2054c001105d 0x400140af8002) (w 0x2c6000883e8007 0x220a05ac00110e1 0x466d40b78002 0x2ee00088808173)) (q (w 0x8aa060c001194d 0x418740c38002 0x31e0008308818b 0x2272064c0010499) (w 0x445540cb8002 0x37e00083aa81bb 0x332070c0010375 0x42ec40cd8002)))) (q (q (q (w 0x2f600080bc81cb 0x6d2067c001019d 0x41d240e98002 0x176000805c81db) (w 0x7f2078c001026d 0x40a340f38002 0x40e000816481eb 0x492082c00102c1)) (q (w 0x403c41078002 0x426000823e80f3 0x6fa085c001057d 0x4059410d8002) (w 0x11e00080468167 0xb6a087c0010441 0x8bc0d940018002 0x44e343832100e6))) (q (q (w 0x167407f411985ce 0x68208dc0e10196 0x47e2998c4f11fe 0x3ca091cce50851) (w 0x3a6074814919a2 0xa5c2f4826301dd 0xba453080de81df 0x1f7c0bd823501de)) (q (w 0x5fc039869f0092 0x3a43fc807d0093 0x5c08887fb0fee 0x19441d3800a81d3) (w 0x30bc08d862f0046 0x1f8c2b5845f0c32 0x5c03380290ff2 0x7d405c402389f2)))))) (q (q (q (q (q (w 0x32c40d88207182a 0x14cc2aa81770342 0x14f427c80cb189e 0x411440b98c32) (w 0x37c24b806908ea 0x219442f80ff05d6 0x19c05c85830b3a 0x1f4039845101c2)) (q (w 0x5c08887fb0046 0x5c3fb80e90fe6 0x17e2000c0170d46 0x1b5c1a586991ada) (w 0x132011ca610db6 0x3d404640b9819e 0x16442f482668197 0xb9c3308bd9052e))) (q (q (w 0x7c09f822f0642 0x1a1c28d817f00ca 0x20da032c0170002 0x47c66f80cf8b92) (w 0x186408b8c450642 0x13e4070853d08be 0x19425b801f1016 0x400b80110d0e)) (q (w 0x120c613406580fa 0x3ba074c17d081a 0x6cc0d88a8103de 0x1cc34f882301d2) (w 0x1cc51d811281d3 0x400b80e905ce 0x3fe03e8065085e 0x5fc56e834b01dd)))) (q (q (q (w 0x1cc3ef81ef1246 0x5fc08c80ef99a2 0xc84067800a8233 0x45c3438c45023e) (w 0x14f422f8619096e 0x46440684f901c2 0x4088806501fe 0x20c028406580fa)) (q (w 0x40328208819f 0x2f430480d680cb 0x1da06bc0570066 0x61c023c047062e) (w 0x12dc13a80eb1772 0x15c01980bd0c12 0x3cc05980f5016e 0x22f442f407780ce))) (q (q (w 0x386241847b109e 0x1a7c07482eb01be 0x205403b80730092 0x1940008017003e) (w 0xa8c0328013085e 0x120c025400180ca 0x1f43e6401386ea 0x32143e7404b8002)) (q (w 0x5c00087c50f9a 0xde423d802080cb 0x6bc19040218e7a 0x208c25b808d05ce) (w 0x10bc07b8c2701a6 0x1a7c00987c50d0e 0x1f34025806500e6 0x2f8427d8001002e))))) (q (q (q (q (w 0x6000807b0002 0x15540dc8a410b75 0x11d40638041022e 0x2942158429065e) (w 0x2cc3f984510b0a 0x27405b803300d2 0x403380f301ea 0x48c4274041802e)) (q (w 0x14945c483bd0bca 0x5fc2c28d33191a 0x2bb405e80ce8097 0xd5c26382f90452) (w 0x9e03380270f76 0x19620889591051 0x1d6c02580270fe5 0x16c4033845103c6))) (q (q (w 0x1fe40208001085e 0x16c401f4027802e 0x401386390caa 0xae40418228807f) (w 0x19c33186cd092e 0x5c27c8621085e 0x298411788348083 0xf8417380df0642)) (q (w 0x48434f804105d2 0x1fcc2288073104e 0x19542d886890096 0x188400b8639085e) (w 0x1a8c01f8001004e 0xcf43474027802e 0xef442784a70e4a 0x177c2f086270a46)))) (q (q (q (w 0x198453e88a901b2 0x88a01fc58518ae 0x3d417383291326 0x7c01f84a912fa) (w 0x10bc0008027002e 0x35413283d4807f 0x2e2417780230202 0x8e0eb86af1ac2)) (q (w 0x37c48b841914c1 0x8a020c55f0c42 0x217c5bb80590abe 0xfc5df82eb0b0a) (w 0x27415c40238002 0x112c1f0403f80ce 0x162c1068c0506f2 0x2fa034c2eb05d2))) (q (q (w 0x217c4278789104a 0x1b3417482eb00d2 0x3d44058827007e 0x400b8023003e) (w 0x2cc079842f004e 0x12c00f880a8047 0x8c2178001002e 0xf7c4b34077804e)) (q (w 0x1aec09a8a3280fb 0x8dc11986da811b 0x17ac14980f8813b 0x1c4435b8627026a) (w 0x5341f586911422 0x5f40bc86db1a5e 0x27403e8a5712ea 0x7fa052c08d00e6))))))) (q (q (q (q (q (q (w 0x2224016831313c6 0x5dc208853b01fa 0x17ac2c180d305a2 0x2ddc01d805f052e) (w 0x2940e882630c52 0x1bcc25b861914fa 0xba400f8765011a 0x13ec04684f7014a)) (q (w 0x186404884f90a36 0x403b807311ce 0xee0138023002e 0x2194411858b184d) (w 0x13dc052405f904e 0x239c02f82e9011a 0x78c025805f80e6 0x10bc00b806709f6))) (q (q (w 0x8e011803b0002 0x26201dca790099 0x160c54185b30b6a 0x16ac43288230d9a) (w 0x3b402640778c42 0x29e406f80a308ea 0xdb4056842a8123 0x14c0134099866e)) (q (w 0x1fba011c0290046 0x11c22640278222 0x34c25b82751772 0xc6a023c0f50532) (w 0x182402382e70036 0x9405b803304b6 0x3d40798067021e 0x4443f785b10166)))) (q (q (q (w 0x5c011800d0002 0x3c3fd400d8052 0x20c08b803a801f 0x1ec4076402580fe) (w 0x2224069804d005a 0x12dc12d86090532 0x852016c6190146 0x29e4047839300d6)) (q (w 0x14405e80f706ba 0x203430c80d7005a 0x94008807301de 0x16c400784b70146) (w 0x3443b38067002e 0x4440118001001a 0x1ec404b80088023 0x204076805d1646))) (q (q (w 0xb9c53c804d017a 0x1d9c05180250022 0x16c400784b701a2 0x19c000800d002e) (w 0x8c00a81110046 0x1f40fd85288013 0x161442787890d3e 0x1f244e58827007e)) (q (w 0x3d406280b30f9e 0x1f1400080f300f6 0x3621780170012 0x2c410c861f1229) (w 0x19c007c6850922 0x4600b80090f8a 0x213c25182c30f71 0x209c02c855f0d3e))))) (q (q (q (q (w 0x443e78bbf1396 0x10bc068817b0eaa 0x240068073002e 0x2403d80010b0a) (w 0x29c18082108023 0xdc14387550d0a 0x443e480010b62 0x5c00487c5001a)) (q (w 0x4841738090802b 0x543e7862100ee 0x1ec1438755096e 0x443e4803709f2) (w 0x16c4217800d00e6 0x5c00487c50002 0x41c000c00917c2 0xc6c0a481748013))) (q (q (w 0x11406180670152 0x1b32000c0010012 0xf92004c479152a 0x3c4348400d8942) (w 0x2a540d180c1160a 0x465a18621108e 0x68c00880c114f9 0x132008c621108e)) (q (w 0x2c4a00ac0bb0112 0x38c0ca4017912a 0x424044801503d6 0x4140e140158576) (w 0x1e2011c0f50492 0x15a012c2530d06 0xcb2016c04d0206 0xfe042803b84a2)))) (q (q (q (w 0x1f12016c0bd0059 0x304411404581ca 0x11fc2a780110346 0x3462840118c42) (w 0xfe42c288eb1432 0x43ae87fd0266 0x3ec0318956801b 0x4cc47a83f1160a)) (q (w 0x3244338842a808f 0x2dc02680eb00ca 0xc6c082804305ce 0x9d4344825303c2) (w 0x114407a86550146 0x13c01d40438002 0x360008801001a 0x93a01dc3891011))) (q (q (w 0xfcc0cd811d03e2 0x18e4006803b066a 0xd407a820f00c2 0x15ec0de81e0801b) (w 0x18143288033175a 0x8a43a288970c12 0xe3c006861906ba 0x3ac17c87bb0016)) (q (w 0x2334107802d000e 0x18407a86550146 0x15cc43c8032800f 0x1a0c0128117020a) (w 0x10a006c06101ea 0x2e2003c451000e 0x28c40044025819a 0x195413a868904a6)))))) (q (q (q (q (q (w 0x1c3fc80f50fe2 0xfc3ad40338002 0xcd417c8b850016 0x28c466802d08a2) (w 0xcc00687f70fe2 0x1e000800701ea 0xce19d855911a5 0x38201dc0010005)) (q (w 0xbac08a8a6105ea 0x2a5423d86cd05d2 0xfe00087f10ff2 0x13f43778a4700b5) (w 0xe5c22e871f0126 0x68c06088230d9a 0x18844238b430c82 0x1a402c4043952a))) (q (q (w 0x11ec01f86cd0aae 0x1fc43fc8a950086 0x13201fc0010076 0x17dc300810d0056) (w 0x36c1808117015e 0x2d400580a3005e 0x2e3fb868313a6 0x43f885391511)) (q (w 0x2741f385be8057 0x1af43db8b77026a 0x1c8c38e87210b16 0x2162021c485027a) (w 0x16cc052804d89e6 0x2a2414388e70b6e 0x6b432f81c700e6 0xac021862708aa)))) (q (q (q (w 0x1fcc30c85b10c72 0x43f8800b146a 0x328c4738c928057 0x1af43db813500da) (w 0x60a021c3790e22 0x43f88073066a 0x13c5638042809f 0x2c0158b430066)) (q (w 0x552005c0010fe2 0xfa015c33f11c6 0x114003803b0016 0x1d62003c0070076) (w 0x6c0f0804706be 0x2ec01787eb005a 0x4413a8b130d06 0x1f8c00180f50fca))) (q (q (w 0x1f92005c001000e 0x400387e3002e 0xc00587c3002a 0x1e00080070fc6) (w 0x78403a81050061 0x1a005c2510146 0x41402b40078052 0x4607a802503c2)) (q (w 0x42668bf500e1 0x440087e5000e 0x5601480011006 0x5440080490195) (w 0x1b7200bc001000e 0xba401080e10346 0x1a7c074801305d6 0x5c343810b00e6))))) (q (q (q (q (w 0x18844008007099a 0x1f1a009c001002a 0x43f2801301ca 0x32c00340138052) (w 0x19245168b7c802b 0x14e445984751582 0x1cc544818307b6 0x1c34383350196)) (q (w 0xba41b240178026 0xb2400384cd0d9a 0x6e27a8a430c42 0x217c2ca85210225) (w 0x1cfc004884f05ce 0x11e400e89030db2 0x188454a8015066a 0x4c00384cd002e))) (q (q (w 0x5e0298006802b 0x740704015802a 0xcd45a682eb0036 0x4c266800908f2) (w 0x540038039102a 0x2407287cc8013 0x2c6a004c0150fd6 0x1ba40d9868f02fe)) (q (w 0x562b08cca8027 0x142a004c0290011 0x1f1a00dc14f0ab6 0x13344018005003e) (w 0xef400c40058002 0x1c26688a90cc2 0x3da00cc0090b0a 0x250200ec5bf06ce)))) (q (q (q (w 0xb9c14a801d01ea 0x2ddc36d87290032 0x22bc58b84f50b12 0x161400380051316) (w 0x3d406240198012 0x1c00c801d8f9e 0x94402a80108033 0x202c3388b850eca)) (q (w 0x2400c809f003e 0x1c00e8001000e 0x32404d80228023 0x242d880dd01ce) (w 0x2200cc2bb0c3a 0x4ec405401d932e 0x640bb8197003a 0x1c04f80050022))) (q (q (w 0x2b446a887ce8023 0x140048011146a 0x177c15a4019800e 0x1cc47380a50db6) (w 0x1c2668009011a 0x7461381ac803b 0xa1c00d818307d6 0x186433880731512)) (q (w 0x27c2d8801f1016 0x133400280090022 0x160008019000e 0x25400785ff137d) (w 0x1d541a38061000e 0x71c48580871206 0x143e780370f92 0x4404f85b10032)))))))) (q (q (q (q (w 0x39400080070012 0x102002c007013e 0x1f1c02c8b7705d6 0x3d40048585177e) (w 0x279a007c001000a 0x3d400785571282 0x140048bbf05ce 0x239c04c870a801f)) (q (w 0x25ec037878906aa 0xd402a80eb0eba 0x1ef43fe86190012 0x460008005000e) (w 0x4407a80a30059 0x3c3e380090b62 0x76c004400f8002 0x12a007c005001e))) (q (q (w 0x460038009099a 0x1ff430c828700bd 0x1c26687c70022 0x3c00280090b62) (w 0xac02140118002 0x1c2668015194a 0x14310855718e6 0x1e00780110012)) (q (w 0x2a2428285b70099 0x1f240e3890b00e6 0x16c402c8007006e 0x24002855715a2) (w 0x394000800f0022 0x22a002c029002e 0x201440b8895001a 0x1d9a003c001000a)))) (q (q (q (w 0x9c46e8acb0016 0x133400385b10052 0x1e000800501ea 0x206406581db102d) (w 0x201400387fb007a 0x9a003c001000a 0x444003400981ca 0x40888804800f)) (q (w 0xa4001400b800a 0x400380050ff6 0x2ac00940038222 0x239c01489030366) (w 0x1cc00588dd0306 0x360008005000e 0x3405081db101d 0x2d040c183791226))) (q (q (w 0x20640398a9508f2 0xc00f84cd11ba 0x400280070016 0xa400440018222) (w 0x44400080050fa2 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  intro h10 h12 h14 h15 h28 h33 h36 h42 h44 h52 h53 h58 h59 h60 h64 h76 h78 h79 h94 h96 h100 h106 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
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
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755655 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4144,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1109 85),Z2047,(R u121 Z2940 121)⟩,⟨(R u78 Z284 78),Z1328,Z2343,Z3304⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u96 (R u79 Z1587 79) 96),Z2551,Z3613⟩,⟨Z946,(R u101 Z1892 101),Z2803,Z4002⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1159 85),(R u121 Z2106 121),(R u57 Z3106 57)⟩,⟨Z373,Z1372,Z2390,Z3373⟩,⟨(R u79 Z762 79),(R u96 (R (R Z1656 u80 80) u94 94) 96),Z2613,Z3747⟩,⟨Z983,(R u101 Z1933 101),Z2841,Z4026⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1213 96),Z2205,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z440 65),Z1447,(R u79 Z2421 79),Z3489⟩,⟨(R u85 (R u65 Z862 65) 85),Z1757,Z2680,Z3821⟩,⟨Z1033,(R u37 Z1972 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4052⟩⟩,⟨⟨(R u36 Z151 36),(R u57 Z1245 57),(R Z2299 u173 173),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z538 u15 15),(R (R Z1521 u14 14) u32 32),Z2472,Z3546⟩,⟨Z920,(R Z1814 u100 100),Z2770,Z3913⟩,⟨(R u85 Z1065 85),(R u36 Z2018 36),(R u57 Z2924 57),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4150,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1130 21),Z2057,(R u121 Z2944 121)⟩,⟨(R u78 Z291 78),Z1338,(R u78 Z2359 78),(R Z3311 u124 124)⟩,⟨(R u78 Z654 78),Z1592,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3649⟩,⟨Z957,(R u101 Z1898 101),Z2813,Z4008⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1170 85),(R (R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨Z389,Z1387,(R Z2406 u15 15),Z3425⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3755⟩,⟨Z992,(R u101 Z1937 101),Z2852,Z4032⟩⟩,⟨⟨(R u65 Z125 65),(R u96 Z1219 96),Z2220,Z3205⟩,⟨(R u65 Z450 65),(R u21 Z1456 21),(R u79 Z2427 79),Z3498⟩,⟨Z883,(R u36 Z1770 36),(R (R Z2698 u100 100) u124 124),Z3854⟩,⟨Z1039,(R u101 Z1987 101),Z2895,Z4058⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u121 Z1265 121),(R u101 Z2311 101),Z3258⟩,⟨(R u79 Z555 79),Z1566,(R Z2483 u80 80),Z3551⟩,⟨Z925,(R u36 Z1831 36),(R Z2778 u53 53),Z3981⟩,⟨(R u85 Z1073 85),(R u36 Z2022 36),(R u57 Z2928 57),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4159,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1141 21),Z2064,(R u121 Z2981 121)⟩,⟨Z332,Z1352,(R u78 Z2371 78),Z3321⟩,⟨(R u78 Z704 78),(R u79 Z1598 79),Z2589,Z3665⟩,⟨Z968,(R u37 Z1906 37),Z2823,Z4014⟩⟩,⟨⟨(R u65 Z70 65),Z1188,Z2188,(R u121 Z3143 121)⟩,⟨(R Z403 u80 80),Z1391,(R u79 Z2412 79),Z3449⟩,⟨(R (R u79 Z775 79) u80 80),(R u42 (R u36 Z1723 36) 42),Z2641,Z3769⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1941 101),Z2859,Z4040⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1225 96),(R (R (R (R Z2275 u76 76) u100 100) u106 106) u124 124),(R Z3209 u94 94)⟩,⟨(R (R Z509 u76 76) u106 106),(R Z1470 u157 157),Z2439,Z3506⟩,⟨Z897,(R u36 Z1775 36),(R u101 (R u85 Z2745 85) 101),Z3900⟩,⟨(R u21 Z1046 21),(R u101 Z1997 101),Z2904,Z4064⟩⟩,⟨⟨(R u36 Z160 36),(R u121 Z1277 121),(R u101 Z2322 101),Z3262⟩,⟨(R Z562 u76 76),(R (R Z1577 u15 15) u32 32),(R Z2487 u80 80),Z3602⟩,⟨Z929,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2793,Z3985⟩,⟨(R u21 Z1078 21),Z2026,(R u121 Z2932 121),Z4133⟩⟩⟩,⟨⟨⟨⟨Z35,Z4167,Z35,Z35⟩,(R Z1154 u151 151),(R u57 Z2076 57),(R u121 Z3039 121)⟩,⟨(R Z349 u69 69),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2383,Z3325⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R u96 Z1650 96),Z2593,Z3689⟩,⟨Z972,(R u37 Z1911 37),Z2837,Z4018⟩⟩,⟨⟨(R u1 Z91 1),Z1201,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3158⟩,⟨(R u1 Z421 1),Z1422,Z2416,Z3472⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1728 36),Z2645,Z3811⟩,⟨Z1022,(R u37 Z1960 37),Z2875,Z4045⟩⟩,⟨⟨(R u12 Z146 12),Z1231,(R u37 Z2284 37),Z3226⟩,⟨(R u12 Z520 12),(R u85 Z1493 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3522⟩,⟨Z903,Z1809,Z2765,Z3908⟩,⟨(R u85 Z1060 85),Z2009,Z2909,Z4090⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2332,(R u96 Z3294 96)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u96 Z1583 96),(R u121 Z2516 121),Z3609⟩,⟨Z941,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2797,Z3997⟩,⟨(R u21 Z1085 21),Z2031,(R u121 Z2936 121),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4146,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1112 85),Z2051,(R u121 Z2941 121)⟩,⟨(R u78 Z287 78),(R Z1335 u94 94),(R u42 Z2346 42),(R u96 Z3305 96)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u96 Z1588 96),Z2560,Z3642⟩,⟨Z953,(R u101 Z1894 101),Z2806,Z4003⟩⟩,⟨⟨(R (R Z61 u10 10) u130 130),(R u85 Z1166 85),(R Z2112 u106 106),(R u57 Z3111 57)⟩,⟨(R Z375 u136 136),Z1375,Z2394,Z3384⟩,⟨(R u79 Z763 79),(R u96 (R Z1657 u80 80) 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3749⟩,⟨Z985,(R u101 Z1934 101),Z2849,Z4027⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1216 96),Z2217,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z441 65),(R u21 Z1449 21),(R u79 Z2424 79),Z3491⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1760 u100 100) u106 106),Z2686,Z3823⟩,⟨Z1036,(R u37 Z1974 37),Z2887,Z4055⟩⟩,⟨⟨(R u12 Z152 12),(R u57 Z1248 57),(R u101 Z2304 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z550 79),(R (R Z1524 u14 14) u32 32),Z2475,Z3547⟩,⟨Z922,(R u36 Z1819 36),Z2771,Z3914⟩,⟨(R u85 Z1066 85),Z2019,(R u57 Z2925 57),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4152,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1131 21),(R Z2058 u100 100),(R u121 Z2945 121)⟩,⟨(R u78 Z293 78),(R Z1339 u94 94),(R u78 Z2365 78),Z3317⟩,⟨(R u79 Z657 79),(R u79 Z1595 79),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3651⟩,⟨Z959,(R u101 Z1901 101),Z2814,Z4009⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1171 85),(R (R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58) u170 170),(R u121 Z3132 121)⟩,⟨(R Z400 u80 80),Z1388,(R Z2408 u15 15),Z3427⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 (R u65 Z1703 65) 101),Z2626,Z3756⟩,⟨Z995,(R u101 Z1938 101),Z2855,Z4033⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1222 96),Z2221,(R Z3206 u94 94)⟩,⟨Z455,(R u21 Z1458 21),(R u79 Z2428 79),Z3500⟩,⟨Z894,(R u36 Z1771 36),(R (R Z2699 u100 100) u124 124),Z3866⟩,⟨Z1040,(R u101 Z1988 101),Z2897,Z4060⟩⟩,⟨⟨(R u36 Z157 36),(R u121 Z1268 121),(R u101 Z2313 101),Z3259⟩,⟨(R u79 Z556 79),Z1571,(R Z2484 u80 80),Z3560⟩,⟨Z926,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2790,Z3982⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2023 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4161,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1142 21),(R u57 (R u42 Z2067 42) 57),(R u121 Z3036 121)⟩,⟨Z333,Z1355,(R u78 Z2375 78),Z3322⟩,⟨(R u78 Z706 78),(R u79 Z1599 79),Z2590,Z3666⟩,⟨Z969,(R u37 Z1907 37),Z2824,Z4015⟩⟩,⟨⟨(R u65 Z71 65),Z1189,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨(R Z404 u80 80),Z1392,Z2413,Z3469⟩,⟨(R u12 Z795 12),(R u36 Z1724 36),Z2642,Z3773⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1957,Z2862,Z4041⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1226 96),Z2276,(R Z3210 u94 94)⟩,⟨Z512,(R u85 Z1487 85),Z2444,Z3517⟩,⟨Z898,Z1782,(R u101 (R u85 Z2746 85) 101),Z3901⟩,⟨(R u21 Z1049 21),(R u101 Z1998 101),Z2906,Z4084⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u121 Z1280 121),Z2325,Z3263⟩,⟨(R u12 Z570 12),(R (R Z1578 u15 15) u32 32),Z2488,Z3603⟩,⟨Z930,(R u37 Z1873 37),Z2794,Z3986⟩,⟨(R u21 Z1080 21),(R u36 Z2028 36),(R u121 Z2933 121),Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1156 85),(R u57 Z2080 57),(R u121 Z3040 121)⟩,⟨Z353,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2385,Z3327⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R u96 (R (R Z1653 u80 80) u94 94) 96),Z2594,Z3742⟩,⟨Z980,(R u37 Z1913 37),Z2838,Z4021⟩⟩,⟨⟨(R u1 Z92 1),(R Z1203 u32 32),Z2198,Z3166⟩,⟨(R (R Z429 u10 10) u137 137),(R u96 Z1425 96),(R u79 Z2417 79),Z3473⟩,⟨(R u21 (R u1 Z842 1) 21),(R u42 Z1729 42),Z2646,Z3816⟩,⟨Z1024,(R u37 Z1961 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4046⟩⟩,⟨⟨(R u36 Z148 36),Z1235,(R u37 Z2285 37),Z3227⟩,⟨(R u12 Z521 12),(R Z1496 u94 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3524⟩,⟨Z904,Z1810,Z2766,Z3909⟩,⟨(R u85 Z1061 85),Z2011,Z2910,Z4094⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u42 Z2335 42),Z3298⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44) u140 140),(R u96 Z1584 96),Z2541,Z3610⟩,⟨Z943,(R u101 Z1889 101),Z2799,Z3998⟩,⟨(R u85 Z1103 85),Z2035,(R u121 Z2937 121),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4147,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R Z1128 u94 94),Z2052,(R u121 Z2942 121)⟩,⟨(R u78 Z288 78),(R Z1336 u94 94),(R Z2353 u14 14),(R u96 Z3306 96)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u96 (R u79 Z1589 79) 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3644⟩,⟨Z954,(R u101 Z1895 101),Z2811,Z4004⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1167 85),(R u42 Z2122 42),(R u57 Z3112 57)⟩,⟨(R Z376 u136 136),Z1381,Z2399,Z3386⟩,⟨(R u79 Z764 79),(R u96 (R (R Z1658 u80 80) u94 94) 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3752⟩,⟨Z989,(R u101 Z1935 101),Z2850,Z4029⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1217 96),Z2218,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z443 65),(R u21 Z1452 21),Z2425,Z3495⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1762 u100 100) u106 106),(R (R Z2694 u100 100) u124 124),Z3824⟩,⟨Z1037,(R u101 Z1985 101),Z2888,Z4056⟩⟩,⟨⟨(R u36 Z154 36),(R u57 Z1251 57),(R u101 Z2307 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z551 79),(R (R Z1526 u14 14) u32 32),Z2478,Z3548⟩,⟨Z923,(R u36 Z1822 36),(R Z2776 u53 53),Z3916⟩,⟨(R u85 Z1068 85),Z2020,(R u57 Z2926 57),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4153,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1133 21),(R Z2059 u100 100),(R u121 Z2977 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R Z1340 u94 94),Z2369,Z3318⟩,⟨(R u79 Z660 79),(R u79 Z1596 79),Z2580,Z3661⟩,⟨Z962,(R u101 (R Z1904 u69 69) 101),Z2815,Z4010⟩⟩,⟨⟨(R u65 Z68 65),Z1180,(R (R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨(R Z401 u80 80),Z1389,Z2409,Z3443⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 (R u65 Z1704 65) 101),Z2630,Z3757⟩,⟨Z1001,(R u101 Z1939 101),Z2856,Z4034⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1223 96),Z2222,(R Z3207 u94 94)⟩,⟨(R u78 Z491 78),(R u21 Z1461 21),Z2435,Z3501⟩,⟨Z895,(R u36 Z1773 36),(R u101 (R u85 Z2736 85) 101),Z3868⟩,⟨Z1041,(R u101 Z1995 101),Z2901,Z4061⟩⟩,⟨⟨(R u12 Z158 12),(R u121 Z1271 121),(R u101 Z2317 101),Z3260⟩,⟨(R u79 Z557 79),(R (R Z1574 u15 15) u32 32),(R Z2485 u80 80),Z3598⟩,⟨Z927,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2791,Z3983⟩,⟨Z1076,(R u36 Z2024 36),(R u121 Z2930 121),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4163,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1143 21),(R u57 (R u42 Z2070 42) 57),(R u121 Z3037 121)⟩,⟨(R u79 Z334 79),Z1358,(R Z2376 u106 106),Z3323⟩,⟨(R u78 Z715 78),(R u96 Z1637 96),Z2591,Z3668⟩,⟨Z970,(R u37 Z1908 37),(R Z2829 u53 53),Z4016⟩⟩,⟨⟨Z88,Z1194,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨(R Z405 u80 80),Z1393,Z2414,Z3470⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u42 (R u36 Z1726 36) 42),Z2643,Z3774⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1958,Z2863,Z4042⟩⟩,⟨⟨Z139,Z1227,(R u37 Z2278 37),Z3211⟩,⟨(R u12 Z515 12),(R u85 Z1488 85),Z2450,Z3519⟩,⟨Z899,(R Z1791 u33 33),Z2753,Z3902⟩,⟨(R u21 Z1050 21),(R u101 Z1999 101),Z2907,Z4086⟩⟩,⟨⟨Z173,Z1282,Z2329,Z3292⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44) u140 140),(R u96 Z1580 96),(R u57 Z2490 57),Z3604⟩,⟨Z932,(R u37 Z1875 37),Z2795,Z3990⟩,⟨(R u21 Z1081 21),(R u36 Z2029 36),(R u121 Z2934 121),Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1157 85),(R u57 Z2083 57),(R u121 Z3041 121)⟩,⟨Z370,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2387,Z3328⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R u96 (R Z1654 u94 94) 96),Z2606,Z3745⟩,⟨Z981,(R u37 Z1914 37),Z2839,Z4024⟩⟩,⟨⟨(R u1 Z102 1),(R Z1204 u32 32),Z2200,Z3168⟩,⟨(R u65 Z434 65),(R u96 Z1431 96),(R u79 Z2418 79),Z3475⟩,⟨(R u21 (R u1 Z847 1) 21),(R u42 Z1730 42),Z2674,Z3817⟩,⟨Z1028,(R u37 Z1969 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4048⟩⟩,⟨⟨(R u12 Z149 12),(R u57 Z1239 57),(R u37 Z2287 37),Z3231⟩,⟨(R u12 Z522 12),Z1507,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3525⟩,⟨Z906,Z1811,Z2767,Z3910⟩,⟨(R u85 Z1062 85),(R u36 Z2016 36),Z2911,Z4096⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u42 Z2340 42),(R u96 Z3299 96)⟩,⟨Z618,(R u96 (R u79 Z1585 79) 96),Z2547,Z3611⟩,⟨Z944,(R u101 Z1890 101),Z2801,Z4000⟩,⟨(R u85 Z1106 85),Z2045,(R u121 Z2938 121),Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4149,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1129,Z2053,(R u121 Z2943 121)⟩,⟨(R u78 Z290 78),(R Z1337 u94 94),Z2358,(R u96 Z3310 96)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u79 Z1591 79),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3645⟩,⟨Z956,(R u101 Z1896 101),Z2812,Z4006⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1168 85),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨(R Z378 u136 136),Z1384,(R Z2404 u15 15),Z3422⟩,⟨(R u79 Z765 79),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3754⟩,⟨Z990,(R u101 Z1936 101),Z2851,Z4030⟩⟩,⟨⟨(R u65 Z118 65),Z1218,Z2219,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z449 65),(R u21 Z1455 21),(R u79 Z2426 79),Z3496⟩,⟨(R u85 (R u65 Z875 65) 85),Z1765,(R (R Z2697 u100 100) u124 124),Z3825⟩,⟨Z1038,(R u101 Z1986 101),Z2889,Z4057⟩⟩,⟨⟨(R u12 Z155 12),Z1256,(R u101 Z2310 101),Z3252⟩,⟨Z554,Z1553,Z2482,Z3550⟩,⟨Z924,(R u36 Z1825 36),(R Z2777 u53 53),Z3917⟩,⟨(R u85 Z1069 85),Z2021,(R u57 Z2927 57),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4155,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1140 21),(R Z2060 u100 100),(R u121 Z2979 121)⟩,⟨(R u79 Z331 79),Z1341,(R u78 Z2370 78),Z3319⟩,⟨(R u78 Z702 78),Z1597,Z2588,Z3663⟩,⟨Z967,Z1905,Z2816,Z4013⟩⟩,⟨⟨(R u65 Z69 65),Z1182,Z2170,(R u121 Z3138 121)⟩,⟨Z402,Z1390,Z2411,Z3446⟩,⟨(R (R u79 Z774 79) u80 80),Z1712,Z2639,Z3767⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1940 101),Z2858,Z4037⟩⟩,⟨⟨(R u65 Z128 65),Z1224,(R (R (R (R Z2273 u76 76) u100 100) u106 106) u124 124),(R Z3208 u94 94)⟩,⟨(R u78 Z502 78),(R u21 Z1462 21),Z2437,Z3505⟩,⟨Z896,(R u36 Z1774 36),(R u101 (R u85 Z2742 85) 101),Z3899⟩,⟨(R u21 Z1044 21),(R u101 Z1996 101),Z2903,Z4063⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u121 Z1274 121),(R u101 Z2320 101),Z3261⟩,⟨Z558,(R (R Z1576 u15 15) u32 32),(R Z2486 u80 80),Z3601⟩,⟨Z928,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2792,Z3984⟩,⟨(R u21 Z1077 21),Z2025,(R u121 Z2931 121),Z4132⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4164,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1144 21),(R u57 (R u42 Z2074 42) 57),(R u121 Z3038 121)⟩,⟨(R u79 Z335 79),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2382,Z3324⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R u96 Z1641 96),Z2592,Z3670⟩,⟨Z971,(R u37 Z1910 37),(R Z2832 u53 53),Z4017⟩⟩,⟨⟨(R u1 Z90 1),Z1195,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3155⟩,⟨(R u1 Z420 1),(R u96 Z1421 96),(R u79 Z2415 79),Z3471⟩,⟨Z830,(R u42 (R u36 Z1727 36) 42),Z2644,Z3810⟩,⟨Z1016,(R u37 Z1959 37),Z2869,Z4043⟩⟩,⟨⟨Z141,(R u96 Z1228 96),(R u37 Z2281 37),Z3225⟩,⟨(R u12 Z516 12),(R u85 Z1490 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3521⟩,⟨Z901,Z1808,Z2764,Z3905⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u101 Z2000 101),Z2908,Z4088⟩⟩,⟨⟨Z179,Z1288,(R u42 Z2330 42),Z3293⟩,⟨(R (R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44) u140 140),(R u96 (R u79 Z1582 79) 96),(R (R Z2511 u33 33) u53 53),Z3608⟩,⟨Z936,(R u37 Z1879 37),Z2796,Z3992⟩,⟨(R u21 Z1083 21),(R u36 Z2030 36),(R u121 Z2935 121),Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u85 Z1158 85),(R u121 Z2102 121),Z3105⟩,⟨Z371,Z1369,Z2388,Z3372⟩,⟨(R u79 Z761 79),(R u96 (R (R Z1655 u80 80) u94 94) 96),Z2607,Z3746⟩,⟨Z982,(R u101 Z1932 101),Z2840,Z4025⟩⟩,⟨⟨(R u1 Z103 1),(R Z1206 u32 32),Z2201,Z3178⟩,⟨(R u65 Z437 65),(R (R Z1444 u76 76) u124 124),Z2420,Z3488⟩,⟨(R u21 (R u1 Z849 1) 21),(R u42 Z1732 42),Z2677,Z3820⟩,⟨Z1029,(R u37 Z1970 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4049⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u57 Z1242 57),(R u37 Z2291 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z528,Z1518,Z2467,Z3545⟩,⟨Z908,(R Z1813 u100 100),Z2768,Z3911⟩,⟨(R u85 Z1064 85),(R u36 Z2017 36),(R u57 Z2923 57),Z4100⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u42 Z2341 42),(R u96 Z3300 96)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u96 Z1586 96),Z2548,Z3612⟩,⟨Z945,(R u101 Z1891 101),Z2802,Z4001⟩,⟨(R u85 Z1108 85),Z2046,(R u121 Z2939 121),Z4143⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
