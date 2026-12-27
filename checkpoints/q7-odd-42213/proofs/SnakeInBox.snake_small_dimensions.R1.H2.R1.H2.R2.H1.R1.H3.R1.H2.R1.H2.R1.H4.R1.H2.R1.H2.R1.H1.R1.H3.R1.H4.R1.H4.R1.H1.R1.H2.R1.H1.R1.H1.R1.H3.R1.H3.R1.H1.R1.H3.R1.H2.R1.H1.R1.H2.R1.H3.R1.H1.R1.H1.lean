import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2739389 : Store4 := (node (node (node (node (node (lf 57349) (lf 1433773) (lf 7583965201) (lf 141304224768189)) (node (lf 9731940485) (lf 1080961229026328720) (lf 1567320846489067610) (lf 3227955)) (node (lf 118209782145159) (lf 1548349) (lf 61029808365607) (lf 131951059927056)) (node (lf 95119098552453) (lf 1035941177349128326) (lf 132507192058031) (lf 1597566))) (node (node (lf 2483101701) (lf 15906250925) (lf 1522266157846519826) (lf 141304224686305)) (node (lf 13892706439) (lf 29140480991253) (lf 123710025162959) (lf 3195211)) (node (lf 12684845205) (lf 1135011022429913260) (lf 132506789404901) (lf 15302156388)) (node (lf 56627600613383) (lf 1695939) (lf 132507192107217) (lf 131956697071716))) (node (node (lf 1543577607) (lf 4058562945784431820814) (lf 47834326425623) (lf 3227925)) (node (lf 5570207763) (lf 34088551858214) (lf 141302345441489) (lf 3342685)) (node (lf 999903581619568790) (lf 4161241136) (lf 68727060930605) (lf 125355600674856)) (node (lf 8486322024707362447522) (lf 13758931085) (lf 1007667) (lf 8486322024707362447522))) (node (node (lf 2751537159) (lf 3288702993) (lf 15101272279) (lf 3162407)) (node (lf 12147925125) (lf 12416630952) (lf 59380406698052) (lf 3309935)) (node (lf 1859747) (lf 1026932878448541828) (lf 139104127393965) (lf 13087719478)) (node (lf 128104984289445) (lf 14966972615) (lf 8523833435) (lf 128104984289445)))) (node (node (node (lf 1106053) (lf 1925295) (lf 132505178595473) (lf 1153060609606910140)) (node (lf 13758505101) (lf 3557187603) (lf 53332690034775) (lf 3326271)) (node (lf 1476558856) (lf 4094074925) (lf 60480052543526) (lf 11275624488)) (node (lf 125905424130181) (lf 5436383241) (lf 1080995317913600174) (lf 15772336214))) (node (node (lf 4630683653) (lf 15906349229) (lf 14698602707) (lf 3162371)) (node (lf 360297316978098184) (lf 29140413874196) (lf 14967038159) (lf 3342667)) (node (lf 103364831690900) (lf 4228309039) (lf 128108541542568) (lf 1925283)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 141303419347121) (lf 131956831289446))) (node (node (lf 4764917767) (lf 11745419407) (lf 47834259308566) (lf 3162391)) (node (lf 10134659219) (lf 105015777091763) (lf 1153045214564843680) (lf 3318163)) (node (lf 1319057) (lf 1630403) (lf 59930162339885) (lf 138549740404776)) (node (lf 22542605918217) (lf 5436465223) (lf 67076786634802) (lf 22542605918217))) (node (node (lf 2751537157) (lf 62125695639569) (lf 6241869907) (lf 3309863)) (node (lf 3691175943) (lf 4094124083) (lf 486444291670442020) (lf 3219847)) (node (lf 55528357437477) (lf 6912925767) (lf 1957999) (lf 126456051843126)) (node (lf 101716705222793) (lf 16040714383) (lf 16846119099) (lf 101716705222793)))) (node (node (node (lf 1204359) (lf 1417261) (lf 132506252353681) (lf 69827243663455)) (node (lf 1171471) (lf 12282405043) (lf 69825498701903) (lf 3293509)) (node (lf 155035032051730) (lf 11658900734477227950124) (lf 131407277777063) (lf 12215148598)) (node (lf 8412490009117514285188) (lf 5369266184) (lf 62129856946225) (lf 125359358771296))) (node (node (lf 13221568645) (lf 3288719399) (lf 14497235140) (lf 3252619)) (node (lf 7674566190327676371080) (lf 101716973625493) (lf 53332622934096) (lf 3227987)) (node (lf 14966595735) (lf 69823216672815) (lf 1958123) (lf 16912769148)) (node (lf 127005338443943) (lf 7315529805) (lf 9445818464107210014928) (lf 16913358972))) (node (node (lf 11208351879) (lf 8781505959783715618958) (lf 119311441649815) (lf 3326231)) (node (lf 3556941829) (lf 105015642742935) (lf 1594330349893869602) (lf 3178861)) (node (lf 1335331) (lf 6778626117) (lf 139104396091621) (lf 117659824472116)) (node (lf 22542538801160) (lf 7449731143) (lf 1859795) (lf 22542538801160))) (node (node (lf 2751602697) (lf 132503030849705) (lf 4501428942933745877018) (lf 3244331)) (node (lf 47832446984199) (lf 12819341499) (lf 128108474179749) (lf 98965710602256)) (node (lf 29140078338053) (lf 56630687883271) (lf 69826572574799) (lf 12214845494)) (node (lf 8560118009301034123428) (lf 7583965263) (lf 68727732019261) (lf 8560118009301034123428)))) (node (node (node (lf 1597587) (lf 7315267629) (lf 1728595) (lf 69827176546398)) (node (lf 11745239183) (lf 12282388627) (lf 12913288357932669026382) (lf 3227975)) (node (lf 1794203) (lf 12685058221) (lf 1071984270166999206) (lf 14362632278)) (node (lf 30239724216359) (lf 1695949) (lf 62129789829168) (lf 138553498501216))) (node (node (lf 13221666949) (lf 3154436111) (lf 14497120404) (lf 3326211)) (node (lf 7674638256168252833928) (lf 846776247694688404) (lf 123710025179345) (lf 3195229)) (node (lf 12819062927) (lf 105015844192430) (lf 68727060930661) (lf 100066832859176)) (node (lf 127005875364007) (lf 3984911095072614285324) (lf 9445818464106941382832) (lf 16912466044))) (node (node (lf 13356032135) (lf 3288719377) (lf 999917878962176150) (lf 3195173)) (node (lf 12147925139) (lf 855785096552431766) (lf 59930162520133) (lf 3162479)) (node (lf 811043) (lf 15369609413) (lf 139104396091565) (lf 15772057652)) (node (lf 101716168335525) (lf 4058707078566841466894) (lf 2056315) (lf 101716168335525))) (node (node (lf 92368171745412) (lf 132503030833297) (lf 1126021967331868826) (lf 3178801)) (node (lf 118209782145171) (lf 16845889723) (lf 1044961022799544484) (lf 123154966773776)) (node (lf 88253503491431971867082756) (lf 127007486173319) (lf 13503521126143398363182) (lf 15436636262)) (node (lf 385069) (lf 62128917192781) (lf 68727664902204) (lf 385069))))) (node (node (node (node (lf 155653) (lf 1925293) (lf 101553901350691461298487312) (lf 139105067180221)) (node (lf 95117487743109) (lf 1466419) (lf 1567320846287716428) (lf 3178813)) (node (lf 963870385950048390) (lf 4094124085) (lf 56631493189671) (lf 138548129792016)) (node (lf 125905692598437) (lf 5436399685) (lf 132507191861423) (lf 123159664394326))) (node (node (lf 4630585349) (lf 12684992677) (lf 1761491) (lf 17249042672)) (node (lf 13892968591) (lf 33538661720085) (lf 15101321431) (lf 3244363)) (node (lf 12684845197) (lf 1564735) (lf 128108608659625) (lf 15435874339)) (node (lf 56628540203047) (lf 1794255) (lf 132507192107185) (lf 138553766936676))) (node (node (lf 2617319431) (lf 11879702695) (lf 52232641372183) (lf 3277077)) (node (lf 3422740499) (lf 34088551858198) (lf 141302345375905) (lf 3211615)) (node (lf 999903581619568782) (lf 507952) (lf 62129722466349) (lf 126455112319016)) (node (lf 8486285992611741450374) (lf 15906480269) (lf 811091) (lf 8486285992611741450374))) (node (node (lf 73735) (lf 7583703085) (lf 15034163414) (lf 3211559)) (node (lf 1237015) (lf 12416614568) (lf 59380406698020) (lf 3342703)) (node (lf 1351717) (lf 1630279) (lf 8855504637150434525356) (lf 117659958689846)) (node (lf 101716168319113) (lf 16040714439) (lf 8523833403) (lf 101716168319113)))) (node (node (node (lf 1204357) (lf 1532067) (lf 132506252353741) (lf 140754468946108)) (node (lf 11610988677) (lf 3959873587) (lf 69825498701915) (lf 3350935)) (node (lf 180232) (lf 8389107765) (lf 56631426072614) (lf 12080021539)) (node (lf 125906229502117) (lf 5369282628) (lf 1076488969238724782) (lf 131955757547606))) (node (node (lf 4630814725) (lf 15906218125) (lf 14430134419) (lf 3187075)) (node (lf 360314359609671688) (lf 32988905898004) (lf 1008928926708973774) (lf 3211601)) (node (lf 103364831690892) (lf 8523341879) (lf 131957033582760) (lf 16107044899)) (node (lf 88859811120685952352403462) (lf 1679437) (lf 132507057660081) (lf 138553901154406))) (node (node (lf 4765048839) (lf 16040452263) (lf 51682885550102) (lf 3227927)) (node (lf 7748434236364146507923) (lf 101717107957927) (lf 9445746397715736690848) (lf 3195235)) (node (lf 1843361) (lf 1728707) (lf 13429734148748914294828) (lf 11275321384)) (node (lf 26940786663433) (lf 6376005711) (lf 2056419) (lf 26940786663433))) (node (node (lf 73733) (lf 7583703057) (lf 8255152219) (lf 3326247)) (node (lf 5838659591) (lf 8254890043) (lf 59380406452260) (lf 9663963152)) (node (lf 29139809902597) (lf 5839052807) (lf 69826572574823) (lf 15772074038)) (node (lf 128105521225897) (lf 8781650092566125265038) (lf 1135045110511911098) (lf 128105521225897)))) (node (node (node (lf 1335431) (lf 3288703013) (lf 1080987069898670284) (lf 69827243663423)) (node (lf 1216014783430647814) (lf 12550840499) (lf 69825364451415) (lf 3342661)) (node (lf 155037179789339) (lf 12685107381) (lf 128108608413863) (lf 1597475)) (node (lf 8412526037914533249156) (lf 745549) (lf 62129856716849) (lf 126458870415456))) (node (node (lf 11074117765) (lf 4228259887) (lf 14497235092) (lf 3260675)) (node (lf 7674638247921714299016) (lf 846777897163571364) (lf 6510329948) (lf 3277139)) (node (lf 14966595727) (lf 11732696719070832541742) (lf 1925347) (lf 1032227)) (node (lf 100616656707719) (lf 6241755205) (lf 9445818464107210014896) (lf 1925246))) (node (node (lf 13355835527) (lf 1450033) (lf 122609976631495) (lf 3244315)) (node (lf 1243022085866012676) (lf 855785096552530086) (lf 15504023779) (lf 3244397)) (node (lf 303139) (lf 5167947781) (lf 132507057823949) (lf 123157382692916)) (node (lf 26391030841352) (lf 5302181903) (lf 1859763) (lf 26391030841352))) (node (node (lf 335881) (lf 132503030849681) (lf 16846151899) (lf 3260715)) (node (lf 10256777044238822162438) (lf 12685107355) (lf 130307497435301) (lf 100065222246416)) (node (lf 55528894341157) (lf 12027736550504854511622) (lf 69826572574767) (lf 14362894422)) (node (lf 8560081976655523119240) (lf 62128917192783) (lf 68727731888189) (lf 8560081976655523119240)))) (node (node (node (lf 873787397950718084) (lf 4094009381) (lf 6107619411) (lf 69827176546366)) (node (lf 13892722831) (lf 12550824083) (lf 12913288357382577635406) (lf 3293511)) (node (lf 14698373275) (lf 139100905971885) (lf 1044962122311188646) (lf 15033172003)) (node (lf 56628003282983) (lf 1679555) (lf 62129789599792) (lf 15033417824))) (node (node (lf 13221798021) (lf 7449468967) (lf 1761367) (lf 3350935)) (node (lf 1204243) (lf 846777897163456660) (lf 141302345490649) (lf 3244381)) (node (lf 14966841499) (lf 4228358193) (lf 62129722662989) (lf 13087604776)) (node (lf 127005338427527) (lf 14027432133) (lf 9445818463007429755056) (lf 127005338427527))) (node (node (lf 7305658333200028598407) (lf 7583703087) (lf 972895731106496662) (lf 3227941)) (node (lf 12147925125) (lf 855784546461073558) (lf 59930162520101) (lf 3211631)) (node (lf 1351843) (lf 13758931077) (lf 139104127590605) (lf 131953475846196)) (node (lf 92919941079177) (lf 14027448519) (lf 8523849851) (lf 92919941079177))) (node (node (lf 92368641532038) (lf 132503030800529) (lf 68725987057755) (lf 3211569)) (node (lf 12282159239) (lf 12550824091) (lf 1062975421309026468) (lf 125353990062096)) (node (lf 88255274378863047984037892) (lf 127008023044231) (lf 13503584177088541343790) (lf 1925315)) (node (lf 483373) (lf 53331750395921) (lf 68727664771132) (lf 483373))))) (node (node (node (node (lf 155655) (lf 1433763) (lf 132506252353743) (lf 141304224653501)) (node (lf 112709673787525) (lf 3691421747) (lf 1567320846489067596) (lf 3211583)) (node (lf 1543675913) (lf 8389107771) (lf 61029808136231) (lf 9664708624)) (node (lf 99517145063557) (lf 4765294601) (lf 131407143362735) (lf 125358687682646))) (node (node (lf 1409392645) (lf 11611185293) (lf 1794259) (lf 17249042656)) (node (lf 927837190414786694) (lf 32988906012708) (lf 15101321423) (lf 3260747)) (node (lf 12684894357) (lf 4228341815) (lf 132506789404841) (lf 15436374118)) (node (lf 56628540137479) (lf 1925327) (lf 141303419347177) (lf 15301853284))) (node (node (lf 4764803079) (lf 16040468655) (lf 51682885648454) (lf 3293461)) (node (lf 5570224147) (lf 30239925518358) (lf 1013431976446263456) (lf 3244383)) (node (lf 999903581619536014) (lf 491568) (lf 68726792429645) (lf 15771959336)) (node (lf 1384489) (lf 1062963875027648652) (lf 811059) (lf 1384489))) (node (node (lf 2751537159) (lf 3288670225) (lf 1794139) (lf 3227943)) (node (lf 3691175955) (lf 1531963) (lf 486444291670442020) (lf 3252619)) (node (lf 29140078370853) (lf 5839118407) (lf 9298240007368015970476) (lf 123157516910646)) (node (lf 128105521160357) (lf 13893165199) (lf 16980599003) (lf 128105521160357)))) (node (node (node (lf 1335429) (lf 1925307) (lf 123709085556881) (lf 139105000063164)) (node (lf 13758734477) (lf 3691405331) (lf 53332690001999) (lf 3178821)) (node (lf 163848) (lf 8389107757) (lf 60480052314150) (lf 12080930868)) (node (lf 125906229436549) (lf 4698177544) (lf 1974385) (lf 138552827412566))) (node (node (lf 10000343173) (lf 8707709976289488437388) (lf 14564352149) (lf 3195139)) (node (lf 360314359609655304) (lf 103915996995749) (lf 1843297) (lf 3293521)) (node (lf 103364831641740) (lf 8523341871) (lf 131957033566376) (lf 16107462768)) (node (lf 100617059377319) (lf 5436448837) (lf 141303419314353) (lf 15436071014))) (node (node (lf 11208302727) (lf 16040583343) (lf 122610110881991) (lf 3277079)) (node (lf 1220629) (lf 105015777091751) (lf 1859683) (lf 3309923)) (node (lf 15100813457) (lf 1859779) (lf 13429788193594314162220) (lf 100067638165556)) (node (lf 26940786647049) (lf 7449747535) (lf 2056403) (lf 26940786647049))) (node (node (lf 2751602697) (lf 91882494582086001678942224) (lf 6376087635) (lf 3162411)) (node (lf 5838921751) (lf 4228341811) (lf 125909316706469) (lf 10939924496)) (node (lf 55528894308389) (lf 6912794631) (lf 62129856897103) (lf 131953610063926)) (node (lf 128105521160329) (lf 1712209) (lf 2072701) (lf 128105521160329)))) (node (node (node (lf 1597575) (lf 4094042157) (lf 1008921229322190992) (lf 69827243532351)) (node (lf 9731956871) (lf 12148170899) (lf 69825364418639) (lf 3162439)) (node (lf 1269907) (lf 139100906021045) (lf 131407143297191) (lf 1597603)) (node (lf 8412526040113556504708) (lf 745551) (lf 62129722499121) (lf 15772418144))) (node (node (lf 13221601413) (lf 7449485359) (lf 118761350267028) (lf 3293443)) (node (lf 7674638256168252850316) (lf 846777897163571348) (lf 6510329936) (lf 3342675)) (node (lf 10403111055) (lf 12819325111) (lf 2056427) (lf 1335422)) (node (lf 127005875314855) (lf 7315497029) (lf 8892402629997261095088) (lf 138554572243056))) (node (node (lf 11208417415) (lf 3288719401) (lf 122609976533143) (lf 3293467)) (node (lf 12147925139) (lf 855785096552530070) (lf 8634112179769926238370) (lf 3309933)) (node (lf 319523) (lf 6778560517) (lf 132507057823917) (lf 125356405981236)) (node (lf 26391030824968) (lf 7449862223) (lf 1728691) (lf 26391030824968))) (node (node (lf 92918464454791) (lf 97318390276241) (lf 14967070875) (lf 3309867)) (node (lf 12282159251) (lf 16845873339) (lf 1062977070778040516) (lf 13087408144)) (node (lf 55528357404677) (lf 127008023109831) (lf 69826438291535) (lf 15033983072)) (node (lf 8560118005452542083208) (lf 6510223437) (lf 68726792364093) (lf 8560118005452542083208)))) (node (node (node (lf 1089541) (lf 7315234853) (lf 5839151123) (lf 69827176415294)) (node (lf 113811198713999) (lf 1482805) (lf 123710025195735) (lf 3342663)) (node (lf 12550627475) (lf 16980091061) (lf 1071984270166769830) (lf 15033720928)) (node (lf 30239321546759) (lf 1794253) (lf 62129655382064) (lf 126459138850916))) (node (node (lf 7231862348606289805445) (lf 4228243471) (lf 52232641470535) (lf 3326223)) (node (lf 1543675923) (lf 1499191) (lf 123710025179297) (lf 3277149)) (node (lf 855771900466610318) (lf 4161241136) (lf 62129722662957) (lf 117659019165736)) (node (lf 127005875298439) (lf 15906513101) (lf 1007715) (lf 127005875298439))) (node (node (lf 1122313) (lf 3288703017) (lf 999917878962077846) (lf 3309861)) (node (lf 1220741) (lf 101717107974313) (lf 55531981545509) (lf 3244399)) (node (lf 1368227) (lf 125907840311429) (lf 139104127590573) (lf 138550545711156)) (node (lf 128104984289447) (lf 16040730831) (lf 8389615707) (lf 128104984289447))) (node (node (lf 92368641532036) (lf 797232803100295312) (lf 68725987057741) (lf 3326257)) (node (lf 14429642887) (lf 16845856923) (lf 1062977070777794724) (lf 126453501706256)) (node (lf 88255274414894044026257412) (lf 1035945575865442498) (lf 13503584176538181550126) (lf 16107724912)) (node (lf 483375) (lf 7584096337) (lf 68726725247036) (lf 483375))))) (node (node (node (node (lf 1161947396767268868) (lf 1532079) (lf 123709085573265) (lf 140754468946156)) (node (lf 11611021453) (lf 3959857203) (lf 1826911) (lf 3277119)) (node (lf 180244) (lf 68723570860085) (lf 60480052543558) (lf 11274616867)) (node (lf 125906229469349) (lf 5436399625) (lf 1080995317913796814) (lf 126458199326806))) (node (node (lf 2483200005) (lf 15906218149) (lf 1728659) (lf 17248944352)) (node (lf 1187857) (lf 32988906012692) (lf 14967070935) (lf 3293515)) (node (lf 87971266199692) (lf 8523341883) (lf 132506789388457) (lf 1925155)) (node (lf 88858040197222780681601030) (lf 1794243) (lf 132507057856721) (lf 15772467302))) (node (node (lf 2617434119) (lf 12819226791) (lf 51682885648406) (lf 3326229)) (node (lf 3025491222364862709779) (lf 34088551759894) (lf 1153045214564909216) (lf 3277151)) (node (lf 999903581216882830) (lf 1614019) (lf 68726792429613) (lf 131952670539816)) (node (lf 26940786663461) (lf 1695823) (lf 679987) (lf 26940786663461))) (node (node (lf 1140924421) (lf 7583703081) (lf 6376104027) (lf 3260711)) (node (lf 5838659603) (lf 4228358203) (lf 55531914428452) (lf 3187075)) (node (lf 24741763391493) (lf 6912860231) (lf 9298226494919463764140) (lf 125356540198966)) (node (lf 128104447385737) (lf 16040845519) (lf 16980598971) (lf 128104447385737)))) (node (node (node (lf 1597573) (lf 1053944579064430754) (lf 132505178579089) (lf 140754468831420)) (node (lf 918828891648401540) (lf 92484965266054652776169490) (lf 69825498701911) (lf 3227973)) (node (lf 1269787) (lf 68723570810925) (lf 128108608643271) (lf 12214255651)) (node (lf 6641602578041397330052) (lf 5369282568) (lf 62129856946257) (lf 14362329174))) (node (node (lf 11074084997) (lf 1433647) (lf 14564237461) (lf 3227907)) (node (lf 6493974569610265067656) (lf 103916265447589) (lf 53332690051153) (lf 3162451)) (node (lf 10805797007) (lf 69823216705591) (lf 1941739) (lf 16912449571)) (node (lf 96218610196615) (lf 6241787981) (lf 132506789224625) (lf 16108052592))) (node (node (lf 13355786375) (lf 16040452239) (lf 122610110881943) (lf 3293463)) (node (lf 3556941843) (lf 101717107859607) (lf 6913040483) (lf 3342691)) (node (lf 15100813457) (lf 1613893) (lf 13429788191944442740780) (lf 13087703092)) (node (lf 26391030841380) (lf 6375989319) (lf 2056371) (lf 26391030841380))) (node (node (lf 139273) (lf 97318524493969) (lf 8255168603) (lf 3195179)) (node (lf 47832446984211) (lf 8254906427) (lf 130307766132933) (lf 92368640737296)) (node (lf 55528088969221) (lf 56630687948871) (lf 62129856897071) (lf 138550679928886)) (node (lf 6789194545579406164104) (lf 6510223439) (lf 68727732019293) (lf 6789194545579406164104)))) (node (node (node (lf 1335443) (lf 3288702989) (lf 1080978823360118928) (lf 69826438225983)) (node (lf 96216999387271) (lf 12550856883) (lf 12913153249393756520526) (lf 3211591)) (node (lf 1532059) (lf 16980091067) (lf 1071984270166999238) (lf 14362001443)) (node (lf 1368103) (lf 181425459019852) (lf 62129789829200) (lf 131956428636256))) (node (node (lf 11074183301) (lf 4228243495) (lf 14094467220) (lf 3318163)) (node (lf 7674638256168252850312) (lf 828761849185206420) (lf 6510313552) (lf 3178845)) (node (lf 14966546583) (lf 12819292335) (lf 1941613) (lf 98967321215016)) (node (lf 127004935774343) (lf 7315628109) (lf 9445818464107209818288) (lf 16107159664))) (node (node (lf 13355901063) (lf 62125695688745) (lf 999917878962176198) (lf 3178789)) (node (lf 1220755) (lf 828762948696850582) (lf 1876069) (lf 3342701)) (node (lf 417827) (lf 1459221259950268420) (lf 139104396091597) (lf 126455917625396)) (node (lf 97318121824421) (lf 7449731087) (lf 137454121795762) (lf 97318121824421))) (node (node (lf 92918464454789) (lf 132503030833321) (lf 16846119067) (lf 3326251)) (node (lf 14429642899) (lf 12819325083) (lf 1062977070778040484) (lf 117657408552976)) (node (lf 55528894275589) (lf 118211393151111) (lf 69826438291503) (lf 15302418532)) (node (lf 8560118009301034123400) (lf 7583965261) (lf 68727664902236) (lf 8560118009301034123400)))) (node (node (node (lf 1409359877) (lf 7315365933) (lf 6107586579) (lf 69826371108926)) (node (lf 11745222791) (lf 33538661834789) (lf 15101321435) (lf 3162443)) (node (lf 12684894363) (lf 16980091053) (lf 1071983720075411622) (lf 15301640227)) (node (lf 56628540153895) (lf 1925325) (lf 141303419363565) (lf 15772450916))) (node (node (lf 1105927) (lf 7449600047) (lf 52232641470487) (lf 3178773)) (node (lf 3422724115) (lf 34638307581975) (lf 141302345490641) (lf 3293533)) (node (lf 999887088542466190) (lf 507964) (lf 68727060930637) (lf 123156577386536)) (node (lf 6715398561535624495238) (lf 15906480325) (lf 1007699) (lf 6715398561535624495238))) (node (node (lf 1140924423) (lf 62125695672361) (lf 999917328870719638) (lf 3326245)) (node (lf 1482901) (lf 12416630964) (lf 59930162274341) (lf 3285391)) (node (lf 1466531) (lf 15369543813) (lf 130307497500845) (lf 12080627764)) (node (lf 101716705222821) (lf 14027448463) (lf 8389615675) (lf 101716705222821))) (node (node (lf 1155085) (lf 1080961229026328744) (lf 1567305453124927564) (lf 3195187)) (node (lf 14429905047) (lf 9224227824150620029082) (lf 1892455) (lf 15771762704)) (node (lf 99517413531813) (lf 963883583311200390) (lf 132507192058063) (lf 16913031292)) (node (lf 1342104577880981538) (lf 6510223377) (lf 141304224768237) (lf 1342104577880981538))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb523ddc3690889 0x176c30e47bd8522 0x1f062df861c8f7f 0x112a3e1c3c1011d) (w 0x66416047c586d2 0x19c40bd81ff0662 0x18bc31586310cae 0x14623e3c0070c52)) (q (w 0x3b408347c98ba6 0x1f362b5861a8f97 0x18743e7c5c10585 0x129424f83a88fa3) (w 0x1f562e384468fa7 0x181c3ebc5cd0865 0x1f6e14282c28fb3 0x199a3eec5db0bf5))) (q (q (w 0x133c28346678dbe 0x1f8637486a08fbf 0x18623f1c55109e9 0xa1415447e58bb6) (w 0x1fa62df86188fcf 0x176c30d47eb888a 0x61c3cf820e8fdb 0x18723f7c15b02fe)) (q (w 0x6dc02d47f18656 0x1fd60bf820e8fe7 0x1fde010801f0fcd 0x8e611e82390581) (w 0xcca11ec3230685 0x1fe62e082870c32 0x193a3fdc5510c1d 0x1b2435346378c6e)))) (q (q (q (w 0x193e0ff83970cea 0xad23fec1b305ad 0x1faa3ffc0d9052a 0xb521e9c3d307ae) (w 0x18ec33b43d78646 0x108c219467783fe 0x200e2e284e69003 0x83a402c31d0c15)) (q (w 0x1b9432548078bce 0x194631d86508c97 0xd0a404c5570c1d 0x454065480b8656) (w 0x203e06b8299101b 0xad2408c1b50a39 0x6b416c4813863a 0x37c1488812902b))) (q (q (w 0x205e26784e69027 0x187240cc5370c1d 0x175416b481b8bc2 0x19d633a81fe903b) (w 0x162a40fc56b0c3d 0x15ac283482187c6 0x9dc2dd4823899e 0x1f0422348258ab2)) (q (w 0x57c16b8710904f 0xcac160482982ba 0x20b613583449057 0x4f41f084750955) (w 0x1f8436d4475828a 0x20be2bc84ab872e 0x17043f84831865a 0x1b9431748339056))))) (q (q (q (q (w 0x20de0038671106b 0x20e618a831b041d 0xe5c00388350d45 0x1fd63fa82b6906b) (w 0x138a41dc2850549 0x123c222483d8b7a 0x210608c8478907f 0x83a421c2850581)) (q (w 0xce2422c317063e 0xbde0a2813f05ee 0x32a31cc63b0c71 0x88c107463b852a) (w 0x1ef415b82b5066a 0xa5c2eb48478522 0x212e14b820e9093 0x210a426c5db0bed))) (q (q (w 0x5b4273484f8656 0x1d9c29c876c90a3 0x21561fe84b690a7 0xd1242bc0ed058d) (w 0x3b422548598616 0x21762a085f890b7 0x17e242fc26703a5 0x38c08548618b22)) (q (w 0x18c4317800690c7 0x18c61f685b88c5f 0xe32432c1170281 0xc2c2fd486780e6) (w 0x21ae33b86e290d3 0x17da436c0e3020d 0x212c16a486f876a 0xaca425c15d0372)))) (q (q (q (w 0x6c410748718522 0x21d6191861a90e7 0x21de03983fd071d 0xa9a41bc83703fd) (w 0x21a6434830b0b82 0x7fa43cc3fd0715 0x171416046718ce2 0x21f62de84e090f7)) (q (w 0x83a351c6a3072d 0x1fd243fc3190626 0x1fd629a85cf05ea 0x1bba440c5bf0bf5) (w 0x13da441c07300de 0x170430e48858aba 0x18ac3148006910f 0x18ae071844a8c53))) (q (q (w 0xea2444c0e90215 0x334083488b8232 0x15e4193886a911b 0x21ae30c861d047e) (w 0x10ca447c2850589 0x5240964891819a 0x164e2c984b49127 0x51a44ac35f09f1)) (q (w 0x14e42fb411f823e 0x225e068810c828f 0x4a244cc16d03a1 0x21c05a489b822a) (w 0x227e14182d4913b 0x10e2450c2790169 0x52438248a386be 0x229e0668436914b)))))) (q (q (q (q (q (w 0x1cc44c48a9854e 0x22b6247874a9157 0xa642eb48af8e7a 0x35c40648b1884e) (w 0x203e213880e901b 0x4a2459c283056d 0x108c22c48b58232 0xbf417d85d6916f)) (q (w 0x150418785f885f7 0xe5c3f086c285fb 0xc8224dc49b0fc3 0x9941a242f385e6) (w 0x22e62b986188643 0x5140a083e51115 0x10d2445c3490fa6 0x171427148bb8846))) (q (q (w 0x74a45fc2a9117b 0x170c28348c180e6 0x10041c748c38892 0x231e04c80b6918b) (w 0x115a464c56b0c31 0xd3c27d48cb8942 0x233e2678508919b 0x234602b805905ad)) (q (w 0x4b2469c3e30b11 0x15dc32748d5844a 0x170c28548d78aea 0x236e269851891b3) (w 0x1f4a46ec56b0a11 0x17e23e9c74f0eb2 0xd8c28f48df8a72 0x13aa471c56911c3)))) (q (q (q (w 0x144c16b48e58a72 0x26412848e788b6 0x23ae0dc82d291d3 0x133c476c3690a15) (w 0x23c646c844891df 0xbfa479c5690c31 0x118445b42ff822e 0x23d61a784e6916f)) (q (w 0x111247bc1170251 0x182247cc36911b2 0xda422448fb8aa2 0x23fe027851a91fb) (w 0x1f92480c363071d 0xd3c1c849038ad6 0x241e2e982b6920b 0x146a31cc639000d))) (q (q (w 0xe42484c4d30a42 0x10042ce490b80e2 0x243e1b4850c921b 0xb4a488c0990289) (w 0x91c16b49138496 0x83c123c2910f7a 0xd8c22249158bce 0x246619182d8922f)) (q (w 0x1c0248dc56b0b31 0x51248ec26704ca 0x247e19b82d90492 0x4b2490c4110171) (w 0x133c28549238066 0x211e1238846924b 0x13ea493c4d30a2d 0x642494c6070b96))))) (q (q (q (q (w 0x1f0a495c033044a 0x56c49547c3806a 0x7060ae81c09257 0x162a2f5c5350bd5) (w 0x14c42c3458b8a62 0xdf61a4837c8b0f 0x13521c0c3490701 0xd241bf44d5869a)) (q (w 0xd861a3836086ff 0x70a0dfc15d037d 0x14c42c441c382ba 0x158e29785628b13) (w 0x159a2b2c52f0ac9 0x56c0c845678a5e 0x63e0ad818e8323 0x6520c9c15b0325))) (q (q (w 0x14c4410419582b6 0x234e29888d29043 0x6aa0d3c155034d 0x5540d441ab82aa) (w 0xa3e0ab828e8353 0x5ea0bcc15302f1 0x54c0be417b82a6 0x222e0a5888a82fb)) (q (w 0x1fe21e9c49507a5 0x54c3e347f9850a 0x18d631a80068f8f 0x1a316c62d000d) (w 0x19b40ff40078c66 0x19b633781fe8c67 0xa3a0ffc67303fd 0x19fc147466f8d02)))) (q (q (q (w 0x19ce34f8396851f 0xe5a33fc6a1072d 0x1a9c1cb46818d4a 0xe5e35483968d3f) (w 0x1082350c6b10841 0x1ad421046a58d66 0x108635784208d4f 0x1342354c6cf09a1)) (q (w 0x1b3426846af8d96 0x1926373864889a3 0x1a52330c6e70cc1 0x1b9c36c46958dce) (w 0x18ce37386328d63 0x1082339c6e70ce5 0x1ba432c44218dce 0x1ace37486b88cb3))) (q (q (w 0x19b2316c6e90c59 0x1ba4147466d8dd2 0x19fe374867e851f 0x1902357c6e90d5d) (w 0x1b9432d46418dca 0x199637286648cb7 0x1a62347c6e50d1d 0x1b9433746998dca)) (q (w 0x1a8637286a08cdf 0x7fa003c6df000d 0x1b7c34041ff8dbe 0x191636486448d03) (w 0x1a4232ac6c90ca9 0x1b2434d46918d92 0x1ab636486ac8d37 0x18d235ac6c90d7d))))))) (q (q (q (q (q (q (w 0x1b2434f46358d92 0x1a2634586888d3f 0x197a31ec68b0c79 0x1a2c335465f8d16) (w 0x191e34586468cd7 0x6a33ec68b0cf9 0xe8400d468b8ef6 0xd2e1a5801a8743)) (q (w 0x6a1a3c3470035 0xd2400d46b98e26 0xd361a6801a8693 0x6a1cdc39b0035) (w 0x1cec00d43a7874e 0x1b263bb801a8d7f 0x6a365c77f0035 0x1df400d46cd8f02))) (q (q (w 0x1b663b9801a8d9f 0x6a36fc7610035 0x1dd400d46e58ef2 0x1ba63a7801a8dcf) (w 0xea200dc6f50035 0x1c541d440198032 0x3e00783a88deb 0x1bd200ac0150751)) (q (w 0x1ca434543a98e52 0x13560b084d48d17 0xd3235cc1510d71 0x564354434d82c2) (w 0x13460ac84d08d53 0x1afa357c1590d5d 0x1c8436446bf8e12 0x1b2e39886ca8d93)))) (q (q (q (w 0x1b3a366c7350d99 0x1c6436c46cf8e5a 0x1b7e38886de8db3 0x1b9a372c7250dc9) (w 0x1c3437446e78e3a 0x6e376801a8dd3 0xaa2376c84b05b1 0x5b445f46f58b8a)) (q (w 0x1c5629b84fa8e27 0xa92394c16d09d5 0x20da39dc16d1006 0x5ac3a7c289050e) (w 0x146a3b0c2ab054e 0x8a43054773836a 0xefc2e687758ac6 0x1dde3ec84330872))) (q (q (w 0x24323bcc285054d 0x193a3bdc26b0a72 0x138c2738219076a 0x1dfe1b487568efb) (w 0x112c20e836b0c5d 0x15ac3ab4781888e 0x9ac1a1484b8eb6 0x24360c282b6917f)) (q (w 0xefc3bac7750c0d 0x6d428c492d8862 0x24c60b682a4925f 0x186a499c34f086d) (w 0x172c2ec851f0ad2 0x24de11580b8926b 0x17da49cc0370565 0xe4249dc4e30b7a))))) (q (q (q (q (w 0xfe425b493d87fa 0x182c1108806927f 0x68441b48078c1e 0x1a0c18849418336) (w 0x39431743118c66 0x250e039810c8d07 0x206a4a2c5890a3d 0xfe41cb481b8916)) (q (w 0x14ec1cb43f387e6 0x252630985c8928f 0x165a4a5c5cf0c19 0x67c467494d8a76) (w 0x1c32680f2929f 0x5bc145883692a3 0x12d24a9c1d10582 0x99c1a249558c2e))) (q (q (w 0x5540a981ce92af 0x129c214884092b3 0x3dc065495b8bca 0x45414a80cb8856) (w 0x1c326495d81aa 0x1a7c36a854e92bf 0x258e14682c292c3 0x13742e4496581ca)) (q (w 0x25a62e382c292cf 0x120a4b5c5e70c15 0x119c4b6c6730d6e 0x25c603981d492df) (w 0x37c219497382c6 0x75426f859c92eb 0x25de03983fd0722 0xb124bcc5c10581)))) (q (q (q (w 0x54366497b833a 0x2ba4bec7b3001e 0x1e924bfc095010e 0x138c38f498189c6) (w 0x165a4c1c15302b2 0x3a4341498587aa 0x261e06981088d07 0x229a4c4c0730215)) (q (w 0xe44086898b869e 0x1b324c6c07307fa 0x14e4270498f8202 0x264e2ed88de9323) (w 0x6aa4cac3fd0b35 0xd824cbc4e3099e 0x4b421b83c1006a 0xa2c2e4499981be))) (q (q (w 0x26762ef85fa9337 0x2da4c6c4231319 0x17544cc499f812e 0x24ae096892b0572) (w 0x26343c2826712ed 0x8cc11a861a92ef 0x2686066810c931b 0xaec15c829105c1)) (q (w 0x42c02381d09347 0x1b442a649a580c2 0x26a61d889a78ce6 0x8644d349ab8432) (w 0x8c44bc898c935b 0xa427549798466 0x17140e382c0935f 0x15324d8c4e109d6)))))) (q (q (q (q (q (w 0x18fc06949b38432 0xcdc47449b58c52 0x26de014810c91d3 0xe5a4dcc3551369) (w 0x19464d280f30ca2 0xcfc1cb83270ced 0x84c4d1830104aa 0x2f44c1865102c6)) (q (w 0x43408589ab019a 0x25dc0e2807307ea 0x20d2328c48b0796 0x260c19589b106aa) (w 0x42c4d580bd01d2 0x194403983f5021a 0x194624583cb12ee 0x269402484df10cd))) (q (q (w 0x1534368864901e6 0x42c08680bd0432 0xd544af464980e6 0x2f44d284eb01e6) (w 0x20d6039810b021a 0x257e176866f0ce1 0x2544024896710cd 0x268c180833f12be)) (q (w 0x11bc41a816302de 0x95412e849b08da 0x33405e86491306 0x1cc1fa810d0216) (w 0xf2c4bb81c5053a 0x55c2e446498ca2 0x219c1aa84d90c52 0x9542bd894f06e6)))) (q (q (q (w 0x11b423786950d62 0x8642a689a70da2 0x3a408680bd0796 0x13aa26cc0730216) (w 0x19d241ac0bd1372 0x5bc4a98635064a 0x95412e8835038e 0x2f407484d91306)) (q (w 0x1cc1fa810d0216 0x25dc14e86510c92 0x186a26cc4b70966 0x171428546498af2) (w 0x40407c86ca8ca3 0x8cc11882c6906b 0x5540ab882a92a7 0x3cc00080d292cf))) (q (q (w 0x16dc395864e9363 0xc14312861b0ad2 0x26342f682530676 0x7424dcc2150bb6) (w 0x26e24ddc15502a6 0x122c2fb85370a8a 0x25dc25685db0fba 0x26e625b83cb07da)) (q (w 0x151c4dec2150bf9 0x26ee03989ba937f 0xdca4e0c3051339 0xd540798867129e) (w 0x42c05e80d30002 0x253e2bd8073021a 0x17da4e1c37310cd 0x27162a283ad10fa))))) (q (q (q (q (w 0x18dc34d86e3129d 0xf2c33a86770c8a 0x9544dd89c1096e 0x25dc4dc89bf053a) (w 0x58c4d144d989b2 0x136626c84b28c8b 0x233a4a7c0490a15 0x138a4dfc2350462)) (q (w 0xf5428349c7899e 0x1cc0e849c9879e 0x27364da89429397 0x253a4dbc069136d) (w 0x133c270494f808e 0x26be0b789ae939f 0x27461d983b709d5 0x272a4e9c0ff05b5))) (q (q (w 0xc744d149d5832e 0xae42e7860a93af 0x276e1db89ac93b3 0x2f44a88049071d) (w 0x7340b7810b021a 0x1b6c32449dd895e 0x16f4327867f064e 0x19264e884e3138e)) (q (w 0x20ac06682e11165 0x71c4ee810d057a 0x260c3248163039a 0x714233849113b6) (w 0x97412a84d912ee 0x26cc33b86d68c93 0x7fc32180d29167 0x268c180833f064e)))) (q (q (q (w 0x42c08680cd017a 0x58c0a981cd02de 0x97412a81c5053a 0x276c193881a93bb) (w 0x16f443549df9166 0x277e4ef84e3138e 0xc9c2de88b309c5 0x277c1e6861f0c32)) (q (w 0x12d44ee89bb075e 0x95426c89770c92 0x178c30e464984ba 0x13824efc32713bb) (w 0x1aec24149e1876e 0x2796267894e93c7 0xd3c4f3c423086d 0x2544024886713d3))) (q (q (w 0x4340b780bd019a 0x265a4f5c1cd0216 0x18b436b86631366 0x74408680bd0c72) (w 0x27b618e860c932f 0x265a4f7c301067d 0x26244e889a500e6 0x19840d5499784aa)) (q (w 0x139c4d984cf0da2 0x1a44db81d109d6 0x27ac4d289d1132e 0x198612a84d912ee) (w 0xc0419f83250ce1 0x3a4066862f0576 0x5bc085810d01ca 0x97412a8163039a)))))))) (q (q (q (q (q (q (q (w 0x120c1ca89c2932f 0x1b4436a86950d6a 0x744275819f1366 0x3944e68069136e) (w 0x265c4d289d11312 0xa7433082bd05c2 0x198626c8977038a 0x198234ac5370c0d)) (q (w 0xe3a324c6490e66 0x18dc079466180e6 0x133c0d58669132f 0xf3430c49b389ce) (w 0x17e24e1c491096a 0xcfa4f5c547042a 0x37c49949f1864e 0x54c0ac84e70846))) (q (q (w 0x17bc26d85c893e7 0x17be43e85f889b7 0x1241c783ef0ce5 0x2f406989b50c7e) (w 0x7340b7810b021a 0x27cc23d847d053a 0x21f605e89b48c7f 0x7424fac03b068d)) (q (w 0xc03489b71366 0x26cc43e89429367 0x26244d289f3053a 0x273607289cc9367) (w 0x13ac15f85f5067d 0x273403489b703a2 0x9544d289b31312 0x192431f89f3053a)))) (q (q (q (w 0xffc1c844d989b2 0x151c41e89ea8c7f 0x7440cf80f28c93 0x193434c802706e6) (w 0x1a8c02480bd10fa 0xfbc085810d0d02 0xd3c0398391071a 0x11f423d80df13ce)) (q (w 0x193626c871f053a 0x1b224d9c1b905b5 0x5244cc49cd81b2 0x99437d8423063a) (w 0x27ce030888893d7 0x136432689eb0f45 0xe344db83568c9b 0x117c1b1807307ea))) (q (q (w 0x38c4c449eb8846 0x5f44d2863893ef 0x42c08689b7017a 0x1a4c039838d0cbe) (w 0x27dc22f89eb06c6 0x2696211871f053a 0x26924dbc02703a1 0x12cc25b848704ba)) (q (w 0x6400a86c8934b 0x152c2fb49eb801e 0x26f610c89bc93f3 0x136626c864d1349) (w 0x19360b7806903a9 0x1b2a4d2c0cd1285 0x65c0e949fb81c2 0xb6a4ffc2db13fb))))) (q (q (q (q (w 0x3343224a01837a 0x12d2322c10d03aa 0x37c21b4a0387de 0xc8c30e4a058846) (w 0x27d60ad89f4940f 0x15e2322c1c50c89 0x124430e4a098dba 0x28362f1861a9417)) (q (w 0x283e04d84090169 0xfaa43ac56910e9 0x26c204857f06ea 0x65c16d43eb8952) (w 0x1cc3224a1181c6 0x136626c83450602 0x191634f86d50a95 0x26aa509c6e30af1))) (q (q (w 0x21ac25789b90916 0x139c12e85bd099e 0x21f40b7864d135e 0xe341c880490792) (w 0x33421c834f0f1e 0x118c039810b021a 0x1c5c4bb829d095a 0x27c226cc4d90f0a)) (q (w 0x97433a4977860a 0x37c4eb49b984aa 0x2856196834293af 0x285e2c081b90a31) (w 0x6400780150db1 0x37c4954a198f12 0x1a1e34383329437 0x193a50ec42308bd)))) (q (q (q (w 0x179c3064a1f93be 0x288e1aa838c9443 0x146c28b824b041d 0x182c2ac85cb0bce) (w 0x20405a4a258c1e 0x28a62c0851c944f 0x27d2515c34f0719 0x3c1b04a2d802a)) (q (w 0x1244245869e945f 0x124424586a29463 0x1ecc00c897c9467 0x28d61fd84b692fb) (w 0xaca51bc3ff0969 0xada159c15f02b6 0xd8c22f4a398b9e 0x2d251ec0e31477))) (q (q (w 0x3641a44a3f84e6 0x290e18683449483 0x6fa3e8c32b0fa1 0x291628d85170496) (w 0xad226ac53309a9 0x10ac1a549399272 0x2926044812c948f 0x292e13980990169)) (q (w 0xad2475c33711d5 0x2ba526c0df10fe 0xf742c44a4f812a 0x18fe037863e94a3) (w 0x294e1c583cf0969 0x29563a082dd0ecd 0x42a529c3ef14a5 0x254c1a14a5780c6)))))) (q (q (q (q (q (w 0x5540ab82c494b3 0x297606f82b894b7 0x138252fc9bf0685 0xd82530c3510a8a) (w 0x18c1b94a63877e 0x12d2532c3910716 0x1740f94a679392 0xca40d182c094d3)) (q (w 0x29b60d282c494d7 0x19d433886350d06 0xf341e4850694df 0xe2a533ca6714e3) (w 0x1b6c2bd4a7386c6 0x29de06a86de94eb 0x5e2130c2610689 0xc2c2fc4a79843a))) (q (q (w 0xf8422a837e94f7 0xcac19f445580ae 0x29fe07182d894fb 0x181a540c5390b31) (w 0x15443034a838c42 0x2a1e29c85ee950b 0x13f2544c3db06fd 0x13447f4a8b8a6e)) (q (w 0x23fe1858a86809b 0x12d2543c53709c1 0xd9c2834a8d87fa 0x21c05c4a8f8ada) (w 0x2a4e21284369523 0x2a562aa818b09ed 0x244a54bc4d309ed 0x3ec35f4913849a)))) (q (q (q (w 0x108c22d4a9981ea 0x2a761fe859c9537 0x1e0407380eb0c71 0xf6254fc6a3072e) (w 0x15c41b283d387a6 0x2a861a7843087b3 0x2002551c369071d 0x1bc4624aa588c2)) (q (w 0x2a9e0808a9a918b 0x4c60988137024d 0x4de23d84890965 0x26f618689bd0689) (w 0x10ca554c0ed0891 0x27d201cc4310072 0x10dc15d82b5052a 0x2186430861a9557))) (q (q (w 0x1322556c24f0289 0x266a557c6210822 0x13cc21b499b85d6 0x2ace13283429563) (w 0x132a55ac5db0fe1 0x15c22c44cb829a 0x9ec0f94ab788ae 0x3f422f4ab980ba)) (q (w 0x2af62a884f69577 0xd8255fc14b098d 0x42a560c5510aae 0x123c55a4ac380de) (w 0x2b1e0cb82c6958b 0x1fb2564c5cd156d 0x109c2194acb8ad6 0x2b3e1158564959b))))) (q (q (q (q (w 0xcf2568c4d309f1 0x2240954ad38656 0x2176186885c95ab 0xb0a56bc14b0989) (w 0x2b6e1428ad98656 0x2b7613584010b35 0x166a56fc2290ac9 0xc2c1524ae184ce)) (q (w 0x103c04480b895c7 0x2b9e18e87fa95cb 0x16ca574c9ef0c19 0xc8c16d4aeb8b06) (w 0x27fe19189fe95db 0x15ea577c6210ff5 0x6d416b4af18476 0x2bd614882b695e7))) (q (q (w 0x19a257bc6650355 0xb7415a4af98d5a 0xb740c38af495f7 0x2bfe185833e95fb) (w 0x291a580c7d50589 0x291e22e845906f6 0x1fce1bd80950fe5 0x1622581c089024d)) (q (w 0x9c42d94b05848a 0x2c1e30788450b02 0x2c261db8467072d 0x2c2e19783310c9d) (w 0x69a586c03b031d 0x2c3e283850b0476 0x2882588c4d30ee5 0x18ea510c20f108a)))) (q (q (q (w 0x153a589c42701b2 0xb0a2a7c16d0616 0x2c5e0768b158faa 0x181c11482f1041d) (w 0x1cb442242f18c16 0x1d3c1534b198f5e 0x2c6e18785fa8e9f 0x2c422afc55f09f5)) (q (w 0x8742fe4b118a46 0x112258ec30f054a 0x2c7e07882c50096 0x1c2c0a9815715c5) (w 0x2c8e06d86b89643 0x23b60ac815511d9 0x149c39588dd0e45 0x5544dd87070a46))) (q (q (w 0x3844864b2582b2 0x91c3fa82b4921b 0xb7414880f901b2 0x1ff608087fc8feb) (w 0x175c48687f50d72 0x1c8c26a88ed0e2e 0x1c1c39582dd0a4a 0x26ec4c184190a72)) (q (w 0x176c59285c90e3e 0xa440ac815102ae 0x1ac6358857a89ab 0x1cca3fac9bb0e0d) (w 0x99c4ac44d589aa 0x2c9e07f82d692b3 0x1cbc409c2dd1025 0x2c8a26ac7f509aa))))))) (q (q (q (q (q (q (w 0xa4416b81b301aa 0xb40fa4b2985ba 0x3ec35c4b2b830a 0x13541688b2b165b) (w 0x2c8a168c0c905ba 0x32416882d300aa 0xb4616e82911652 0x1356393815110fd)) (q (w 0x6b4591c33705b1 0xb6407a8b2c9653 0x61426a81ad066e 0xb7414882b5056e) (w 0x6e446d42d185a2 0x1fa63f4844689ab 0xada168c2d10fe9 0x6435c47f58baa))) (q (q (w 0x296a46dc00f002a 0xc043064a5b81da 0x1fce03a87f29657 0x1a92596c3b50715) (w 0x55446e4b2f8d02 0x123c30c48dd82b2 0x259c3994b318bb6 0x28a2168c2d10e1e)) (q (w 0xf8c1bf49678362 0xb445904a298a32 0x2cce51487729643 0x158a40cc3011031) (w 0xaa259ac3c30456 0xb44385815302ae 0x2ce6180860a966f 0xa9259dc5cd086d)))) (q (q (q (w 0x9bc4634b3d8602 0x2d0624784b2967f 0x55c20d85e10b91 0xebc2414b4382b2) (w 0x1c8c44589268907 0x1ae44768b2501f6 0x15a401a83c106c2 0x1f0430c84370646)) (q (w 0x1c3c39385bf0832 0x23743914b2594b6 0x158c4ac87071622 0x18841e1822b0e56) (w 0x17641b18b390c1a 0x56459285c9088a 0x4540968a5b0e1e 0x2c84397814b0252))) (q (q (w 0x54c1528301019a 0xb443858b3702ae 0x1ae407d814492b3 0xcdc37580810132) (w 0x8ac395820f04d6 0x2ce430683430c42 0x1c9c0a885d90c2a 0x4a408b8115025a)) (q (w 0xc0459b80cd0296 0x54c168870b054a 0x2c4230ac48702ae 0x54391870706f2) (w 0xd8435c88ed00e6 0x10dc08580350782 0x18542e48419087e 0x296c38781590e4e))))) (q (q (q (q (w 0x4a408c8115025a 0x334590872f0296 0x55c0a982a50602 0x2564168870b166e) (w 0x1ae65a086158e36 0x270c1e485bf107d 0xebc35b867311db 0x123c5a184b50906)) (q (w 0x185630a86b91642 0x12d217fc29705fd 0x1cca35cc48707da 0x238c3f446158c2a) (w 0xb4c07185d30896 0x236a471c48f05b2 0x160c1dd88db8e4e 0x63c13885b30b76))) (q (q (w 0x211427b84f50076 0x1fec2e585e5063e 0x1c9c0a88551150a 0x55c59e495985a2) (w 0x296e168870b02a6 0x236c1ba85850a2d 0x183c2ae855b041e 0x1ccc46e872314b6)) (q (w 0x5442e585e70bca 0x1cac30a87170e4e 0x2cf4305415192b2 0x1c2c0a9815702a2) (w 0xd3c274415185a2 0x2cdc0668423086e 0x185438b815902a6 0x1c7c52d860f0a6e)))) (q (q (q (w 0x102c2dd415182a2 0x148c38f47278aae 0xd3c4dd870709ce 0x54c59b80cd13ce) (w 0x54430a871702b2 0x1c8c46e873282a3 0x260a0a8c72b02a2 0xc0430787fb0a6e)) (q (w 0x5440a98157054a 0x2c8439782d10e16 0x236c1ba8b1082a3 0x20ac2f283590e1e) (w 0x5542a8860d13ce 0x1c3e30a871702ae 0x1c5c0a884610c49 0x10242da472b8c2a))) (q (q (w 0x14242f2856911b6 0xd6413d87230c1a 0x1bac293870f0aa2 0xd3c273863f0e3e) (w 0x554399872b13ce 0x334152830102b2 0x1c6c0a981570552 0x1c2c4dd870708c2)) (q (w 0x189c30a871705a2 0x54430a871708c2 0x1c5c066880082a3 0x55c15481510c2a) (w 0x546168870b02a6 0x2b3a0a9c4871519 0x3f43f941558786 0x5660a78b0282af)))))) (q (q (q (q (q (w 0x26aa168c52512cd 0x86c2a746158b2a 0x192610986488a9f 0x2c1a1ecc49507b1) (w 0x2403e46eb8a4a 0xebc4e2407b80f6 0xf661f883d880fb 0x2142383c16d0fcd)) (q (w 0x1734558470b899e 0xc74305860f13b2 0x64516470f81be 0x10dc01d8a628e2f) (w 0x20144ec860f0b9a 0x158a38dc0df063a 0x2cd4096471f8786 0x20da395c60f0e47))) (q (q (w 0x8cc17380bd129e 0xb140e782a9054a 0x5440cf82851086 0x73c10a82a48e5f) (w 0x1cbe0cf82850e5e 0xa14397801f0551 0x5b4267819f03a2 0x1cce0bb82a88e5f)) (q (w 0x1fce0d0806103a1 0x201241bc19f0589 0x15a431848058bca 0x107407384488c63) (w 0xb0246dc36910a3 0x142246ec2e705d2 0x21ee11a823310f6 0x133c4acc3690a0d)))) (q (q (q (w 0x24ce20c893292cf 0x4224c1c4450716 0x1e7c4f549ab81da 0x156418d860e9377) (w 0x276602181a6938b 0x12624f5c0e7088d 0x1382516c67f0d86 0x296e2e183510a76)) (q (w 0xb12520c0e11481 0x5f2567c0ef051a 0x3b45804b038426 0x160c1be805a960f) (w 0xffc3804583849e 0x20f446f4b2187fa 0xa41c8483d8a72 0x2cd620584c8964b))) (q (q (w 0x2cde118823b0b35 0x1a9259cc4610861 0xa4457d46a588da 0x2cf618685fa95f7) (w 0x138c1da853d0c9d 0x18625a1c15109ce 0x4fa5a2c5e10926 0x1f3c30d4b47829a)) (q (w 0x124c24a864e9693 0x101c0074b4b82a2 0x15743034b4d881a 0x174421b4b4f8eea) (w 0x12d41d784b296a3 0x21ae0a8886a96a7 0x1d8246bc15111ad 0x5444a0476182a2))))) (q (q (q (q (w 0x1df60a8877c9283 0x1a314c1510c51 0x544316400782a2 0x18e60a886388c5b) (w 0x18d2317c1510c5d 0x54433a463582a2 0x19de0a886768ceb 0x18ca338c1510ce1)) (q (w 0x544336463382a2 0x7fe0a881fe8cdb 0x25423c0c1510f01 0x54450f495182a2) (w 0x193e0a8864e943f 0x26e24afc15112bd 0x54418849b982a2 0x26d60a889b48623))) (q (q (w 0x22ca43ec15110f9 0x54434148b382a2 0x29be0a88a6e8d07 0x2c2a54fc151153d) (w 0x5443a74b0b82a2 0x1d3e1f7864e82a3 0x13825aac0d70d7d 0x19a40d44b5786a2)) (q (w 0x1a0435e4b598c6a 0x18d433a46bd8906 0x18d433481a696b7 0x2d7e05e894f16bb) (w 0xdac2bc862f0db9 0x2d863dd883f07a2 0x134c0da85230a31 0x2d961ff870296c7)))) (q (q (q (w 0x19725b3c5510c4d 0x69a5b4c17b0c6a 0x187a5b5c6710cca 0x123c30f4b6d892a) (w 0x3c00a86e696df 0xe5a5b8c7950032 0xc944dc4b738c72 0xe2a5bac33f068a)) (q (w 0x23ba5bbc3ef06ca 0x3e422c4b79833e 0x5b41544b7b8856 0x7dc01781f096fb) (w 0x2e062e7860696ff 0x2e0e11582290259 0x11fa439c15d10e5 0x2da25c2c6730d6e))) (q (q (w 0x2da615282a7004e 0x15c430c83cb0b2d 0x841098150970f 0x41c08682ab01d6) (w 0x1a1e0ff86869713 0x21c25c5c1730549 0xdec28d4b8d85ba 0x12243514b8f836e)) (q (w 0x8d42bc4b91891a 0x243616e890c9727 0xb0a5cac0e1086d 0x2e661428b9781da) (w 0x147a5cdc1b50a3d 0x14d43044b9d832e 0x13c1bf4b9f8a5e 0x2e8e0b681d49743))))))))) (q (q (q (q (q (q (q (q (w 0x2e9628c80590a2d 0x26aa5d3c5330a62 0x234428f4ba980e6 0x23462998531037a) (w 0x147a55dc37b1575 0x67c1604bab86fe 0x2e7c3d84bad850a 0x23360b188cc975f)) (q (w 0x14cc29781d50722 0x2ece2a0864e9763 0x14d45dac4230bad 0x2ee61488bb78a66) (w 0x145a5ddc3630a39 0x1d125dec5330a62 0x65c0da8bbf9182 0x2f0629985310a32))) (q (q (w 0x18aa5d8c0731761 0x147c315c2db06c6 0x754466838c9787 0x14cc297852d00e6) (w 0x18343d848cd8e8a 0xb142e38aa8978b 0x13d25e4c0ed178f 0x80c586c4f7161a)) (q (w 0x17225e5c5330a5e 0x10642eb4bcd8182 0x2f462998535179f 0x2e9c0df82531781) (w 0x14c429985190412 0x123c07687d0974f 0x2f560cb88c097a7 0x94c26c8ba30eb1)))) (q (q (q (w 0x128c2654bd78f3e 0x1d140398bd70f2a 0x14842d785ad04fa 0x824101827f174e) (w 0x1cc5eb44cb8876 0x1d1426584610f2a 0x80c13f8ba70a42 0x2dca265c43b0412)) (q (w 0xd443d9849301ce 0xfc22284490796 0xa445e8866110ce 0x147c3ac836306fe) (w 0x74c0ea819702da 0xe9429880730c9a 0x1e243a282530a66 0x2e9c290879f0996))) (q (q (w 0x132e104820304fe 0x16be180830b175d 0x1dac5d3c80b0f65 0x132e12984cb175f) (w 0xd043d88301173d 0x166c2ce86170a72 0x1e7c3d7862707fa 0x132c12985230a4a)) (q (w 0x1daa5cfc7950f66 0x2e7c28c81b51016 0x94c29985310f66 0x2cac19e4b9f8996) (w 0x14e430387b097af 0x1ebc1fe86270b3a 0x14d429185250f3e 0x1e5426582530a5e))))) (q (q (q (q (w 0x14bc29a860697b3 0x1e7c3f784f697b7 0x14cc297820d0412 0x14cc298892e841b) (w 0x14c45ec85188fdf 0x221c160492f8a66 0xcac497819717bb 0x1fbc3b58b9f0f66)) (q (w 0x2e9a497cbd90996 0x25a45544b9f84a6 0x1eca5d3c0ed12d3 0xc2c5e24bd98656) (w 0xc042978535178b 0x2ce62118b3897bf 0x11625f0c4230071 0x3fc3b54459903a))) (q (q (w 0xc045e24be3973e 0x2f8c2308458978b 0x1fbc0f581b5125e 0x11662658b9f0ed6) (w 0xc8c3ac8bc50679 0x2344497c2d90522 0x7ac22c837f00ae 0x1dac0da87ef0a3e)) (q (w 0xe942988535173e 0x132c12985330a5e 0xc8c30e87b288b3 0x234622c848705b2) (w 0x16fc46880ed0ed5 0x132c0f584450896 0x116422a8363090e 0x14641bd878900b2)))) (q (q (q (w 0x2346299853100b2 0x2d0c331821b0cd9 0x15cc2de85e10352 0x187c3f880470ae2) (w 0x2f743e88ad313be 0x71427f82530656 0x148c3cf8459090e 0x1ecc26585250f5e)) (q (w 0x121c41987b29687 0x14cc28c819708b2 0x239a5e2cb430a62 0x6d43f781eb125e) (w 0x11342298bc50ed6 0x14d422a88d106fe 0x132c129852f074a 0x14c45cd444d88b2))) (q (q (w 0x2d0c28e44538a66 0x132c229876b0a62 0x11540ee851688ab 0x113426585330a62) (w 0x11561848b8a889b 0x94c405445996d6 0x1f342de89588997 0x1ebc473c56b11a3)) (q (w 0x11343d386ff04f6 0x15ac1b488c2925f 0xae25a1c44d0f4e 0x41c06682b503be) (w 0x10da0efc30101da 0x29c41c548f591ea 0x2f7c1a24b8b86ce 0x6143454b9b84a6)))))) (q (q (q (q (q (w 0x2f8e1298344978b 0x2f9616e829105a5 0x23f25f3c443058d 0xb5c5e88be981c6) (w 0x11343d382dd0522 0xda45d34beb8f12 0x2fbe013817897db 0x1dac0ef8283172d)) (q (w 0x1d643c48be317d6 0x2fac3b58bd91736 0x138a0efcb9b0eb2 0x7d25cbc21b043e) (w 0xb7414887fd178a 0xb7414882d701f2 0x2e6c3ac8b9f0ed6 0xa4459341f583be))) (q (q (w 0x77c0fa81e9175e 0x77e1298b9b0eb2 0x25020f4c0ff05b1 0x28ca0fac2870512) (w 0x194441547fd8c5e 0xc343274651833e 0xa445ef87589737 0x2f160b581d4975f)) (q (w 0x2ebc19180e305b5 0x1cc1a283430216 0x2fae0ef874504a6 0x2fac3b5819f1181) (w 0x11343d3874504a6 0x3c447841df83be 0x2cac1a248f186e2 0x5e432d86709657)))) (q (q (q (w 0x2fc61af84fa97d7 0xc8c19581e90ed5 0x1d641488bb483d3 0x14a447d87b10616) (w 0x1dac22685330a6a 0x80c13f85ad173e 0xcf418081df0412 0xa4417148fb84a6)) (q (w 0xc8c0f480ff05b6 0x2e7c3b587b311f6 0xcf45d78b2691f7 0x94c47d81eb03d2) (w 0x2e7c3b587b303be 0x2c9e24384c891f7 0x2f445f4823d05b5 0x1e2422687a704a6))) (q (q (w 0x121c3dd423d91f6 0x2ebe1918a7e973f 0x9fc47d892f0f11 0x80c1048281014e) (w 0x2fb43d342818f66 0xcac22688fb0f12 0x8f63d9823d0ed6 0xcac3288be717b9)) (q (w 0x2f43e2492f833e 0x194286862f0c2e 0xd3c1b4838d0392 0xcb43cf867109f6) (w 0x5ac0b68165064e 0xa94153833d02c6 0x1dac14887590b5e 0x1d1413f85ad125e))))) (q (q (q (q (w 0x14cc29782090406 0x11343d381df04a6 0xa0c47d87890f66 0x2d2c55a427f847a) (w 0xa441828a610ed6 0x2e5c30487590f62 0x15dc5f183010b5e 0x149c3cf84cf12ce)) (q (w 0x1e9c29785350b5a 0x8f447d8789089a 0x8f63d981df04fe 0xcac5a18a7f0ed5) (w 0x8f43d782810646 0x7ac47d87890f66 0x2a9a0efc1df04fe 0x8f60e181c100b2))) (q (q (w 0x14bc0ee81d709ed 0x1d620ebc1df0a66 0x2f7c0b182cd10e2 0x73c02881450602) (w 0x70c0e0814d067a 0x185c3ca874504fa 0x20fc0eb80e3090e 0x1e7c2e188fd088a)) (q (w 0xda4477850b0a1a 0x65c12982090406 0x11343d387b303be 0xe04251845680a3) (w 0x8f421183a50366 0x82422681df08c2 0x704265876a8383 0x14602887890f66)))) (q (q (q (w 0x12d4312861717ad 0x1bfc20a83ff0b62 0x233c2b587af04f6 0x14d40ee81d70f3e) (w 0x14bc1d2839f0a62 0x1e540ef819704a6 0x1ecc22687a700a2 0x77c0cb8253177e)) (q (w 0x70633b86e280a3 0xa920ebc6210c1d 0xa8c1a241dd82c6 0x14e40b689c683bf) (w 0x8f62ed85f88407 0x2b2a13ec48f1519 0x18d4334427f8656 0xaaa166cb0f0503))) (q (q (w 0xc8c565444d82c6 0x14f429d864e8997 0x16be02983808b5b 0x1e24251846108b9) (w 0x1a0a304c0e301da 0x33c53748fb80d6 0x2d0e22e878894ff 0x216a5dac037031d)) (q (w 0x11ec258485b891e 0x2f325dfca330d46 0x1a0c3178109051a 0x24025e6c39106aa) (w 0xa0c0ee4bd180e6 0x42406285c883bb 0xd5431780cf0512 0x3443994bd78722))))))) (q (q (q (q (q (q (w 0x139c53c84e097c7 0x196c5e6806b070a 0x176c1b68367177e 0x2dca53cc4cf14c2) (w 0xa1c1524bbf819e 0x12442ba8618979b 0x2fa6014887c97cf 0x2fce31c869306ad)) (q (w 0x2fd62f684ad0c49 0xe3c1b183691685 0x2e3c05282f69687 0x1fbc3b580ed0f12) (w 0x42c0718b430f4e 0x130420886ff00de 0x16d41f684bf0986 0x14bc1d282090a62))) (q (q (w 0x2f5a052c0510a66 0x9b4037810b13ca 0x2634338866d0cf6 0x151c2678977068a) (w 0x8262ed830b0bf2 0x12fe25184610989 0x225c261c9e50c69 0x100c144806f0216)) (q (w 0x19d423486ad0b92 0x25dc1a2898d0c9e 0xc2c2fc8547099e 0x1f741048a710bb6) (w 0x1ab62678a610616 0x18245a1cbb90ed5 0x1826085838f06c6 0x15dc324c64916b5)))) (q (q (q (w 0xcac3f6834312ca 0x18c5a18b8f92ee 0x18263ac860900d6 0x18b45c78663161d) (w 0x236c1c7806b00c6 0x714304878906d2 0x745c74609899e 0x2ee421a876b06c2)) (q (w 0x27941cf84610846 0x434066879f0216 0x2be458744358eb2 0x18c1c38b8f0806) (w 0x29c4530806b00de 0xd545af4af9899e 0x259c076838d0aee 0x10d43c4836911de))) (q (q (w 0x1e5457c810b021a 0x111221ac79f099e 0x2be61b4841b0926 0x1e7c35684350c11) (w 0x29429285270f4e 0x1ebc3ca87b3038a 0x9c05e8b5a814b 0x434186804b065a)) (q (w 0xd0c0ea89770216 0x1bfc13283451182 0x1cc1f684110cc2 0x1ab631986d0886b) (w 0xedc10c854b131a 0x176c3ee85f9068a 0x14141c64b4392ee 0x250419d80290fda))))) (q (q (q (q (w 0x268c0b181d103aa 0xc04185830d0eb2 0x43405e80cd1686 0x1d1403989770216) (w 0xa244a84b4389ae 0x2f5e5c287dc971f 0x16d427f8b430a51 0x1e543d98745086a)) (q (w 0x14bc29887af00a2 0x11c31a89b89687 0xc2c44c8897068a 0x1cc086810b017a) (w 0x1241aa89b497ef 0x2f403986610722 0x65c4dc88c097f3 0x10ec1b9851f0d36))) (q (q (w 0xd8c3d385330a62 0x5a412e81d497f7 0x21ac221878897fb 0x2fee02483c917f6) (w 0x26d245dc4611175 0xd5445d878901d6 0x2fe45fd8867069e 0x43405e80cd17ee)) (q (w 0x2ff42ed89770216 0x16d43d385210f3e 0x14c43d78051086a 0x1d145a180730a5e) (w 0x2fd43ca87b3014a 0xa6407a880c814b 0xdc4492480d884e 0x10d43d948bb8342)))) (q (q (q (w 0x14429785310b6e 0x11f41e786a2886b 0x1e5425b84b508f6 0x2f4014862f086a) (w 0xe44085810d0092 0x16dc1f6866100e6 0x10d6028852f0a62 0xfb43d982090c11)) (q (w 0x149c3cf85250f4e 0x16cc2db84350e8a 0x1ebc297853100a2 0xd3c53c838a8c13) (w 0x1e245dc8a050ed6 0x12d4104848f0eb2 0x1e7c30487950f66 0x1d1429285270f4e))) (q (q (w 0x16cc2db83ed086a 0x1442978531014a 0x24cc1c640a58f5e 0x82624783690f76) (w 0x14bc29a832715d1 0xe441d984b6886b 0xdb44cb460987ea 0xcfc1c689b90656)) (q (w 0x10dc180834f068a 0x1e2421184350c1a 0x1ecc29785350412 0x42c08680bd019a) (w 0x18843ca874500e6 0x8263d780a50f62 0x1d6431780471131 0x28cc4d384d9135e)))))) (q (q (q (q (q (w 0x1cc2458491091e 0x285221ac79f017a 0x178434f8a1f1372 0x277c25a83ef10d6) (w 0x14843cf8bfd086a 0x42c3d982090f4e 0x1d140398609021a 0x2943d886210f2a)) (q (w 0xa43fe42098f5e 0x19841c884b50092 0x182410485b507da 0x1cc085810d017a) (w 0x14c431087b30f2a 0x1ec43d780510a5e 0x1ec45ed8745014a 0x9c2734209814a))) (q (q (w 0x279405e862f06aa 0x10d6267810b021a 0x38c3418a3b161d 0x27b43ac47fd8cca) (w 0x108c3fe8107019e 0x10d403580630c5e 0x133c29785351466 0x10d62478789090e)) (q (w 0xfd41a889e1096d 0xa0c5db87888ffb 0x11a42e487bb1267 0x12cc4b684b308d6) (w 0x133c53387fd086a 0x24cc15244358f62 0x58c25a8bdf091e 0x83427b83ed0eb2)))) (q (q (q (w 0x14c43cf85270b6a 0x83602885330a5e 0x1ac031862d0cf5 0x8541c7893384da) (w 0xcfc4b2836312f2 0xcac5de80a70686 0x16d43b583ed082a 0x10d43d385250fde)) (q (w 0xe941cf8531041a 0x1ecc0e280510a5e 0x1ebc3d886210f2a 0xda459c8788841b) (w 0x1bc1c8838f069e 0xe7e1f684110dfe 0xe7c3ca84350f65 0x149429387a70f3e))) (q (q (w 0x71410685b30b6e 0x14c43d780a50412 0x2832028c0510a5e 0x27b45e540a5864e) (w 0x27b2104c52f0a6a 0x14aa106c52f0a6a 0x1e7c10488cd11c2 0x754106875902da)) (q (w 0x14c44608073032e 0x1d14133858d0a66 0xfb4264420980a2 0x15ac464859b090e) (w 0x1e9c2968bc0873f 0x163426b85391236 0x2fc08343a580a2 0x10d64af80c3082b))))) (q (q (q (q (w 0x14d43548bcf0b91 0xe9421a839f0a66 0x1dac33b814b0522 0xc2c195832d0eb2) (w 0x21741a2834312ee 0x8243d886230bb6 0x1d143ca858d04ce 0x71c4e3420980a2)) (q (w 0x67c4e5439f919e 0x163c5d8879e874b 0x2e1221ac0510a72 0x1cc1c84533875e) (w 0x83610687588dff 0x18ba3d7c23703a5 0x12da3f7c671033a 0x189c5ed48cd876e))) (q (q (w 0x265e25680510b1a 0x2a724d7c2090f62 0x164421a49e184ce 0x27b62ed80510c32) (w 0x10d602884351329 0x1dac07f8bd108bd 0x165432787ed065e 0x108c21a82570b22)) (q (w 0x122c248848f0f12 0x150429f89ed090e 0xb9c5cd443580a2 0x11ec5c387bf1172) (w 0x10d42fb85f908fa 0x167245cc5db00a2 0x22e425789ed84ce 0x26bc2ed84350bee)))) (q (q (q (w 0x1ecc3a280510412 0x177423385f68413 0x14bc29a8b2a886b 0x12d423d83f28e8b) (w 0x3ac31c48b98966 0x118c21949af81ce 0x177c18385f894f3 0x2ba623e864e953b)) (q (w 0x11143d3836308a5 0x178420d88c91657 0x1ec25a1c20900a2 0x15cc33847458e8a) (w 0x3ac5b585089763 0x15ac46487e90b7a 0xf6452d864e976f 0x2d8c1b1879f088a))) (q (q (w 0x2d0c5db87a708a6 0x7140288531064e 0x1dac229c2bd0412 0x2caa5a1c7b30656) (w 0x1444ef87c1176e 0x82458b876b038a 0x98c12d8b430f66 0xb743de4b2b80a2)) (q (w 0x2d0e25188b68f7b 0x2f643b58bb781fe 0x2d8c5ab879e9773 0x15c42c887a70c9e) (w 0x277c2de85e10ad6 0x824298861d0c3e 0x2d5e028825b04c6 0x2f743e780470351)))))))) (q (q (q (q (q (q (q (w 0x19b43318b570ed6 0x187430f89df0ad6 0x96c1318209038a 0x1e243d98bb900a2) (w 0x1d163ca87451656 0xcb43b5885d08a5 0x1ecc0288ab50bb6 0x1efc3d944538e8a)) (q (w 0x114e3a284531657 0x1d625abc05706fd 0x237c0f4830b05ba 0x1e9c0da8b630f3e) (w 0x14410485311192 0x114c3c487b30bb6 0x2cac3a241e98e8a 0x1daa0f4c1e908a7))) (q (q (w 0x2ba0f4c1e917b2 0x98c19e45318272 0x7a42294745861a 0x18ba0f4c051151a) (w 0x3ac52b445386d6 0x344067862f1193 0x14bc30683011712 0x98c338820d0a6a)) (q (w 0x1441968327068a 0x14bc30683010f66 0xd441c5420d8a6a 0xc04106833e9657) (w 0x1ec429785350c1a 0x2dec55b868a841b 0x1a2c53e876a8d17 0x108c3068be10602)))) (q (q (q (w 0x8343c487b308c2 0x7a4243852f0a6a 0x2f1a106c7950f62 0x14be07680450086) (w 0x8363d889970419 0xc043cf81631079 0xa4457d8afd056e 0x144106820905ba)) (q (w 0x1a2e33686628a6b 0x14d23cfc1a90516 0x25944da453581be 0x42c00f852f17b2) (w 0x14d43b580ed020e 0x2e1229ac7890eb2 0x124c3ee85f90a7e 0x7a43d985db092a))) (q (q (w 0x83418580510f12 0xebc2cb45358a6a 0x1e9a3d8c53f0bee 0x118426344cb8996) (w 0x7a4243858d0c46 0x83429a87950bda 0x3fc45b453580a2 0x265e34581a88f4f)) (q (w 0x14d63ca814b0a69 0x3fc57984cb0f79 0x83410482dd0522 0x25dc574420980a2) (w 0x176c028885d10aa 0x7a4248848b041a 0x2f6430d85730a6a 0x123c3c482090ed6))))) (q (q (q (q (w 0x83429a81e90bb6 0x19d2104c7b300a2 0x28c4265c32d064e 0x185c17e87b10ed7) (w 0x14410681e90bb6 0x8243ac85350f66 0x834104875915fe 0x65c48c87cc80a3)) (q (w 0x8262f187cc83d3 0xa92106c0dd1145 0x1f043dd45358426 0x1e263dd886a8eb3) (w 0x14223cac5e10836 0x11ec32747b38b7a 0x1d3e23d874e8f7b 0x228e23e83f5096d))) (q (q (w 0x23c248cc47d1469 0x8fc28448f1834a 0x71c1524a35846e 0x71e142833d1086) (w 0x2ba603080eb0211 0x2dee1ea83cb0b35 0x26bc31c83710891 0xe5c24989de9713)) (q (w 0x2ef623585c89773 0x1c125e0c3d10fc9 0x132c3824bc7829a 0x24ae18e892a9797) (w 0x151c2fc4bcf8296 0x75411881aa97a3 0x12c0e84bd983a2 0x2f6e07580610892)))) (q (q (q (w 0x6aa5eec5df0bf1 0xcac30d4bdf83f2 0x74458181d297eb 0x2fde28282c69607) (w 0x2fe61cb836b0c71 0x2fee18481730555 0x2f725e8c30d17a1 0x2bdc3384bff860a)) (q (w 0x2456028891495ef 0xb52600c1bd0a35 0x26da601c5d9140e 0x9c0ea49b7803e) (w 0x198c5ec4c05803e 0x302618482aa980f 0x17841cb4c0b82ca 0x303e10c81d4981b))) (q (q (w 0x1f1a4eec32f13b9 0x1f1e0b6828502ca 0x1872608c09500b5 0x19c2609c5e305ce) (w 0x2f3212fc25f04ae 0x11344944bcd860e 0x11362a887fb0602 0xb4a494c041071d)) (q (w 0x18e260ac15f02ba 0x185c2864c178512 0xe325d6c19f175a 0x1d6a032c36b00ca) (w 0x13d260cc7530c42 0x18843b64c1b8b96 0x148427a4c1d8eca 0x3be0778962983f)))))) (q (q (q (q (q (w 0x307a4b1c55d031d 0x1441074c1f89a6 0x1bb602886ec841f 0x2112423c051108d) (w 0x14443f484580a2 0x222e028888a90ff 0x3a41cc0511071 0x144403400f80a2)) (q (w 0x560288014900f 0x289200cc0510031 0x1445174a2580a2 0x29360288a4c945f) (w 0x1baa178c05105e1 0x14451046eb80a2 0x2d360288b4c9443 0x21ca38bc0510e2d))) (q (q (w 0xebc1c5405180a2 0x167411a857c90e7 0xdac2244c218b2e 0x3c3744c2381e2) (w 0x309e07d82d8984b 0x1722614c3290ce9 0x8dc3f64c2b817e 0x2c2c5164c2d8476)) (q (w 0x3c00c86de9617 0x9cc2c088e8985f 0x2abc3b64c318372 0x643654c338de6) (w 0x6400a86e4986b 0xa1458f4c37801e 0x6400a8c24963f 0x3c00c86be984b)))) (q (q (q (w 0x30ee4a78b0e9873 0x17f261ec0810079 0x17041524c3f8616 0x2b462918ad09883) (w 0x30d600780151869 0xcf2621c4df16d1 0x31161528b690426 0x311e18183090ce9)) (q (w 0xada624c0f50d91 0x1322625c15f02b6 0x1dd41de8c4d8296 0x3436f4c4f8c0e) (w 0x22c36f4c51802e 0x4a408b8115041e 0x193a628cc51025a 0xc1419f4c538612))) (q (q (w 0x2b460c38ad098ab 0x2ba62bc163102d 0x4b409a884504de 0x2ba09ac081024e) (w 0x17c0854c598132 0xd8c588877e80bf 0x9c413b820e98b7 0x1c444228c5098bb)) (q (w 0x21c08b820e98a3 0x317e422812d0252 0x2e32630c65702f5 0xcd41074c63830e) (w 0x133c5874c65866e 0x31a658887ac98cf 0x1832635c66318cd 0x88c3074c6d9706))))) (q (q (q (q (w 0xd064df834098df 0x30ba61cc0151871 0xa445794c2f802a 0xca412d834295e7) (w 0x211447b820e98e3 0x31ce11b81a891ef 0x138a63acacf01de 0x174c1694c778a6e)) (q (w 0x309e0d98c2698f3 0x1b9a63dc01d0c71 0xd1263ec0f501f6 0x320610d8c7f8426) (w 0x186a641c6230991 0x1041c64c858ae6 0x3192643c36b0892 0x322641c8b8d02fe))) (q (q (w 0x2d8a645c3af0721 0x3142646cb1111a6 0x1472628c1b1036e 0x8741524c8f8b42) (w 0x186c2c8833c9923 0xc2c2fc82fd0996 0x2e4c19e4c938bb6 0x10142644c958c36)) (q (w 0x21941074c978c42 0x263419e486598ca 0x326e2b985989933 0xcdc632884518d9) (w 0x31b62e585d305b6 0x146446983371559 0x154460d4aad8ee6 0x1a8a60dca850a4e)))) (q (q (q (w 0x86c0bd4c9d8cca 0x146a64fc2a9054e 0x234c28c4a299452 0x328e5d081f69943) (w 0x1462652c1831109 0x129464b4ca78b02 0x25fe03a897e9953 0x13da655c6211509)) (q (w 0x83a656c5510a4e 0x18bc5c84caf8aba 0x32ce2b485189963 0x263464d4cb58c36) (w 0xa4c0bf820e996f 0x18d265cc2b50576 0x25fa65dc6e7007e 0x14fc5d9497f84ea))) (q (q (w 0x32f600481949767 0x32fe0f681eb016d 0x29ca18cc3190571 0xcb464c4a7387da) (w 0x330612d8c9a9933 0x330e07580630211 0x208a662c5690a39 0xd3c5454cc786d2)) (q (w 0x126431786c49517 0x332e0cb82c49993 0x333607a80fb0d95 0x152a667c1550259) (w 0xcdc16d46ad8d5a 0x334e0da8c8d19a3 0x2e4266ac119024d 0x6945ad4cd78cca))))))) (q (q (q (q (q (q (w 0x33161b18cc499b3 0x336e13a826f041d 0xd1266ec6350995 0x21143954cdf84c6) (w 0x30a61928c2899c3 0x83a671c3010259 0xb6c2e98297194e 0xffc1c74ce598ca)) (q (w 0xb444228a2499cf 0x3ac1b888c285a3 0x33a6422860a944b 0x33ae0ad8cad0e59) (w 0x11123e3c16b0f8d 0x14c1bf4bad975a 0xf9c1f482f699db 0x199412f42f78b0a))) (q (q (w 0x30ba677cbd903aa 0x20643894cf1893e 0x93c23a47138556 0x13d44b184f89033) (w 0x15602a851a92c7 0x146a650cca10a35 0xb2c3e4820f1032 0x323439242cb852e)) (q (w 0x33ce2bf897c9033 0x183c67ac559041d 0x182c2e585e7142e 0x231e13988c699ef) (w 0x339467cc0fb06fd 0x52c0dc8ca90a3a 0x46c23c4cfb908a 0xbfe17f820e88f3)))) (q (q (q (w 0xb6c12582430b71 0x183267ec20f18ca 0x65c6624cff8bca 0x186419388d6998b) (w 0x160467d4d018c3a 0x51267dc845063e 0x148454b4d0398ca 0x341663289b2952f)) (q (w 0xb2a376cc650dd9 0xb2e3768c650ba6 0x32ba683c635188d 0x319417f4caf8bce) (w 0x181a17fc60d0aba 0x172c5864d098ab6 0xec44b04d0b8c0e 0x343e030810a9a1b))) (q (q (w 0x1dd2688c2870c9d 0x32bc3074d13877a 0x181a657c8450c16 0x34345704d139a26) (w 0x83c2b0860e9a2b 0x6e46684d17908a 0x34661a7806499a3 0x22162ae8c6f1109)) (q (w 0x166a637c22309f5 0x96c6234d1b8c2e 0x347e0b282a49a3b 0x221465782cb1a09) (w 0x26cc51042cb89a6 0x59433a49b398ca 0x27c1278baa9a0b 0xa4448640a38146))))) (q (q (q (q (w 0x2f862308be0921b 0x1c9a579c2dd15e5 0x52c25f47278c42 0x33ae0b08cea9a43) (w 0x32e2459c2191165 0x312c4234cb98566 0x28e12480a29897 0x21ea124c5810b05)) (q (w 0x173c60145838346 0x160028c7490f7 0x4d2601c1b518a1 0x14941684135801a) (w 0x2aac0048a6285a3 0x18342ea843709e6 0x37c15d82b50b9e 0x1c3c38d4009863a))) (q (q (w 0x1c6e0a4897e8e1f 0xbfa124c24b0491 0x58463642ff908a 0x4d60a4813492ff) (w 0x166a555c15d1071 0x31941694c519a1a 0x183c2f38cf498db 0x83a63ac8450c16)) (q (w 0xbfc2e585e7194a 0x34361958b9899eb 0x2ab2691c06f0219 0x173c16d4aad836a) (w 0x2d5e1f18b569a4b 0x2192693c21f0b31 0x15f2432cc651222 0x5ac154457d8382)))) (q (q (q (w 0x97460983109223 0x34a61a1833f04aa 0x32e2695c4070991 0x16141bf4cb99072) (w 0x34be2e982d49a5b 0x134c54b82231619 0xb6c191861e961b 0x146c28e85d30ad2)) (q (w 0x20fc223836301c6 0x15443754d31891e 0x34ce310858d19d6 0x83a69ac0fb0d99) (w 0x182a4b5c83912d6 0x9346464d378b96 0x7ec1818b689a73 0x34ee1418ad896d3))) (q (q (w 0x1f0430c89c31061 0x34f65fe886a9063 0x31d269fccfb19ed 0x1c4a6a0c6f91862) (w 0xa24154471382da 0x351626583429a87 0x2fec155817702a1 0x352607584469a8f)) (q (w 0x1dd26a5c4cb067d 0x2c345774d4d8bca 0x146a6a7c5210aa2 0x13542c286ed19f2) (w 0x134c65788850372 0x2b3606b8acc99f3 0x35126a8c5810b71 0x123c43d4d459372)))))) (q (q (q (q (q (w 0x182c11486069aa7 0x38c376874b1aa6 0x250c3848739020e 0x106c41f4d5585c6) (w 0x1ac1f78387153e 0x356618189b89aaf 0x1bb442285590c19 0x57c0ae82d69ab7)) (q (w 0x189c6a98d5a9abb 0x1bb410084ad0e96 0x250c08380e30e12 0x1ce26a9cd5505c6) (w 0x354e6a98d559286 0x28526afc1b9041d 0x5346954d6184aa 0x121c19188bf0dde))) (q (q (w 0x21ec3a38c3905aa 0x15642b085cf0bca 0x358e3a5860f0c16 0x8a419f8b8107ad) (w 0x1cfc3768d630602 0xb8c0718d5d1286 0x358e310879a87af 0x347619f8d1d0685)) (q (w 0x1ac31a4d658996 0x8443a587471aca 0x250c39f86ed0c42 0x39c6a9810d07ae) (w 0xb8c0718d5d01d6 0xf5c4a1873687af 0xbfa1ebc1071aaa 0x65c3d282d70b9e)))) (q (q (q (w 0x8040ea81d302da 0x35743db86ed04ce 0x35560b58bd89aa7 0x1bb26b3c8eb1089) (w 0x3740964d5d9aba 0x26c0a24d698102 0xd6427d4d6b894a 0x84c2ce4d6d8ab6)) (q (w 0x89c0ca4d6f843a 0x7ca5bfc1f116fe 0x96c6a34d71960a 0x1dcc66888d29ae7) (w 0x182c69b85cf0a32 0x6d45994d75836a 0x35de1fb85969667 0x18340458c651a49))) (q (q (w 0x35e606e8723025a 0x4b430680351675 0x35ee0a580dd0e46 0x314a6bec0dd0269) (w 0x1f0415389c3065a 0x2d4c2e385bf0836 0x314e2478d3113be 0x33dc69b80131665)) (q (w 0x29a26c0c43b1aff 0x29a61a2810d04a6 0x29a26a0c71d1a81 0x6d4534c2ab02c6) (w 0x20944368ce49b07 0x1d7c24784b507da 0x6d46c1870d0ea6 0x3492412cd810602))))) (q (q (q (q (w 0x1dcc469824d10da 0x6d43058d370a32 0x360e1808a689b03 0x132a6c0c1b51b02) (w 0x9f43af4d8584c6 0x20946c087530eb6 0x96445984e2904b 0x33cc1a187050756)) (q (w 0x1b3428c83230e36 0x6042e58d250dea 0x183467f87a502c6 0x9dc2ac8cf503e6) (w 0x1cd4672880f0402 0xc0c2c681b50bda 0x43402e810701c6 0x6d453481b518a6))) (q (q (w 0x349443a851898a7 0x156430685cb0bb2 0x6d4436887599ca 0x314c6b18c530e3a) (w 0x20c2629c1b51b06 0x2d4c69885bf0836 0x314c3a9875f091e 0x20c60da84ff0b1a)) (q (w 0x314e26981891129 0xf5c41288310c4d 0x14743e4862a904b 0x1f0430c83230ad2) (w 0x18ae2478d310b7e 0x1dcc1268d7f11a5 0x182c69b8d250a32 0x172c5564831836a)))) (q (q (q (w 0x89c095860d0276 0x94c0f98195044a 0x334c1918d7b0686 0x35fe0a581b505b6) (w 0x1dcc0b183e31ae1 0xa0c2e987c90552 0x188402e8d7f036a 0x38c53483011062)) (q (w 0x6d421d8107021a 0x138c1da8b4a9063 0xa7c4438c8509ce 0x251a534c5c10b8a) (w 0x15cc6608b6d168a 0x1ccc4d7862f0ce2 0x39c5fd830314d2 0x35cc19e494781d6))) (q (q (w 0x1b324a3c0eb128e 0x35e4632880f0e36 0x1c026b8c7350e0a 0x2d8a6b9c6fb128e) (w 0x2d5c5b14d399a72 0x188469f4b579622 0x48421b4d798e1a 0x93c445813d077e)) (q (w 0x17543e48b810ee6 0x21146328cd10ba6 0x35fe0da814b063e 0x1bc26c0c70d1aea) (w 0x35ec45f86e90e36 0xb6c669832318ca 0x203c3ad870d036a 0x1f4c1df843099a7)))))))))) (q (q (q (q (q (w 0x17543068aad0976 0x52c66985cf0ba6 0x4f4090843299a7 0x1f24556824f0976) (w 0x31944d985d30baa 0x334c302831f108a 0x360438681b50296 0x20c421d8d7910da)) (q (w 0xaa41438a688243 0x10446a846058556 0x20c63108c7504f6 0x486412812107ad) (w 0x10c401c8d1706c1 0x334419a82f10b9a 0x24b45c042f185b6 0x1cb2412c5cf0baa))) (q (q (w 0xbc438e873504fa 0x6d44368627104a 0x4aa178c43b08c6 0x7b442280870a62) (w 0xb5c6688c6503d6 0x1c12298c1b505b6 0xde400a48259ae6 0x182c68b85e5126a)) (q (w 0x143c02d492d908a 0x10b409585d70272 0x52c30687230456 0xde40468014885b) (w 0x17942ff8935045a 0x18d420c80c68a1f 0x311c218810f053e 0x33041b0812b1a8e)))) (q (q (q (w 0x10b429b85610456 0x84496850f0c1a 0x209401f86050212 0x1c0437d801b0e0a) (w 0x203c42285311af6 0xcd466885230296 0xb5c0f681eb03ca 0xc8c6918c650422)) (q (w 0x43e29281b505b6 0x42426080b51049 0x4ac02e84310272 0x158411581ef06c2) (w 0xc8c1648c650442 0x219209cc14b0baa 0x52c25d84c1126e 0x14c051894483cb))) (q (q (w 0x7940a2801b0142 0x4e416c81eb03da 0x174c29281b50876 0x10c425d814b0532) (w 0x348c2ea852314c6 0x58c306860b1af6 0x173c15382a90602 0x148c292810f0506)) (q (w 0xc8c4a38106821f 0x1cd4396872105b6 0x14940da810f02be 0x43e1eb886d0a46) (w 0x1c6c21884bb10c9 0x183430586e914c6 0x203c0a6870d1af6 0x7b409180ae8273))))) (w 0x20541378099027a 0x175409c8845066e 0x148c29285310b9e 0x91c14d0e1a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,10847144930335655264275),(3,220453289377796),(4,16980050101),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(28,14497235077),(38,1044962122310688903),(40,1040433780048076967),(42,8560329705973257265287),(47,1476534279),(50,47833319546887),(61,11275468937),(62,68726255394893),(81,1040455773099253903),(82,8523726907),(101,968371786755506323),(119,47832917008403),(135,42041561740131922299309714628390854676),(143,8191210156570895892622),(144,626467786099160087338596876308),(145,42041561740131922299309759714810798132),(152,122605681148044),(154,76470793770247126453911685),(155,68725987041367),(163,563017031214735452),(168,18135842856281024290144260),(169,14966202465),(170,138554573168781),(171,1040449722765156487),(172,1013422626436186257),(188,10773132750418941878276),(189,10773348923201055662084),(190,10773348927599370608644),(199,810742502202318980),(200,1026915284316102788),(201,1026919682362613892),(202,1026919682631049348),(211,10846928735012546469894),(212,10847144907794660253702),(213,10847144912193109417990),(223,819750800968704134),(224,201764276387884),(225,1035923583082487942),(227,279256165937225769),(235,1139543212715417788),(238,98417364140085),(239,29140279664661),(244,455617248347862556790955499559),(250,31131795439656287464644612),(255,220455974060076),(257,4612194981816908029993),(260,572019281995743291),(262,15369699461),(263,102266259734690),(284,30239925592079),(286,69827377856572),(291,828762948898250902),(292,72846599139315178533879943),(303,1783487578738401321),(304,4026900497),(318,69826572460119),(319,572025879736934455),(320,162179173105668),(327,14499402080404399087634),(345,103366442524835),(357,348491185268498710115581843104656283402390),(358,255045269358156281734655688708),(360,77380587593332081292550306),(376,5132043910766608406739985736851476),(377,1135011022027194523),(379,8818584112558756855958),(381,124258908332187),(382,563017031214342189),(383,9335178527110239469730),(392,4575067281746565644332),(396,815249400700108948),(400,4026867729),(416,463926291117604911),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,124804368744580),(432,125358017388676),(446,126458200178887),(447,117661570228358),(448,126457663250566),(459,224306412503116),(461,923326993851793540),(463,4058770141607484596265),(464,932334193106534532),(466,56628540153892),(467,986377388634980484),(468,119860593524899),(489,38387453479846891496267846),(491,76473081297127646855348244),(492,69826572378191),(501,1085494518219399313),(505,1837530776884428881),(522,3422732307),(528,1751949738842415122),(538,68726725271643),(550,77380587593330981645754388),(553,1787976885586771972),(554,55528894382125),(556,2048666987335829961805140569939974),(570,67707742001203571661652110),(572,1126021967331868859),(577,1567320846287716433),(589,4649007398023202455628),(597,201766424133708),(607,123709488234656),(609,14942326625993236824068),(613,222109872152620),(616,222108194734179),(618,8781695141208258961583),(620,1026920227353051177),(621,37782953708079925550268453),(663,47832446869511),(665,432396697558720590),(666,270245118056210477),(679,110016271317446433922424869),(687,8449626711987856973988),(689,1080994217999302828),(690,1135039063399170220),(691,1135037413527748780),(702,38085258954455229361668140),(705,56628540219439),(707,131957436235982),(708,131957436039342),(709,131407076245678),(713,508967787298537521),(726,34156176249234388490338350),(727,126457663250575),(757,138555311210682),(759,563009333827764284),(772,6510190600),(778,4575283472122811891761),(788,213856219611140),(789,70126220757660545743331415),(790,216055242866692),(791,218254266122244),(792,9445818460804647608401),(793,213858904293420),(794,222652312633348),(795,3318039),(796,224851335888900),(797,7748447747163028619411),(798,3350799),(799,6510116881),(800,3252501),(802,33853944789827131569438764),(803,3350805),(804,309515537338333352333466976260),(805,3252503),(806,55528558764037),(807,3320765255823988736044),(808,572013782222954537),(810,3318043),(812,3219749),(813,3252517),(815,3350821),(816,5369282601),(818,3252519),(819,3285287),(821,3350823),(822,216057927548972),(823,14646976032994075500562),(824,217707194990636),(825,213861052039244),(826,222105241501740),(827,224854020571180),(830,3350833),(831,216060075294796),(832,220458121805900),(833,218256749289476),(835,4648863265240792809516),(836,3350847),(837,162181857787948),(839,3252549),(840,3318085),(842,140754468946029),(844,3252551),(845,3318087),(847,222657145061452),(848,1787978535861379090),(849,217709342736460),(850,1801492083522560018),(851,1837518131762454546),(852,224307217989731),(854,33853944789819433645621292),(855,216060880781411),(856,14352134404479180718126),(857,3219805),(858,3318109),(860,14966988897),(862,4575211414528773963852),(863,756685010740740136),(868,1026900988382969956),(869,1134987379439861884),(870,80273342496894),(871,1080944183911415920),(876,963850593599782998),(879,819735405523927094),(882,1035908187637710950),(883,1008886589873487968),(884,810728206269186100),(885,77380587593334832286212258),(886,8523224525002107011222),(890,54429382639636),(895,5369266217),(899,454893802491289620),(901,463926291520200745),(903,17181941941),(905,9445872431973909471252),(906,1031448572636463213),(907,981897982156251301),(909,95119098388615),(911,1080994217999040653),(913,8855504633849214926996),(915,9335137996365679403184),(916,486444289657053225),(917,77380587588826831726575764),(919,463926290647785513),(921,454892702778163205),(925,454900949786730537),(930,68727060545581),(935,309514329703929954547395837996),(940,572013783833829438),(944,18135842856281025699545094),(949,4685909896117984157740),(953,8560329705973257527465),(954,9445872513900076630220),(955,9445872508401713086612),(956,32989040254996),(957,68727060865041),(958,250093509938992619872183500836),(959,1035926876180766772),(960,1787980734951243780),(964,314473646348478894724377853996),(970,38387527266825385827483692),(975,252556392626012362523747344390),(979,123709958054071),(983,283753167957860360),(984,563017031214809165),(985,67627347927078),(989,56631157776466),(990,309514329703916443748513726508),(991,69827377741886),(992,69825297276990),(993,108313439240333),(994,56631157776406),(995,314454301432251563378183651334),(996,1071984270166614182),(997,5838921748),(998,572024230469492798),(999,67624126308374),(1000,69825297047574),(1001,1013432525396541492),(1002,51682885394454),(1003,16846094484),(1004,1153060608667222164),(1005,34088551882774),(1006,69827377725500),(1007,60480052568134),(1008,192970331111500),(1009,9335137996365948010692),(1010,69827377872990),(1011,30240126828564),(1012,572017632124526614),(1013,572017632124526662),(1014,69827377872958),(1015,143617668984422448746939432964),(1016,69827176415287),(1017,56627600588807),(1018,950360688592978068),(1019,30240126607365),(1020,96113661366432238636785710),(1021,1153060609002873020),(1022,55531914666061),(1023,103366442524819),(1024,14497276052),(1025,55529901023268),(1026,140754468692149),(1027,9445872479810987868322),(1028,1153060609002676412),(1029,8523276336),(1030,1499283),(1031,12282151059),(1032,8781695141206178586793),(1033,139100503318697),(1034,7010591510958125162646),(1035,56631627382820),(1036,72543998609917910120161382),(1037,69825498669118),(1038,950360688727212182),(1039,572019281996005438),(1040,131407076188334),(1041,572019281996062790),(1043,572008835561537558),(1044,101166009729078),(1045,69822679760934),(1046,7583793169),(1047,33854018585810625662386222),(1048,626470506219363905928288288913),(1049,69825297047590),(1050,9298127387684947132540),(1051,463901001544704022),(1052,1139514621721690274),(1053,32989040255012),(1054,563012082606768164),(1055,572010484829143110),(1056,137453853434066),(1057,34088551882790),(1058,139100905914530),(1059,6789226077373598974100),(1060,1126024165750956215),(1061,8855473082259450224692),(1062,69827377856604),(1063,69822679785510),(1064,5839044627),(1065,8855464076159572877366),(1066,7584096348),(1067,47832917008422),(1068,8389042224),(1069,572010484829044791),(1070,68727664943149),(1071,62125158744072),(1072,38388007008284184792236081),(1073,1237000),(1074,67102135271651103980306577),(1075,4698177577),(1076,68725651185684),(1077,38387896282777701094899756),(1078,1237012),(1079,563017029805252677),(1080,846777897297813668),(1081,51132458647620),(1082,42041724001886445164454283673896927359),(1083,62128917102633),(1084,62128917102660),(1085,9261094287949012394078),(1086,234199826416320516),(1087,103915996954786),(1088,68725651431484),(1089,11275468809),(1090,9445872504003733766317),(1091,69825297104947),(1092,3691053063),(1093,1013422079700615318),(1094,1220630),(1095,30240126844950),(1096,14497234965),(1097,103364026310796),(1098,1044961022799282309),(1099,3556835333),(1100,454892702174330888),(1101,103364831641747),(1102,7674638263316085088398),(1103,855785096552300595),(1104,72845455256526777146785932),(1105,8389402701),(1106,10805559312),(1107,14094467093),(1108,945863677914292274),(1109,55528894308390),(1110,756658070088245288),(1111,963862685744357416),(1112,137454121574547),(1113,37480832969660160073408558),(1114,120409141018772),(1115,123709958054038),(1116,1837537375027994718),(1117,463926292795170823),(1118,59380406312996),(1119,7583809553),(1120,3221561382),(1121,495452589698629654),(1122,7583875089),(1123,8892267488468502978696),(1124,712711),(1125,8302007728900404797638),(1126,59929893929037),(1127,60480052568102),(1128,4685981961960171429950),(1129,131957435981998),(1130,846771848775729300),(1131,38387490413869084560539692),(1132,56630419439654),(1133,6912925715),(1134,33539064520742),(1135,563017031214735420),(1136,1071983720075149383),(1137,571985728915503451014106456151),(1138,563012082606833700),(1139,572019281995948094),(1140,8781474434586324025489),(1141,1040432681274720431),(1142,572010484829134927),(1143,56631627538470),(1144,56630687752199),(1145,131400163344478),(1146,945837292387057700),(1147,9334836222201068519572),(1148,56631157776422),(1149,218256749289481),(1150,56630687973398),(1151,563012082606833717),(1152,13355319304),(1153,572025879736934494),(1154,13221101576),(1155,1022418282630906004),(1156,1085494519158849702),(1157,43985028849681),(1158,100617462030469),(1159,60480052453414),(1160,238718270792957957),(1161,1076461478293684399),(1162,626473526762809314453939830934),(1163,109407715909714),(1164,68725986926609),(1165,572019282331623472),(1166,131951059410985),(1167,8191183131675536392342),(1168,72846082459336082153635976),(1169,846767450393575557),(1170,56631627399206),(1171,1071984270167023814),(1172,43985162919943),(1173,9335079421529151504532),(1175,572013783363805225),(1176,454896551270432809),(1177,277313379838514095941117673481),(1180,846777897163571333),(1181,563009333827960868),(1182,62128917086216),(1183,62128917282893),(1184,31131979875570177766735876),(1185,335892),(1186,72544072590566583067590822),(1187,314470925859524853243891081236),(1188,4685972948162437439538),(1189,139104060145843),(1190,508967237811044429),(1191,56631425687559),(1192,3173083187703512612868),(1193,30239858483222),(1194,572018182081609791),(1195,7583793193),(1196,60480052543575),(1197,16980336855),(1198,14429888659),(1199,19042574141505591390339090),(1200,37480722248671019093557292),(1201,626467786025566774630070681732),(1202,4161200147),(1203,60480052568151),(1204,391851654649405462),(1205,9445872475962495828130),(1206,558497487125069900),(1207,558498586838024268),(1208,3221561380),(1209,11073355817),(1210,14497235125),(1211,8523849787),(1212,69822679752751),(1213,247725470047715335),(1214,119860593524862),(1215,76472933736684761449152660),(1216,1026889991521583140),(1217,666584427736465478),(1218,508966137896763471),(1219,10182836927964131688452),(1220,335894),(1221,14093426709),(1222,69827176046639),(1223,7932924193449842868350),(1224,563012082607079492),(1225,572025879736918076),(1226,62129789739056),(1227,30829748429675369062522886),(1228,1026936176379338912),(1229,441397847553171511),(1230,68725651243067),(1231,62870636662092568298848391),(1232,1220616),(1233,846776247023599764),(1234,1220649),(1235,37480832969667857997201452),(1236,37480832969667858198544428),(1237,47832446959624),(1238,37480832969667857997201457),(1239,224855966539780),(1240,688378080897308045903734677522),(1241,626468995024979700873965093014),(1242,234198726703366148),(1243,22542538678277),(1244,222105241526313),(1245,1026940575633997924),(1246,8389361709),(1247,56631627227183),(1248,8389361723),(1249,69827176439887),(1250,1153060609002479789),(1251,59380540940324),(1252,56631426277455),(1253,2751774756),(1254,8412530531066719535204),(1255,59380540940356),(1256,55531578957860),(1257,968378385771675814),(1258,11207516196),(1259,139100368994468),(1260,10846928735012546469897),(1261,37480832969669508069965873),(1262,69825297080375),(1263,8523595835),(1264,62129655521321),(1265,1783493628401500236),(1266,56631627014151),(1267,14430011540),(1268,14429618245),(1269,51682885648403),(1270,62129655382057),(1271,1548350),(1272,8523317307),(1273,3691323399),(1274,108312969494662),(1275,1237033),(1276,901258132033129809413424119852),(1277,9297974246605583335548),(1278,91812442480648),(1279,55314923963834107286593544),(1280,8523251546600273789063),(1281,6510329935),(1282,14430011573),(1283,105011884277854),(1284,14610325770565971460142),(1285,572024229395554366),(1286,69826370846779),(1287,8892262985418631422092),(1288,855784546460033047),(1289,15053047628335000698926),(1290,8523218991),(1291,8892375605650314944687),(1292,981902380337037398),(1293,1026924081281564832),(1294,122060220711062),(1295,38386863166017186210103340),(1296,1139540459775164578),(1297,55530034888709),(1298,60480052453383),(1299,7674638256168252850309),(1300,8560329705974331129990),(1301,13221019656),(1302,4649011904371877331020),(1303,1026940575633998021),(1304,1824027674583752780),(1305,1783495277937418316),(1306,56631426015279),(1307,6510329873),(1308,1130504673687797908),(1309,999917328870326343),(1310,999917328869679127),(1311,72845455265533976401526924),(1312,896315842521899142),(1313,8389001261),(1314,70126220951332925597876358),(1315,69823657410009289765077124),(1316,923341288442593425),(1317,8892267488468502978700),(1318,828761849185288354),(1319,6493974569610130817159),(1320,131957436063918),(1321,6510207044),(1322,8412548563055132721192),(1323,180231),(1324,34088551833622),(1325,62129185644621),(1326,103366241173668),(1327,56631627333679),(1328,68726255534157),(1329,130307430326404),(1330,12027736550504988786756),(1331,56631426293839),(1333,56628540227631),(1334,463901001544548359),(1335,255033179546539802133392408580),(1336,56631426162767),(1337,14027382852),(1338,14462814868921438027822),(1339,6715430076285440786486),(1340,123159665328276),(1341,68727664902197),(1342,8523317303),(1343,2089231806845364757556692634476548),(1344,563012083211083824),(1345,1139548160853377249),(1346,1153060609606951141),(1347,130298906689604),(1348,117661771554950),(1349,1044961018638082117),(1350,7584096350),(1351,62129319985231),(1352,7674638263316085088392),(1353,14698446996),(1354,8892375604550803300525),(1355,1085497268072390820),(1356,824251100920053800),(1357,118761685827734),(1358,68726724976693),(1359,3468393257657849970692),(1360,14497235013),(1361,56630687957000),(1362,15101255828),(1363,972895730301067399),(1364,47834259308599),(1365,1139514621721690279),(1366,4868352778878434329160778991796374),(1367,9335137992517187010705),(1368,1067479019862401172),(1369,4161085457),(1370,69827377741879),(1371,999917878962176135),(1372,72846340682231216505757705),(1373,1040453574143393927),(1374,9335137996365948010660),(1375,140752589668568),(1376,1139543212782297220),(1377,180241),(1378,572025878663061559),(1379,91813382119446),(1380,1130525566757953671),(1381,572025879736934462),(1382,1769619),(1383,47832447107091),(1384,1040457421158785193),(1385,69823015346224),(1386,923341288442642577),(1387,123709958062288),(1388,69822679760918),(1389,69822679785494),(1390,7584202769),(1391,1135039063399170237),(1392,62129789599785),(1393,68723033915428),(1394,8892253978219376681096),(1395,1153060609002873013),(1396,47831507435527),(1397,77380144848956864486310063),(1398,824256599484973119),(1399,1139543212245655740),(1400,13503584177088541343783),(1401,1040432131384615062),(1402,828762948898160788),(1403,30829748465705265861550086),(1404,69825901322327),(1405,846777347407683732),(1406,1031424932129874068),(1407,8389115957),(1408,423386197419933718),(1409,88255274414892394825711620),(1410,131957436039345),(1411,51682885427238),(1412,1837528577726980174),(1413,237713202851774116047855476780),(1414,596758434119240263244606505128),(1415,88859848212345678522023942),(1416,1040457421293019305),(1417,99516138307731),(1418,423386197889835030),(1419,51682885484599),(1420,1139542659805069424),(1421,563017029805056045),(1422,563000534513369133),(1423,391858251249393671),(1424,131951059804241),(1425,828762948495523990),(1426,43981874462725),(1427,1153045213624926303),(1428,828762948495548566),(1429,55530706542662),(1430,59928753053766),(1431,3320801288470640820242),(1432,572025879535558743),(1433,70126220951341721758015622),(1434,9445818456959444689056),(1435,62127776063527),(1436,15101255876),(1437,16845930644),(1438,68727664771117),(1439,7674633757517434462344),(1440,69825498677335),(1441,15101255830),(1442,69826371084375),(1443,8302034716959037333646),(1444,572017629976780822),(1445,38386900045993434027507756),(1446,1013429776952729733),(1447,9445872513900076433581),(1448,15235317908),(1449,6510329933),(1450,756686660008181800),(1451,8523427204028507168919),(1452,30829305680793252013326340),(1453,2140029502323630850052),(1454,16322195845417701916852228),(1455,2089330841746017833618149363326980),(1456,21103766337813157110295239067227537412),(1457,1071983720276615337),(1458,1134986279256858705),(1459,1157564208361808096),(1460,30225322444884697820577798),(1461,17531416839961858464342022),(1462,572017631654699070),(1463,572017632325853246),(1464,1008926177124515936),(1465,3320765255821304053764),(1466,222105375793193),(1467,53332153065540),(1468,463926292795285545),(1469,62128782958640),(1470,454892702778335252),(1471,586853704731351957705168593062),(1472,140754468831411),(1473,130303739035796),(1474,432396697558696012),(1475,572024230469533775),(1476,15089900570890291265540),(1477,56631426146372),(1478,846777347407683748),(1479,25993897608793307228454916),(1480,1783478785128718412),(1481,13503521126143398363185),(1482,115461875736709),(1483,55531914371117),(1484,47832917008437),(1485,37782252628212985899728942),(1486,1071983720075411495),(1487,122602459422802),(1488,117661570228361),(1489,454892702644117512),(1490,1071984270166999175),(1491,47833453936695),(1492,47832447131668),(1493,71939609680763667063554182),(1494,314467903028444469007130992681),(1495,828762947890700311),(1496,14610393325660497461292),(1497,37783101318059662709833774),(1498,810742502202318997),(1499,15101255863),(1500,15053115169133661093947),(1501,1071984270166507591),(1502,441403896880578610),(1503,27203708975707365268570116),(1504,572025878461669447),(1505,4827785482278566801817606686490711),(1506,238717171281231877),(1507,123705863684112),(1508,47833453879334),(1509,1819533418523099152),(1510,68723436593188),(1511,9335079445719279796372),(1512,68727664844845),(1513,69825498636343),(1514,11207573545),(1515,38388006891177951170756668),(1516,88859811120683203371794438),(1517,391858250309730311),(1518,68726724984891),(1519,10847144912193042309126),(1520,15101255813),(1521,55528894382085),(1522,855784546662424742),(1523,572024229798355023),(1524,310776963134562310),(1525,17531343052985563626119172),(1526,56630687809591),(1527,10773132750418941878293),(1528,1062975421308764293),(1529,3689691126247949647876),(1530,69827176546359),(1531,4095641094161963606038),(1532,27204041026120539034501124),(1533,55528894341140),(1534,55528357437448),(1535,8389492795),(1536,8560329705973257527431),(1537,76473081247587506098176054),(1538,26391030702085),(1539,118478493701241618152095750),(1540,29140078329876),(1541,29140078370836),(1542,1837538475210555468),(1543,490917101146767368),(1544,7305658333200229924999),(1545,69825297096763),(1546,104465954168995),(1547,1842001388075270148),(1548,9482765963555997745204),(1549,9445872508951535845545),(1550,9482765964655509372982),(1551,1085497268072390852),(1552,110621361583211282659147854),(1553,47834259185671),(1554,981897982156111924),(1555,855785096552456327),(1556,222105577119788),(1557,549493036112060435),(1558,69827377356839),(1559,981897982156128310),(1560,1085494516071653521),(1561,626465670146929853817703284752),(1562,1135026966690889852),(1563,1035947774888738918),(1564,981897982156013608),(1565,88859848212345678522023959),(1566,7231862348606625349765),(1567,68726725247029),(1568,67623992074276),(1569,18112131077400955559801738128393388038),(1570,247606748421128088847904817158),(1571,222105442885678),(1572,8412539539365485903972),(1573,828762948898046100),(1574,140752589668560),(1575,77380587633869427754934494),(1576,2515298598551167508531403343396908),(1577,1044962122512277637),(1578,8389115963),(1579,90716622331972),(1580,6494042131851214160008),(1581,69217755492009345446109236),(1582,1085469776657326242),(1583,9334836216703376064657),(1584,14315123785353289572356),(1585,1031427681043259561),(1586,105015642783906),(1587,88859848225856477404135430),(1588,8449500599101850370150),(1589,118478530806414892184436742),(1590,6789226075725002752162),(1591,8707894651363545030829),(1592,7583752239),(1593,10847144917140509089798),(1594,1153060609002422434),(1595,130298906689572),(1596,1022421581367271590),(1597,224859053506566),(1598,1008906931979452512),(1599,4026900517),(1600,368677),(1601,9298240000770140930208),(1602,572024230469156911),(1603,47834259292167),(1604,76471605571119701638324386),(1605,51132458631176),(1606,8855477612800871088297),(1607,72846525433434467273851046),(1608,490925348289396781),(1609,1819524076835577909),(1610,906210496653181138926179958844),(1611,9335137992517187395744),(1612,69827176136751),(1613,572019282331172911),(1614,162184005533772),(1615,88255274419400942389723140),(1616,8855482117502895767718),(1617,574468863360720706075104714918),(1618,9335097462319832473769),(1619,8892375605650314879142),(1620,1139543211977072800),(1621,1139548160853319905),(1622,9335137994716478775460),(1623,1153060608197116066),(1624,29319956398883712532529156),(1625,1044962122310926447),(1626,70126220951315329720467518),(1627,572024230469533743),(1628,76471347307691621823561876),(1629,122412004034924345624248324),(1630,1026919682631049351),(1631,70427603671345663134802062),(1632,69826572550191),(1633,5838635015),(1634,1044962114592628775),(1635,572019281996062807),(1636,311989907624873321228211896324),(1637,91812912316438),(1638,1135007721545826428),(1639,9298240007364928602260),(1640,1040432131183337622),(1642,120407261872268),(1643,1328615222764298316),(1644,255033179546521786635035754500),(1645,837766848812695697),(1646,4685756745689214271492),(1647,7583793197),(1648,633901773527669397807661580436),(1649,87970863480893),(1650,596757225156310956348273868950),(1651,53331011706888),(1652,1153060609606402210),(1653,1139536611148849264),(1654,117661570228367),(1655,279805278626961644643747430406),(1656,8302039249149591207990),(1657,8892407130847169839230),(1658,76473118411300428192227490),(1659,633901773564580931691416576162),(1660,5192923326320926995802115993428130),(1661,5132046386949029117389278486651042),(1662,42540184500298837219543457506650243222),(1663,139104060399804),(1664,38387896242240906133602348),(1665,67102135271651103980306574),(1666,14905230449475850674213),(1667,2250741493062791380996),(1668,1153060609606852813),(1669,633901773380113489854272471208),(1670,69824827285557),(1671,2751643655),(1672,27203708975707367282163756),(1673,9445872513900076630225),(1674,2515298598551167508531403343364137),(1676,108307734142983),(1677,4685981953712290521136),(1678,222108932620341),(1679,270245118056177705),(1680,15101255888),(1681,163857),(1682,1130507972356915350),(1683,508967235126427693),(1684,4686031492757227733033),(1685,9445746397715132317841),(1686,8818584116408188526726),(1687,1022421581367271574),(1688,574474000446755190729370951762),(1689,9335137995816192188585),(1690,824241754735673470),(1691,140754468757692),(1692,8855477612801408032937),(1693,98414813962262),(1694,2576168110887034316544274585690120),(1695,5192923329041046992436427637579938),(1696,633901773564576424243162251280),(1697,29139474219027),(1698,1819524072338718761),(1699,3726512548007116963846),(1700,51682885648391),(1701,222109872128044),(1702,9445872508401713111244),(1703,76473450461726246408978600),(1705,42041703716986756371216545761697538056),(1706,727939572700690847966047551493),(1707,38386973864500975115010057),(1708,1819487788119498793),(1709,5132068672589819163702514154750102),(1710,1040432681274671254),(1711,8523233532201361793186),(1712,8523210793),(1713,1157564208629399648),(1714,1819524076029780012),(1715,76473081337668846038171810),(1716,103364831617157),(1717,8301967182756507205777),(1718,1139536614974398628),(1719,62127776047141),(1720,2821370976573240213954362411220162440758018064),(1722,5192923328738815537512427298300054),(1723,62129789829197),(1725,9335133490567028637829),(1726,9334813692656918528133),(1727,42540427889221033801924391087107227798),(1730,1819524076029861937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739389,get4 s2739389 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739389 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x424374805d1af9 0x48c07180fb01ea 0xcfc6c283448247 0x348c09186f08273) (w 0x149417883d7021e 0x43e09083d70a46 0x2d141cb853b1aed 0x1ccc1aa88028243)) (q (w 0x15cc090412382ee 0xa240b9863902a2 0x1a8a090c2a70556 0x111c3c0841b14b6) (w 0x7961dd8360827b 0x39c0758cdd128d 0x14943b68771020e 0x148c3b38bfb0246))) (q (q (w 0x127c3938c2e83df 0x1db46198ca904f6 0x18d40a684cb128e 0x39c69181230de6) (w 0x139a164cbfb01d6 0xb243b342f18046 0xbdc5828ca28593 0x1b7a216c5190a36)) (q (w 0x10ec216450f81ae 0x6dc2878c02885b 0x7e462341b7885a 0x18d4216cd650272) (w 0x1bcc0a681b68a1f 0x314c26980e31a46 0x7bc08387710592 0x41c3b882c91a66)))) (q (q (q (w 0x355a0dbc74d03de 0x43424784b516a6 0xb7c0db87650ee2 0x3042087c3d7021e) (w 0xa1c15341b780ea 0xc8c63c851e83df 0x1fa43e083630ad2 0x2e9a164c4470896)) (q (w 0x3b45a485691776 0x14941ebc0ed158e 0x43e3e5810e8a63 0x1ba22b0c41d16b1) (w 0x2b542b145ff81ae 0x9bc1078a21022e 0x35c44d460584ea 0x111c19885608e67))) (q (q (w 0x15860768b171602 0x200e1848c7f0555 0x1622412c04b0895 0x2d341b042f785ee) (w 0x105e1dd83db082e 0x226e0ae81b118e9 0x24b62e585d91969 0x16840f98ba10a39)) (q (w 0x14942648c970b56 0x4c62e87268b43 0x10dc2bf837f145e 0x179c2f285190a36) (w 0x16ae29285cb0b9a 0x14451783dd0a3d 0x132418f83bb082e 0x10dc0a584178e56))))) (q (q (q (q (w 0x172c2e685e70bca 0x313c26b80cd090e 0xdfa49ac4d7090e 0x323c64b85a1197a) (w 0x52c2d0c5250992 0x16ac30586070452 0x33421d89351136 0x10da49ac4d7090e)) (q (w 0x172c2e685e5082e 0x13243958d13062e 0xdfa49bc14b082f 0x146c1ed8a69802a) (w 0x179421b805106b2 0x148c26985cd0bce 0x2ccc02b8aac958f 0x2ab629184d31622))) (q (q (w 0x32cc2cb4ad58eda 0x14dc18b805115aa 0xfb4563860b0c0e 0x148c26988850992) (w 0x14641f18a68958f 0x10dc02883590a36 0x134c2e685e70bca 0x52c5634a698a46)) (q (w 0x1c8469f4ac7926e 0x14946998ad58ece 0x43c066843b158e 0x24d60878935090e) (w 0x10ec58bc4630eed 0x16e407d8a889743 0xc7c138858119ca 0x149467b82d118ea)))) (q (q (q (w 0x47c16542d1836a 0x34e463e824f1aea 0x148c6298b63191a 0x1d9438e82d11742) (w 0x33421d8487126a 0x23cc5e1411f821e 0x281c2e585cf0bb2 0x245c28f424f8bb2)) (q (w 0x186454f85690836 0x129461783d90756 0x17642f2824f0eda 0x18d409c42cb8b96) (w 0xb6c3b6844701d6 0x49c2ea84190276 0xefc1e184370262 0x14416586070eea))) (q (q (w 0x1cac180831f062e 0x33c0688937097a 0x1faa09cc0cd0eee 0x2c445b183630ad2) (w 0x4ec2528cf08277 0x22145638a691a12 0x33409c852309a6 0x2ac209cc43b021e)) (q (w 0x13400a81f3084a 0x323459983e3048a 0x148c2698b1116c6 0xea41688c2e8597) (w 0x52c65485a1093e 0x181c2ab860b063e 0x226c699843b0b56 0x4e608780cd0272)))))) (q (q (q (q (q (w 0x1c74168813b1741 0x33421d81390eca 0x1caa08fc11f021e 0x1c246b341398296) (w 0x4e4180873b0e72 0x23ac0a58ce08273 0xd3c09c87670e42 0x313c2e685cf086e)) (q (w 0x1ce44758cae862f 0x16ae37f85a18e12 0xd3c0a584c907da 0x1fae2e685cf086e) (w 0x19c42cb822f1631 0x5942e485e30c22 0x198c2688bd90542 0xdac31686350c5e))) (q (q (w 0x10642d0866100e6 0x33c06884ff0baa 0x33e439c45a189ae 0x13bc2d586ff02be) (w 0x10ec2d08437069e 0x1fac30385370c16 0x52c26483ed019a 0x121c0668317090e)) (q (w 0x16ae0a68aae8b43 0x17342f28a2f086d 0x1c2467d87388c23 0x5b445e82a4910b) (w 0x169c56a8885117b 0x182c30383010a6e 0x2cd465484c90c22 0x9940ea45a78296)))) (q (q (q (w 0x169e6a785a6910b 0x33421d84870b42 0xb222d0c2e3021e 0x21146ae81b901c6) (w 0x23ce18f87090e72 0x4c43b387211365 0x10dc1a783c10272 0x17342e786110c06)) (q (w 0x1ddc25e872b063e 0x5b46774139894a 0x1d9c075810513be 0x10646ae84470eda) (w 0xefc1e184370262 0x23cc09c86070eea 0x12f4395831f09fe 0x33418b80cd0eee))) (q (q (w 0x17242f18d448273 0x10645ec82a102ca 0x18d421b866309a2 0x1bfc1b5834f0c5a) (w 0x33427f80731306 0x13241f680cf01a2 0x1fac305814b11e6 0xd1a18bc4d7019a)) (q (w 0xd641d480150032 0x38c37644bd86be 0x2d3c22383a9185e 0x10dc2e684191a12) (w 0xc5c252849f097a 0x202209cc139019a 0x4c218bcc3911e6 0x184443d84370782))))) (q (q (q (q (w 0xd2c21b44d18b9a 0x3c51780190c07 0x1cea308c3a9002a 0x134421b8767069e) (w 0x202430383010b9a 0x127c18b86110aae 0x33421d85a7094a 0x31d218bcd4f021e)) (q (w 0x3ec5d544d18372 0x23ac6ae8ca90ba6 0x16040dc82010296 0x168418b81388b4f) (w 0x207209cc10f05c6 0x1ddc106819718fa 0x99c23188c10866 0x18428743178f2e))) (q (q (w 0xc5a030c0cf01a2 0x357218bc73f019a 0x3504100806d10c6 0x1cfc38e831718ea) (w 0x47c17181390eca 0x2e82036c10f0876 0x12b40da862b0a46 0x4e6546876c823f)) (q (w 0x18aa18bc48f023e 0x9c45bf45a1836a 0x1bac63a889b0aa2 0x1684292871105be) (w 0x43c06683170a4a 0xcdc674431780da 0x1bae247824f11c6 0x1dd625680cd1741)))) (q (q (q (w 0x23ac698815d05fd 0x17342ea841909de 0x118c21984390fb2 0x12b4066843b0eea) (w 0x6e46578b168eeb 0x1bae256843b0dd6 0x4e624787750271 0x182c071831f1ab9)) (q (w 0x1342164c24f0592 0x123c16484d182ba 0x154439487668eeb 0x10e43ec834f0a6e) (w 0x10ec3ba873908c6 0x175453c4775895a 0xb8c3ba81388fb3 0x1b408780cd062e))) (q (q (w 0x4e629285a080db 0x33c06880eb0a1d 0xe3c1a88bf8862f 0x18c31a45a18722) (w 0x2cea3bac42d0216 0x4b4046860d06c2 0x211447b8d7b0e46 0x18c287408d8296)) (q (w 0x143c18b810a8a1f 0x1b3a3f5c0cf01a2 0x219407d80f5026a 0x1cb402e806f0e02) (w 0x25fc0518144826b 0x4d440ec10b01c6 0x1cb40468201066e 0x2ab40da80cd0fd6))))))) (q (q (q (q (q (q (w 0x4d621d814b090e 0x18d408580450895 0x10b406780d1062e 0x1e041e88a0890c7) (w 0x19d244dc44b0fd2 0x334431a828308aa 0x8bc44d80e301d6 0x1cb409d87a1011a)) (q (w 0x34427f89df10c6 0x10ca431c0cd019e 0x28c2ea81450976 0x4d443148f399a2) (w 0x4d43f5876c826b 0x4d6087806d0c4e 0x1f2407d8d2d0a35 0x6e4475891f0ba6))) (q (q (w 0x6f407d805a90c7 0xd1c03d83790142 0x10dc0458087097a 0x17342f2812d0e66) (w 0x16e17f884511ee 0x3ec21b835f068d 0x23ac48f85d50532 0xa8c19e405b80b6)) (q (w 0x99c030832303aa 0x23203dc709182a 0x52c02d852d10c6 0x1ee03d872c80b7) (w 0x175425e88eb0119 0x129424f84330872 0x1ec045c05b0976 0x43c31380cd0876)))) (q (q (q (w 0xed42cc407b85c6 0x1e0403286171696 0xc9c26586710c6a 0xa8c0b2833d065a) (w 0xc5c133806103aa 0x34403d876d0e72 0x4d4036810f019e 0x211407d887480c3)) (q (w 0x10cc2e88ca71666 0x10ec0da852508c6 0x5b45ec407b8e3a 0x18b417f86630f22) (w 0x175420c8c8711d6 0x10e4219834f0b9a 0x13fc21d846300e6 0x1ec171873f0e3a))) (q (q (w 0x1842c68621183a 0x43c06780d1019a 0x167c306406180da 0x17446538519108a) (w 0x524601407b8b9a 0x10cc51b807b0de6 0x1c4429284ad08c6 0x206c1968b608143)) (q (w 0xfbc54f841b168a 0x12d45a98135891e 0x12b424786270b1a 0x33c068806d00c2) (w 0x18b46034061821e 0xa660a58c9680db 0xe32431c68d06ad 0x2ab420b4875875a))))) (q (q (q (q (w 0x175466848f78296 0xefc1e184370262 0x4ec127808d0c0e 0x6d447b84870fa6) (w 0xb22127c70d0876 0x16c133848717aa 0x1d6c12782e30e6e 0x1c3408780cd0876)) (q (w 0x169a02dc0610e9a 0x93e63a82d105c6 0x1d34386843b00b6 0x33408f405b80c2) (w 0x47e030874d021e 0x33408f82e30dd5 0x1d4c3a6870d021e 0xb4a08fc06100b6))) (q (q (w 0xb4419b82e30fb2 0x16c08f8c7509a2 0x1c3408780cd0876 0x343a02dc0610e9a) (w 0x28bc21c411f81d6 0x1304203840d0232 0x1bc404c8b3f0286 0x20740a5805d00de)) (q (w 0x52c556808d066e 0xb26066870d036a 0x175410081311365 0x10cc04683c1077e) (w 0x12ec3e9813b0872 0x33421d82c9090e 0xb8c045413b8e1a 0x33421d86270276)))) (q (q (q (w 0x1843a6870d021e 0x39c09a408b80b6 0x65c03989b70216 0x12d45a9832311c6) (w 0x4e417187371a52 0x22c2c68c19091e 0x1d3408785ed00b6 0x8fc3e0405b80c2)) (q (w 0x18644d87e9088e 0x1794045c4251081 0xa401384e48273 0xa2c5ac87550b5a) (w 0x321424985230b8a 0xdac16182c701de 0x2e9c3e883d707b2 0x3b419587cf09fe))) (q (q (w 0x6744da413b838a 0x99c16380ef180a 0x3b43ad813b0e6e 0xcac298413b8656) (w 0x1b6c5fe866c833b 0x6643aa857900e6 0x2d2424a85210516 0x1f441eb82c3058e)) (q (w 0x4ec2c6819d0e6e 0x43c27f8d0d0656 0x158202dc05b01da 0x4ee0768b01104a) (w 0x12d20cec1df03a9 0x33c2478609026a 0x1ccc65d41df81a2 0x5241808c471ad2)))))) (q (q (q (q (q (w 0xcfc19389b88593 0xd9435144e5868a 0x111c225841b14b6 0x105c24387a50c5e) (w 0x15865e38523082f 0x29a468482cb0c0d 0xb2e0da84d3194a 0x15841658bc7082d)) (q (w 0x1d2c21d806f00c6 0xb2e3cd810b00e6 0x103404083610871 0x26459f80af0982) (w 0x105e0a7808d04de 0x288421380970695 0x2041b08563086e 0x32fc05c8089010e))) (q (q (w 0x1cd420b409783d6 0x7cc62381dc83d7 0xf8c582822f05b6 0x2d8c6468d3916ae) (w 0x6d40f585231622 0x18c3a587050c6a 0x42c02e807300de 0x33416586270876)) (q (w 0x43c06780d100b6 0x25a0eec05b0ee2 0x9ac1318bcb03da 0x35fc1a2833f0dda) (w 0x1cac25c8301063e 0x342204bc14b0eee 0x25c2918ca514d2 0x25fc252849f12fa)))) (q (q (q (w 0x52c39a81b511ee 0xb8c6a9874a812f 0xb2e19b88f283d7 0x25fc1658c8d0119) (w 0x52c0f581b5012e 0x10ec31a87b70e6a 0x1dc43cd810f019a 0x77407180eb020a)) (q (w 0x33c068805b0f6e 0x18c5ac408d821e 0xb14194810b00e6 0x3b406780d11732) (w 0x23408784ff050a 0x25e6238b74811b 0x1d2c38285251061 0x77639a807300de))) (q (q (w 0x93c3b880ed0215 0x358c0ee87350876 0x16c3cd805b011a 0x1b6c5848c20811b) (w 0x18b431c844710aa 0x24f45bb8c87020a 0x10cc21c8419069e 0x33421d83fd08c6)) (q (w 0x1edc25680cf01a2 0x234087805b09fe 0x7ae20c8a7883bb 0x29e2127c2851995) (w 0x14940da82d100f6 0x23ac6ad407b8e6a 0x10cc07185cd0baa 0xb8c03984630216))))) (q (q (q (q (w 0x12b403d874b0e6a 0x10ec08780cd011a 0x25b203dc05b03ba 0x7ac58f41dd8792) (w 0x2d620f5c4ad0876 0x8dc0f58635012e 0x3b41428b99058a 0x16c06684ff0ee2)) (q (w 0x23408780cf01a2 0x16c3af407b80f6 0xc4058405b80f6 0x111a01ac361006a) (w 0x25e249808d8836 0x16742cd85431761 0x43e351825f07ee 0x210a0f5c14918bd))) (q (q (w 0x43a165c3310332 0xb46223841b0f02 0x25ea20bc0950161 0x14dc45e40f181e2) (w 0x12e654286070f22 0x1586389898b0e75 0x20da2b1c6771425 0x148458645a7850a)) (q (w 0x170c22246eb8aa2 0x1cae1ff86fc8ddb 0x23d23bbc0ed0b4d 0x12f23e7c4190b86) (w 0x1f465428c1b0bca 0x12e62b085cd0971 0x14dc21b834f0e51 0xc04305860f0b9a)))) (q (q (q (w 0x1c4c06684b90e53 0x1f4e66181508973 0x17342e28c771505 0x1ca40b685611262) (w 0x19823ecc713019a 0x1d5c3bf89670c62 0x18c63aa87370a52 0x113240ec7d90e41)) (q (w 0x10da226c437019a 0x1e72412c4fb176a 0x1e923bbc7670eee 0x1d7c418c74b0fb2) (w 0x11341a78866906f 0x1d2c3d6889b86d2 0x2a142e68d4f0ebe 0x5bc1aa84e691c7))) (q (q (w 0x3174575820e91d7 0x15442e585e7194a 0x48c3e948f38a4e 0x18d23e9c2ab02e6) (w 0x23d606780d10a5e 0x109447bc49f1081 0x259c3d649178bca 0x1c9c2db85250ad2)) (q (w 0x102c54185e718ba 0x1e9448b897d0aae 0xc9447a86748e4f 0x1154083810b0652) (w 0x23d614280ed1732 0x1f4214cc4a50531 0xda45e447d191e6 0xde428f48f3833e)))))))) (q (q (q (q (q (q (q (w 0x25c20ddc5850376 0xea41a5491d923a 0xd445cb89a6926b 0x5b43858931138e) (w 0x27144b54937899e 0xda446c8bac92d7 0x1c3c3a948d9833e 0x26e45ed863492f7)) (q (w 0x171c14382890052 0x5b4498873b0556 0x1eec15f87c092ff 0x1d2c45788f90f8a) (w 0x26ce397873f0876 0x171c20d8575126d 0x24da503c7bb12ce 0x24de2498397182e))) (q (q (w 0x1c1c49880cd0e51 0x158a383c2850e96 0x187c41f83d10476 0xcac42789df0f82) (w 0x26cc22a8707091e 0xfb43304729850a 0x271c2b485370b62 0x1d2c0b6836912ce)) (q (w 0x27942e384589367 0x1f143dd85771413 0x284e4ef88ef12ce 0x14a44d9848f140e) (w 0x26ce2c685ed09fe 0x26cc14e805b0f59 0xa7402d8742945f 0x1c4c03981de94f3)))) (q (q (q (w 0x26cc5178a790b1a 0x1cfa389c58d0e52 0xb6225cc7130972 0x38c3e0832305c6) (w 0x1f143dd8767032e 0x123c14e88d911f2 0x16c3ce47138e82 0x12e43c887a50e26)) (q (w 0x1e5450f44b9853a 0x26405b805d17fa 0x52463a822f04e6 0xfb41f783ff0de2) (w 0x1c342c684b516a6 0x1c3c39b875f091e 0x1c444247138972 0x12e4389897a8e53))) (q (q (w 0x1c4c38787548e27 0xa844e344b98972 0x1c4e1a28d471166 0x34923e0c06917f9) (w 0xc8c39c80e3032e 0x18743f887c511f2 0x10ec3a588af0e86 0xda443348858bb2)) (q (w 0x16da47cc7ad11b3 0x12d41a283ed04a6 0x123c4d9c6190ad2 0x11341a7888511f2) (w 0x17342a8829d0dd6 0x1fec1808a850bb2 0x2216573875e889b 0x2a142ec85511365))))) (q (q (q (q (w 0x221424787fb0602 0x83a226c4b9089a 0x226c3c9427384e6 0x113439f829d0dd6) (w 0x25ec25c8a850b9a 0x31f416d444d889a 0x1bae191832b0eca 0x113625c844d0ff5)) (q (w 0xe7e48d856b073d 0x12e6307853713c1 0x221623188911285 0x1a7a47cc44d0f6d) (w 0x2d4c26588ed0f2a 0xd1412e833f096a 0x1d1c1808795891e 0x1d2a47cc44d11f2))) (q (q (w 0x23e4180895704fa 0x182c2e6888491f3 0x113447c87470876 0x23e425c874a910b) (w 0x12e6442827d110a 0x14ac68548858f36 0x23e627f891b0a6e 0x158445e85cd0d29)) (q (w 0x16c47c87928ac3 0xc7c3a985610f22 0x99c44283010e1e 0x12e439f844d0f2e) (w 0x246c02d87928ac3 0x1e5c13388850a6e 0x113425c829d0e7e 0x12e4387860f0ea6)))) (q (q (q (w 0x98c614444d8ac2 0x1e2225cc345067e 0x158620d85e10612 0x87c34ac38309d5) (w 0x277c2b083110436 0x206c19684b511da 0x1e263a0841b107e 0x39c6a380d116c1)) (q (w 0x268c0b18694910b 0x221439b831d01be 0x16343c483451166 0x206c1968b4513be) (w 0x106c223883f0092 0x2d4c25a88ed0d7a 0x22bc2f6874b1682 0x113431387410876))) (q (q (w 0x27444b64695895a 0x1c8e391860c8f13 0x225a442c069135d 0xdbc3ef48b380d2) (w 0x26b427548bd8ada 0x23e61aa816f0c9a 0x23b425a49ad953e 0x1eec1c38d3c91db)) (q (w 0xe5c4d789889367 0x24ae06f892a93c3 0x163434a85ed1359 0x16c1488cd0935b) (w 0x1cd43b8814918be 0x26cc38280cd0f5a 0x111451b89430f76 0x11ac22380ed01c6)))))) (q (q (q (q (q (w 0x26b425a841b0966 0x2d4c50186950b1a 0x23e647c89e0935b 0x58c0b689d70ebd) (w 0xec41d684ea9367 0x23e44d98789096e 0x26b4247848d0912 0x189c34a85ed0b1a)) (q (w 0x23b23c4c4ad089a 0x97443548ed891e 0x250c09a87bb180a 0x111c07384b511da) (w 0x15843ca4135891e 0x1bea2b0c48f11da 0x268c0a481630e52 0x1d5406f831d1256))) (q (q (w 0x17b4259896d0ac2 0x16343d288ed091e 0x123c5a987890d2a 0x11322b0c7890f4a) (w 0x158425686958c4e 0x186411f85788ac3 0x13f4269852a8f13 0xd3c29b816309f6)) (q (w 0x1c4485859d03aa 0x2a841c6407184d2 0x1e563dd83690832 0xda42e18c3b0895) (w 0x6f428e48f98f76 0x1eec35f87430a42 0x12b421d8463041a 0x15a40718363101e)))) (q (q (q (w 0x106c5a28447088a 0x23b45e986bd0e72 0x15842f687470e96 0x17b41f7896c9217) (w 0xd1a4d6cb53096a 0x2b3410684bd0376 0x1cd421c81eb09a6 0x4d406687050f5a)) (q (w 0x12d44a183ff0f76 0x12b421d846316a6 0x26b420d846b08ca 0x2d4c2b0890b0966) (w 0x4d654684b50966 0x28ac21c4561915a 0x250c08580cd0886 0x12b421d846300e6))) (q (q (w 0xd2a09ac1350ac2 0x15ac5a24561802a 0x198c3598482915b 0x120e3dd88f90836) (w 0x14d2359c0e30f89 0x1dc23fcc26d0ff2 0x8ec53a490b98d2 0x26b64b388ef0cfe)) (q (w 0xe3c1c5802306ad 0x1ff466b89d893c3 0x23bc267856f071e 0x28be1fe836912ce) (w 0xecc4f0868f1721 0x26b253ac4b70716 0x4b253cc3691656 0xedc4b6407f80fe))))) (q (q (q (q (w 0x33c31c4a898b2e 0x2a2425b4aa181a2 0x2d4c20d81dc9513 0x112c22384b50966) (w 0x311c29a834483bb 0xca431a8b5914de 0x2e6406782c516d2 0x14d6076828511ea)) (q (w 0x147433f83ab19e5 0x1eb400285250cc6 0x2aa40cb836311b6 0x1c3c20e8acf0c4e) (w 0x4e429a875f136a 0x774243848d0912 0x2f4c085852f003e 0x12b42f680ed020e))) (q (q (w 0x29d20eec135038a 0x14d61fe8369145e 0x23d62e1843d0a0d 0x120a517c42f03d5) (w 0x77409a81c50bda 0xbc2241c4b3096a 0x432178c89702ee 0x2d4c25a8d5703be)) (q (w 0x120c3ab87ad04fa 0x1bd461d41df80b6 0x43422189af0042 0x2e2237ac66b020e) (w 0x1bd637a80d1019e 0x10f447a8af10a15 0xe5c36d86f50b86 0x29e453a443d8cfe)))) (q (q (q (w 0x1224246848f06d2 0x71421e83f503be 0x123424781dd026a 0x77c29a81df0912) (w 0x1d7c09a81c503ba 0x123c3d681df091e 0xb620efc05b03be 0xcfc19188151556)) (q (w 0x1b2221ec2dd0602 0x271c0fb81b318c6 0x189c29b85a50b52 0x434305860d00ba) (w 0x3640b1817f122a 0x2bec43882b3019a 0x12b416e890d087a 0x10f607a8d348567))) (q (q (w 0xaca29acc65184d 0x123c3b8890d087a 0x77c0ee81350906 0x8401184ea8567) (w 0x1c3c06f80a08047 0x77c09a843b0eda 0x2860ee82b30ed2 0x2842c686270e1d)) (q (w 0x1dc2050c1df095a 0x204c0ee80a1091e 0x25b2050c13503be 0x776259813596a6) (w 0x20540efcc271891 0xb744e2896b18ca 0x6cc4e68cb88567 0x120e48682dd035a))))))) (q (q (q (q (q (q (w 0x174c69781d905b5 0x169607d834a83b3 0x1d943c8872f0ea5 0x1e922d4c7930e7e) (w 0x2de43aa46f58e0e 0x1c1e39b874d0eae 0x1ce40768adb0de9 0x1bd43ec87768deb)) (q (w 0x2842d486210e0e 0xda43288d628b53 0x1e4c226873f0eca 0xcac5d346518142) (w 0x1d0c39c86f586d2 0x1cbe310870e8e0f 0x12f22d4c5a90ca2 0xc0453e47779952))) (q (q (w 0x1544310860f11eb 0x1da444d874c922b 0x188447189150e72 0x16a42a88a830b9a) (w 0x19443108ae70ca2 0x125449b45a98b52 0xed445d8a0706aa 0x17b4385816d138e)) (q (w 0x9945e246518b1a 0x1aac347840306ae 0xe3c1d6867f0d46 0x12542498403871a) (w 0x118c03987950d57 0x19442c6843b06d2 0x1cfc2268d630ea6 0x37c21c444d8142)))) (q (q (q (w 0x118c039838d069e 0x28439f843b06d2 0x11360508793089a 0x20c45098617067d) (w 0x259c39b86210602 0x173c63646518e82 0x1944307860b0ab2 0x1d0c3a088ef032e)) (q (w 0xb8c31082bd0e12 0x100a328c44d0b52 0x1eec2e1841b14e2 0x1cc33084038d56) (w 0x2843ec883106d2 0x2502418c6210b1a 0xd5419e875f064e 0x24945fe886704a6))) (q (q (w 0x1d54318807311b6 0x194431088310efe 0x1e72418c301089a 0x226e31087570fb2) (w 0x101467e86ab0d65 0x20744dd836900e6 0x18842c680a10fb2 0x83c1218c6c8d57)) (q (w 0x20dc355870d0c62 0x15642e785e70bca 0x20c4307860b0aae 0x188429486511136) (w 0x90e22685a905c6 0x12f2294cc6f1049 0x17342f285290532 0x15445778cab0b96))))) (q (q (q (q (w 0x2ee2121c44d0486 0xd5453889410c72 0x133c45d88ef17fa 0x1c3c1214529875a) (w 0x1a54121c44d0c42 0xe5c63d8962889b 0x256428684cd0342 0x19841a783ad07b2)) (q (w 0x2d141b488d911b6 0x331c3a545a98ad6 0x18c612187470e82 0x19463d085290f6d) (w 0xd5c663816d0ebd 0x68401586390d26 0x194413381d303aa 0x236c46c8661075a))) (q (q (w 0x90c318836900e6 0x38c0f446318e1e 0x2564461850d0b7a 0x1d1c3a587070ad6) (w 0x100c3db41e986d2 0x2fca201c3690eb6 0x7543af81a102d6 0x100c13385a91182)) (q (w 0x1cc46c8661075a 0x2841b488db03d2 0x18c417184d70a56 0x26bc34941e98486) (w 0x7a638781e88b53 0x1d1c3a088230e95 0x236429486608c63 0x1e843db88db00e6)))) (q (q (q (w 0x752294c3690c62 0x99c3d280731366 0x90c1b486310a52 0x258410e89708ca3) (w 0x246c5708b450762 0x19442b58cc707b2 0xda4318852904ce 0x19fa294c2430bda)) (q (w 0x198c48d859b0762 0xcac5b581a704c6 0x11c3e68327065a 0x230c2868b450b7a) (w 0x1d2c1ec856b12b2 0x2fca318c3690e8e 0x7541fb81a10056 0x1cc46c86611182))) (q (q (w 0x1946133836911b6 0x219234ac4d70f6e 0x12ec1a5891d01f6 0x10e4112803302c6) (w 0x1ccc09689a3086e 0x100c18e80df0296 0x1cc46c8661069e 0x135c050872d0eda)) (q (w 0x18c434a892f06d2 0x14a426b86310ca2 0x7a6226824303d2 0x5b43ab80df179d) (w 0x99c3ce807303aa 0x11340f487430f52 0x2a2c37f44038486 0x38c168444d93da)))))) (q (q (q (q (q (w 0xc9c19682d91696 0x1da41a183d90646 0x1d5c0b581651a1a 0xb463a1826705c6) (w 0x12f461b855b09f9 0xb4225dc4a5093e 0x58c22683f713ae 0x1cc46081d5032e)) (q (w 0x1ea413384030f5a 0x90c29581e90e86 0x90e07d82da83d3 0xb464b386170f89) (w 0x100e4e789a90715 0x14a620d8a5b1459 0x23bc15f87c511fa 0x18c619587b7117a))) (q (q (w 0x133c1b48c3b05a1 0x16b4131891a8ca3 0x233c5a2837116d6 0xc9c2b58823117a) (w 0x2843cd4695865a 0x1e54035862c8d57 0x194430b89e50cc6 0x118c46d896705a2)) (q (w 0x37421b46b38876 0xdc42e084588e0f 0xc9c46787df0c32 0x28242224459865a) (w 0x32e23cac5050896 0x1b9c3e6c81501b2 0xb744868c2718fa 0x1bd435947d98e3a)))) (q (q (q (w 0xa0461d46b3838a 0xe420c88fd13ca 0x20761b484cf003a 0xb6c201821118c9) (w 0x10cc21c85d5069e 0x48c16486f88807 0x100c0668d230fa6 0x124c0cb881d18fa)) (q (w 0x1d6447785770aea 0x118c1b488db12ce 0x1bd43b2871d0876 0x27940738b5a8593) (w 0x221c413857708aa 0x221c5f1861f13be 0x7142f682c88807 0xb2635980a10b1a))) (q (q (w 0x1f64359c3371911 0xb243a947d98e3a 0x1aac37a87650fb2 0x1c9a164c0a10f22) (w 0xb2439a86210532 0x115466e429983d2 0x1c9e22387d5083a 0x139c4e383b50e25)) (q (w 0x17242658c4702e6 0x1c9c07384410c6a 0x184c3ca850b06e2 0xc9c26786f508b2) (w 0x185c4b34459865a 0x184c17884588c27 0x184e2c68459899e 0x1bc6918b5f0215))))) (q (q (q (q (w 0x172421f81068e27 0x1df42ec829f0546 0x26fc18083030c16 0x124c2678343067e) (w 0x184c3108403092a 0x2794140443f8bda 0xa0646d82d10ca2 0xa04168c06b1445)) (q (w 0xe32140c1c506d2 0x1bc69187130052 0x15dc24385ab0de2 0x1dfc4b3875911de) (w 0xa04310870f099e 0xa6437a81c5087e 0xa9a140c1e90592 0x19b4316830901a2))) (q (q (w 0x23e407585c70cc6 0x10fe46d87c50f76 0x3ac5b5830904c1 0x16ac461850d0df6) (w 0xda421f84870c2e 0x16ae19683270dea 0xace390890d0565 0x2cd409c8ca91375)) (q (w 0x16ac3ac84870296 0xa043b382b30eaa 0xb2431082990dea 0x2d72140c1e9038a) (w 0xa6646787df06e2 0xace07583710895 0xcfa164c41d13d5 0xb322d5c635188e)))) (q (q (q (w 0x18c2166c36911b6 0xb32309c2810142 0x14a42244631899e 0x28407583710566) (w 0x14a417886308a53 0x184c26781c5117a 0x18c614087b703d2 0x309c21e87cd0d99)) (q (w 0x1dc43af82dd121a 0xc8c30987350c62 0x15a414c461383d2 0x9bc06780d111d2) (w 0xc044228d47035a 0x1c7c0574299838a 0x1b3403a80950e36 0x35ec399860d0c0a))) (q (q (w 0xa62302c14f0e6a 0x181414cc845045e 0x2e643b887350a52 0x1edc45f8705117a) (w 0x6cc6b88d248c0b 0x35ec399843d0d9a 0x14a414c8705029e 0x22f445f87050c0a)) (q (w 0x2e643db87350ee2 0x184c14081e90d56 0x14a629a86cc8533 0x18163b888130ebd) (w 0x7a4309829917da 0x1a5422c42998f4a 0x39c06344598dea 0x10c08540c7883a))))))))) (q (q (q (q (q (q (q (q (w 0xdc60758371124a 0x31a309c57712cd 0x18d4151829f0226 0xc0c623877d0caa) (w 0x133c1788343067e 0x124c24a861306e2 0x17b40e284590806 0x1db4409875a818f)) (q (w 0x1bd40638cc70227 0x98c5b5890e818f 0x1e842b586f5068a 0x714180832d064e) (w 0x4340108150853f 0x246c19d82630556 0x1c8c30680cd0a6e 0x6cc07d8d25065a))) (q (q (w 0xa7c6bd87330d92 0x52c37a87670f42 0xa0414c80c70f22 0x234419180a103d2) (w 0x31c3d0856b144a 0xa7e140829903d2 0x120c35981df05b1 0xa7c3aa8a55121a)) (q (w 0x1bd406387210ece 0x7a40e282810532 0x33ac3e88caa818f 0xafc28641df8b1a) (w 0x18840ef42819186 0x19fc2a1891a83bf 0x69c5b5866304c6 0xf64461850d008e)))) (q (q (q (w 0xc9c2b58b4506d2 0xcac4684299865a 0xa6614c88e6853f 0xbc605086f50f35) (w 0x25640f184cd1959 0x205412885690492 0x33d41388337013e 0x9260d9843b0a4e)) (q (w 0x31f412482990f2d 0x118c566820d0dce 0x1d9438e81c50876 0x284178879b0142) (w 0x9263ec8764841b 0x34420d83d51991 0x23c455487c51186 0x236c1b480ed0f96))) (q (q (w 0x170c5cf886485e3 0x230c4ac870501c6 0xdc639a836915ba 0x8b2201c28716d1) (w 0x157413a8087063e 0x2b741b887050306 0xe3c33389d886e3 0x28b424c83f70d8e)) (q (w 0x23f42e1841b0a16 0x2aa22cc3690f8a 0x244135806f0802 0x319443281450e0a) (w 0x1ac51540918e6a 0x19c42e5862f09f6 0x8440c1855d05fe 0x10fc24380910402))))) (q (q (q (q (w 0x116407180eb0806 0x52c1b8856f0ada 0xbc43db87350ee2 0x77c050836911b6) (w 0x7a40e284d7041a 0x21943804091818e 0x18641848261090e 0x38c2de840316d6)) (q (w 0x230c4ac8a250a1a 0x1db439688db06d2 0x2daa055c22f0402 0xbc62018c450612) (w 0x18c084898b0719 0x170c2bb850b05e2 0x230c30b85c70832 0xda468687c511fa))) (q (q (w 0xcb421f42f191b6 0x34921b8cd0d0eb2 0x65c17f861b0646 0x256428680ab0b7a) (w 0x1db4396836909ae 0x3440b88c088157 0xda428582cd16d6 0xd4c035838c82e3)) (q (w 0x311c46b8635087f 0x5c42e28c450612 0x124c05585770c2e 0x38c075840306e2) (w 0x236c14c814b05e2 0x2ae68684d706d2 0x7e412d8c511981 0x714055809082e3)))) (q (q (q (w 0x7a4063820d03be 0x1b0c21f862c8123 0x106c1ea8499145a 0x23c455488c30896) (w 0x2ae46d836901da 0x44a178c0a10c0a 0x24417886f50532 0x31c10681df038a)) (q (w 0x31e3d6809183d2 0x121c09c8b350c21 0x163406680d100c2 0x44e0a58ca90c42) (w 0x1bf402e8411167d 0x31d40898d230212 0x44e310814b0e4a 0x2a0c2ab8917186d))) (q (q (w 0xcdc08980e31a4a 0x188463a8ca9035a 0x1ea2089c14b0e4a 0x34343b481130fd6) (w 0x31c0f480a10f26 0x18c09041398122 0xf6409c81230212 0x34343b481130f52)) (q (w 0x31c0f480a10f26 0x2192090c0910f3a 0x1bf409e871b090e 0x3ec09c8d230246) (w 0xc046bd87330dca 0xf640a587250242 0x34343b481130f52 0x31c0f480a10f26)))))) (q (q (q (q (q (w 0x3372090c0910f3a 0xc5c4a38bfb0246 0x1ea409080eb01ce 0x31c68687690226) (w 0x7a405087930f3a 0x17344cc41138122 0x37c090c14b0e46 0x1b9209cc72f063a)) (q (w 0x2e3406c817f0a6a 0xb7459488391972 0x38c0768769121a 0x4e43ab413d8e4a) (w 0x28404887930226 0x34406787748227 0x161a09cc1df0f52 0x9bc59f8251080e))) (q (q (w 0x8360d683370132 0x35a4107871b0dc9 0x21142f3873305e3 0x1bf402e820d05fe) (w 0x1c9409c8d230212 0x12ea09cc14b03be 0x2ca443281ed03c6 0x77c3928201041a)) (q (w 0x179c17841e38296 0x1bf40f182ff108a 0x38c18b880f1a46 0x77c3d487250272) (w 0x7a468687690296 0x31c08980a10f26 0x34ec15c41398122 0x204c18e80df0ed2)))) (q (q (q (w 0x4e43ab8187027a 0x2440f48113018e 0xaf417080088123 0x58c39486f8818f) (w 0x16c49589d70292 0x44e05080910e7e 0x189a09cc05b0121 0x1d94355832b0a62)) (q (w 0x24409c88130e1e 0xf5a089c1130142 0x1cbc089413d8656 0x2a6466841e38272) (w 0x7b60de824283d3 0x1c42106c15b13ad 0x90e00981611666 0x4e4089831d0241))) (q (q (w 0x6d45f2411383c6 0x4e406f81128243 0x183427982b88227 0x1834279843883c7) (w 0x10cc2e6831d13ae 0x4e4089843b08c6 0x922178c13901be 0x148c09c879b027a)) (q (w 0x24408980a105e2 0x31e06381388143 0x7a2124c18d17e1 0x4e20f4c7390522) (w 0x28041a542f1863a 0xcd44248a991162 0x7a4148820f0bce 0x24408984d30e72))))) (q (q (q (q (w 0x1ccc07d86ce83d3 0xa44632814d05b6 0x74413381970eda 0x7a448e807303aa) (w 0x268c0b1818b031a 0x4e406382f115de 0x4e406f81130142 0x7ca050c139041a)) (q (w 0x83c02687c9048a 0xc740f1404d80a2 0xa4c026834680a3 0x29a4028404d852a) (w 0x61c568804d0876 0x148c6298ca50272 0x24408984d30142 0x1cd2026c13901be))) (q (q (w 0x10ec0268243027a 0x24408980a10a46 0x1463198678809b 0x30c40f5409184da) (w 0x1d2c19587388143 0x44e16e81f0818f 0x4e6211846108ad 0x1fba0f1c57f124d)) (q (w 0xed42a541e98332 0x29c41e586ec841b 0x91613c820e8487 0x3440f486830589) (w 0xe3a0f4c285019e 0x2e3a178c10b147a 0xa9c020806b050a 0x175a17fc107021a)))) (q (q (q (w 0xb6a19ac15f02c2 0x13438c437180b2 0x226411881d487af 0x94221fc16d00e6) (w 0x5746af445987c6 0x147a241c4d30a3e 0x128c26344998ba2 0xea41a38b388977)) (q (w 0x10345a680150032 0x42c00f8106898f 0x5d60ba84e28a63 0x14d618683051695) (w 0x150e4de89c10ce1 0x1d822b6c30f1a3d 0xe5a2b7cc0b1932 0x2d045a9860588f6))) (q (q (w 0xccc2ed89c3091e 0x184e33b866d0d0a 0x42c02180450a15 0x37c552463193ca) (w 0xa2c0218b5a8ca3 0xb0c16385310216 0x115a021c96514b2 0x43222bc3490696)) (q (w 0xd541c4810b10fa 0x1956267863109ce 0x1c2333c6250b75 0xfe44a640718802) (w 0x5740b0851a87f3 0x1aae02687508d2b 0x5a44e38219039d 0x1b0e2b586e48d67))))))) (q (q (q (q (q (q (w 0x1b1e0b0815d0a3d 0x2a5a376c30b0679 0x108c19a47138aa2 0x5740098a28866b) (w 0x119c222471b82c2 0xecc439471f8836 0x14e42ca89e08e4f 0x1cbe1db8b848b2b)) (q (w 0x125a3acc215143d 0xcac5a447758fc2 0x1f361338a808f2b 0x1f460b0815b09ed) (w 0xea23eac3670715 0x156c27d47d98952 0x56c2a884fa8fc3 0xf3c32747eb82c2))) (q (q (w 0x1f6625387d88fdf 0x1cd2407c3db0701 0x1dac39a48138c2e 0x26542cb8263076e) (w 0x215454683fd1026 0x17d44c2864e8ed7 0x119c19f8c5508fa 0x204e1a1825b04c6)) (q (w 0x29dc08388fb0219 0x1c3415c8b8d019a 0x57c34f86a3188e 0xc040ad8013001a) (w 0x20762488734902b 0x15a436386c30e69 0x20543938a8906c6 0x96c3848813103a)))) (q (q (q (w 0x2154233834304ce 0x3400b833f151a 0xada361c3fd0026 0x1b1e0ad815f01be) (w 0x5c19589d30dbd 0x574009800d02be 0x1dac36148138646 0x1dae48289e68d87)) (q (w 0x283240aca5d0e19 0x1b1c386481d865e 0xc0418588149047 0x1c7240ac15b02be) (w 0x147a412c6c30ca2 0x23f41b1872505ee 0x8140b0815d1552 0x1c6436f80ed0206))) (q (q (w 0x40e00b8013001a 0x30a429f86b508fd 0x2204161885d0bf2 0x40c2e385bf0836) (w 0x6c0a786df01da 0x37c15c8301105a 0x1cc40ad815f0b1a 0x5c4128719009a)) (q (w 0x1b0c38e8013001a 0x10dc68c89b48207 0x320a17bc419083a 0x1c941b1851f14a2) (w 0x111c47e8449090e 0x1cc0848c0505ee 0xcf419182db01c6 0x40c16e86bf04ce))))) (q (q (q (q (w 0xa74102816102ba 0x1b1c416801b029e 0x163406f82b90602 0x1c64026815b02be) (w 0x4c0068017104a 0x2b4a081c6c30e3a 0xbde2ed832b10c2 0x4c36f8d0d0e69)) (q (w 0x3522363c00d002e 0x11fc31a841b0926 0x1c6635a80d1019e 0x15bc38482991031) (w 0x56c27d834f190e 0x1b1c15e820502c2 0x14dc46f87210b1a 0x14fc38c82a70b8e))) (q (q (w 0x1f7464985db0bf2 0x1cc418586c30e6a 0x3408186e9009a 0x17e20b0c013002e) (w 0xa6629b815519c6 0xb8c69c8acb0dc9 0x3fc41482db1026 0x237c17b87210dbe)) (q (w 0x5740af85db0616 0x163439a81610db2 0x5c00681030dd2 0x103425f456f8026) (w 0x256c0a58d6b0752 0x2b6c45f80e30036 0x81436f83390656 0x1b64361871d0416)))) (q (q (q (w 0x40c374873502c2 0x5c006856f0e62 0x1c7425187a70026 0x340b086d90d86) (w 0x2192081c013002e 0x3344422416181fe 0x117a102cb810c1e 0x40c1a5834902a6)) (q (w 0x82e1318d2682a7 0x2dc219cc0cd13cd 0x121c251861f0b26 0x98c02180e308be) (w 0xd241d3832b0686 0x40c1a5839b0742 0x54c5b8456f8d9a 0xe9c07f845f0946))) (q (q (w 0xd2c1cd83a10692 0x54e2b786df0206 0x146c28b824b0b11 0x51e2ed81468497) (w 0x23522b7c7151375 0x164e5c184fb0446 0x58c46f856f14f5 0xc2c15382ab0b82)) (q (w 0x183e2b589588adf 0x33406f856f0dd1 0xd2c1a3834d086e 0x54c50c804d0d96) (w 0x40c1d3839b0742 0x106c21a84448adf 0x1b1e2df84488d87 0xdd42eb84770031)))))) (q (q (q (q (q (w 0x2fa4086471589a6 0x148456f471d8216 0x63412489a309f2 0x1c862698afd06be) (w 0x1c96589842705f5 0x195c3348bdf02f9 0x3b407386290c6a 0x4340858047004e)) (q (w 0x99c03988c103aa 0x2dec2b887e482fb 0x2066269851a8f4f 0xd02412c0cf0c59) (w 0x2faa1a0c4cf146a 0xbbc3be81cd0426 0xc1a08345067e 0x15ec46741cd899e))) (q (q (w 0x1f40bc81c913da 0x17c42ed86e30cae 0xc4433b86330c9e 0x297a001c2eb0006) (w 0x138a0e4c4cf146a 0x72418880030be2 0x11bc0e682eb172e 0x41c06780bf0b92)) (q (w 0x25f2001c4cf0216 0xcca05fc407081a 0x17cc1a2833f0466 0x18c16641cd8bbe) (w 0x11f425b42cd80d6 0x78e1ba81e285df 0x2652199c8930e09 0xf7c057434184ce)))) (q (q (q (w 0x154c27a43df8172 0x17c6246844a88df 0x17ce07b80fd0d99 0x1b32413c28515c5) (w 0x11cc4be482981ae 0x13b41ac83770bae 0x108c2188ab7154e 0x20c6185875e88e7)) (q (w 0x8bc6578b671441 0x1ac0c1862f0ce2 0x200c4a1810d0e96 0x1b3401f847308c2) (w 0x1ee414382890e6a 0xdc3f387711062 0x1d7c15582a90506 0x37c06b8163019a))) (q (q (w 0x20c654687b688e7 0x1c1420486250b61 0x20de23988008b63 0xfd423280bb16e5) (w 0x1b34031806b07de 0xdec1c6838b0e2e 0xd3c22f836306ea 0x9ec33348498076)) (q (w 0xfb41fe874b0f6e 0xd8c1c6838b00e6 0x117c3cd863f0e0a 0x20dc23084f3069e) (w 0x28ec1c646678846 0x21ce211834f10c3 0x274137845908bd 0x65c67f8a21097a))))) (q (q (q (q (w 0xc043ed82c50646 0xa143f3883b020a 0x327204ec4230e6a 0x1c5c11781a708ca) (w 0x15a41f188210a1a 0xfd43db827b0b6a 0xe2c1f683ef07fa 0x1eb41a7845f06c6)) (q (w 0x60c3af809d0e96 0x1cc031874b030e 0x13cc0b1866710e6 0x21241a7863f0e0a) (w 0x20dc230879b06b2 0xa943af409d8846 0x18042eb8283055a 0x12d412983ed0b76))) (q (q (w 0x58c18083451062 0x179425484bc855b 0x1e6c21182ad0c1a 0x121c27984ed08c2) (w 0x25c43a542ad906e 0x13b6129827b08b3 0x1c5a2d8c3e70b61 0x13cc41885b1094e)) (q (w 0x1e6c243834f0c7e 0xd64230809d055a 0x11c085409d906e 0x2744f342ad80c6) (w 0x13c44f3409d88e6 0xbc204ec473013a 0x1d2c1fe848700e6 0x148429187b71062)))) (q (q (q (w 0x1d7c2d3874a88e7 0x3fc0c681890ee2 0x263a278c0e30be6 0x13c404e44f381f2) (w 0x1d7c127851a89e3 0x38c0c385231216 0x134c41b809d08a2 0x2912127c4f10f5a)) (q (w 0x1e6c211847300aa 0x1eb412780ff09a6 0x118404e845109e2 0xffc1784055906e) (w 0x93e1ba88ca813b 0x64a239c9f70e95 0x205c3d6419389b2 0x1d2c21d819289e3))) (q (q (w 0xdc4f3419380aa 0x10c20c9c1930076 0x291c27845b18846 0x1e940b184a30e6a) (w 0x2ce401d834f08c2 0x15423981930f36 0x7dc58982de8327 0x2cc05c8515025e)) (q (w 0x1edc29284ed0b6a 0xe341c5805d07fa 0x4be31f870506c6 0x2ce05981330171) (w 0x4ce0f0827b0495 0x2cc0f381db0a35 0x1b34097845f0266 0x133c38287ad02ae)))))))) (q (q (q (q (q (w 0xaf4273863f099a 0xec1a7842302c6 0x18fc19940b38f36 0x13c457981950446) (w 0xec1a787a502c6 0xeec2f980b30ee2 0x298c3cd83990782 0x1e94400846106c2)) (q (w 0x13c43d240b38076 0x116c1bd8828825f 0xd3c2118163025e 0x64c059842f0076) (w 0xee01d85f300aa 0x229c15440b38b62 0x2c3c3358b088267 0xe241c284b7096a))) (q (q (w 0x2f44a8419594ce 0xd540ca810d0216 0x4bc26789c70c62 0x4320cac7a50f5a) (w 0x18bc4f141db914e 0x4cc15582890616 0x38c0828af30ebe 0x71415e81950846)) (q (w 0xd541a881630876 0x12d425b846700c6 0x64c01d87a50712 0x2cc230879b00aa) (w 0x784453810683c3 0x76e211803b03b6 0x7860c284f315e5 0x4cc2e281db09cd)))) (q (q (q (w 0xaf40ca81e10ebe 0x714211843b02c6 0x1e9405984610f36 0x4ce02a81930076) (w 0x6563af88a70fcd 0x348c36681570e09 0x55e4f380cd01b2 0x87c0edc2190689)) (q (w 0xe2423584b683c3 0x39420f810b0b92 0x79e34f8635051a 0x1c2a686a51519) (w 0xcfc4b28c551336 0x79c36a86751852 0x18c41a8835503c2 0x133c0e489c714ce))) (q (q (w 0x6140ab87ad025e 0x108c21d8163032a 0x1e9405984610f36 0x1dc402a81930076) (w 0x18c44440078266 0x15607689888077 0x142059c0070f1e 0x1bc4a9826d064a)) (q (w 0x151c0858345067e 0x1d7c0c387a50a72 0x1ee40b185f51076 0x1463a580ed009a) (w 0x1d7c2de81871301 0x4ce0b1883b0bf2 0x13ac22483850215 0x61c06f87a50f9e))))) (q (q (q (q (w 0x144099830b0ebe 0x3b402687b902c6 0x61c3af40518e96 0x58c49d8c3f0f4a) (w 0xe144da89aa8267 0x2e9c07782c70096 0x236c002415781da 0x19b401d86350cc6)) (q (w 0xd540ab83291852 0xca43458c7282af 0x170c16182c51846 0x4bc27384ff0b8a) (w 0x1e942a381570f4a 0x3b40b1829d030e 0x1d2c02881331382 0x1e3c02687b90166))) (q (q (w 0x1ee4413875f000e 0x58c003878f009a 0x1cd406c852880a3 0x10f442340b385ba) (w 0x1d7c05982dd0e6a 0x2ce3af817f030a 0x19ec075805f04d9 0x8cc33a866d0c6a)) (q (w 0x34402fc345067e 0xc2c14482870556 0x1ee40b1874b0166 0x25c2059c78f009a) (w 0x1c72097c30b12fe 0x139c5ed812f00e6 0x58c29c85470166 0x1c3c7804d0f72)))) (q (q (q (w 0x171c2e280510ee2 0xc14176833e8167 0x1ee42a586d10c66 0x2cc003878f009a) (w 0xed41d886fe825f 0x25cc1338255025e 0x4ce12e8970825f 0x1a1a097c163025e)) (q (w 0x7841a2833f0466 0x61c3af830b050e 0x2cc3d2812f0e96 0x1c3c7804d0f72) (w 0x39c20a40b380a2 0x25cc12a86710cde 0x1d7c06f8afb0e96 0x29ec180830d060a))) (q (q (w 0x1ee42e080b30bf2 0x1dc4003878f009a 0x58c22c40b380a2 0x293421e8b28825f) (w 0x4bc0abc2dd030a 0x2b8c3af82910e6a 0x1343dc81630166 0x1443b880070f1e)) (w 0x25f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,31133566525266640389718035),(2,10847144930335655264275),(3,14429757566),(4,16980050101),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(17,59380405968901),(26,68916446482411162749247630),(28,14497235077),(29,450567),(33,34088551809046),(38,2072663),(40,11073994807),(42,5838921769),(45,139103724535895),(47,277324865150372321577427681284),(48,38387527302855832113430532),(50,47833319546887),(54,252556090025577527100190015492),(56,8855468572061812989969),(61,1139537711398051893),(62,68726255394893),(63,103364831641613),(69,16779034843),(70,51683154124822),(72,33852062992223840661471248),(75,69825095983126),(78,8191322758102156189704),(80,76473450461700953413419153),(81,1040455773099253903),(82,8523726907),(85,567510184340676663),(89,11073994803),(95,1013429776952729726),(99,100066832932904),(101,968371786755506323),(119,47832917008403),(120,391843407506776071),(129,1335409),(135,119688342123799251673104425),(137,70124449861227770748911780),(143,5838807047),(144,1040435979809628329),(145,55528894136325),(151,11073994800),(152,122605681148044),(153,3020234788),(154,4575229431127112106062),(155,68725987041367),(156,123709958054086),(157,38387158331941710465400836),(158,1044962115666501687),(163,572025879736918108),(168,18135842856281024290144260),(169,968354193227153521),(170,138554573168781),(171,55315034770457621079277694),(172,1013422626436186257),(176,67103315912816914985123985),(184,314474250848354254927784689711),(186,486444291670253573),(188,10773132750418941878276),(189,10773348923201055662084),(190,4169423582801770741801),(199,810742502202318980),(200,1026915284316102788),(206,238717171281338376),(211,10846928735012546469894),(212,10847144907794660253702),(213,10847144912193109417990),(219,7305671852795540676743),(221,1040455772629491847),(223,819750800968704134),(224,201764276387884),(225,1035923583082487942),(227,279256165937225769),(228,6913040431),(230,11732696753160055398454),(235,1139543212715417788),(236,8375677594009993519254),(237,7315357741),(238,558499686416859214),(239,1139543212245655721),(240,892973),(241,8892375605650516533455),(242,125358352932996),(244,119988027666791615414214677),(245,1139506374109200529),(246,1040435979809603719),(247,32989308690452),(250,31131795439656287464644612),(255,220455974060076),(257,4612194981816908029993),(258,77380587570814082149007510),(260,572019281995743291),(261,62129789444141),(262,13429734148748914237484),(263,102266259734690),(284,30239925592079),(286,69827377856572),(289,463918595811434566),(290,8892168410377152118929),(291,828762948898250902),(292,1062975421308903557),(295,8523409190731657134287),(303,1783487578738401321),(304,4026900497),(313,8892168410377017901201),(318,69826572460119),(319,572025879736934455),(320,4058747614811174461495),(327,14499402080404399087634),(332,76171182140318101141430394),(335,4685981961960171429943),(342,319495),(345,56631157776391),(356,6308945939),(357,571987392802971689),(358,3800470679780029956105),(360,6778568709),(375,68725986951245),(376,999917328869752840),(377,1135011022027194523),(379,572025879736582199),(381,124258908332187),(382,563017031214342189),(383,47283026960404),(392,4575067281746565644332),(395,4685981949312431742997),(396,815249400700108948),(400,4026867729),(410,16778977443),(412,14430011413),(416,62129789739049),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,124804368744580),(432,125358017388676),(440,7342659925882862485639),(446,126458200178887),(447,117661570228358),(448,126457663250566),(459,224306412503116),(461,923326993851793540),(463,4685981960860659916841),(464,932334193106534532),(466,56628540153892),(467,986377388634980484),(468,119860593524899),(489,38387453479846891496267846),(491,16980295843),(492,69826572378191),(495,7637744768020833730696),(501,1085494518219399313),(505,1837530776884428881),(508,508967237811183693),(513,3689614556259667820550),(523,7674566190327542120583),(528,1751949738842415122),(534,222109872562229),(538,68726725271643),(542,100615448461438),(543,55528894357545),(550,8560320664683437228073),(553,1787976885586771972),(554,55528894382125),(555,67103352950414751847989380),(567,8892375604550803497156),(570,67707742001203571661652110),(572,1126021967331868859),(577,71939609694265668510605484),(588,1071983719068778662),(589,4649007398023202455628),(597,201766424133708),(604,222108932603959),(605,1153045214162247840),(606,125908712800453),(607,123709488234656),(609,14942326625993236824068),(611,8302016736099592421521),(613,222109872152620),(616,9445872508951669956775),(618,8781695141208258961583),(620,1026920227353051177),(621,37782953708079925550268453),(626,222109872128041),(647,4685981930618385145860),(663,47832446869511),(664,180229),(665,432396697558720590),(666,38388006886672702141603886),(673,217711691661358),(679,110016271317446433922424869),(687,8449626711987856973988),(688,65894242622850079749456004),(689,33854018585804027250196524),(690,1135039063399170220),(691,1135037413527748780),(694,562979093835259945),(695,80273342496881),(702,38085258954455229361668140),(705,56628540219439),(707,131957436235982),(708,131957436039342),(709,131407076245678),(713,8449626707038511038612),(714,97927603583770076916531249),(720,250091091976681944363867111428),(722,7785350246907816067204),(723,463901001746030614),(724,178676478173188),(725,2287634981210210484228),(726,34156176249234388490338350),(727,126457663250575),(757,138555311210682),(759,563009333827764284),(760,436896997912920086),(767,810729855536627764),(769,7231853341407437701252),(770,15053106167432971141196),(772,6510190600),(775,572019281996038231),(776,1026940575633997972),(777,309514329482487950973715464236),(778,4575283472122811891761),(788,213856219611140),(789,70126220757660545743331415),(790,216055242866692),(791,218254266122244),(792,56631627628551),(793,213858904293420),(794,222652312633348),(795,3318039),(796,224851335888900),(797,7748447747163028619411),(798,3350799),(799,6510116881),(800,3252501),(802,33853944789827131569438764),(803,3350805),(804,309515537338333352333466976260),(805,3252503),(806,55528558764037),(807,3320765255823988736044),(808,15101255861),(810,463926292392607780),(812,3219749),(813,3252517),(815,3350821),(816,5369282601),(818,3252519),(821,3350823),(822,216057927548972),(823,14646976032994075500562),(824,217707194990636),(825,213861052039244),(826,222105241501740),(827,224854020571180),(830,3350833),(831,216060075294796),(832,220458121805900),(833,218256749289476),(835,4648863265240792809516),(836,3350847),(839,3252549),(840,3318085),(842,127558852591779),(844,3252551),(845,3318087),(847,222657145061452),(848,1787978535861379090),(849,217709342736460),(850,1801492083522560018),(851,1837518131762454546),(852,224307217989731),(853,139102583685172),(854,33853944789819433645621292),(855,216060880781411),(856,14352134404479180718126),(857,463926289976598566),(858,3318109),(860,14966988897),(862,4575211414528773963852),(863,756685010740740136),(865,563009333156831302),(867,67625804152854),(868,1026900988382969956),(869,1134987379439861884),(870,80273342496894),(871,1080944183911415920),(876,963850593599782998),(879,819735405523927094),(882,1035908187637710950),(883,1008886589873487968),(884,810728206269186100),(885,67706413686979588818468927),(886,68723637919792),(890,69825901289527),(895,5369266217),(899,14094467205),(901,463926291520200745),(903,17181941941),(905,1139543212379906212),(906,4685803659969039927738732335292563),(908,1002769818758124531896023425045),(909,127558852722851),(910,37936640884742),(911,51133398310982),(912,623991603715442024084417970309),(913,76473782543651417588236436),(914,1017916332270862483),(915,6241755206),(916,2751758353),(917,1035907085978312785),(919,490945142183379022),(921,12617777299),(925,454900949786730537),(930,68727060545581),(935,309514329703929954547395837996),(940,314465183056012789434173235246),(944,18135842856281025699545094),(949,118207432753160),(953,8560329705973257527465),(954,3542202753600629358668),(955,76473450452716847661359264),(956,32989040254996),(957,68727060865041),(958,250093509938992619872183500836),(959,1035926876180766772),(960,1787980734951243780),(964,906210496653181138927253831743),(970,69826370789398),(975,252556392626012362523747344390),(979,572025879736737840),(983,283753167957860360),(984,563017031214809165),(985,67627347927078),(989,56631157776466),(990,309514329703916443748513726508),(991,69827377741886),(992,55528357437445),(993,108313439240333),(994,56631157776406),(995,314454301432251563378183651334),(996,1071984270166614182),(997,5838921748),(998,563012083211083817),(1000,129757943210147),(1001,3726634149045816639508),(1002,56630218186820),(1003,16846094484),(1004,122609976574115),(1005,34088551882774),(1006,69827377725500),(1007,60480052568134),(1008,9335083949870273822884),(1009,9335137996365948010692),(1010,69827377872990),(1011,30240126828564),(1012,572017632124526614),(1013,1139543212245418147),(1014,69827377872958),(1015,28715308972093318854197292),(1016,69827176415287),(1017,56627600588807),(1018,950360688592978068),(1019,30240126607365),(1020,3546232288535968179472744754432088208218325008),(1021,1153060609002873020),(1022,55531914666061),(1023,103366442524819),(1024,14497276052),(1025,3557138452),(1026,140754468692149),(1027,9445872479810987868322),(1028,1153060609002676412),(1029,8523276336),(1030,1499283),(1031,126457864577158),(1032,8781695141206178586793),(1033,118208439771199),(1034,10939768893),(1035,56631627382820),(1036,1044962122512515238),(1037,69825498669118),(1038,69826370822199),(1039,572019281996005438),(1041,12349366324),(1042,1769943792024076292),(1043,68723168157732),(1045,69822679760934),(1046,7583793169),(1047,33854018585810625662386222),(1049,69825297047590),(1050,9298127387684947132540),(1052,1139514621721690274),(1053,32989040255012),(1054,563012082606768164),(1055,572010484829143110),(1056,137453853434066),(1057,34088551882790),(1058,139100905914530),(1061,8855473082259450224692),(1062,69827377856604),(1063,69822679785510),(1064,5839044627),(1065,8855464076159572877366),(1066,7584096348),(1067,47832917008422),(1068,8389042224),(1069,572010484829044791),(1070,68727664943149),(1071,62125158744072),(1072,8191322758105713377288),(1073,1747451636101980164),(1074,67102135271651103980306577),(1075,4698177577),(1076,68725651185684),(1077,38387896282777701094899756),(1078,1237012),(1079,563017029805252677),(1080,846777897297813668),(1082,44535388880904),(1083,62128917102633),(1084,62128917102660),(1085,9261094287949012394078),(1086,234199826416320516),(1087,103915996954786),(1089,11275468809),(1090,1842020079101992969),(1091,69825297104947),(1093,1013422079700615318),(1094,1220630),(1095,30240126844950),(1096,14497234965),(1098,1044961022799282309),(1099,3556835333),(1102,7674638263316085088398),(1103,855785096552300595),(1104,72845455256526777146785932),(1105,8389402701),(1106,10805559312),(1107,14094467093),(1108,945863677914292274),(1109,55528894308390),(1110,572019281995980887),(1111,963862685744357416),(1113,3557105669),(1114,120409141018772),(1115,123709958054038),(1116,1837537375027994718),(1117,463926292795170823),(1118,508963389520404559),(1119,7583809553),(1120,3221561382),(1121,495452589698629654),(1122,7583875089),(1123,8892267488468502978696),(1124,712711),(1126,59929893929037),(1127,60480052568102),(1129,131957435981998),(1130,846771848775729300),(1131,38387490413869084560539692),(1132,56630687858729),(1133,6912925715),(1134,33539064520742),(1135,563017031214735420),(1136,1071983720075149383),(1138,563012082606833700),(1140,8781474434586324025489),(1141,55531914207237),(1142,69825498636367),(1144,56630687752199),(1145,56630687752233),(1146,12684615735),(1147,137454054760658),(1148,10847149437785720930344),(1150,56630687973398),(1151,563012082606833717),(1152,13355319304),(1153,572025879736934494),(1155,1022418282630906004),(1156,1085494519158849702),(1159,60480052453414),(1160,238718270792957957),(1161,1076461478293684399),(1163,16980386011),(1164,68725986926609),(1165,572019282331623472),(1167,8191183131675536392342),(1168,72846082459336082153635976),(1169,846767450393575557),(1170,56631627399206),(1172,43985162919943),(1174,9261310487120478986302),(1175,572013783363805225),(1176,454896551270432809),(1177,277313379838514095941117673481),(1178,65894242622850078675615876),(1180,846777897163571333),(1181,563009333827960868),(1182,62128917086216),(1183,62128917282893),(1184,31131979875570177766735876),(1185,335892),(1186,72544072590566583067590822),(1188,4685972948162437439538),(1189,139104060145843),(1191,56631425687559),(1192,3173083187703512612868),(1194,572018182081609791),(1195,7583793193),(1196,60480052543575),(1197,16980336855),(1198,14429888659),(1199,19042574141505591390339090),(1202,4161200147),(1203,60480052568151),(1204,391851654649405462),(1206,558497487125069900),(1207,558498586838024268),(1208,3221561380),(1209,11073355817),(1210,14497235125),(1211,8523849787),(1212,69822679752751),(1213,1153060607860932660),(1217,666584427736465478),(1219,10182836927964131688452),(1220,335894),(1222,69827176046639),(1224,563012082607079492),(1225,572025879736918076),(1227,30829748429675369062522886),(1228,1026936176379338912),(1229,441397847553171511),(1230,68725651243067),(1231,62870636662092568298848391),(1232,1220616),(1233,846776247023599764),(1234,1220649),(1235,37480832969667857997201452),(1237,47832446959624),(1238,311994743623349231121865490508),(1239,224855966539780),(1240,688378080897308045903734677522),(1242,234198726703366148),(1243,22542538678277),(1244,222105241526313),(1246,8389361709),(1247,56631627227183),(1248,8389361723),(1249,69827176439887),(1251,59380540940324),(1252,56631426277455),(1253,2751774756),(1255,59380540940356),(1256,55531578957860),(1257,968378385771675814),(1258,11207516196),(1260,10846928735012546469897),(1261,37480832969669508069965873),(1262,69825297080375),(1263,8523595835),(1264,1459221260218761286),(1266,56631627014151),(1267,14430011540),(1268,14429618245),(1270,62129655382057),(1271,1548350),(1272,8523317307),(1273,3691323399),(1274,108312969494662),(1276,901258132033129809413424119852),(1277,9297974246605583335548),(1278,91812442480648),(1279,55314923963834107286593544),(1281,6510329935),(1282,14430011573),(1285,572024229395554366),(1286,69826370846779),(1287,8892262985418631422092),(1288,855784546460033047),(1290,8523218991),(1291,8892375605650314944687),(1292,981902380337037398),(1293,1026924081281564832),(1294,122060220711062),(1295,38386863166017186210103340),(1296,1139540459775164578),(1298,60480052453383),(1299,7674638256168252850309),(1301,13221019656),(1302,4649011904371877331020),(1303,9335029890729746120849),(1304,1824027674583752780),(1305,1783495277937418316),(1306,56631426015279),(1307,6510329873),(1308,1130504673687797908),(1311,72845455265533976401526924),(1312,896315842521899142),(1313,8389001261),(1315,69823657410009289765077124),(1316,923341288442593425),(1317,8892267488468502978700),(1318,828761849185288354),(1319,6493974569610130817159),(1320,131957436063918),(1321,6510207044),(1322,8412548563055132721192),(1323,180231),(1326,103366241173668),(1328,68726255534157),(1330,12027736550504988786756),(1331,56631426293839),(1333,56628540227631),(1334,463901001544548359),(1335,255033179546539802133392408580),(1336,56631426162767),(1337,14027382852),(1341,68727664902197),(1342,8523317303),(1343,2089231806845364757556692634476548),(1344,563012083211083824),(1346,1153060609606951141),(1347,130298906689604),(1350,7584096350),(1351,62129319985231),(1352,7674638263316085088392),(1353,14698446996),(1354,8892375604550803300525),(1355,1085497268072390820),(1356,824251100920053800),(1357,118761685827734),(1358,68726724976693),(1359,3468393257657849970692),(1360,224853684822022),(1361,56630687957000),(1362,15101255828),(1363,972895730301067399),(1364,47834259308599),(1367,9335137992517187010705),(1369,4161085457),(1370,69827377741879),(1371,999917878962176135),(1372,72846340682231216505757705),(1373,1040453574143393927),(1374,9335137996365948010660),(1375,140752589668568),(1376,1139543212782297220),(1377,180241),(1378,572025878663061559),(1380,1130525566757953671),(1381,572025879736934462),(1385,69823015346224),(1387,123709958062288),(1388,69822679760918),(1389,69822679785494),(1390,7584202769),(1391,1135039063399170237),(1392,62129789599785),(1393,68723033915428),(1394,8892253978219376681096),(1396,47831507435527),(1398,824256599484973119),(1400,13503584177088541343783),(1402,828762948898160788),(1403,30829748465705265861550086),(1404,69825901322327),(1405,846777347407683732),(1406,1031424932129874068),(1407,8389115957),(1409,88255274414892394825711620),(1411,51682885427238),(1412,1837528577726980174),(1413,237713202851774116047855476780),(1415,88859848212345678522023942),(1416,1040457421293019305),(1417,99516138307731),(1418,423386197889835030),(1421,563017029805056045),(1422,563000534513369133),(1424,131951059804241),(1425,828762948495523990),(1426,43981874462725),(1427,1153045213624926303),(1430,59928753053766),(1431,3320801288470640820242),(1432,572025879535558743),(1433,70126220951341721758015622),(1435,62127776063527),(1436,15101255876),(1437,16845930644),(1438,68727664771117),(1440,69825498677335),(1441,15101255830),(1442,69826371084375),(1443,8302034716959037333646),(1444,572017629976780822),(1445,38386900045993434027507756),(1448,15235317908),(1449,6510329933),(1450,756686660008181800),(1452,30829305680793252013326340),(1453,2140029502323630850052),(1457,1071983720276615337),(1458,1134986279256858705),(1461,17531416839961858464342022),(1462,572017631654699070),(1463,572017632325853246),(1464,1008926177124515936),(1465,3320765255821304053764),(1470,454892702778335252),(1473,130303739035796),(1474,432396697558696012),(1475,572024230469533775),(1476,15089900570890291265540),(1477,56631426146372),(1480,1783478785128718412),(1481,13503521126143398363185),(1482,115461875736709),(1484,47832917008437),(1485,37782252628212985899728942),(1486,1071983720075411495),(1489,454892702644117512),(1490,1071984270166999175),(1491,47833453936695),(1492,47832447131668),(1495,828762947890700311),(1497,37783101318059662709833774),(1499,15101255863),(1502,441403896880578610),(1503,27203708975707365268570116),(1504,572025878461669447),(1507,123705863684112),(1510,68723436593188),(1512,68727664844845),(1513,69825498636343),(1515,38388006891177951170756668),(1517,391858250309730311),(1518,68726724984891),(1520,15101255813),(1523,572024229798355023),(1524,310776963134562310),(1527,10773132750418941878293),(1530,69827176546359),(1531,4095641094161963606038),(1534,55528357437448),(1535,8389492795),(1536,8560329705973257527431),(1538,26391030702085),(1541,29140078370836),(1542,1837538475210555468),(1543,490917101146767368),(1544,7305658333200229924999),(1545,69825297096763),(1551,1085497268072390852),(1553,47834259185671),(1554,981897982156111924),(1556,222105577119788),(1557,549493036112060435),(1558,69827377356839),(1562,1135026966690889852),(1563,1035947774888738918),(1564,981897982156013608),(1565,88859848212345678522023959),(1566,7231862348606625349765),(1567,68726725247029),(1568,67623992074276),(1569,18112131077400955559801738128393388038),(1571,222105442885678),(1573,828762948898046100),(1574,140752589668560),(1578,8389115963),(1579,90716622331972),(1580,6494042131851214160008),(1581,69217755492009345446109236),(1584,14315123785353289572356),(1585,1031427681043259561),(1586,105015642783906),(1587,88859848225856477404135430),(1589,118478530806414892184436742),(1592,7583752239),(1594,1153060609002422434),(1598,1008906931979452512),(1600,368677),(1602,572024230469156911),(1605,51132458631176),(1606,8855477612800871088297),(1608,490925348289396781),(1609,1819524076835577909),(1610,906210496653181138926179958844),(1612,69827176136751),(1613,572019282331172911),(1615,88255274419400942389723140),(1616,8855482117502895767718),(1619,8892375605650314879142),(1620,1139543211977072800),(1622,9335137994716478775460),(1624,29319956398883712532529156),(1627,572024230469533743),(1632,69826572550191),(1634,1044962114592628775),(1635,572019281996062807),(1638,1135007721545826428),(1639,9298240007364928602260),(1640,1040432131183337622),(1642,120407261872268),(1644,255033179546521786635035754500),(1645,837766848812695697),(1647,7583793197),(1649,87970863480893),(1650,596757225156310956348273868950),(1651,53331011706888),(1654,117661570228367),(1664,38387896242240906133602348),(1665,67102135271651103980306574),(1666,14905230449475850674213),(1667,2250741493062791380996),(1670,69824827285557),(1672,27203708975707367282163756),(1674,2515298598551167508531403343364137),(1677,4685981953712290521136),(1678,222108932620341),(1680,15101255888),(1681,163857),(1685,9445746397715132317841),(1687,1022421581367271574),(1691,140754468757692),(1697,29139474219027),(1699,3726512548007116963846),(1701,222109872128044),(1702,9445872508401713111244),(1706,727939572700690847966047551493),(1708,1819487788119498793),(1710,1040432681274671254),(1712,8523210793),(1716,103364831617157),(1717,8301967182756507205777),(1718,1139536614974398628),(1719,62127776047141)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739389 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab40d5871d11b1 0x19b4331807303a2 0xc1457d874b04aa 0x37c02887710602) (w 0x58c0598ae30ebe 0x1c3c7804d0f72 0x2a8a0c9c12f0432 0x1eb42678655059a)) (q (w 0x1d2c0c381210f4a 0x2b8c3af80510ee2 0x1343dc81630166 0x42a090c0070f1e) (w 0x48403981d11422 0x2cc571875f0522 0x1e3c02687b902c6 0x4860288771000e))) (q (q (w 0x64e0c9833f0646 0x55e148873502ad 0x1cd446a8c650241 0x1d7c06f80510ee2) (w 0x1ee40b180b315c6 0x524003878f009a 0x4bc3a582650e0a 0x19b434281cc8243)) (q (w 0xc045ee85f90bfa 0x1e3c02687b90242 0x9540c98051000e 0x55c097874b04ba) (w 0x58c0598ae30ebe 0x1c3c7804d0f72 0x4b2003c0510ee2 0xd5a028c12705e6)))) (q (q (q (w 0x129c25e40b3875a 0x4be1af8c3c8243 0x55e10a82130555 0x64e20684071849) (w 0x115a0caca0f0b15 0x73652380fd01ee 0x16343ad884b0681 0x102c61241e78e6e)) (q (w 0xf942d741f7880a 0x88e1b6838c843f 0x271a125ca870b65 0xa3629e891b0426) (w 0x165a176c37b154d 0x46461242f387fa 0x12f42a98c1e8667 0x105625e84308683))) (q (q (w 0x18ba20fc0ff08bd 0x4fa217c06b00c6 0x940864457812a 0x29b2012c0670152) (w 0x12a46124067929e 0x3dc37440a9894e 0x1166133834281ef 0x18720f1c52103c5)) (q (w 0xf441c5446b8f12 0x11ce24883ef0c32 0x13aa0b0c14902c1 0x2cba273c1e11902) (w 0x116a060c46d0182 0x17fa22dc42301fa 0x3f407b44eb81ba 0x32e08e80ca81ef))))) (q (q (q (q (w 0x1f9411f8c131735 0x105a08ec5db0c3a 0x13ac22d8149009e 0xf0431f86f11002) (w 0x1d4c218834f0776 0x64c69044318846 0x10c40668d230de2 0x30920c9c801073a)) (q (w 0x117456483771082 0x108c27580a901fa 0x28720c9c1931002 0xe2c1b1843190da) (w 0x14940da81f288b7 0x13c60c0803c89db 0x4fa22dc9e908b5 0x3f404a83770666))) (q (q (w 0x52422d84eb0862 0x116e086806f0de2 0x424040805d0161 0x3de0a480e301ee) (w 0x2045138a4b0489 0x45408b83770dd2 0x26c07b813f08be 0x9160a484230e1a)) (q (w 0x3de0a480f7027d 0x13ac107808719a9 0x17a407b80950132 0x91461281191082) (w 0xfb4211870d0292 0xffc37883fd0eb6 0x64c230875308b6 0xe0401984ec81ef)))) (q (q (q (w 0x2dc04a809b0dd2 0xd0a122c27b0172 0x10c53e845b842a 0x107c3a684f38656) (w 0x64c21180e308a2 0x50404d83328a53 0x338c19f4141828a 0x25943a68161010e)) (q (w 0x26d438681410646 0x1bc4298810b00c6 0x3dc06685291586 0xcce56186f10292) (w 0x18fc1c780490e39 0x206c351458b87fe 0x5240a083ef0646 0x124069838f0c82))) (q (q (w 0x605e81050002 0x40a0c71d10c1 0x414304858b0de2 0x108c07b85290666) (w 0x60c984610ea6 0x41407184230281 0xd3c5c183c481ef 0xe340a4816107da)) (q (w 0x3a4024874d071e 0x334386810501ee 0x295c07bc0010112 0x1ba4278820e8283) (w 0x2bc1dd80950132 0x49c08b8cdb0172 0x2ec044870d0292 0x7c03989b50e6e)))))) (q (q (q (q (q (w 0x3dc0a0810b00ba 0x279a07bc0cd0002 0x49c08a86e906b6 0xdec27580890292) (w 0x336c0f341418002 0x4fc20781170eb6 0x13c0a48417015e 0x11440a0838100a6)) (q (w 0x64c23087530e1a 0x600080890732 0x600080f70861 0x4378806f0139) (w 0x64c23087530846 0x206c3df86bc8003 0xe244d089e680a7 0x8ec3ac409d869e))) (q (q (w 0x20cc1a1881b0c3e 0x121c3a6832b14fa 0xc3435e40f78756 0x13f40ec84f48283) (w 0x139a0ecc527097a 0x155c0ec8755013a 0x26e439b823d0eba 0x287c0a083450432)) (q (w 0x1d6c25484a70d3e 0xc8c4ef83fd01ee 0xeac1f78053065a 0x4243844f0152) (w 0x14e0c984610ea6 0x155c5258a2f0789 0x11ec3ae81490112 0x28dc37880530e1a)))) (q (q (q (w 0xfb400080a9090e 0x11843a983fd0eb6 0x11843a984b30326 0x12d400084870326) (w 0x11843a98001090e 0xd7c4f340018326 0x276217810a80a7 0xcfc1a182150085)) (q (w 0x3de000875e8153 0x16220a0c32b1565 0x18c45ad4193849a 0x20920ecc4cf137e) (w 0xf2412141e781a2 0xcce3fb88968487 0x974316816712e1 0xd94235886b0db6))) (q (q (w 0x196039838d00ca 0x2b840e985691739 0x1b0c5c2416784ce 0x702218c84d0703) (w 0x1efc2358c13047e 0x113e2ed8493168a 0x112c22285c31875 0xd6c04283c489cf)) (q (w 0x12141c98480810b 0xad4167863a8727 0x93416d42cf8522 0x12060dc84d5078b) (w 0xb6c1f180f906fd 0xbe4008851b0a32 0x134c14884270bae 0x4406c82ce8023))))) (q (q (q (q (w 0x109c2eb82fb05ea 0xae2008c29109a6 0x13dc11482cf81aa 0x134c0dc820f0316) (w 0xbee00880170522 0xac427b85550325 0x120416d82d7041e 0x4400b82910192)) (q (w 0xbec28c851b07c6 0x8a415c40c989a6 0x1202158c18b09ee 0x324158820f01ea) (w 0xa4426980170022 0x40c389872c8023 0x52064c73102b6 0x175c21284bd08de))) (q (q (w 0xdfc02b82db05f2 0x2a5410782910a2a 0x15fc38d84d3142e 0x6344e586be8563) (w 0xbee0de819702c6 0x11be27c8895068d 0x6f42378b1105f5 0x134c00882b10a36)) (q (w 0x63423742b18e36 0x146428b81bd0692 0xbee38d801109a6 0x634242c56f0d9d) (w 0x234a278c46f09ab 0x6f428d80570902 0x4414884d309e2 0xbec15882fb0e36)))) (q (q (q (w 0xd244ea89088563 0x58c0c3818d0d7e 0x134c008846f09e2 0x219c08986be85f7) (w 0x14642d18363069e 0x1cb43e8869509f2 0x340ad815d0206 0x46269801105f6)) (q (w 0xac4008837b1801 0x40c396401189a6 0xbe42ad85ea8207 0xd743f04113873a) (w 0xc62158c18d001e 0x2b7c27d42fb8316 0x26bc20d84488633 0xfc434686930ce6))) (q (q (w 0x198401580b307ee 0xd76133886712e2 0xc66157831d0631 0x11be08c849f168d) (w 0xb6c02b80f50691 0xa440c6818b18ca 0xd241af831889e3 0x15c1bf839901ea)) (q (w 0x134c19b82d305b6 0x148408185130522 0x1484081887f0022 0x13c452e43198022) (w 0x148408185130522 0x13ea18cc3190022 0x1c541ac811309e2 0xd2407c8b1305b6))))))) (q (q (q (q (q (q (w 0x108c52085d700a6 0x134c289831906f6 0x4429081030522 0x108c1ac84368227) (w 0xc6425480188633 0x3e4589845f08ee 0xa4421185d70226 0x54c367431989a6)) (q (w 0xb6c1f3819282a7 0x4040de845f0a3e 0x13c6070805288ef 0x13c40a980d90631) (w 0xa44269842308ee 0x54e08980110a42 0xc660c5831b0571 0x83c24181b90789))) (q (q (w 0x4429081030522 0x1c9417d81b98226 0x3d426980d90522 0xbee14882fa878b) (w 0x10dc39080fb068d 0x40c0dc85eb073a 0x134c14885d7078a 0xe8223bc0110a42)) (q (w 0xae416d818d01f6 0x81c17a82f90b12 0x1484081851f08ee 0x175c1e281130022) (w 0xae217cc4d30522 0x6f424182f509aa 0x148417d82f90a22 0x175c1e281130022)))) (q (q (q (w 0x10da17ac4d30522 0x120c1078585097a 0xbd42f285e70632 0x44c00885210206) (w 0xbd626982910bae 0x10e423181311899 0x188c56f8155077a 0xac46b685608263)) (q (w 0x40c15784fb0262 0x1692098c425097a 0x161409882b9031a 0x120c0dc820f1226) (w 0x1484081829109a6 0xf140a981130022 0x217c3c5413185ea 0x62c2af42af8e7a))) (q (q (w 0x14840de89448563 0x81c1cc81130022 0x134c1ac82b10262 0x63418982b885f3) (w 0xbd409882f90696 0x4429081030522 0x134c1ac82b1078a 0x81e103858885eb)) (q (w 0x147c10380fb0371 0xbd4070839b037a 0x44c00885210206 0xd641588399078a) (w 0x5f43db41b989a6 0x13220bec78f0e96 0x2dbc3818799029e 0x1ed4311878d117e))))) (q (q (q (q (w 0xaba103c17d0fda 0x1cc0b886650356 0x13439e878b021e 0x29430d85e1040e) (w 0xf9c1ee817d0fda 0xaf41918193078e 0x148c14e84ff09ae 0x147c2b4803f0a42)) (q (w 0x54c08984d3037a 0x44e14881ed0022 0xae42ae83150261 0x3840c682490e42) (w 0x134c0dc8113090a 0xf1400885210522 0x38625e84f48023 0x16441ea8467105d))) (q (q (w 0xcf430e861b046a 0x1f742ed8a7b076e 0x72c3cf41138616 0x110c02282c70586) (w 0xebc1d983910e4e 0x32541db84aa8263 0x119c2ed87dd0bf2 0x1efc1ea85db0bf6)) (q (w 0x171c61141538fda 0x5f640a833e82e3 0x64e4928af10fbd 0x2d4c259874f0969) (w 0x6e626688e08357 0xfdc42681310b39 0xbdc18285351766 0x124c195857310ba)))) (q (q (q (w 0x4c62ed87f107aa 0x6f65c989790381 0xc342b1823b10ad 0xcac0988153060a) (w 0x1d342ed87f107aa 0x4c6355875d0ea2 0xc3419e82190bf1 0x152c1aa838a8383)) (q (w 0x81e34f83d9079a 0x1c9c42683b11659 0xf34494862e8493 0x106c20e864f040e) (w 0x1b5c3f2844b088a 0x19d433b86711696 0x1efc11f87e4840f 0x50e08b8142855f))) (q (q (w 0x13aa081c7eb0205 0xa6c06542b181be 0xa6e0a68d6a8197 0x4ba17ac407098d) (w 0x524432412f81ba 0xbee1b285f085f3 0xb3218ac0cf1a85 0x71403842cd80e6)) (q (w 0x1e3c569876280e3 0x5545c18050867b 0xf163e18050875f 0x31321eec13d0f71) (w 0x14dc11e43e7893e 0x120e186826088ef 0x11aa24fc00f0909 0x303437183970926)))))) (q (q (q (q (q (w 0x2ecc23f884c8957 0x17ea263c6730d6e 0x10a26ac5dd08ce 0x10e195880b04c6) (w 0xba617482e70585 0x12fa275c411147d 0x1e1c17ac14f05ea 0x1343c3895b009a)) (q (w 0x1446026878689e3 0x145655f85138946 0x3fc45f832b0ed1 0x131461b83db08ba) (w 0x13c437e814b12b6 0x1eb431087a90a22 0x127461b44c58a2a 0x131628884c50942))) (q (q (w 0x144c56b83bb1671 0x1442262c511098a 0x2f02262c4c508c2 0xd4c34f44f1879e) (w 0x111c03086e10836 0xf2c3f2406188d6 0x1343a44353879a 0x8dc11f850c8797)) (q (w 0xe3c059838c8a27 0x1456135880a8167 0x11d2294c5050fd1 0x28c126837f00ae) (w 0x25ba126c8d307c6 0xa4416b43e3879e 0x157e1998d0688eb 0x2d6436e82671725)))) (q (q (q (w 0x117a2b0c0e90d06 0x74365837b0932 0x65c24385690ac2 0x23744ee80a51416) (w 0x2594188895d05d6 0x38c3d582150656 0x13cc074855f0eba 0xcac4b28a7d0f1a)) (q (w 0x12665e9880b12f2 0x2e4c1f98727096d 0x19fc34d86e306e6 0x6a433186690cd6) (w 0xbac46e80a51416 0x85440d8bd30622 0x25e427980e90abe 0x29f419589651016))) (q (q (w 0x11f42fb456189fe 0x282c0de864f1766 0x6f62ed87ed060a 0x206c4bc84ff0ac2) (w 0x29f440582150656 0x206c4bc81bc8ac3 0x1bf20dec2150656 0x30dc1358377036e)) (q (w 0x19fc37183ab1726 0x74331866b0dca 0x282c0cb8b590352 0x256c17588dd014a) (w 0x25740de84990622 0x2f4c3c387570e86 0x157c07182151036 0x202c4bc84f301d2))))) (q (q (q (q (w 0x158453e832b12ca 0x41c442810c8353 0xbae12e8a42837b 0x12241cb83f305dd) (w 0x159a177c8b9091a 0xaba115c22b0786 0x4745eb42af891e 0x1aac3ae82490aea)) (q (w 0xda4283841b0876 0x21d41c743778b86 0x1b6c36e867f085e 0xddc3af43c38af6) (w 0xfce2ed885c86ef 0x12663ae80f70d55 0xd8c1c389fd0a39 0x43a886c30a5a))) (q (q (w 0x326c2b4807d0c9e 0x2ffc5c38a8113da 0x135c3af85db07e6 0x1d5c29c858d038a) (w 0x11121f9c2670932 0x26bc4c343838706 0x214425586470ac3 0x1f41c844ab8492)) (q (w 0x9e4139456786a2 0x1616464863884e7 0x8f2273c66309cd 0x11ec08e858b83c2) (w 0x1efc2598b530c26 0x176c4bb82af1386 0x1d742cbc2bd091e 0x1cda2d1c75f00b6)))) (q (q (q (w 0x1f2416d45a58cc2 0x38c2d28525036a 0xd4c19185690896 0x1d743df87e509e2) (w 0x30922d2c49500b6 0x132c34f83ab0116 0x2d1430d8211090e 0x15a42bf820f0fca)) (q (w 0x174c14b87c9194e 0x16942ed870d0b9e 0x16c3ae81b50a4a 0xc8c0f68b328117) (w 0x10ec28c85690c36 0x13a22d7c1b50a4a 0x742fb81790766 0x3d4374865b0a8a))) (q (q (w 0xb6c0f686711696 0x2f441918327065a 0x17425544e98bb6 0x13fc00e818109da) (w 0x9dc02d875d0b4a 0xb445b944ab8eb6 0x16c3ae803f0492 0x912276c3630eaa)) (q (w 0x10dc25583c50062 0x203415881f70dd2 0x2144276814b1082 0x186c2b4881106c6) (w 0x172c2e884cd09d2 0x6d429281c50b5e 0x21ac24984870116 0x1d6c2d2875517a2)))))))) (q (q (q (q (q (q (q (w 0x16c3ae85db09fe 0x7dc26985ae83ef 0x22c02d875d0bb6 0x38c6ae408b8eb6) (w 0x21ac032821100c2 0x219a030c4ff0592 0x42c221887d0052 0x1960398943023e)) (q (w 0x8f20fbc0871141 0x182122c7dd0e5e 0x1d7439b85db00ca 0x169404582e300b6) (w 0x10c2030c7530eb6 0x3ec0db83630492 0x52c4068d690dd2 0x14e43bd83010de2))) (q (q (w 0x176c1ec875311be 0x2d14052864e80cb 0x316c2b4822f0492 0x1943aa8b63191a) (w 0x16342ed81b510ba 0x18402d875d07b2 0x1f92032c75f0b46 0x59c2b483ed164e)) (q (w 0x23041b181970a3e 0x99c1ae86230296 0x1d7c02d875d0b1a 0xfcc3aa84d300e6) (w 0x1d4c032873709fe 0x16e3af85a300c2 0x1d7c02d80010ea1 0x277c15781aa80b7)))) (q (q (q (w 0x2e1459e4061891e 0xcb43bf82491696 0x1f945a2861b092a 0x1d742ed8751014a) (w 0x16c25680010d56 0x22e1bb87ba80cb 0x124c0b3c53517ad 0x1dfc124808b036f)) (q (w 0x1d44355875d095a 0x1d5c2ba85770002 0x1d4202dc06500b6 0x4355875d0b2e) (w 0x19402d875280cb 0x196257838a80b7 0x143202dc05b0ebd 0x144c1a18231046a))) (q (q (w 0x12c41d885f68117 0xca431942b188fa 0xdde548820e86bb 0x1fb41e2cbf7174d) (w 0x1d4435580ed0eba 0xcac000805b0e9a 0x16c3a687570ebe 0x1fb407b81308003)) (q (w 0x1264195800109fe 0x63af805b0e9a 0x74202dc3b310dd 0x3644fd40f7820a) (w 0x4c60728a6e81b3 0x26d2087c62f021d 0x178423543f3936e 0x3c60b880f08863))))) (q (q (q (q (w 0x20b4056830100fd 0x9ac037810d019a 0x37406b848480ff 0x1f1c07b87e6815b) (w 0x169c19780e501d2 0x90207bc19f1086 0x8e42bb81a30b06 0xccc34141718662)) (q (w 0xb1411b8cd88473 0x1ed2120c2850fb6 0x3e4242426b809a 0x874155432f8202) (w 0x1e0a198c30f047a 0x1343c24499809a 0x16241f4889c8957 0x2efa1f4c20114a2))) (q (q (w 0x311c27244b181a2 0x170453d44e59ac2 0x1460a5805089d3 0x13b66b487330add) (w 0x147e06880cf0b09 0x19da2c1ca310859 0x13a41534585861a 0x6f628f81bc89d3)) (q (w 0x11ec1f7851f872e 0x162625984b516a6 0x4b226cc4d90001 0xab4036459790fe) (w 0x21ac1b282068b47 0x15fc1ba851c8b4b 0x16be185873a8b4f 0x23214ac295059d)))) (q (q (q (w 0xc2c0e3408d8912 0x12264db8634859f 0x12d22d8c4250865 0x3c49a45d792de) (w 0x6400a849e8bcf 0x17ae2f08774893f 0x93628d824d0a31 0x2eca2f3c0150bcd)) (q (w 0x72c4cb45f18ae2 0x202c086830912f2 0xcac415833f0606 0x7a45d441cb850a) (w 0x3b416281990ce2 0x19cc43142c5850a 0xc3c64885f88be7 0xa142b682c48beb))) (q (q (w 0x1de40f48670858b 0xd720f4c2850ada 0x220c673435d864a 0x129c23c45ff8dde) (w 0xe746a644798852 0x180649c8000873b 0x137450282a90001 0xd8c1c589e1069e)) (q (w 0x176c2e48423083e 0x121c1fe84b712da 0x314347848b0922 0x1a0c39c842f0186) (w 0x41c519810d00d6 0x37466a44dd915e 0x103c04a8c390d7e 0x9e450780b9015e)))))) (q (q (q (q (q (w 0x58404384dd0e8e 0x1a0c05d81490e72 0x174035842f1106 0x121c384810d020e) (w 0x205dca33115e 0x244bc80e90abe 0x202c4b28a7d09e6 0x103e39c82e1018e)) (q (w 0x137605b8a2700f1 0x2274057804f101d 0x1afa057c21f010e 0x1fe2279cd690e66) (w 0xe5c41786890cfa 0x21fc3a4800108f6 0xfbc26e8099108a 0x1c2454684b507da))) (q (q (w 0x94c1808149014e 0x162c265455f8466 0x126c4b6869f0b17 0x12443a5461388ce) (w 0xd1419f855f0c26 0x13fc0a484f30602 0x10ec1b187270bfe 0x1ae40a244f386f6)) (q (w 0x2540278057016e 0xf6c1f284dc809f 0xc8c129804f06fe 0x1112027caff10b2) (w 0x10e420c834f00ca 0x13c00080df12ea 0x1cf423183cb0292 0xd8c2ff84ad09e6)))) (q (q (q (w 0x43401480d280cb 0x2e44320842f071a 0x335430840d390a2 0x2e541edc05306b6) (w 0x257421186bf0102 0x34c39e837506f6 0x12dc1fa84b301be 0xd8c2ff814900ca)) (q (w 0xf6c4f340d38002 0xdda1edc1490102 0x1e406588c704e6 0xf6c0a487090d7e) (w 0x32e1f6837506f6 0x13e39e804f0795 0x32c1bac0dd16a9 0x524069804f06f6))) (q (q (w 0x21543a383630bfe 0xbe2027c065096e 0x11440f582e10402 0x108c4ba80df0012) (w 0x247c207874a80cb 0x52421981eb08a2 0x1c2403282e30846 0x30c6338c9e8197)) (q (w 0x18d432b86630d06 0x311c319866d0ce2 0x22c03580630606 0x434083880305fe) (w 0x1940658001019a 0x17fc02787430e12 0xf2c39e874906c6 0xf840a14065890e))))) (q (q (q (q (w 0x2241a18c390646 0x2dc058825304e6 0x1c2402e814912b6 0xd8c2ff804f043e) (w 0x1d1c1e5873d0e92 0x19425a83ed151a 0x4341a7833880cb 0xf2c39e8065071a)) (q (w 0x27941ab406586c6 0xe5c33986390d1a 0x832058c4b308f6 0x18bc21a86d713ca) (w 0x26f42a1864f0cee 0x2f405884af1382 0x18241fe83ef0052 0xe341c7810d0216))) (q (q (w 0xc2a540b18116 0x10bc23684350dae 0xfbc1fa864f0cee 0x12dc4e089bd0a86) (w 0x2001c10510aa 0x514502832315fe 0x10e40a4846308a2 0xc257838b069e)) (q (w 0x17fc10f84ad019a 0x1d0c03280b10116 0xe2438363009e 0xd8c39380bb0e95) (w 0x319c2a540bb8006 0x199434184350dae 0xfbc1fa864f0cee 0x12dc4e089bd0a86)))) (q (q (q (w 0xc08380bb10aa 0x2c4031806b0116 0xd8c027874300ca 0x47461486868007) (w 0xd141a182e5061a 0x52405b825304e6 0x11ec1f683ef0d3e 0x12cc25a8b530e8e)) (q (w 0x2c402e8003151a 0x1c242ff80650116 0x13c10f874306c6 0x13e32880008007) (w 0xc2c032c0df0001 0x2ee2468a028163 0x30e2061c53f0bf9 0x344415340cb8952))) (q (q (w 0xcfc1a282331006 0x47623d84b281a7 0x166a06fc0df0b2d 0xd0a0a1c573131a) (w 0x87448d41459a36 0xaa4010810c841b 0x310210fc62f01a2 0x7841a28a7b0426)) (q (w 0xfdc1c842738612 0x5fc00042e580b6 0xade15b800082ff 0x215ac2b50001) (w 0xaec00042b98572 0x36e06d80008577 0x206ac0d50001 0xb740004185830a))))))) (q (q (q (q (q (q (w 0xa46148800085bb 0x2149c2930001 0x61c00043138626 0x62e0c58000830f) (w 0xb8a0c6c18d0001 0xa7416f42e3853a 0x63e14e818e85bf 0x218ec31d0001)) (q (w 0x21c4000431b8636 0xf86625800086ef 0x21f2c87f0001 0x91c00044519072) (w 0x12364838000848f 0x226ec9750001 0x281400044f392ba 0x157e4d180008a87))) (q (q (w 0x22cbc9990001 0x295400045ff949a 0x184e57e80008c23 0x231dcaf50001) (w 0x1c3c0004647900a 0x19565ca80008ca3 0x2333cc630001 0xa7403d40098012)) (q (w 0x19a650d800080f7 0x2339c7ff0001 0x2a5400040118022 0xc6618c80008cfb) (w 0x21d7c29d075d 0x28e4000447588ea 0x1a263fa80008d0b 0x214ac2950001)))) (q (q (q (w 0xa7402840d981b2 0x606f800080a3 0x186c3df83d50ee9 0x13c41c740df8bb6) (w 0x1634038429d86a6 0x1a2e0b282aa80e3 0x3d607d80f50db1 0xae2347c0d11221)) (q (w 0x1052189c2930626 0x161220ac4610846 0x11f40614585860a 0x1a562b587948187) (w 0x1b4431a82d10a95 0x235c3198675086a 0x14140d2828b0492 0x1fb42bb82c70586))) (q (q (w 0x1cba0d2c7bf12ca 0x10d63ee823d09aa 0x11b435086c5092d 0x2ce224bc5c90c3a) (w 0x75e0eb8be11582 0x1a863c68bb70edd 0x59460746ab8f32 0x24c1fd80248d6f)) (q (w 0x17342cb402584da 0x24e18e80650e46 0x29ec1fdc3b70a95 0x6aa35cc30b0bf6) (w 0x270c32746bd9462 0xd761ae8c608d87 0x8fe11d823f1085 0x2f3454e816d07f5))))) (q (q (q (q (w 0x10942f343fb83f6 0x15c1b84425884e 0x216c294813a80af 0x34424780ed160e) (w 0x23f400887428277 0x2042c9841900a2 0x3743778b51086e 0x38c54c8ac306be)) (q (w 0x1465db873d0296 0x8f41db81db1a01 0x139a0edc5db0bf6 0x83c11785350cda) (w 0x1cfc0a58129022e 0x1bd41b4824900c2 0x62c18683050e12 0xc2c18080b10abe))) (q (q (w 0x1ce2030c7410796 0xdc60088521027a 0x3b419583c517e9 0x259c0308434878b) (w 0xf2c59887e5092a 0xc345b5850a80c3 0x11142e1841b03b6 0x18430b83690566)) (q (w 0x176c1e2832d064e 0x92429a40618796 0x123c24a8577086a 0x1843df87ed06d2) (w 0xdc433440618796 0x1d0c1e583010616 0x52c21a81db80c2 0x123c39f84950796)))) (q (q (q (w 0xdc62c5833e8567 0x11842118891020d 0xf1625188b701c6 0x11842118ab706e9) (w 0x118421184330946 0xedc0f085a486eb 0x1f7411e83270566 0x8cc3a585db00c2)) (q (w 0x16341ba873d0796 0x10662ed85a48567 0xace19f82b30689 0x52c15981db0e95) (w 0x215a0edc3750e7a 0x1ce4063822f132e 0x1afc008820f007e 0x19a40198225022e))) (q (q (w 0x4b409487330abe 0xc0418280b10616 0x87a019c7430e12 0xc8c171836b113e) (w 0x14400882070ce2 0xedc16489df0f7e 0x8f421a87410e72 0x32644c982f70fba)) (q (w 0x18442e87430066 0x12b43a585db07b2 0x1cf41e5814b009a 0xce0ed874706ea) (w 0x11ec327885d105d 0x13c45a0806113be 0x123c15882af1662 0xf2c2ed80330e7e)))))) (q (q (q (q (q (w 0x12d41fe882e80a3 0xabc598806111da 0xf2c2ed848f0562 0x1cfc028883f0836) (w 0x11431c40518066 0x146028874a80c3 0x11ec10c89770d85 0x29ec64c834508fa)) (q (w 0x2c62ed830b0fba 0x32a063c48b0239 0x2c439f40cb894e 0x16120edc74b0066) (w 0x8941b8820f045e 0x4b41cb869f022e 0x87e063847d0252 0xace196898d0685))) (q (q (w 0x12dc59e83b10c9e 0x25dc063821f109a 0x157c3a587090bb6 0x76c03280330e7e) (w 0x1a7a10fcc39078e 0x1f741b8847d08f6 0xf1c10f83010e96 0x87e019873f1872)) (q (w 0x2d41bac63f0ddd 0xc041a2809f04a6 0xeec2cb86bf0002 0xd3c1ac835b0782) (w 0x108c384821f0a86 0x76c27980330e7e 0x18fa000c0510e7a 0xcc39f8543069e)))) (q (q (q (w 0x52437780510e7a 0x1cfa000c1db0002 0x115a04fc03306ea 0x5241ed86bf01fa) (w 0x464549834f013e 0x13cc00083a3094e 0x76c03280510e7a 0x32c20f840e8003)) (q (w 0x37421b835b0006 0x1d24019873f0846 0x1d2c028873d0002 0x155c13c8a20813f) (w 0x1d1c1f680b51496 0x32c54684b50112 0x254001841f090e 0x1c2440681490d7e))) (q (q (w 0x43a4809f0846 0xcc39f80510e7a 0x420787488007 0x121c17840018e96) (w 0x32e211809f946e 0xffc028873d1106 0x1cfc00080030dde 0x12c5b540018066)) (q (w 0xce200807e8007 0x15ac0a18b370f65 0x1fe22d833e80a3 0x76e4c682310f65) (w 0x117a10fc5770fd9 0x1f6a1bac42b01f2 0x351a1d1c843008e 0xeee19f83450466))))) (q (q (q (q (w 0x34aa1e0c04d0f1d 0x53404943cb894a 0x1e2c3c785150dee 0x24e3288621009a) (w 0x259424b85e314dd 0x2e2c0bb878f0656 0x133c22a84ad102e 0x16aa0bbc28514d6)) (q (w 0xcac3c7440f92ca 0x29ac0bb8355081e 0x24c14284cf00ce 0x213c3c741778956) (w 0x10ce1d189968857 0x14dc3108cc10f15 0x2fd42ec860d0c16 0x213c1d18997047e))) (q (q (w 0xc04181878f0656 0x103a22bc28508aa 0xcf419582310746 0xa9c068842b0f1e) (w 0x71415e817708ae 0x13404984ab050a 0x1cc5d180088127 0x15a42ab85b682ef)) (q (w 0x121c195861f1432 0x2abc48b878f1952 0x1bdc310814d0822 0x94c13382650f16) (w 0xb8400084ab02ee 0x24e02682bd0126 0x5de459863509c9 0x2d2a132c0dd07b5)))) (q (q (q (w 0x240c3d880a5065a 0x176c42e856b1596 0x15d424a83d2867b 0x199c00043d386a6) (w 0xe2c00f806087b7 0xcac089401f8722 0x394074862880c3 0x103e02489508717)) (q (w 0x1d8a215c7f302ed 0x27bc3fd44578126 0x1d8c3c7832b08ae 0x1ddc59d44578c42) (w 0x42f28943019a 0x52c31081df150a 0xdc4159858483bf 0x2464063869f072e))) (q (q (w 0x174c15a42b38bb6 0x61e0c3800086e3 0x116e24a83531305 0x2dc224bc2e71419) (w 0x158a252c4a9094e 0x14a65fa84e787aa 0x32122abc5c1110e 0x22420b455f865a)) (q (w 0x151402d89ce882f 0x15dc2ba81b68b17 0x6de2ed861b0f7e 0x1d8a22dc36508b5) (w 0x149c3f14575809a 0x127425083a88aef 0x14dc40a823c8753 0x1b2c36683470fa2))))))))) (q (q (q (q (q (q (q (q (w 0x27d41a68485157a 0x219c1b181388b27 0x41a783590752 0x12141a385930a4e) (w 0x4e40f28d208273 0x81c1b484188273 0x125421a420793be 0x2f4411e8c99040e)) (q (w 0x15bc2ed84ad102a 0x13436586c90756 0xd1c09c86d906b2 0x1b92103c3470e6a) (w 0x149c290800111b2 0xd821d4c34f090a 0x11dc3e84207840e 0x13436588150752))) (q (q (w 0x81c09c86d9068e 0x136209cc3470e6a 0x277c31942078e16 0x15344d386d10916) (w 0xea41d888cc8753 0x133c2b781c914ce 0x1b944e78817043a 0x1b9c36686c9069e)) (q (w 0x263441744198272 0x204c1a1861b1036 0xd842ec84730756 0x15bc20c84ff066a) (w 0x1b9c36c86cd069e 0xe3219ac3470272 0x6c43380011572 0x121428d863f06c6)))) (q (q (q (w 0x5744fa834f069a 0xeae09c86e7068e 0x149400085af09b1 0x1b241a784850756) (w 0x106609c86e7066a 0x19ec33f84d50239 0x72440a834504da 0x205c10e83470ade)) (q (w 0x133c5c589cf0a8a 0x1b24372834f0c7e 0x1b9410381390dce 0x1b9c1a783350832) (w 0x287a08ec6c90272 0x123c063c9c3018e 0xb6c17042078bb6 0x2624411832301c6))) (q (q (w 0x5740af85af02fa 0xd3c02686cb038a 0xcd608e86c9068e 0x38c07682db0e21) (w 0x26b220cc15d02be 0x149437284cf1716 0x234085805d03e6 0x8cc2a282070832)) (q (w 0x17bc19182530432 0x1b2c40a817d068a 0xd3c2b78485009a 0x1b241a3815d13ea) (w 0x408e81390dce 0x14841d5411d866a 0x18e2103c11d090a 0x33c068842f0446))))) (q (q (q (q (w 0xc041cb86a30572 0x213411e847d08f6 0x88e06685db17ce 0x42a19ac815068d) (w 0x1a8c31c842f129e 0x2e2c23e847b072e 0xcd42fc85bd0bfa 0x1b9429b80cf01a2)) (q (w 0xd3c09c86e7040e 0x17415f810a866b 0x142430981f30dbe 0x94c4dc857b0002) (w 0x1b840be8345146a 0x11ec2de8b8b0d3e 0x17f45ee85f908fa 0x88c19a82b90602))) (q (q (w 0x5740af853709de 0x47410386e5019a 0x27d41a381390dce 0x5f2111c56f069e) (w 0x262407182e115da 0x41a3815d02be 0xd1c0af89f5056e 0x177458d89f882fb)) (q (w 0x18e436b839708f6 0xfd40be80cf01a2 0x219c37f836706da 0x88c3e885270002) (w 0x121406682070dca 0x4e4373834f0ade 0x5f61a3811d09ae 0x9ec0f9805d0219)))) (q (q (q (w 0x12144a180010a4e 0x18fc00d815d13ea 0x1b9c1a7811d068e 0x107a09cc17d0272) (w 0x5dc15b82e10fb2 0x250c4c480cd017a 0x1b34433836306da 0xf5c37280010846)) (q (w 0x4e439880c9195a 0x27d41a7834d090a 0x4741a3835902be 0x3244d289e68193) (w 0x47636583d70002 0xea209cc0c91671 0x122c4b6415f83c2 0x13841c484b7096a))) (q (q (w 0x72453387fd02be 0x7cc29286e5099e 0x43400d805d04f6 0x56c2b784851a46) (w 0x1b3409c86e702ba 0x32408186c9023a 0xf5c06483390d96 0x134365401b8d96)) (q (w 0x47606485428207 0x1b3209cc1030db2 0x250c37280cf0856 0x13ec0008c1f02c6) (w 0xd3424285770aa2 0xe2425a415d8192 0x57c62389cf1462 0x133c0e48a670ffa)))))) (q (q (q (q (q (w 0x14943b986de82bf 0x1b340af8c370396 0x41c00080410776 0x5743648943021a) (w 0xe9c1a4834d0ade 0x2ce437384850736 0x4e445381030db2 0x1b2c00d834b0742)) (q (w 0x17a423c401b8192 0x3d607f80f48083 0xd02081c4a30949 0x5341e541398732) (w 0x57e0a484ec82bb 0x17c20bec23503b5 0xc2c27441cb8ae6 0x81e2ed8c9883b7))) (q (q (w 0x1652111c36f07a5 0x133c31842358a7e 0xa662f68298866b 0x219cc395089d) (w 0x9dc000427584ea 0x6060c0800084ef 0x20bfc17f0001 0x148c00043418a4e)) (q (w 0xd2e2928000868f 0x213dc27b0001 0x9bc000427184e2 0x1de03b800084df) (w 0x203ac0750001 0xb740004185830a 0x6b60d6800085bb 0x20d7c1af0001)))) (q (q (q (w 0x6d400041b18362 0x60e0c18000836b 0x20c4c1890001 0x7c400041b38366) (w 0x60f9800083e3 0x70a0dfc1c5037d 0x7140c841c3838a 0x63e0e2818e8323)) (q (w 0x14b20f9c1c505c1 0x71429542e1838a 0x1e60e2807886df 0x8f20e2c1c505c5) (w 0x13e2171c30f0d6e 0x89c0c74389830e 0x146a0c7c4f909ea 0x229c1554227836a))) (q (q (w 0x17e42e088a88733 0xe640b184fb0a6e 0xe6e1a083888733 0x2e8c5e680470c91) (w 0x1cc0b688ab087e 0x6c05886cc8743 0x1de45db86de874f 0x11840648439019a)) (q (w 0x6c18583a70dce 0x81c3e986ac8753 0x8741db82870d9a 0x21a40ed82a70556) (w 0x1b6400d856f0616 0x120c6a543ab8752 0x132c0db81128777 0xc2c3ee823d076e))))) (q (q (q (q (w 0x25c41a084f4836f 0x2f4410e82190d92 0x14dc1db8719036e 0x1b342ed87dd047a) (w 0x32424283ab0616 0x1b64256801b069a 0xe9c37341b78752 0x263404841b7836e)) (q (w 0xa2c11d85568123 0x47210cc2c3058e 0x1c6c1a4411d836e 0xd2c08e834d044e) (w 0x4f436f421d890a 0x12141a586cd043a 0x26b2161c11d0db2 0x112c30b841b1392))) (q (q (w 0xda407689691552 0x1b8a1a4c4cf12b2 0x26b40c9841b1712 0x15820c9c8db06d2) (w 0x2be434083970c86 0xb341c78a710326 0x236c53082d10692 0x133c0db856f06d2)) (q (w 0x1b6400d82c30dca 0x122433a42c3823a 0x35844bb8bd115ee 0x47c4a1810b01ce) (w 0x6c2ed811d0db2 0xd2627f82c300e6 0x88c57c88eb16e5 0x1b9426788bb11b6)))) (q (q (q (w 0x1b3403985670692 0xb0c08e86d90036 0x2f4410c43498d92 0x8662ed832b17ea) (w 0xd2407686cd125e 0x1b6400d856f0586 0x42a161c6c9023a 0x1cc08f894317d2)) (q (w 0xe6c00886e511b2 0x3241a681b70586 0xd2608e86d9090a 0x148427c815b0c05) (w 0x23cc5d486e5019a 0xb0c1cd83490dbe 0xd340db811d0db2 0x2482064c4850192))) (q (q (w 0x20408ec27b029e 0x6d41a5800082b7 0xd221a6c27b0587 0x1dc05c4349901a) (w 0xd221d3c08304ea 0x2e405a809500ee 0x2c03c43a9829a 0xb408b81268017)) (q (w 0x2540a6800b0036 0x2e3988099041e 0xae421282290109 0x1b200dc2910caa) (w 0xa1c4a0807997b6 0x22ac0b685c70512 0x13ec18087a31262 0x2e0c108878d045a))))))) (q (q (q (q (q (q (w 0xc40168b510036 0x17415e801d005e 0xea400583490172 0x2d404d80950172) (w 0x50c327400b829a 0x176c23e8491095e 0x9dc138820e8037 0x108c1ad8706805b)) (q (w 0x154c1ac84fc805f 0x21634980b28063 0x1a8c34983f113c1 0x1ac031842f0c72) (w 0x50e3448436816b 0x3b45548503111d 0x2d4427d42298b86 0x1b1c1a787a50532))) (q (q (w 0x1edc1b488d90406 0x106c2e44299800e 0x10ec03d85108693 0xea6013817a86b3) (w 0xc1c1438bcd054e 0x1b21d5c6590cda 0x42414481f5008e 0x1cc0b68b7d0246)) (q (w 0x99c4b840479156 0x422091c16d0f2e 0xaea022c0450092 0x62444a41f58602) (w 0x265a1e5c34709a6 0x1343cc43d38476 0x10660c3863a87af 0x111a0f7c30703dd)))) (q (q (q (w 0x17da212c449079e 0x10ae585853f0e4e 0x10d60da83471031 0x87a21fc075149d) (w 0x236c217421f865a 0x1f9451a87ee888f 0x133c46b861b0fbe 0x12f44f344498bb6)) (q (w 0xd2c0d88ca68897 0x9c4266824a889f 0x92e1a58581089e 0x1c0c214806f05e1) (w 0xfb42058411186a 0xe3c121819288e7 0xda41668a6105a2 0x23cc3b74477899e))) (q (q (w 0x3c06444798f56 0x1014007c019002a 0x6623084ba802b 0x60e0c18555152d) (w 0x34721bbc17f06ed 0x40423a44058c6a 0xdda080c2dd0366 0x101218dc2dd0636)) (q (w 0x196c369437792ca 0x200c098417b82f6 0x2ef2202ca6b0263 0x130c120446988d2) (w 0xcfc1928c2906ba 0xd76413830b04e6 0x1ae223ac4c50f55 0x26c007417b82f6))))) (q (q (q (q (w 0x12960ef80928913 0x29fa11cc239020d 0xd143bc832504c6 0xccc6388285067e) (w 0x7bc35681da895f 0x177c0bd8bcc896b 0x246425a80d10d0e 0x8cc1d5867b04da)) (q (w 0xc2c1398345067e 0xeae23e893e82f7 0xf7c11683bd0825 0x2e2116c0870172) (w 0x2e60a4808704ea 0x1c9c3fe85690371 0x14e41d441b987f2 0x19dc5ff8bcd03de))) (q (q (w 0xbbc139825b0cbe 0x18ba1d4c30b068a 0x2b7a002c665000a 0x121c54f43bd877e) (w 0xd0c6ac833e87f3 0x130e4a78950896b 0x131606d89230571 0x19842cd82e11989)) (q (w 0x9a420080711182 0xe3c1e88ae084d3 0x2c0a170c07307e2 0x26dc1c581050cae) (w 0x1a460289aa8717 0x1336186895687a3 0x7a2274c3071339 0x7a619483250616)))) (q (q (q (w 0xa145358131020d 0x13b603789328263 0x126c529834f0a85 0x1212277c8a308f6) (w 0xae2242c07500ee 0x4540db44f580ca 0x22403a8077024e 0x10fa093c27b15ca)) (q (w 0x99400780c90112 0x1de41818130836f 0x84c61441318666 0x311c19f83451076) (w 0x3441ae42658c6a 0x13cc064435d819e 0x61c1a0800089f7 0x13f60a481b68003))) (q (q (w 0x5c00680130191 0x4e0c4812e801b 0x8741a780d713cd 0x117c1b1837b10f2) (w 0x12da00bc423065e 0x1a0c44740d78bae 0x14e06e8052825f 0x3760fd86451539)) (q (w 0xf8415b81851069 0x40416e829101b2 0x7a60f482ce8313 0x676039819d1285) (w 0x39431a8c290969 0x6744c489f304ba 0x1dbc10ec2850d1e 0xb3e057841e84bb)))))) (q (q (q (q (q (w 0x2bda1bdc1f30011 0xb9c10d82371282 0x23044b88343180a 0x117e4a1826712ae) (w 0xbce17983b70b05 0x12d64bb82b30121 0x140e31780bd193d 0x5245728489016d)) (q (w 0x2dc204800e816f 0x58205bc27b15ca 0x15744ad849f0952 0x812244c00d0ab6) (w 0x12a46814205801a 0x3fc204809b03ee 0x107a04dc00d0292 0x121c19b81c300b2))) (q (q (w 0x173c43d82d505ae 0xe8c68340598b9a 0x70e165832b038e 0x71e2b689310d59) (w 0x17405bc149016d 0x348c08686f303ef 0x4340fb87048597 0x9ec04d84fc83ef)) (q (w 0x79c34b43a3901a 0x6cc608440986e6 0xab4285449f80ea 0x13de1a384f689fb) (w 0x3194107829705a9 0x12a40904297801a 0x146e15681768243 0x121406480370459)))) (q (q (q (w 0x7ac095843f022a 0x9d418f82010292 0x58201bc00d010e 0x52421484a7059e) (w 0x1034007412b801a 0x49400c422d880e 0x6655281d70c42 0x2e405783750909)) (q (w 0x2be006816104ea 0x328205cc0750191 0x9bc62c41258902 0xdd6187868a859f) (w 0xd9e1b3836d0961 0x322203c02b06ad 0x10362118abb0796 0xd5c20380d10551))) (q (q (w 0x127425084148553 0x2b6c0748376882b 0x211440343778656 0x58425481b704de) (w 0x340a4895b006e 0xe8e4ad83a2806f 0x2112107c00d041d 0x341f24429801a)) (q (w 0x1146006845087cb 0x3192240c00d0bfd 0x34672449d801a 0x12c60068c748943) (w 0x7aa17cc00d05f1 0x3405041eb801a 0x58600681608143 0xb20e6c00d0399))))) (q (q (q (q (w 0xfbc3ea400d801a 0x8162448204805b 0x66e0cd817d03a5 0x129c095827905f1) (w 0x148e561870485f3 0x1da2245c48b0c9d 0x12f2292c793176e 0x2745c8452791ee)) (q (w 0x13de26984f6813b 0x134c0da83470a31 0x12860da84a08a33 0x98619f82610995) (w 0xf7c01e835b0825 0x9d41d380830302 0x22b468a891a807b 0x322041c2670ad6))) (q (q (w 0x11f43de40fb81f6 0x9d647987ac8303 0xd6e49d82a30bf9 0x1dc0408cd5016d) (w 0x2e603b80b8874f 0x16ca1d3c3a70191 0x9e42aa8087032a 0x8ec28541958402)) (q (w 0x4ee09d87ca84f3 0x4ba1efc04b0165 0xec097c671132e 0x84c11983250827) (w 0xccc1a2883b067e 0x202c4bc84328a17 0x4ba219c32b109e 0x10cc3db803b18e2)))) (q (q (q (w 0xccc28583090606 0x12bc53e87b6825f 0x33c01d8635188e 0xa140988a6b01a2) (w 0x124430c4433825e 0x1141c744af8ae2 0xecc532450b80c6 0x10b42c184910d36)) (q (w 0xff442a827d151a 0x1246037809e8767 0x203401b87011642 0x1ed4026878b0846) (w 0xecc3b680b10a57 0x35a1d9c4330c4e 0xe740dc800f078e 0x5c029802f0f4a))) (q (q (w 0xff43dc807b0f1e 0x1edc5468487036a 0x324056803c802f 0x20340a48161090a) (w 0x1e3c38284231576 0x5c18583a9105a 0x189c42a8a8d090e 0xecc3db87ad0ee2)) (q (w 0x18c1c740178866 0xbcc546403d86da 0x1db203dc56b10aa 0x2c4313807b0a56) (w 0xde406803680f7 0x108c178806f0e0a 0x1edc546848707fa 0x35e3dc83c10f72)))))))) (q (q (q (q (q (q (w 0xd9c5ff86930469 0xbfc11986871542 0x2bfc1d488590186 0x119c06b830b04e6) (w 0xf43138855151a 0x1ec3db877107fa 0x1be200bc433002e 0x1d94691807b806e)) (q (w 0x18d4031876a8187 0x30c06680d1019e 0x100403d40c38932 0x12643b287970186) (w 0x121c1f4816080f7 0xd1c2698519049a 0x16443c881490fca 0x8f44c982530df2))) (q (q (w 0x1e641858859105a 0x189c3cd842d00f6 0x10cc3b28797036a 0x3fc102407b802e) (w 0xde01b84988187 0x1ee00b807b0f25 0x15ac56e80370df1 0x1ec423f40378f2e)) (q (w 0x1f742ed890309aa 0x1ad401b87990616 0x189c3cb856b085a 0x5c3b2879b00f6) (w 0x108c20f40178866 0x215430483e2806f 0x1ee43b8073151a 0x294c024c0490811)))) (q (q (q (w 0x3344f3834f10ce 0x1343c589431312 0xd7c151839881af 0xfc15680c903a2) (w 0x1cc21d842312a2 0x5864a180cf1166 0x35c0dcc0b10f69 0x5c0ce82670f6e)) (q (w 0x1e94003844c81af 0xff403d82030162 0x5c06b84ff06de 0x219c1b6895080f7) (w 0x33406789e7069e 0x3dc45989431312 0x1edc0dc804d0f16 0x1ee00b80d700f6))) (q (q (w 0x219c37f83c90091 0x42c06689e7069e 0x126402680731286 0x2b6c07281c28093) (w 0x1e44061876501af 0x189c4b88ba302d6 0x1e4c13486f904ce 0x1e6c3cb801700e6)) (q (w 0x30e03d87990932 0x189c0e280590c0d 0x13fc029832f0912 0x12643b280710df2) (w 0x30c07b81230f22 0x1ec3cb879b0f32 0x20340b04059802e 0x33c1d0879109a6))))) (q (q (q (q (w 0x1cc08588b31286 0xd22061c7650f26 0x1b435483970542 0x1e0c1ec811f037a) (w 0x33c1d080610186 0xb9445989430216 0x742036c0730bb6 0xa8c348863507be)) (q (w 0x30e27485fb0cea 0x39612b87af1909 0x1982036c06d0f2d 0x119c1b38b8506a6) (w 0x22cc4a180cf0186 0x80c48185db00e6 0xbf417280e500da 0x1e5c3cd80590bb6))) (q (q (w 0x5e00b807300f6 0x7e532801f0d39 0x32c202cc5110f55 0x228c08f8589019e) (w 0x10aa036c8b31286 0x1b1c547841b05fa 0x2e641148aa90f8a 0x32203dc36901da)) (q (w 0x33455240c3893e 0x48e1e2801681cb 0x2b655282ed0159 0x3a0b5c33306ed) (w 0xde40dcc22d082e 0x57c04a849f08de 0x41c17f80e30602 0x20436c41bd8296)))) (q (q (q (w 0x7ac31a82cf007e 0x6f406680d1019e 0x5ac3b1880d090a 0x10b40a580330dee) (w 0x48c3c7878d0f0e 0xd8c54d4123802e 0xd3c084886701c6 0x11845528b39019a)) (q (w 0x99c0ce41bd80e6 0x52c25d41238246 0x17b40cec62308c2 0x13c458487e48387) (w 0x1a4411a85910cee 0x21644bb82070fba 0xbf41858c9314f6 0x70c3c782038bb6))) (q (q (w 0x48e00b81230387 0x69c14488cf0a05 0x196c3328239085e 0x18c03584970ce2) (w 0x15ac086810705fe 0xbfa116c0e5040b 0x15ac116820b01ca 0xfdc2f5881e845b)) (q (w 0x144196855f07e2 0x8b6256822d00a3 0x434031806b02a1 0x55c10682aa82a3) (w 0x38c14d858682af 0x9bc19b81ad11d2 0x33c21781eb0216 0x13fc1028671019a)))))) (q (q (q (q (q (w 0x337a102c4ad00a2 0x1d8c37b82050416 0x1e340b580a515ba 0x48c2b58017045a) (w 0x141c001850882d7 0x55e10581568007 0x2bc3b882850809 0x534181895b017e)) (q (w 0x41c17f870500d6 0x128c27f8d23021a 0x1ee43c780e50f1e 0x2be091801702d6) (w 0x240205fc9510215 0x1184690845d07da 0x70c057416b8946 0x68428640af802e))) (q (q (w 0x15ac0ab41a186da 0x246c1fb854e82af 0x3cc18a826715c2 0x19d433b86370dae) (w 0x4240ab8761092e 0x15ac0d080f700e6 0x25c207bc4ad00a2 0x18d413380a51a0a)) (q (w 0x14407b80d1019e 0x1462b581a1095a 0x5c02881bd0f1d 0x22da028c0af0246) (w 0x333409240af882a 0x1e8c1e584d3068e 0xa0c2e0855f0fa6 0x3de3dc81b5054e)))) (q (q (q (w 0x333404a846f0371 0x3dc1808d6902be 0x52c406815d090a 0x1dbc3118d230e06) (w 0x10ec02c80170f96 0x18ba07bc05106b2 0x3da091c6651aaa 0x1bd43dc40f79286)) (q (w 0x1343dc4125809a 0x125c0418b6a8373 0x17142de82a70abe 0x183c0ab890f144a) (w 0x6e42b58cc707b2 0x20e02880f7024a 0x2d14217858f0721 0x1ad4338840708fe))) (q (q (w 0xc2c64982070d22 0x3de29f85390a82 0x3dc3d684f70f49 0x14dc29c828902c6) (w 0x76c43482a70556 0x3de0f784ad0616 0x97c46082370dd9 0x42407381230ce2)) (q (w 0x1cc1ba8ba915d2 0x1eea07bc1ef01ee 0x171c547860f145a 0xa9c29f871f0b8a) (w 0xda418581db10d2 0x5c256808301ee 0x33b4237408380a2 0xd1c21a8ccd01c2))))) (q (q (q (q (w 0x1322070c3cb09a6 0x3de1f683f707f2 0x49606780d10a1d 0x27b20abc0f70b41) (w 0x1e8c2f980e1076a 0x25c07b81570722 0x1c0c0ae8125062e 0xcc31183af0ede)) (q (w 0xd6402c814b1a1a 0x33c06880cd0876 0x5c0dc83d90106 0x414042403380a2) (w 0x331c51288c31542 0x6e401983690ad6 0xce04180d100a2 0x17cc35184530719))) (q (q (w 0xe3a070c2e5010b 0x159c5c2836507e2 0x3dc21786ba81ef 0xd4461f85dd08fe) (w 0xc2c47f853911be 0x1e944ab84f681ef 0x1c140a783af01ee 0x1c3d6830b105a)) (q (w 0x33400b84ad0406 0x20c01985ed019e 0x2d407040f780a2 0xf646638af90492) (w 0x30a05ac3690bb6 0x574009837d087a 0x1e944068623090a 0x1dc421d84ff0bda)))) (w 0x2d438284ad00f6 0x9c369118a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,72846230033291969760231464),(1,272377942098461814094416937000),(2,119989651124386389173518340),(3,1351806),(4,16980049972),(5,5111724357823105387131234514206844),(6,132503634845736),(7,14631420108),(8,127008962437172),(9,326708459317063381722631937377351963394052),(10,1085491219885859020),(11,16107962421),(12,139104395993303),(13,2576175538829316989266697464004652),(15,30830781600484577704583186),(17,59380405968901),(18,3390080793744088858916265813238012480088752133),(22,56631359037508),(23,14430085253),(24,1085495068914720932),(25,131949717758005),(26,68916446482411162749247630),(27,122060220711095),(28,14497235077),(29,450567),(30,6912868359),(32,14698602683),(33,69826572115990),(34,4764893191),(35,3726485526409218695188),(36,9335061363695100010537),(38,2072663),(39,15101255732),(40,131948979339317),(41,15369691269),(42,5838921769),(43,896320791733747847),(44,126458199507046),(45,68727664648261),(47,277324865150372321577427681284),(48,572025878998343733),(50,1220660),(51,463924641380319239),(54,563003285574164521),(56,125901665017873),(58,79723788034088),(59,79723788017704),(60,2069021205924277774537687931355140),(62,68726255394893),(63,507949),(65,131948979068948),(66,247615211898102175515302494212),(69,6912786479),(70,53332421566486),(72,314473646348316744244521140240),(73,1139536065151549495),(75,69825095983126),(77,1085485721589309585),(78,3579096240098109472786),(79,7933045760948537794568),(80,9335137995813104550033),(81,1040455773099253903),(82,8523726907),(84,4161200150),(85,567510184340676663),(86,8855477610604062761143),(87,125909182636182),(88,69827377766453),(89,1459221259547115524),(90,38388006967746292265140228),(91,1085487366695616552),(92,80274080735272),(93,6510272591),(95,3173083184954062454788),(96,3505268729207736336405),(99,314474553411792001817219809324),(100,9798992004),(101,968327251567452168),(105,3320765255824123011092),(106,10000425012),(107,571987392802922500),(108,1134989028707237940),(109,10000310324),(110,309518863434048459936100737077),(111,38388006891177951707627582),(114,15101255701),(119,47832917008403),(120,47832447131655),(122,100615448461398),(123,131948979470389),(125,100615448576132),(128,968374534258720808),(129,122609976574048),(135,2576145821316349534419402820206596),(137,572025878998401077),(142,8892344033168151609384),(143,5838807047),(144,125909048418501),(145,982955220793479184595938246662),(147,72845344517508942663163944),(149,8486488680434570231953),(151,1080919989353357352),(152,56628540252180),(153,3020234788),(154,4575229431127112106062),(155,68725987041367),(156,1085494519159013581),(157,4685909891718528278568),(158,1044962115666501687),(160,69822679687185),(161,882806693041438772),(162,572019281459019824),(163,572025879736918108),(168,270245117787734036),(169,4686036006255144190012),(170,138554573168781),(172,1013422626436186257),(173,8892344033167883149352),(174,140752589545617),(175,103363824894065),(176,4645231413119139335503660070543383),(179,2576175533691308446406931156402222),(181,123709487759368),(184,572013781216280623),(186,486444291670253573),(187,571986292485799942),(188,10773132750418941878276),(189,311998672964299872239903744040),(190,69825900978223),(191,95118829191208),(192,37782510950185111554211884),(193,1085494519158644776),(194,90718635196456),(195,125905154768936),(196,9298127387683134537768),(197,125905692565556),(198,125905155432500),(199,70126147164355527891656745),(200,1026915284114505769),(201,311994743623349229471994052612),(202,633898146455071686177347338385),(205,572013780679335944),(206,138554573070551),(208,60480052076551),(210,314474553042884124347197653014),(211,10846928735012546469894),(212,572013234279079976),(213,4612122919272182038572),(214,100617059360808),(215,96218475716648),(216,127005338427432),(217,100616522227752),(218,127005875298344),(219,539806844492081366047640395816),(220,8456732759),(221,1040455772629491847),(222,15101255721),(223,819750800901324841),(224,68727664525357),(226,12415574057),(227,20771459333908819869865572055300554793),(228,6913040431),(229,38388006967750691788636218),(230,1040453574210543748),(235,1139543211977138364),(236,31133566358615309953417220),(237,68726724927508),(238,558499686416859214),(239,139104396026081),(240,892973),(241,1085494519158989007),(242,125358352932996),(243,216057591799814),(244,68723168157737),(245,139099899068561),(246,1040435979809603719),(247,68723436593172),(248,8560118009300832780328),(249,12416630825),(250,828752501322260532),(251,8892312497518687715344),(255,220455974060076),(259,69827377463343),(260,572019281995743291),(263,12483674284),(268,38388006963242143821783062),(270,3691421737),(271,69827377815599),(273,572025879065714767),(275,8560329705973257527336),(276,463925193283657781),(277,138554371768461),(284,218256749535252),(286,69827377856572),(287,61026586763311),(288,255033179546553311831286497284),(289,56630687965263),(290,4686035997458245992508),(291,828762948495392820),(292,69827377602630),(293,77380144826407523153641512),(295,8523409190731657134287),(302,1135007169977425961),(304,222109872128017),(306,2029380564178276761604),(309,131949717749847),(311,97318524297256),(312,132503030849576),(313,8389042221),(314,1035897189366685737),(315,132503030833192),(316,499956190064197679),(317,132503030603816),(318,69826572460119),(319,572025879736934455),(320,4058747614811174461495),(326,572019281996062765),(327,14499402080404399087634),(328,12282388532),(329,12550823988),(330,103365100068916),(331,828762948428464278),(332,39880085425552397858322402579080093718),(334,69827377618952),(335,4685981961960171429943),(340,11953940561512599298098),(343,572025878663061551),(344,563017030140936269),(345,572025878662987793),(346,846777896961998900),(347,828760198978109492),(348,846774597487591476),(349,846777896022474804),(353,72846303851798961427906600),(354,4612077863484497764393),(356,6308945939),(357,8892312528305952981012),(358,463924643527835657),(360,6778568709),(366,101717106917416),(367,12416630837),(368,7583948841),(369,4686035973815725793288),(372,33539064520726),(373,8388976681),(375,1837537375027994711),(378,123709689618577),(379,572025879736582199),(380,72846267120461842346066065),(381,53332153065494),(392,4575067281746565644332),(393,102815344263220),(394,3557064723),(396,9335083923479846879284),(397,1139511322648936488),(398,16980090932),(400,4026867729),(408,572025875709927444),(409,3691421701),(410,6913040391),(412,314474553042879636692636508204),(414,572025879736934487),(416,132506789388328),(419,128108608659496),(421,132506789404712),(422,72846303851792363083071528),(428,139095066730549),(429,4612172462718655569941),(430,4612149919429133926421),(432,125358017388676),(435,3800434644936837996565),(440,1022420481855356980),(445,139100435152937),(447,117661570228358),(448,309517654360668408464068411462),(449,423386199232225349),(452,8560320698773867495464),(453,30225174866423560580292629),(457,191323345518685),(459,224306412503116),(461,8892362092100639424552),(463,4685981960860659916841),(465,9335137987017011503144),(466,56628540153892),(467,72843684256498013764108328),(469,68727060832333),(477,1819524076835143697),(478,1135039063399112893),(481,311994743918447590107106361362),(482,1843415),(485,127008962027560),(488,391843407372558341),(489,33551454891329966674599942),(491,123153624596567),(493,1031427681042202664),(494,9298203975265079189559),(496,828762946817654836),(498,12685000756),(499,140752589643984),(501,1085494518219399313),(505,1918646052142645919750),(509,110016861775403971802210345),(513,3689614556259667820550),(518,8523427208428700975144),(519,3173159765939943784452),(521,252557299467982552382476451844),(524,8449437548705657290792),(527,999917328870719671),(528,1751949738842415122),(530,47834259382294),(532,16980091054),(535,26642366473),(536,110621398472192531379216462),(538,1040457421293019176),(543,6493974569610130808872),(547,218259971039241),(548,314474552710833739215743172652),(549,1031444175865364628),(551,1085494518957334568),(552,139100905914420),(554,55528894382125),(555,9335137992516650319958),(556,7583809577),(557,666602572228517967),(559,508936447458426886),(564,53882311630898),(565,110621398517234025747955790),(569,623994625882498190455036559484),(570,126458937704550),(571,38085775508339036284182582),(572,9298194941127789568041),(576,101167016558644),(577,8388976657),(578,1080944184649654312),(581,314466089934844941142948429868),(582,1022418281489924148),(584,968389375115788305),(589,4649007398023202455628),(590,12819292332),(591,7305734894393895215144),(592,72846340961463739788476456),(594,1139543211977130039),(597,139103523487844),(599,572024230469443663),(600,140754468872366),(602,2576175541549953494720774559596584),(604,222108932603959),(606,125908712800453),(607,123709488234656),(609,31133455804254404632264708),(610,846774597219033140),(611,2576175538829280073252304631316526),(613,222109872152620),(614,68727060406313),(616,9445872508951669956775),(618,68725852823612),(620,1026874047126208553),(621,37782953708079925550268453),(622,14497234996),(626,222109872070697),(627,33854018585813373099032620),(628,68725651234869),(629,72846082454832482526281868),(630,33851730937318615227187209),(631,532352302668154298849913651252),(633,14429610036),(634,103366039732276),(635,1062976521021718568),(637,118206493655092),(638,56631426072583),(645,5368872967),(649,56629546967087),(650,69826572115985),(653,571986292485971986),(655,3320805789321354715177),(657,9664708630),(658,1035946118641090614),(659,9224403484878596325573),(660,2576168110887034289502884068704300),(663,47832446869511),(664,180229),(665,432396697558720590),(666,38388006886672702141603886),(673,14430011444),(689,33854018585804027250196524),(690,1135039063399170220),(691,68726255362056),(698,139102583701558),(702,38085258954455229361668140),(706,224858516987950),(709,563017030543646797),(715,1026936176379166772),(721,252556090025591047795347881988),(722,1416267481563153874216585487480240383430344748),(723,8892375605649576943782),(724,178676478173188),(726,34156176249234388490338350),(728,14698610836),(759,563009333827764284),(762,563017027187785773),(768,846777896961876020),(770,15053106167432971141196),(772,6510190600),(776,8412548518521824772136),(778,4575283472122811891761),(789,70126220757660545743331415),(790,216055242866692),(791,218254266122244),(793,213858904293420),(794,222652312633348),(795,3318039),(796,224851335888900),(798,3350799),(799,6510116881),(800,3252501),(802,33853944789827131569438764),(803,140754468692020),(805,3252503),(806,55528558764037),(807,3320765255823988736044),(808,17181941812),(813,3252517),(816,5369282601),(821,3350823),(822,216057927548972),(823,14646976032994075500562),(824,217707194990636),(825,103366442246196),(826,222105241501740),(827,224854020571180),(830,8892375604550803234868),(832,220458121805900),(833,218256749289476),(834,1130504672546816052),(835,4648863265240792809516),(836,950360687451996212),(839,29140413915141),(840,3318085),(842,572019281995685910),(844,3252551),(847,222657145061452),(848,1135030809477693494),(849,217709342736460),(850,1801492083522560018),(851,1837518131762454546),(852,224307217989731),(853,1134975282261442614),(854,33853944789819433645621292),(855,216060880781411),(856,14352134404479180718126),(857,463926289976598566),(862,1002769819828053696521164931116),(885,67706413686979588818468927),(890,69825901289527),(895,5369266217),(905,1139543212379906212),(908,1002769818758124531896023425045),(916,2751758353),(917,1035907085978312785),(921,12617777299),(930,68727060545581),(956,32989040254996),(957,68727060865041),(958,250093509938992619872183500836),(960,1787980734951243780),(970,69826370789398),(979,572025879736737840),(985,67627347927078),(991,69827377741886),(992,55528357437445),(994,56631157776406),(996,1071984270166614182),(997,5838921748),(998,563012083211083817),(1001,3726634149045816639508),(1003,16846094484),(1006,69827377725500),(1011,30240126828564),(1014,69827377872958),(1025,3557138452),(1028,1153060609002676412),(1029,8523276336),(1030,1499283),(1035,56631627382820),(1037,69825498669118),(1038,69826370822199),(1043,68723168157732),(1045,69822679760934),(1047,33854018585810625662386222),(1053,32989040255012),(1054,563012082606768164),(1057,34088551882790),(1062,69827377856604),(1065,8855464076159572877366),(1066,7584096348),(1070,68727664943149),(1075,4698177577),(1076,68725651185684),(1077,38387896282777701094899756),(1086,234199826416320516),(1093,1013422079700615318),(1094,1220630),(1095,30240126844950),(1098,1044961022799282309),(1099,3556835333),(1105,8389402701),(1106,10805559312),(1107,14094467093),(1109,55528894308390),(1110,572019281995980887),(1113,3557105669),(1114,120409141018772),(1115,123709958054038),(1118,508963389520404559),(1119,7583809553),(1120,3221561382),(1121,495452589698629654),(1122,7583875089),(1127,60480052568102),(1131,38387490413869084560539692),(1132,56630687858729),(1133,6912925715),(1134,33539064520742),(1135,563017031214735420),(1138,563012082606833700),(1140,8781474434586324025489),(1141,55531914207237),(1142,69825498636367),(1144,56630687752199),(1146,12684615735),(1147,137454054760658),(1148,10847149437785720930344),(1150,56630687973398),(1156,1085494519158849702),(1174,9261310487120478986302),(1175,572013783363805225),(1176,454896551270432809),(1182,62128917086216),(1184,31131979875570177766735876),(1185,335892),(1188,4685972948162437439538),(1189,139104060145843),(1192,3173083187703512612868),(1194,572018182081609791),(1195,7583793193),(1197,16980336855),(1199,19042574141505591390339090),(1202,4161200147),(1203,60480052568151),(1204,391851654649405462),(1208,3221561380),(1209,11073355817),(1211,8523849787),(1212,69822679752751),(1213,1153060607860932660),(1220,335894),(1222,69827176046639),(1224,563012082607079492),(1225,572025879736918076),(1227,30829748429675369062522886),(1229,441397847553171511),(1231,62870636662092568298848391),(1239,224855966539780),(1240,688378080897308045903734677522),(1242,234198726703366148),(1248,8389361723),(1249,69827176439887),(1251,59380540940324),(1252,56631426277455),(1256,55531578957860),(1257,968378385771675814),(1260,10846928735012546469897),(1261,37480832969669508069965873),(1262,69825297080375),(1263,8523595835),(1264,1459221260218761286),(1267,14430011540),(1268,14429618245),(1270,62129655382057),(1272,8523317307),(1279,55314923963834107286593544),(1285,572024229395554366),(1290,8523218991),(1301,13221019656),(1305,1783495277937418316),(1316,923341288442593425),(1321,6510207044),(1328,68726255534157),(1331,56631426293839),(1333,56628540227631),(1335,255033179546539802133392408580),(1337,14027382852),(1341,68727664902197),(1342,8523317303),(1350,7584096350),(1355,1085497268072390820),(1358,68726724976693),(1360,224853684822022),(1362,15101255828),(1364,47834259308599),(1370,69827377741879),(1373,1040453574143393927),(1374,9335137996365948010660),(1377,180241),(1378,572025878663061559),(1381,572025879736934462),(1385,69823015346224),(1388,69822679760918),(1389,69822679785494),(1393,68723033915428),(1394,8892253978219376681096),(1396,47831507435527),(1403,30829748465705265861550086),(1404,69825901322327),(1407,8389115957),(1415,88859848212345678522023942),(1418,423386197889835030),(1422,563000534513369133),(1425,828762948495523990),(1426,43981874462725),(1431,3320801288470640820242),(1432,572025879535558743),(1436,15101255876),(1438,68727664771117),(1440,69825498677335),(1441,15101255830),(1442,69826371084375),(1444,572017629976780822),(1445,38386900045993434027507756),(1449,6510329933),(1452,30829305680793252013326340),(1458,1134986279256858705),(1461,17531416839961858464342022),(1462,572017631654699070),(1474,432396697558696012),(1475,572024230469533775),(1476,15089900570890291265540),(1484,47832917008437),(1489,454892702644117512),(1490,1071984270166999175),(1491,47833453936695),(1492,47832447131668),(1495,828762947890700311),(1499,15101255863),(1507,123705863684112),(1510,68723436593188),(1512,68727664844845),(1513,69825498636343),(1520,15101255813),(1523,572024229798355023),(1524,310776963134562310),(1527,10773132750418941878293),(1530,69827176546359),(1531,4095641094161963606038),(1534,55528357437448),(1535,8389492795),(1538,26391030702085),(1541,29140078370836),(1551,1085497268072390852),(1556,222105577119788),(1557,549493036112060435),(1558,69827377356839),(1566,7231862348606625349765),(1569,18112131077400955559801738128393388038),(1571,222105442885678),(1578,8389115963),(1579,90716622331972),(1589,118478530806414892184436742),(1592,7583752239),(1598,1008906931979452512),(1602,572024230469156911),(1605,51132458631176),(1615,88255274419400942389723140),(1620,1139543211977072800),(1627,572024230469533743),(1638,1135007721545826428),(1639,9298240007364928602260),(1640,1040432131183337622),(1642,120407261872268),(1664,38387896242240906133602348),(1667,2250741493062791380996),(1670,69824827285557),(1680,15101255888),(1681,163857),(1687,1022421581367271574),(1691,140754468757692),(1699,3726512548007116963846),(1712,8523210793),(1719,62127776047141)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739389 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f4530838106b5 0x1ee1b484cf0a72 0xa64061c5a90165 0x53c03d801300e6) (w 0xda446280b50e0a 0x344067803301ee 0x5c2568083019a 0x13dc3b3401380a2)) (q (w 0x41406140338ed2 0x2b6c0718b4280a3 0x1ee00987b7002e 0x1ec3b684610159) (w 0x1ee00980170f52 0x1e843e982070f6d 0xaac29b816309ee 0x1ed418587a903b6))) (q (q (w 0x7b41bf4083809a 0x1e84141815d086a 0xeec2a385f50e02 0xc8c1db87190996) (w 0x44c3ee823d0c46 0xc2c3d484ad0bb6 0x2b63c5804d0f6a 0x1b0426d841b08fd)) (q (w 0xa1c5e68a9d09d2 0x2b0c02f8567135e 0x1eda05ac30b00de 0x20c097876d015a) (w 0x4c03d878b002e 0x13a436b83fa8107 0x2ea407882c51542 0x39c09186d2815b)))) (q (q (q (w 0x42402383b70a96 0x2ba44348c0b03b6 0x1c62023c0ad00e6 0xb8c11e84cb076e) (w 0x1edc18581130fba 0x1ed40418073008e 0x12b403d878b009a 0xbd203dc013002e)) (q (w 0x394691870112b6 0x67400980170f16 0x20e00980170f16 0x235c32785130fd9) (w 0x88c57c82490662 0x1122061c1ef06d2 0x2142e384e9163a 0x3442238b89170a))) (q (q (w 0x92406186a3072e 0x236c1b4822315f2 0x20c02687b50f6e 0x1ec0098017095a) (w 0x5e0d487928027 0x32a03dc3ff013d 0x29c3cc878d16ca 0x6a437c408380de)) (q (w 0x7c40cb882a810b 0x58c691808504f6 0x2161a582850fce 0xec405897916b1) (w 0x3a04fc2851056 0x27a065c95b024e 0xb7c04280d1019e 0xb2a00bc013002e))))) (q (q (q (q (w 0xfac065408592b6 0xd3c31f86f30292 0x1da404280cd13ce 0x5c3b287630ede) (w 0x128c23940178026 0x108c0eb824f1a42 0x1e32042c01308c2 0x23d4042409f894a)) (q (w 0x4c00b809f08ea 0x32e13d81f0810b 0x2143b180190edd 0x7da00bc013002e) (w 0x8c462340859a46 0x30a419f88430686 0x256c04280cf0c6a 0x1e9401d833308aa))) (q (q (w 0xa1400387b90e26 0x5c3b887ad0f1e 0x1cac24840178026 0x1e4c3d583a30dfa) (w 0x9dc25040858846 0x254418a81630586 0x174031806b01c6 0xd2c15e810d020e)) (q (w 0x42c207838c81c3 0x1a8c519843081e3 0xfd4078842f0dba 0x229c1a78a53003e) (w 0x163407080d1019e 0x1bac496401f857a 0x3c4a5860d005e 0x12844ad831f0ab2)))) (q (q (q (w 0x169c211801f01fe 0x7e042834b036a 0x21c0938cd5001d 0x3fc2508149019a) (w 0x7c041870301c2 0x2141a581b50b4e 0x1bda00fc0170026 0x10e4050834f0c7e)) (q (w 0x4c3c680e1019a 0x7c231878300b2 0x5c5db801f802e 0x229c2858d46805f) (w 0x34dc1a783ed0602 0x113c12585b90ba2 0x12c411782710b02 0x1e340ef86210f0a))) (q (q (w 0x7c23a834b005e 0x1741a6401f8026 0xbe691810d0e0a 0x18fc041c3a30e09) (w 0x1c01788a7069e 0x1e3c21187b90f36 0x2edc3c740858f5a 0x4c00b801f010a)) (q (w 0x7e09c800e802f 0x60c227820f0082 0x18aa020c1e309a6 0x16409d876f036a) (w 0x34343b740858876 0x21c66684a08143 0x104413d800b0102 0x96462340e18696)))))) (q (q (q (q (q (w 0x84426582610686 0x38c07584a10c6a 0x348c5618897019e 0x1c0a07bc34b00de) (w 0x1e6405080f701c2 0x1641a58359010a 0x1ee400b80130876 0x1da200bc01706b2)) (q (w 0x3c2042c017043a 0x28634880cf06ae 0x13944a188b30c12 0x146a070c4d700e6) (w 0x3de455816d062a 0x21415e80e10f3a 0x11d43c94085802e 0x2422042c08501c3))) (q (q (w 0x744433819706c6 0x1c4c60f8163069e 0x1d9a082c0730aa2 0x3de00b821d01ee) (w 0x22ac03988b30b45 0x284084c16d062a 0x13944a188b30c12 0x3dc02482bd00e6)) (q (w 0x21400b8013020a 0x28610e81088093 0x94c2c088e90ded 0x2e8c25884d10e52) (w 0x27c3c2876302da 0x12431081bd03be 0x5c0398013010a 0xfc01b81be8093)))) (q (q (q (w 0x1a642c083730242 0xfd435189090a2e 0x1bfc23283630792 0x63c1a784bd10ce) (w 0x78c269852100a6 0x1e343cc87ab0026 0x5a01bc0170092 0xaf4084403f84ba)) (q (w 0x5c01b87a3007e 0x1a3c06b40378092 0x1a8201fc76f050a 0x12401b803f057a) (w 0x2843d24037802e 0x1ee43d68013020a 0x5da01bc017006e 0xfe08f8943019e))) (q (q (w 0x10440ae83e7003d 0xdc01f8016803f 0xfe2e38078802f 0xdc1ac80170f71) (w 0xde1998412802f 0x136a024c061002d 0x28cc2354053965e 0x2c43b240618dba)) (q (w 0x29ca03cc0170092 0x89c35685bb09be 0x174c108827715c6 0x3fc4e984a10506) (w 0x1f741918537076e 0x44c196832714f6 0xd2c0da86250616 0x1e405887930f06))))) (q (q (q (q (w 0x176c2f680130b1a 0x30b40e94085802e 0x71a050c5db131a 0xc8c16a83b70506) (w 0xc9c53d81c50fba 0x176c07f830b0226 0x163400b80730142 0x1e405887830026)) (q (w 0x1bca03cc017010a 0x22dc20880e31586 0x1d8c00984a31a42 0xe32024c0790092) (w 0x137c2178d47008a 0xaac33886ad0512 0xedc1038331054e 0xc2c3ee85db14f6))) (q (q (w 0xf2c07a84a0808b 0x21aa042c34b0306 0x1b0423f839509aa 0x2143c28bd10cee) (w 0x2edc3c38113064e 0x29ec3ee8207076e 0x4c2c680490616 0x1e425680170bb6)) (q (w 0xc9c08486ac80f3 0x29ec08987dd076e 0x28402482bd0616 0x163403c807305c6) (w 0x12600b85db0026 0x132a03cc1ef0089 0xc9c022871904e6 0xc2c3ee83b70226)))) (q (q (q (w 0x12405885db14f6 0x11600b80130b1a 0xda024c06f00f5 0x84c57f83250652) (w 0xde1858827068a 0x12416180b90e09 0x1c250880d04ee 0x1e3c1a5842301fe)) (q (w 0x1e6c3d680370ee2 0x38c208852280f7 0x1e3c25188b71a42 0x34bc0b0407b80f6) (w 0x424191880d0f4a 0x3fc185833f1312 0x1e3c03d81e90ee2 0x5c009807b038a))) (q (q (w 0x2743c0407b808a 0x1a8c06880cf135e 0x228c0698085872e 0xc2c3c981370176) (w 0x1dc4042802e813b 0x4dc00380bb1146 0x4c04e879b006e 0xbe03d8045002e)) (q (w 0x2b0c0cb80cb0e09 0xaf4076888f05be 0xde03d80450026 0x100a042c0b90699) (w 0x33c075805f016a 0x348c5618483112e 0x2034042870500de 0x163400380370ee2))))))) (q (q (q (q (q (q (w 0x1eb41a584ad0616 0x11403d8017005e 0x2e94064402f8026 0x7c54b88950b3e) (w 0x24c201bc4d30a42 0xda01fc16d007e 0x1c143b887a5101a 0x1b43cd803f000e)) (q (w 0x11c06880cf0f5a 0x1cc1858321015a 0x5c022807b005e 0x37200bc0130b1a) (w 0x2a74274847b00a6 0x52017c287179a 0x11ec2fb40158816 0x228c36983670a96))) (q (q (w 0x1a0c3d9850d119e 0x29bc12081a3047e 0xde14280cf01a2 0xfbc016803d1885) (w 0x2a7427483b7005e 0x33c01b8307179a 0xf344f0402d850a 0x2a842838693072e)) (q (w 0x11f40b9806706ce 0x2c7441d85bd0bba 0xa14016830f0bea 0xc0c11c8670805b) (w 0x5c43f387790436 0x25241a1402f850a 0x327c13684cf119e 0x19b45b5865b0cf6)))) (q (q (q (w 0x5f450a40378ce2 0xa240628036807f 0x348c0a889510606 0x18c4018107005e) (w 0x163401f810d00d6 0x341a017c0170026 0x33c0688a7d0076 0x1a441ab4037807e)) (q (w 0x132c30480f103b2 0xd1419f84ed064e 0xdc01f80cf01a2 0xdb419a80b2808b) (w 0x19c43488635085e 0x1141818c47008f 0x11601f80cf01a2 0x2c3c284838712a9))) (q (q (w 0x18c0f38663034e 0x14c261810a80a7 0xd1410982a50b8a 0xdc022830900fe) (w 0x11601f80cf01a2 0x1a4431a836d0165 0x132c27681d900a7 0xcfc1a2832d064e)) (q (w 0x19e06780d100bf 0xfc023c0470ce9 0x344033803f8606 0x11c41b34067819e) (w 0xe141c386170772 0x276458781110a12 0x198c329810b0726 0x79c31789510d82))))) (q (q (q (q (w 0x1b606780d11542 0x171c036836d09f9 0x85c15285c10b8a 0x1fc1a281e10426) (w 0xc240fc81fb006e 0x1b6654800e806f 0xbc022803700cd 0xbe009858d002e)) (q (w 0xde10f8977008d 0x9cc03c80cf01a2 0x4c2c68017005e 0x9ec09580b6805f) (w 0x1743c780458e0a 0x13fc0988771021a 0xbc00b80131a46 0x1e6c02e816a808f))) (q (q (w 0x992022c04501fe 0x1761428a6b0076 0x1e3c21180490105 0x344067805d0ee2) (w 0x3943c740678f72 0x2fa033c0670f36 0x9cc0e4833509da 0x344016817b068a)) (q (w 0x5aa016c30b019e 0x3fc022879b00de 0xb41ae87710f1e 0x1634017804700ce) (w 0xb600b84ff0026 0x123c5a080bb0269 0x1162ba876e805f 0x3334064888b093d)))) (q (q (q (w 0x21c0408089093a 0x203413d84110016 0xf5c022804d0e06 0x10ec0618d23005e) (w 0x17a005c6f515f2 0x14447e403f807e 0x84c15289c70b8e 0xfc18481e1068a)) (q (w 0x2c1b480d111b6 0x197464f400b8b1a 0xb3431a85c5099e 0x41c08680eb00d6) (w 0xf0a01fc8db0f96 0x230c289841b1392 0x2e641148aa90f8a 0x11e46d836901da))) (q (q (w 0x106c1ea82790785 0x1f1447e88c30b86 0x31aa02fc8db06d2 0x17c075805103ce) (w 0x2c01f80d1008e 0x4c01683690b1a 0xb64a1800b802e 0x250433a88ab00a5)) (q (w 0xfe06780d100e6 0x4ca023c30313e1 0x11c01f805382ca 0x74a023c0730336) (w 0x1cc01f894104aa 0x1ac201fc0cf01a2 0xf40d0868d07de 0x182407889510552)))))) (q (q (q (q (q (w 0x1e6a01ec0731312 0x1e3c07f87a5015e 0xc0c1438931007a 0x1743b8803f03fa) (w 0x11c06780d10b1a 0x5c009802d00a6 0x2be428f402d8016 0x198412188d9075a)) (q (w 0x64c028403d86d2 0xf402f894301a2 0x23643308243075a 0x5c005802d06d2) (w 0x1692005c0130b1a 0xc9c1db85db1696 0x54c11e87dd040e 0x5e0ef878a8027))) (q (q (w 0x206c0e5801b1099 0x1812016c7ed0f7e 0x2924007403d88fa 0x16c425e403f916a) (w 0x1e9454b87ac808f 0x259c57c88d680a7 0x17e313865080bb 0x19e005831d0c19)) (q (w 0x13b440e85051455 0x25e4188882b0736 0x1fc4b282830ba6 0xcfc18082b91016) (w 0x61c3dc832b0b1a 0x1043d580650016 0x1eaa035c00b0f1a 0x83c0a4803f0376)))) (q (q (q (w 0xa4c38183a50192 0x5040b1818b031a 0x13cc15d82b506e2 0x7cc066833f0602) (w 0xaf4195806b1286 0x1ae00587b90f1a 0x4404d82f90895 0x1c0c03cc00b01fe)) (q (w 0x6244a18049019a 0x1e34211806b0ede 0x824188406b8016 0x2c1958a7d0352) (w 0x1ec0c4876e80f7 0x514133826304b6 0x1ac3da83fd151a 0x1ae005878d0f72))) (q (q (w 0x10ec02c8af9005d 0x10ec5e980450022 0xf0a017c00b00d6 0xca414088db011a) (w 0x3b417d8369174e 0xbe01787b880d7 0xbc3cc804f0f19 0x4f402c402f8016)) (q (w 0xbc21d83410dea 0x1641a3813c80ff 0x10ec03f87b50d2a 0x1fe3dc802f01da) (w 0xbc23c852107b9 0x43a040c07f057a 0xb1c2b882e90096 0x2b4c04b8ba712ca))))) (q (q (q (q (w 0xf44076832b0f2a 0x1ed43dc808384ce 0x1fe017807f0102 0xcfc08381b3175d) (w 0x106418080cd01b2 0x1fc02282dd07b6 0x206005802f0876 0xda4085802900a1)) (q (w 0x14603988d91286 0x11400880590102 0x135c017843b00fe 0x172c033402f8016) (w 0x61c2a88341157a 0x12b402f407f8016 0x189c4bd405f8016 0x17c02780818016))) (q (q (w 0x1fe017807f0016 0x9c40d780750001 0x174426e40018016 0x115c1a08abd08c6) (w 0xbc026807f030e 0xae2042c00b057a 0x19418e84dd0baa 0x12b4231809b8016)) (q (w 0x1304137899e813b 0x1ccc0af809b090a 0xc7432881eb0296 0x1e2c28a86f700ca) (w 0x1e0c3c7800b009a 0x2c0268187013a 0x21603f802f010a 0x6b419f8baf020d)))) (q (q (q (w 0x10641808451019a 0x21402282dd07b6 0x1fe005802f00fe 0x2c042c2bd06f5) (w 0x107c02b84fa8137 0x1274211835f0242 0xc642a1800b0522 0x2c1bd40578522)) (q (w 0x1fc4a180cd00ae 0x19a02bc00b005e 0x1fc4a180cd0fae 0x15c231802f0aa2) (w 0x19421c4067895a 0x118c039893d069e 0x1fc033878b095a 0x2c017804d00ae))) (q (q (w 0x1fc042802e80cf 0x25cc15c40858016 0xa440058065063a 0x5c1338085008a) (w 0x1fc02b80670f06 0x5e005802f009a 0xd1c27b83bd09f1 0x2c0c380170bda)) (q (w 0xacc62a8090805f 0x176c19583430382 0xd7c03b8c3c80af 0x65410780010192) (w 0x19427983130292 0x60058341030e 0x176c5f38057002d 0xfb45924067802e)))))))) (q (q (q (q (q (q (q (w 0x16e40378d23006e 0xc4c000800d0df2 0x7044b2856900ca 0x17b4312832b17ea) (w 0x13fc00b85db030e 0x19c3cb800b0682 0x1e0c5f3805680cf 0x15e00b85db00ce)) (q (w 0x1043cb40678352 0x19e02b80670f26 0x15c03381a90f05 0x282c25a834280af) (w 0x19e2ed832b0382 0x5c2f686250001 0x1c1402b87b70082 0x15c3cd84230092))) (q (q (w 0x2b0c5f48d2280df 0x1e3a03fc00b0c7e 0x6a202bc05700de 0x21600b806f84fe) (w 0xefc14a81030819 0xd1c27b802f0712 0x21413f879309a6 0x2c2c68017030e)) (q (w 0x2140378782810b 0x2a32042c057002e 0x276005885509de 0x10e424d83c7008d) (w 0x2a34451847b08c6 0x1e6c0328855013a 0x2c00b8057010a 0x1bd409e8792808f)))) (q (q (q (w 0x5c56287970682 0x18c00286a280af 0x228c05d810b0a62 0x16076808d00d6) (w 0x1e6c023801700ae 0x12e202bc04700ae 0x1094177869f0b0a 0x14c429789b5083a)) (q (w 0x41c63883ab0216 0x18e00580ed011a 0x21602b8047002e 0x11c3cd80ed0085) (w 0x19f2021c057010a 0x4b415c808f0ba6 0x244180801d014e 0x25dc405833f006e))) (q (q (w 0x7040c383410062 0x5c19589650bb6 0xc60a5800b00ca 0x2c01bc04f0f1d) (w 0x15e14184f4808f 0xc142b1823b0582 0x61c01881530602 0x2fd41ea832b0382)) (q (w 0x5c0238ab50bb6 0x10fc06440318016 0xc4027878a810b 0xf4a018c0430016) (w 0x704163828b06d6 0xcac5fa8ad912d2 0x23607685db0dea 0x9441b18323174d))))) (q (q (q (q (w 0x83c0d880990a3a 0x1eb400f85550b3e 0xc4c006870500a6 0xd040c384d700ca) (w 0x2ac0768ac30016 0x362568017011a 0x159414a82210109 0xbc1c483bf02aa)) (q (w 0x134c1a384f70796 0x1c04055814d0f52 0x61c2f68ac3011a 0x3400b80ed095a) (w 0x3602180310016 0x1aa435280570b91 0xc04182858503fe 0x21745658965190a))) (q (q (w 0x176c19582f7156a 0x2c00b818709ae 0xbc667401f808e 0x5c2f684d309ee) (w 0xbe0058065030e 0x234055814b0f5a 0x12b400f80170b1a 0x158a006c043001a)) (q (w 0x1eb43f68c55053a 0xe2c0cf8199057e 0xbac03989430216 0x14a455a401f8016) (w 0xc62ed8d6112ee 0xafc19f800703e9 0x250c08580cd0716 0x13fc175803100e6)))) (q (q (q (w 0x2c00b84d7003e 0x1944b982ba803f 0x7c13383450602 0x3415e81f30016) (w 0x2e1402d8c8a801b 0xec402d86fe803f 0x176c4268b3d0c8a 0x10e00583f28063)) (q (w 0x11ec33588f9105d 0x12cc05d82af007a 0x176c2478b310562 0x9244bb864e807b) (w 0xda4045822315f2 0x217423d801a80a7 0x6e2ed8855151a 0x1db2000c0410001))) (q (q (w 0xacc37980010036 0x17b431289771386 0x1dc43b185db0eca 0xf2000c017001a) (w 0x1dc400dc48f151a 0x3400080170eca 0x25dc24581aa8003 0xa7445182eb1ac2)) (q (w 0x1d94000877100e6 0x1d8a000c00d002e 0x34000800b009e 0x14c1868244807b) (w 0x1f2415c404195f2 0x8f40d885810602 0xcc0c18537041e 0xc4c00b84d70ed2)))))) (q (q (q (q (q (w 0x2c1a0818700ca 0xce00b876d0082 0x163419e802f0ed1 0x12b422d814b0066) (w 0x1dc40058065002e 0xbe000800d007a 0x176c039801f0061 0x1abc1478468803f)) (q (w 0x11ac43586db167a 0x2be424982c913be 0x1dc42ed845b003e 0x19400b84ad09ae) (w 0x50a018c00b0b1a 0x58c34286890a4e 0x7cc311897102ba 0x5c01785ed04ce))) (q (q (w 0x343b6800100ca 0x1db403886f30016 0xf4000802f0062 0x19420c4001801a) (w 0x26c2017c00b05ba 0x19c405e86410c96 0xbac6b089770216 0xc600580731286)) (q (w 0x1c12019c02f002e 0x19421180790092 0xcc3cd878f0016 0xcc01b800d0002) (w 0xce005800d0002 0x301418280bd1281 0x250c4ab810b1182 0x1eb43db8267099a)))) (q (q (q (w 0x5c03980330062 0x34000802f0022 0x25dc57b40338016 0x10c3d68c050462) (w 0x144073800b136a 0x250c08f82eb0216 0xcc26b801100e6 0x5c000800d005e)) (q (w 0x1a408640018016 0x4600582b6801b 0xae200bc00b0569 0x2c15d402f8016) (w 0xde00580648067 0x36a01ec00b01a9 0x2c0bc40418016 0x1460058290809f))) (q (q (w 0xf8202bc00b0639 0x2c1f240658016 0x1c6005824680d3 0x13ca03cc00b0919) (w 0x2c33740858016 0x23e00585968117 0xc4204cc00b12bd 0x2c4da40a18016)) (q (w 0x2b6005887c814f 0x1202057c00b09b1 0x2c30840b18016 0x2d600586008167) (w 0x19ca05dc00b0c8d 0x2c34240bf8016 0x31600585428187 0x22065c00b0d11))))) (q (q (q (q (w 0x2c0c240098016 0x34600582dc819f 0xc6a069c00b02fd 0x2c5f740d58016) (w 0x366005810081af 0x139a005c00b0989 0x1efc3f68305061a 0x58c01740db82a6)) (q (w 0x1784233861c81bb 0x37e19580de81cb 0x2da03bc07702b5 0x25403a813f0232) (w 0x266a03ac14901fa 0x133c53389dd0182 0x6a4050810d0c12 0x85403387a309da))) (q (q (w 0xd0c19f896512f2 0x256000832b015e 0x2de000863f0df5 0x13844ed8615096d) (w 0x282c0d48501016e 0x2842f188dd103a 0xcfc4bc881b042a 0xd3c19580af1016)) (q (w 0x31404781490002 0x42f6842300ae 0x1af42654095812a 0xacc0488343065a) (w 0x228c4bb8bd11386 0x18fc37940918bb6 0x314047834f0292 0x1dbc000842300ae)))) (q (q (q (w 0x2bc04a87670122 0x1af433a40958002 0x9434040b79146 0x1a9433c863d0c72) (w 0x405784210d4e 0x266c26781a8804b 0x178c4ee89c3004a 0x206c07482150142)) (q (w 0x2a419f896512f2 0x1e1419580670686 0x405780950ec6 0x32455d80e0804b) (w 0xa4243801d102e 0x2144ee80ad004e 0x26c27680a1021a 0x25e44b284230f32))) (q (q (w 0x3a41a1833f042a 0x43c8832b0152 0x43401388168053 0x133c47584ed06aa) (w 0x19d41ea86350ac6 0xa44bb8ab50fda 0x2a44bc821501d2 0xcac4b28343067e)) (q (w 0x23a013c0010f22 0xe9a014c00100ae 0x19e042803700ea 0x943b280270f05) (w 0x2fc05a80c8804b 0x1d64bb80b6804f 0x34c18080370065 0xb5414b8323067e))))))) (q (q (q (q (q (q (w 0x2bc068807180e2 0x256000805101fe 0x4602080cf0021 0x9a020c0950049) (w 0xb640d681b30852 0x34402880d5093a 0x9c048878c804f 0x2bc068801101ea)) (q (w 0x9402880410f0a 0x3e403240418002 0x36400880c9007a 0x1be201ec05101a2) (w 0x644394820103d6 0x334180802f02c6 0x334421440658002 0xcd40b18525005e))) (q (q (w 0x18dc0cb80f303a2 0x19419f84cb0dd6 0x2ff406682bd00a2 0x1cc08580bd01c6) (w 0x43c187911286 0x744f480f080cb 0x2f406682bd00ca 0x1e0c4a180730216)) (q (w 0x7401886aa803b 0xaf40208783007a 0x2ffc016401d804a 0x1ea012c5390e8a) (w 0x1d43b7402d80de 0x98c12d802d00be 0x2bc1fe8a8d028a 0xb6000801d0b1a)))) (q (q (q (w 0x176c46f8301011d 0x1be404087990292 0x1e0c1958423117e 0x163401687910eca) (w 0x27fa016c001003a 0x1441a1807301fe 0xb401e8267007a 0xcb40c0403d803a)) (q (w 0x51c42e8977095e 0x9c3c685db004a 0x2bc068801101ea 0x14401e87850f06) (w 0x76000801d005a 0x72012c0d3041d 0x6b4591402797a6 0x3334038402d81a2))) (q (q (w 0x344028804d0022 0x74013843b008a 0x9c00d801c807b 0x1acc04c401b807a) (w 0x2d1423484450a0a 0x133c247841b1036 0x158c3e0862e804f 0x17845a2802700c2)) (q (w 0x23b45a08b5303ba 0x358408f82c913be 0x134000848f0f46 0x9e00d801d17a6) (w 0xac415782eb018d 0x6c00e848f0bb6 0x12ac3d1401b804e 0x9f400d40278002))))) (q (q (q (q (w 0xf5c00e401b803a 0x2fdc10c403d8036 0x3b4195879512d2 0x7400d87910083) (w 0x31f4038405f8002 0x6c02880d10022 0x172420d877c80c3 0x18d4045816f0c9a)) (q (w 0x1074615810680cb 0x133c111806501ce 0x35843388675023e 0x25dc3c885db17a2) (w 0x196000801d0036 0x32037c0e71311 0x1bc31a800d8086 0x47c33a806515ee))) (q (q (w 0x1d944bb80611ac2 0x176c3c88bd100be 0x400e801b007a 0x26442e28ad880bf) (w 0x25c17484c700b6 0x32dc4c98b8701da 0x1e4402f801d0a72 0x401e85db0036)) (q (w 0x73c08f8af680b7 0x1942668bff02c6 0x144030802f04ce 0xdc180805b0eca) (w 0x176c00e8993196e 0x1e4401e805f0a72 0x6400dc0010036 0x1e8c00087a10f0a)))) (q (q (q (w 0x10ec01340198002 0xf1400d40198032 0x6c1e28784803b 0xa2c2b1403d8002) (w 0x2b6424a823b0a0a 0x2e9c5fa81c1058e 0x176c19580ed156a 0xb202dc019007a)) (q (w 0x44058880d01f6 0x1d9c059801180a2 0xce400f402d8002 0xbac029801308b6) (w 0x12b402d8037005a 0x6600c803d0036 0x6a00fc14b00d9 0x315a01ec01d013e))) (q (q (w 0xa0c31a802f06aa 0x270418085c90cea 0x39426a846d01d2 0x87c2c580df034a) (w 0x1efc00d84ad099e 0xcac0e08965006e 0x202a029c0190bb6 0x176c19580db131a)) (q (w 0x7a01ec03d00a6 0x188402b80bb1012 0x7e00e878d0036 0xc4029c0d10021) (w 0x7401e8763003e 0x7c00e878a803f 0x128c01c81cc803f 0x4a2018c4610846)))))) (q (q (q (q (q (w 0x1a4107800f0236 0x21c2da85810afe 0xd2c08e8ae50456 0x40a7827b0822) (w 0x1641a5813c801f 0x2d241638ba70a0a 0x10ec02280ed0656 0x64020801e8073)) (q (w 0x2be40b38d00807b 0x6c256858b043e 0x642ed8bd1003e 0xbc22780248083) (w 0x4a42ea85d1022e 0x4c3b48301011e 0xdc0a5845b0082 0x176c5e8801f0036))) (q (q (w 0x4e01e80010032 0x96068801f0072 0xe600f80110071 0x9401c80110025) (w 0x236c47580a68023 0x6408f84cf1286 0x110c4ef4013803e 0x2b402182d115ee)) (q (w 0x1cc0858bfd01ce 0x358408f82bd1286 0x4e009801f0032 0x1b6c2a481750c59) (w 0xa2c41785790ac6 0xf3c025823b0b8a 0x2c5456c8097058e 0xcac4b28ba70f2a)))) (q (q (q (w 0x4c02280ed125e 0x4e00f80190876 0x7c2ed858b00b9 0x3431740258032) (w 0x47c3388af700de 0x35844bb8025001b 0x7c00c85db17a2 0x17540474019807a)) (q (w 0x4400c8012804b 0xbc11281908023 0x401b812d0016 0x1a401280b08017) (w 0x175400540138002 0x14c3b64025811e 0x7c1358019007a 0x404940118022))) (q (q (w 0xa3405280028033 0x442b584cf0392 0x6c00c878c8007 0x35c086401f803a) (w 0x274432b804f0042 0xc14186864f0c66 0x8f423385730ae2 0xcac3df87ed109a)) (q (w 0x1e14008801f0a72 0x6a00fc001003a 0x119c29940198032 0x1efc3d3814713da) (w 0x99c00c878d0a72 0x12b43b1832b003e 0x743c280110036 0x223400b40198002))))) (q (q (q (q (w 0xc8c071833f0602 0x5e0da82d305ae 0x743c280030f0e 0x640688051057a) (w 0x52c005401d8002 0x14400d83450602 0x4400e82670032 0x18cc32b804e8017)) (q (w 0x15ac14f800a8033 0x16b41cf401d8022 0xc45e88ad014a 0x442b580270392) (w 0xe005843b003a 0x2c008857116d9 0x2d642d68174803b 0x15cc2e2828b132e))) (q (q (w 0x1e5456c82c70096 0xc0768ba7012e 0x9c008801d01de 0x20c195800b0876) (w 0x5a00ec0110016 0x74022805101a2 0x2c21d800300b2 0x185c164845e8007)) (q (w 0x99c1a1811f0b32 0xc0058011003a 0x2d2c1648634802f 0x5c29e853b0996) (w 0xd0c173864d023e 0x446b0826712ae 0xc005843b004e 0xc046800a8007)))) (q (q (q (w 0x5e008832b08b2 0x1dec379815d007d 0x8f418080370296 0x6c00b876710a6) (w 0x17b4008858d0c46 0xb200bc0010006 0x167200dc017057a 0x14d43df833b0706)) (q (w 0x239427189d10b86 0xc29c85db196e 0x6200ec0110016 0xcc066810d0046) (w 0xc3465b801d02c6 0x213411e8301060a 0x44068801b0a72 0x6e00b80030bb6))) (q (q (w 0xc146b0833d0019 0x6c13384cd068a 0x2c0088017057a 0x43d240038006) (w 0x1fc452400b8006 0xcd4006c0030052 0x2f1c25f40118846 0x2ce406681e51a46)) (q (w 0x443cd8aa517c2 0xc3c780010006 0x41a008c0030f72 0xda446d82d1014e) (w 0x10ec02288f101da 0x6da008c00b0022 0x52403384a70952 0x27438287b704f6))))))))) (q (q (q (q (q (w 0x1e3c00bc003010a 0x2c008833500fe 0xc023401b8006 0x6e001801b0f36) (w 0x76001806300d5 0x17f42ee807d1709 0x64186885d1ade 0x2aa00cc53917fe)) (q (w 0xc3b88003003a 0x46029801b0022 0xc43cd803b0019 0x443d6878f0846) (w 0x12400b400d8006 0x443d680310f36 0x1ee4001878f0846 0xc3b88003001a))) (q (q (w 0xc0318004801b 0xac2128018800b 0x20f42f7822f0b7e 0xfc180806911be) (w 0x1edc311853902ba 0x5343d2804d0f72 0x4001879b006e 0x10dc0ac8360802f)) (q (w 0x3c05c8427022a 0x443d68037002e 0xc000879b009a 0x143cd801700ee) (w 0x3b43dc8ac30e0a 0xc3b8800d009a 0x154057400580a6 0x1400187710f36)))) (q (q (q (w 0x3344034400d8002 0x38c23b802f0f5a 0x43408587b9019a 0x14415e87a5009a) (w 0x1400180af00e6 0x1c3cd800d0002 0x4012400d8006 0x224275400f800a)) (q (w 0x28c3828015006a 0x4c180832111ee 0x32c0618079086e 0xf140a5800f04ea) (w 0x1dc40f98047006e 0x3e00280030002 0x136c26f844110cd 0x270416d819703a2))) (q (q (w 0x1e3c0dc868717fe 0xc8c12a8099154a 0xcfc1a280e3017a 0xbc180810b17fa) (w 0x1e94039810d019a 0xc0028051057a 0x34003800f0002 0x600187b70006)) (q (w 0x140f980090f71 0x15f43e640078006 0x67c0cc8bff05c2 0x1dc40ea81d302d2) (w 0xc29c807304ce 0x4003800b000a 0x33418080dc8007 0x1cc4a1834503aa))))) (w 0x140288267000a 0x10006 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  intro h12 h14 h15 h16 h28 h32 h33 h36 h44 h52 h53 h58 h59 h60 h64 h76 h78 h79 h96 h100 h106 h110 h122 h123 h127 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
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
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2739389 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1060 85),(R u36 Z2030 36),Z3188⟩,⟨(R u78 Z284 78),(R Z1232 u96 96),(R (R Z2352 u14 14) u42 42),Z3557⟩,⟨Z558,Z1500,Z2607,Z3914⟩,⟨Z921,(R Z1814 u100 100),Z2839,(R Z4102 u127 127)⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1106 85),(R (R Z2086 u33 33) u42 42),Z3304⟩,⟨(R u79 Z344 79),Z1296,Z2413,Z3663⟩,⟨(R u78 Z703 78),(R Z1548 u96 96),Z2674,Z4002⟩,⟨Z946,(R u101 Z1894 101),Z2888,Z4144⟩⟩,⟨⟨(R u1 Z90 1),(R Z1154 u151 151),Z2185,Z3415⟩,⟨(R u1 Z415 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2478,Z3749⟩,⟨(R u79 Z773 79),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2768,Z4026⟩,⟨Z984,(R u101 Z1938 101),(R u57 Z2925 57),Z984⟩⟩,⟨⟨(R u12 Z149 12),(R u32 Z1196 32),(R u106 Z2250 106),Z3498⟩,⟨(R u106 Z505 106),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3824⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1761 u100 100),Z2799,Z4052⟩,⟨Z1028,(R u101 Z1995 101),(R u57 Z3117 57),Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1068 85),Z2047,(R Z3206 u122 122)⟩,⟨(R u78 Z288 78),(R u57 Z1245 57),Z2383,Z3612⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u32 Z1511 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3982⟩,⟨Z925,(R u36 Z1831 36),(R Z2856 u127 127),Z4128⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1111 85),(R u121 Z2102 121),Z3317⟩,⟨(R (R Z375 u16 16) u136 136),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2426 79),Z3670⟩,⟨(R (R u78 Z720 78) u110 110),(R u32 Z1558 32),(R (R Z2697 u100 100) u124 124),Z4008⟩,⟨Z959,(R u101 (R Z1904 u69 69) 101),Z2900,Z4150⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1167 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3422⟩,⟨(R u65 Z434 65),Z1368,(R Z2485 u110 110),Z3756⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 (R u65 Z1698 65) 101),Z2772,Z4032⟩,⟨Z992,(R u37 Z1959 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z992⟩⟩,⟨⟨(R u12 Z155 12),Z1201,(R u37 Z2281 37),Z3505⟩,⟨(R u12 Z520 12),(R u21 Z1452 21),(R (R Z2566 u58 58) u178 178),Z3868⟩,⟨Z896,(R u36 Z1773 36),Z2806,Z4058⟩,⟨Z1032,(R u101 Z2000 101),(R u121 Z3150 121),Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1076,Z2057,Z3225⟩,⟨Z300,(R u121 Z1265 121),Z2390,Z3639⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1525 u14 14),Z2627,Z3986⟩,⟨Z932,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2863,Z4133⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1130 21),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3322⟩,⟨Z401,Z1328,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3701⟩,⟨(R u79 Z757 79),Z1571,(R u101 (R u85 Z2742 85) 101),Z4014⟩,⟨Z969,(R u37 Z1908 37),Z2906,Z4159⟩⟩,⟨⟨(R u65 Z126 65),Z1180,Z2205,Z3430⟩,⟨(R u12 Z473 12),Z1384,(R (R Z2511 u33 33) u53 53),Z3810⟩,⟨Z830,(R u36 Z1724 36),Z2790,Z4040⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1970 37),(R u121 Z2942 121),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z160 36),Z1215,(R Z2299 u173 173),Z3521⟩,⟨Z532,(R u85 Z1475 85),Z2583,Z3901⟩,⟨Z900,Z1785,Z2814,(R Z4064 u127 127)⟩,⟨Z1037,(R u36 Z2017 36),Z3167,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1080 21),Z2064,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z334 79),(R u121 Z1277 121),(R Z2406 u15 15),Z3645⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z1543 78),(R Z2642 u123 123),Z3998⟩,⟨Z941,(R u101 Z1889 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4139⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1141 21),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3327⟩,⟨Z405,(R Z1339 u122 122),Z2466,Z3743⟩,⟨(R u79 Z764 79),(R (R Z1601 u96 96) u127 127),Z2764,Z4018⟩,⟨Z980,(R Z1931 u166 166),Z2910,(R Z4167 u127 127)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1190 32),(R Z2219 u123 123),Z3489⟩,⟨(R u106 Z495 106),(R Z1392 u123 123),Z2547,Z3818⟩,⟨(R u21 (R u1 Z849 1) 21),(R u106 Z1755 106),Z2794,Z4045⟩,⟨Z1017,(R Z1983 u167 167),Z3105,Z1017⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1224,(R Z2325 u110 110),Z3545⟩,⟨Z554,(R u85 Z1488 85),(R Z2591 u122 122),Z3909⟩,⟨Z904,Z1810,(R Z2829 u53 53),Z4090⟩,⟨(R u21 Z1044 21),Z2025,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1044 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1064 85),Z2035,Z3193⟩,⟨Z285,Z1235,(R (R Z2354 u14 14) u42 42),Z3598⟩,⟨(R Z562 u76 76),(R u32 Z1501 32),Z2610,Z3916⟩,⟨Z922,(R u36 Z1819 36),Z2842,Z4124⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1107 85),(R u121 (R u106 Z2093 106) 121),(R (R (R Z3312 u96 96) u124 124) u127 127)⟩,⟨(R u79 Z346 79),Z1305,(R u79 Z2415 79),Z3665⟩,⟨(R u78 Z705 78),Z1553,Z2677,Z4003⟩,⟨Z954,(R u101 Z1895 101),Z2889,Z4146⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1156 85),Z2188,Z3417⟩,⟨(R u1 Z420 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2481,Z3752⟩,⟨(R u79 Z774 79),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2769,Z4027⟩,⟨Z985,(R u101 Z1941 101),(R u57 Z2926 57),Z985⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u32 Z1197 32),(R (R (R Z2274 u76 76) u100 100) u124 124),Z3500⟩,⟨Z512,(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3825⟩,⟨Z883,Z1765,Z2802,Z4055⟩,⟨Z1029,(R u101 Z1996 101),(R u57 Z3118 57),Z1029⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1069 85),Z2051,(R (R Z3207 u110 110) u122 122)⟩,⟨(R u78 Z290 78),(R u57 Z1248 57),Z2385,Z3613⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u32 Z1513 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3983⟩,⟨Z927,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z2858 u127 127),Z4129⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1112 85),(R u121 Z2106 121),Z3318⟩,⟨(R (R Z378 u16 16) u136 136),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2429 u127 127),Z3690⟩,⟨(R (R u78 Z721 78) u110 110),(R u32 Z1560 32),(R (R Z2698 u100 100) u124 124),Z4009⟩,⟨Z962,Z1905,Z2901,Z4152⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1168 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3425⟩,⟨Z455,Z1369,Z2486,Z3767⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 (R u65 Z1703 65) 101),(R Z2776 u53 53),(R Z4033 u127 127)⟩,⟨Z995,(R u37 Z1960 37),(R u121 Z2939 121),Z995⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u32 Z1202 32),(R u37 Z2284 37),Z3506⟩,⟨(R u12 Z521 12),(R u21 Z1456 21),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3898⟩,⟨Z897,(R u36 Z1774 36),Z2811,Z4060⟩,⟨Z1033,Z2009,(R Z3155 u127 127),Z1033⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1077 21),(R Z2058 u100 100),Z3226⟩,⟨(R (R Z326 u5 5) u15 15),(R u121 Z1268 121),Z2394,Z3641⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u78 Z1532 78),Z2630,Z3990⟩,⟨Z933,(R u37 Z1875 37),Z2869,Z4134⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1131 21),(R (R (R u106 Z2166 106) u110 110) u122 122),Z3323⟩,⟨Z402,(R Z1336 u122 122),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3703⟩,⟨(R u79 Z759 79),(R Z1579 u15 15),(R u101 (R u85 Z2745 85) 101),(R Z4015 u127 127)⟩,⟨Z970,(R u37 Z1910 37),Z2907,(R Z4161 u127 127)⟩⟩,⟨⟨(R u65 Z127 65),Z1182,Z2207,Z3445⟩,⟨(R (R Z484 u14 14) u42 42),(R Z1389 u123 123),(R u121 Z2516 121),Z3813⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1725 36),Z2791,Z4041⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1971 37),(R u121 Z2943 121),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1218,(R u101 Z2316 101),Z3522⟩,⟨(R Z538 u15 15),(R u85 Z1481 85),Z2586,Z3902⟩,⟨Z901,(R Z1791 u33 33),Z2815,Z4084⟩,⟨Z1038,Z2019,Z3168,Z1038⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1081 21),(R u57 Z2076 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z335 79),(R u121 Z1280 121),(R Z2408 u15 15),Z3649⟩,⟨(R u78 Z654 78),Z1544,(R Z2644 u123 123),Z3999⟩,⟨Z943,(R u101 Z1890 101),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4140 u127 127)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1142 21),Z2170,Z3328⟩,⟨Z406,(R Z1340 u122 122),Z2467,Z3745⟩,⟨(R u79 Z766 79),(R u32 Z1608 32),Z2765,Z4021⟩,⟨Z981,(R u101 Z1932 101),Z2911,Z981⟩⟩,⟨⟨Z139,(R u32 Z1191 32),(R Z2220 u123 123),Z3491⟩,⟨(R u78 Z502 78),(R Z1393 u123 123),Z2548,Z3820⟩,⟨(R u85 (R u65 Z862 65) 85),(R u106 Z1756 106),Z2796,Z4046⟩,⟨Z1018,(R u101 Z1985 101),(R u57 Z3106 57),Z1018⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1227,Z2332,Z3546⟩,⟨(R u79 Z555 79),(R u85 Z1490 85),(R Z2592 u122 122),Z3910⟩,⟨Z906,Z1811,(R Z2830 u53 53),Z4094⟩,⟨(R u21 Z1046 21),Z2026,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1046 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1065 85),Z2045,Z3199⟩,⟨Z286,(R u57 Z1239 57),(R (R Z2355 u14 14) u42 42),Z3608⟩,⟨(R u12 Z567 12),(R u32 Z1504 32),Z2613,(R Z3917 u127 127)⟩,⟨Z923,(R u36 Z1822 36),Z2851,Z4125⟩⟩,⟨⟨(R u1 Z40 1),(R u85 Z1108 85),(R u121 (R u106 Z2096 106) 121),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩,⟨(R Z349 u69 69),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2417 79),Z3666⟩,⟨(R u78 Z709 78),(R u32 Z1554 32),Z2680,Z4004⟩,⟨Z956,(R u101 Z1896 101),Z2896,(R Z4147 u127 127)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1159 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3418⟩,⟨(R u1 Z421 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2483 u110 110),Z3753⟩,⟨(R u79 Z775 79),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2770,Z4029⟩,⟨Z989,(R Z1957 u110 110),(R u57 Z2927 57),Z989⟩⟩,⟨⟨(R u36 Z151 36),(R u32 Z1199 32),Z2276,Z3501⟩,⟨(R u12 Z515 12),Z1447,(R (R Z2564 u52 52) u178 178),Z3854⟩,⟨Z894,(R u36 Z1770 36),Z2803,Z4056⟩,⟨Z1030,(R u101 Z1997 101),(R u121 Z3137 121),Z1030⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1073 85),Z2052,(R (R Z3209 u110 110) u122 122)⟩,⟨(R u78 Z293 78),(R u57 Z1251 57),Z2387,Z3632⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u32 Z1515 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3984⟩,⟨Z929,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2859,Z4131⟩⟩,⟨⟨(R u65 Z63 65),Z1128,(R u106 Z2147 106),Z3319⟩,⟨(R (R Z379 u16 16) u136 136),Z1319,Z2435,Z3694⟩,⟨(R (R u78 Z723 78) u110 110),(R u32 Z1562 32),(R (R Z2699 u100 100) u124 124),Z4010⟩,⟨Z967,(R u37 Z1906 37),Z2903,(R Z4153 u127 127)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1170 85),Z2201,Z3427⟩,⟨Z459,Z1372,Z2488,Z3773⟩,⟨(R u79 Z812 79),(R u101 (R u65 Z1704 65) 101),(R Z2777 u53 53),Z4034⟩,⟨Z1001,(R u37 Z1961 37),(R u121 Z2940 121),Z1001⟩⟩,⟨⟨(R u12 Z158 12),Z1205,(R u37 Z2287 37),Z3517⟩,⟨(R u12 Z522 12),(R u21 Z1458 21),Z2577,Z3899⟩,⟨Z898,(R u36 Z1775 36),Z2812,Z4061⟩,⟨Z1035,Z2011,Z3158,Z1035⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1078 21),(R Z2059 u100 100),Z3227⟩,⟨(R u79 Z331 79),(R u121 Z1271 121),Z2399,Z3642⟩,⟨(R u79 (R u78 Z645 78) 79),Z1533,Z2639,Z3992⟩,⟨Z934,(R u37 Z1879 37),Z2875,Z4136⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1133 21),(R (R u106 Z2167 106) u122 122),Z3325⟩,⟨Z403,(R Z1337 u122 122),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3706⟩,⟨(R u79 Z761 79),(R u79 Z1591 79),(R u101 (R u85 Z2746 85) 101),(R Z4016 u127 127)⟩,⟨Z971,(R u37 Z1911 37),Z2908,Z4163⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1187 32),Z2214,Z3447⟩,⟨(R u78 Z491 78),(R Z1390 u123 123),Z2537,Z3816⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1728 36),Z2792,Z4042⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1972 37),(R u121 Z2944 121),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z173,Z1220,(R u101 Z2317 101),Z3524⟩,⟨(R u79 Z550 79),(R u85 Z1482 85),(R Z2588 u122 122),Z3905⟩,⟨Z902,Z1808,Z2823,Z4086⟩,⟨Z1039,(R u36 Z2022 36),Z3178,Z1039⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1083 21),(R u57 Z2080 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z336,Z1288,Z2409,Z3651⟩,⟨(R u79 Z656 79),(R u78 Z1545 78),(R Z2645 u123 123),Z4000⟩,⟨Z944,(R u101 Z1891 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4141⟩⟩,⟨⟨Z87,(R u21 Z1143 21),Z2181,Z3390⟩,⟨(R u1 Z408 1),Z1341,Z2468,Z3746⟩,⟨(R u79 Z771 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2766,Z4024⟩,⟨Z982,(R u101 Z1934 101),(R u57 Z2923 57),Z982⟩⟩,⟨⟨Z141,(R u32 Z1193 32),(R Z2221 u123 123),Z3495⟩,⟨(R u106 (R u78 Z503 78) 106),Z1422,Z2551,Z3821⟩,⟨(R u85 (R u65 Z868 65) 85),Z1757,Z2797,Z4048⟩,⟨Z1022,(R u101 Z1987 101),(R u57 Z3111 57),Z1022⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z1229 u96 96),Z2343,Z3551⟩,⟨(R u79 Z556 79),(R u85 Z1493 85),(R Z2593 u122 122),Z3911⟩,⟨Z908,(R Z1812 u100 100),(R Z2832 u53 53),Z4096⟩,⟨(R u21 Z1050 21),(R u36 Z2028 36),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1050 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1066 85),Z2046,(R (R Z3205 u110 110) u122 122)⟩,⟨(R u78 Z287 78),(R u57 Z1242 57),Z2382,Z3610⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1507,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3981⟩,⟨Z924,(R u36 Z1825 36),(R Z2853 u127 127),Z4126⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1109 85),(R u121 (R u106 Z2100 106) 121),(R (R (R Z3315 u96 96) u124 124) u127 127)⟩,⟨Z353,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2421 79),Z3668⟩,⟨(R (R u78 Z719 78) u110 110),(R u32 Z1557 32),Z2686,Z4006⟩,⟨Z957,(R u101 Z1898 101),Z2897,Z4149⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1166 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3420⟩,⟨(R Z429 u137 137),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2484 u110 110),Z3754⟩,⟨(R u79 Z776 79),(R u101 (R u65 Z1692 65) 101),Z2771,Z4030⟩,⟨Z990,Z1958,(R u57 Z2928 57),Z990⟩⟩,⟨⟨(R u12 Z152 12),(R u32 Z1200 32),(R u37 Z2278 37),Z3503⟩,⟨(R u12 Z516 12),(R u21 Z1449 21),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3866⟩,⟨Z895,(R u36 Z1771 36),Z2804,Z4057⟩,⟨Z1031,(R u101 Z1998 101),(R u121 Z3138 121),Z1031⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 (R Z1075 u69 69) 85),Z2053,(R (R Z3210 u110 110) u122 122)⟩,⟨(R Z296 u69 69),Z1256,Z2388,Z3635⟩,⟨Z618,Z1518,Z2623,Z3985⟩,⟨Z930,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2862,(R Z4132 u127 127)⟩⟩,⟨⟨(R u65 Z64 65),Z1129,(R u106 Z2158 106),Z3321⟩,⟨Z400,Z1325,Z2437,Z3697⟩,⟨(R u79 Z752 79),Z1566,(R u101 (R u85 Z2736 85) 101),Z4013⟩,⟨Z968,(R u37 Z1907 37),Z2904,Z4155⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1171 85),Z2203,Z3428⟩,⟨(R u12 Z462 12),Z1375,(R u57 Z2490 57),Z3774⟩,⟨(R u78 Z818 78),Z1712,(R Z2778 u53 53),Z4037⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1969 37),(R u121 Z2941 121),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1214,(R u37 Z2290 37),Z3519⟩,⟨Z528,(R u21 Z1462 21),Z2579,Z3900⟩,⟨Z899,Z1782,Z2813,Z4063⟩,⟨Z1036,(R u36 Z2016 36),Z3166,Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1079 21),(R Z2060 u100 100),Z3231⟩,⟨Z332,(R u121 Z1274 121),(R Z2404 u15 15),Z3644⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1536 78),(R Z2641 u123 123),Z3997⟩,⟨Z936,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4137⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1140 21),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3326⟩,⟨Z404,(R Z1338 u122 122),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3742⟩,⟨(R u79 Z763 79),(R u79 Z1596 79),Z2753,Z4017⟩,⟨Z972,(R u37 Z1913 37),Z2909,(R Z4164 u127 127)⟩⟩,⟨⟨(R u65 Z129 65),Z1189,(R Z2217 u123 123),Z3488⟩,⟨(R u106 (R u78 Z492 78) 106),(R Z1391 u123 123),Z2541,Z3817⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1737 u33 33) u42 42),Z2793,Z4043⟩,⟨Z1016,(R u37 Z1974 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z1016⟩⟩,⟨⟨Z179,Z1221,(R u101 Z2322 101),Z3525⟩,⟨(R u79 Z551 79),(R u85 Z1487 85),(R Z2589 u122 122),Z3908⟩,⟨Z903,Z1809,Z2824,Z4088⟩,⟨Z1040,(R u36 Z2023 36),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1040⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1085 21),(R u57 Z2083 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z343 79),Z1293,(R u79 Z2412 79),Z3661⟩,⟨(R u78 Z700 78),(R u78 Z1546 78),(R Z2646 u123 123),Z4001⟩,⟨Z945,(R u101 Z1892 101),Z2887,Z4143⟩⟩,⟨⟨Z88,(R u21 Z1144 21),Z2183,Z3412⟩,⟨(R u1 Z414 1),Z1358,Z2469,Z3747⟩,⟨(R u79 Z772 79),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2767,Z4025⟩,⟨Z983,(R u101 Z1937 101),(R u57 Z2924 57),Z983⟩⟩,⟨⟨(R u12 Z146 12),Z1195,(R Z2222 u123 123),Z3496⟩,⟨(R u106 (R u78 Z504 78) 106),(R (R (R Z1443 u76 76) u96 96) u124 124),Z2560,Z3823⟩,⟨(R u85 (R u65 Z873 65) 85),(R u106 Z1758 106),Z2798,(R Z4049 u127 127)⟩,⟨Z1026,(R u101 Z1988 101),(R u57 Z3112 57),Z1026⟩⟩,⟨⟨Z247,(R Z1230 u96 96),(R (R Z2351 u14 14) u42 42),Z3555⟩,⟨(R u79 Z557 79),Z1496,Z2594,Z3913⟩,⟨Z920,(R Z1813 u100 100),Z2838,Z4100⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u36 Z2029 36),Z3186,(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
