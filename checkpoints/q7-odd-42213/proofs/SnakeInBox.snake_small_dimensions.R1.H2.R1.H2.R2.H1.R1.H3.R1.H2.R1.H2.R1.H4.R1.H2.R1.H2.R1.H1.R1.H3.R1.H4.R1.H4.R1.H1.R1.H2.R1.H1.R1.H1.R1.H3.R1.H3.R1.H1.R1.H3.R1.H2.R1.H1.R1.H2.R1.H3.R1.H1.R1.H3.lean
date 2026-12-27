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
private def s2520914 : Store4 := (node (node (node (node (node (lf 57349) (lf 132503030800529) (lf 131407143297191) (lf 139654083887216)) (node (lf 11745239183) (lf 1630403) (lf 8523849851) (lf 11745239183)) (node (lf 12819062935) (lf 7449731087) (lf 3178821) (lf 12819062935)) (node (lf 8560118005452542083208) (lf 68725987057741) (lf 17046986878) (lf 8560118005452542083208))) (node (node (lf 4630683653) (lf 30239925518358) (lf 68727060930605) (lf 4630683653)) (node (lf 1543675923) (lf 12027736550504854511622) (lf 69827176546366) (lf 1543675923)) (node (lf 417827) (lf 62128917192783) (lf 3277149) (lf 417827)) (node (lf 7315234853) (lf 140202833862875) (lf 819252) (lf 7315234853))) (node (node (lf 4765048839) (lf 1548349) (lf 13503584176538181550126) (lf 4765048839)) (node (lf 47832446984199) (lf 745551) (lf 3252619) (lf 47832446984199)) (node (lf 94569275629730) (lf 132506252353681) (lf 3285391) (lf 94569275629730)) (node (lf 7449468967) (lf 1843297) (lf 15033983072) (lf 7449468967))) (node (node (lf 2751537157) (lf 69823216672815) (lf 508967238280806448) (lf 2751537157)) (node (lf 1269907) (lf 7315497029) (lf 3227943) (lf 1269907)) (node (lf 100616656707719) (lf 51682885550102) (lf 131951059927056) (lf 100616656707719)) (node (lf 3288719377) (lf 59930162520101) (lf 131956428636256) (lf 3288719377)))) (node (node (node (lf 1335429) (lf 3959873587) (lf 1071984270166769830) (lf 1335429)) (node (lf 44533509398537) (lf 6778560517) (lf 8523833403) (lf 44533509398537)) (node (lf 14966841487) (lf 16040730831) (lf 3293511) (lf 14966841487)) (node (lf 483375) (lf 1567320846489067596) (lf 117659019165736) (lf 483375))) (node (node (lf 13221568645) (lf 101167352037526) (lf 132507057627309) (lf 13221568645)) (node (lf 3556941843) (lf 963883583311200390) (lf 140754603065534) (lf 3556941843)) (node (lf 1351717) (lf 62128917192781) (lf 3244383) (lf 1351717)) (node (lf 12685025453) (lf 15101321431) (lf 1015860) (lf 12685025453))) (node (node (lf 10134610055) (lf 4094074925) (lf 140203907735759) (lf 10134610055)) (node (lf 118209782145171) (lf 1794253) (lf 3350935) (lf 118209782145171)) (node (lf 1368103) (lf 5839151123) (lf 3187075) (lf 1368103)) (node (lf 11879702695) (lf 6510329936) (lf 1597564) (lf 11879702695))) (node (node (lf 92918464454791) (lf 17114325179) (lf 141303419314353) (lf 92918464454791)) (node (lf 12684845197) (lf 14027432077) (lf 3162411) (lf 12684845197)) (node (lf 8486285992611741450374) (lf 118761685827734) (lf 426019) (lf 8486285992611741450374)) (node (lf 3288702993) (lf 59380406698020) (lf 1925220) (lf 3288702993)))) (node (node (node (lf 1335443) (lf 32988906012708) (lf 16108036264) (lf 1335443)) (node (lf 114910844559501) (lf 1630279) (lf 68727664902236) (lf 114910844559501)) (node (lf 999903581619568782) (lf 13893165199) (lf 3260747) (lf 999903581619568782)) (node (lf 1532067) (lf 53332690001999) (lf 15771959336) (lf 1532067))) (node (node (lf 13221798021) (lf 1515688) (lf 62129856897103) (lf 13221798021)) (node (lf 1220741) (lf 5436399625) (lf 141304358904033) (lf 1220741)) (node (lf 29139809902597) (lf 7583965201) (lf 3342691) (lf 29139809902597)) (node (lf 15906349229) (lf 140202699612375) (lf 123157516910646) (lf 15906349229))) (node (node (lf 13356032135) (lf 11658900734477227950124) (lf 8855513644349823500462) (lf 13356032135)) (node (lf 118209782145159) (lf 1925327) (lf 3277079) (lf 118209782145159)) (node (lf 56628540153895) (lf 1777813) (lf 9664102416) (lf 56628540153895)) (node (lf 12819226791) (lf 141302345375905) (lf 126458199326806) (lf 12819226791))) (node (node (lf 9731940485) (lf 17114325167) (lf 9445818463007429755056) (lf 9731940485)) (node (lf 103364831690892) (lf 1695823) (lf 3309867) (lf 103364831690892)) (node (lf 22542538801160) (lf 15034163414) (lf 14362632278) (lf 22542538801160)) (node (lf 7583703057) (lf 1892455) (lf 15772467302) (lf 7583703057)))) (node (node (node (lf 1409359877) (lf 1499191) (lf 68727060930661) (lf 1409359877)) (node (lf 7674638256168252850316) (lf 5839052807) (lf 2089087) (lf 7674638256168252850316)) (node (lf 15100813457) (lf 1712209) (lf 3293521) (lf 15100813457)) (node (lf 4094042157) (lf 69825364418639) (lf 12214255668) (lf 4094042157))) (node (node (lf 2617319431) (lf 8254890043) (lf 69826438291535) (lf 2617319431)) (node (lf 3691175943) (lf 5369282568) (lf 3162371) (lf 3691175943)) (node (lf 55528894275589) (lf 132505178595473) (lf 3342701) (lf 55528894275589)) (node (lf 4228259887) (lf 14967038159) (lf 131953610063926) (lf 4228259887))) (node (node (lf 1140924423) (lf 8523341883) (lf 62129856716849) (lf 1140924423)) (node (lf 1476558856) (lf 5436448837) (lf 3227941) (lf 1476558856)) (node (lf 88858040197222780681601030) (lf 52232641372183) (lf 123154966773776) (lf 88858040197222780681601030)) (node (lf 8781505959783715618958) (lf 1153045214564843680) (lf 139652339056726) (lf 8781505959783715618958))) (node (node (lf 13758505101) (lf 507964) (lf 811091) (lf 13758505101)) (node (lf 14966595739) (lf 6375989319) (lf 3178813) (lf 14966595739)) (node (lf 128105521160329) (lf 4501428942933745877018) (lf 1925283) (lf 128105521160329)) (node (lf 132503030849681) (lf 60480052543526) (lf 16108052592) (lf 132503030849681))))) (node (node (node (node (lf 155655) (lf 3691421747) (lf 130857454854342) (lf 17046683772)) (node (lf 13892722831) (lf 1613893) (lf 8389615707) (lf 13892722831)) (node (lf 14966546583) (lf 4058707078566841466894) (lf 3227973) (lf 14966546583)) (node (lf 8560118009301034123400) (lf 1567305453124927564) (lf 11274715176) (lf 8560118009301034123400))) (node (node (lf 4630814725) (lf 34088551759894) (lf 68726792429645) (lf 4630814725)) (node (lf 5570224147) (lf 127008023109831) (lf 69827176415294) (lf 5570224147)) (node (lf 811043) (lf 53331750412305) (lf 3293533) (lf 811043)) (node (lf 4094009357) (lf 15101321435) (lf 15435874356) (lf 4094009357))) (node (node (lf 10134560903) (lf 4094124085) (lf 140203907735783) (lf 10134560903)) (node (lf 10256777044238822162438) (lf 181425459019852) (lf 3260675) (lf 10256777044238822162438)) (node (lf 774711505958748292) (lf 1080987069898670284) (lf 3309935) (lf 774711505958748292)) (node (lf 4228243471) (lf 53332690051153) (lf 1597540) (lf 4228243471))) (node (node (lf 73733) (lf 11732696719070832541742) (lf 62129789599792) (lf 73733)) (node (lf 1532059) (lf 7315628109) (lf 3260711) (lf 1532059)) (node (lf 127005875314855) (lf 119311441649815) (lf 9664692240) (lf 127005875314855)) (node (lf 7583703087) (lf 55531981545509) (lf 15033401440) (lf 7583703087)))) (node (node (node (lf 1597573) (lf 3691405331) (lf 130857387475110) (lf 1597573)) (node (lf 360314359609655304) (lf 1459221259950268420) (lf 68727732019293) (lf 360314359609655304)) (node (lf 855771900466610318) (lf 14027448463) (lf 3162443) (lf 855771900466610318)) (node (lf 1342104577880981538) (lf 1826911) (lf 123156577386536) (lf 1342104577880981538))) (node (node (lf 11074117765) (lf 855785096552431766) (lf 1080994218401956012) (lf 11074117765)) (node (lf 3556941829) (lf 1035941177349128326) (lf 140754602934462) (lf 3556941829)) (node (lf 29140078370853) (lf 53331750395921) (lf 3277151) (lf 29140078370853)) (node (lf 12684992677) (lf 140202833862863) (lf 17046683700) (lf 12684992677))) (node (node (lf 13355835527) (lf 8389107765) (lf 140203773452495) (lf 13355835527)) (node (lf 12282159239) (lf 1925325) (lf 3178773) (lf 12282159239)) (node (lf 30239724216359) (lf 1522266157846519826) (lf 3219847) (lf 30239724216359)) (node (lf 12819243183) (lf 6510313552) (lf 17047249022) (lf 12819243183))) (node (node (lf 92918464454789) (lf 12819292335) (lf 9445818464107210014896) (lf 92918464454789)) (node (lf 12684796045) (lf 13758931085) (lf 3195179) (lf 12684796045)) (node (lf 1384489) (lf 999917878962077846) (lf 1335348) (lf 1384489)) (node (lf 7583703085) (lf 55531914428452) (lf 16107044964) (lf 7583703085)))) (node (node (node (lf 1597587) (lf 32988906012692) (lf 1941739) (lf 1597587)) (node (lf 6493974569610265067656) (lf 5839118407) (lf 68727664902204) (lf 6493974569610265067656)) (node (lf 999903581619536014) (lf 16040845519) (lf 3293515) (lf 999903581619536014)) (node (lf 1053944579064430754) (lf 69825498701911) (lf 131952670539816) (lf 1053944579064430754))) (node (node (lf 7231862348606289805445) (lf 1531963) (lf 62129856897071) (lf 7231862348606289805445)) (node (lf 1237015) (lf 5436383241) (lf 17249059056) (lf 1237015)) (node (lf 55528894308389) (lf 101553901350691461298487312) (lf 3178861) (lf 55528894308389)) (node (lf 15906218125) (lf 14967070935) (lf 12214632502) (lf 15906218125))) (node (node (lf 7305658333200028598407) (lf 12685099180) (lf 1974385) (lf 7305658333200028598407)) (node (lf 963870385950048390) (lf 1794243) (lf 3244315) (lf 963870385950048390)) (node (lf 56627600613383) (lf 14497120404) (lf 100065222246416) (lf 56627600613383)) (node (lf 11745419407) (lf 1153045214564909264) (lf 15772336214) (lf 11745419407))) (node (node (lf 95117487743109) (lf 1144019321196298414) (lf 1007715) (lf 95117487743109)) (node (lf 103364428988556) (lf 5436465223) (lf 3326251) (lf 103364428988556)) (node (lf 26391030841352) (lf 1794139) (lf 15033720928) (lf 26391030841352)) (node (lf 91882494582086001678942224) (lf 56631493189671) (lf 131956831289446) (lf 91882494582086001678942224)))) (node (node (node (lf 2483101701) (lf 34638307581975) (lf 62129722662989) (lf 2483101701)) (node (lf 7674638256168252850312) (lf 6912794631) (lf 69827243663423) (lf 7674638256168252850312)) (node (lf 15100813457) (lf 6510223439) (lf 3277139) (lf 15100813457)) (node (lf 3288702989) (lf 12913288357932669026382) (lf 1597492) (lf 3288702989))) (node (node (lf 4764803079) (lf 12819341499) (lf 69826438291503) (lf 4764803079)) (node (lf 5838659591) (lf 5369266184) (lf 3187075) (lf 5838659591)) (node (lf 88253503491431971867082756) (lf 132506252353741) (lf 3162479) (lf 88253503491431971867082756)) (node (lf 7449485359) (lf 17114587351) (lf 12214829110) (lf 7449485359))) (node (node (lf 2751537159) (lf 4228309039) (lf 62129722499121) (lf 2751537159)) (node (lf 180232) (lf 6241787981) (lf 3309861) (lf 180232)) (node (lf 88859811084653856798556166) (lf 51682885648454) (lf 9664495632) (lf 88859811084653856798556166)) (node (lf 1450033) (lf 1153045214162190496) (lf 15033204832) (lf 1450033))) (node (node (lf 112711552868493) (lf 507952) (lf 811059) (lf 112711552868493)) (node (lf 12819112087) (lf 7449731143) (lf 3211583) (lf 12819112087)) (node (lf 6789194545579406164104) (lf 14967070875) (lf 16107462768) (lf 6789194545579406164104)) (node (lf 97318390276241) (lf 56631426072614) (lf 1925244) (lf 97318390276241))))) (node (node (node (node (lf 1161947396767268868) (lf 3959857203) (lf 130857454854310) (lf 1161947396767268868)) (node (lf 927837190414786694) (lf 6778626117) (lf 8389615675) (lf 927837190414786694)) (node (lf 14966841499) (lf 14027448519) (lf 3293509) (lf 14966841499)) (node (lf 385069) (lf 1567320846489067610) (lf 100066832859176) (lf 385069))) (node (node (lf 10000343173) (lf 104465954168998) (lf 68726792429613) (lf 10000343173)) (node (lf 84672462880915) (lf 118211393151111) (lf 69826371108926) (lf 84672462880915)) (node (lf 1351843) (lf 6510223437) (lf 3342685) (lf 1351843)) (node (lf 7315365933) (lf 123710025162959) (lf 1925172) (lf 7315365933))) (node (node (lf 11208302727) (lf 8389107771) (lf 132507192058063) (lf 11208302727)) (node (lf 12282159251) (lf 1695949) (lf 3293443) (lf 12282159251)) (node (lf 92370051022980) (lf 1008921229322190992) (lf 3342703) (lf 92370051022980)) (node (lf 7449600047) (lf 53332622934096) (lf 15436636262) (lf 7449600047))) (node (node (lf 139273) (lf 12819325111) (lf 62129655382064) (lf 139273)) (node (lf 1794203) (lf 3984911095072614285324) (lf 3309863) (lf 1794203)) (node (lf 127004935774343) (lf 122060287959238) (lf 139647641436176) (lf 127004935774343)) (node (lf 3288703017) (lf 59930162274341) (lf 139653010145376) (lf 3288703017)))) (node (node (node (lf 1335431) (lf 29140480991253) (lf 132506789404841) (lf 1335431)) (node (lf 97316510998665) (lf 13758931077) (lf 68727732019261) (lf 97316510998665)) (node (lf 999887088542466190) (lf 14966972615) (lf 3195211) (lf 999887088542466190)) (node (lf 1417379) (lf 53332690034775) (lf 11275108392) (lf 1417379))) (node (node (lf 13221601413) (lf 104465886920854) (lf 1957999) (lf 13221601413)) (node (lf 1243022085866012676) (lf 5436399685) (lf 1153061708313116862) (lf 1243022085866012676)) (node (lf 24741763391493) (lf 7584096337) (lf 3318163) (lf 24741763391493)) (node (lf 11611185293) (lf 15101321423) (lf 13087719478) (lf 11611185293))) (node (node (lf 11208417415) (lf 8389107757) (lf 140203773452463) (lf 11208417415)) (node (lf 14429642887) (lf 1695939) (lf 3227925) (lf 14429642887)) (node (lf 56628003282983) (lf 1777861) (lf 10939924496) (lf 56628003282983)) (node (lf 11879702671) (lf 141302345490641) (lf 123159664394326) (lf 11879702671))) (node (node (lf 92368171745412) (lf 140200551833775) (lf 8892402629997261095088) (lf 92368171745412)) (node (lf 87971266199692) (lf 15906480269) (lf 3244331) (lf 87971266199692)) (node (lf 26940786663461) (lf 122060220711062) (lf 12215148598) (lf 26940786663461)) (node (lf 3288670225) (lf 486444291670442020) (lf 1015908) (lf 3288670225)))) (node (node (node (lf 873787397950718084) (lf 29140413874196) (lf 1958123) (lf 873787397950718084)) (node (lf 7674566190327676371080) (lf 6912860231) (lf 68727664771132) (lf 7674566190327676371080)) (node (lf 1319057) (lf 16040714383) (lf 3342667) (lf 1319057)) (node (lf 1417261) (lf 69825498701903) (lf 11275305000) (lf 1417261))) (node (node (lf 1105927) (lf 4228358203) (lf 69826572574799) (lf 1105927)) (node (lf 3691175955) (lf 5369282628) (lf 17249059040) (lf 3691175955)) (node (lf 55528088969221) (lf 132506252353743) (lf 3244397) (lf 55528088969221)) (node (lf 8707709976289488437388) (lf 17114587355) (lf 126456051843126) (lf 8707709976289488437388))) (node (node (lf 1122313) (lf 1564735) (lf 62129856946257) (lf 1122313)) (node (lf 1543675913) (lf 1053962173398220994) (lf 3178789) (lf 1543675913)) (node (lf 56628540203047) (lf 1761367) (lf 13087408144) (lf 56628540203047)) (node (lf 16040583343) (lf 1013431976446263456) (lf 131955757547606) (lf 16040583343))) (node (node (lf 112709673787525) (lf 4228358193) (lf 1007699) (lf 112709673787525)) (node (lf 103364831641740) (lf 6376005711) (lf 3178801) (lf 103364831641740)) (node (lf 26391030824968) (lf 6376104027) (lf 1335396) (lf 26391030824968)) (node (lf 97318524493969) (lf 61029808136231) (lf 15436054630) (lf 97318524493969)))) (node (node (node (lf 4630585349) (lf 34088551858214) (lf 62129722662957) (lf 4630585349)) (node (lf 7674638256168252833928) (lf 56630687948871) (lf 69826438225983) (lf 7674638256168252833928)) (node (lf 303139) (lf 7583965263) (lf 3178845) (lf 303139)) (node (lf 7315267629) (lf 12913288357382577635406) (lf 14362001460) (lf 7315267629))) (node (node (lf 2617434119) (lf 12685107355) (lf 13503521126143398363182) (lf 2617434119)) (node (lf 5838921751) (lf 647245) (lf 3195139) (lf 5838921751)) (node (lf 88255274378863047984037892) (lf 123709085556881) (lf 3211631) (lf 88255274378863047984037892)) (node (lf 4228243495) (lf 17114587343) (lf 139650191573046) (lf 4228243495))) (node (node (lf 73735) (lf 8523341879) (lf 62129789829200) (lf 73735)) (node (lf 163848) (lf 7315529805) (lf 3326245) (lf 163848)) (node (lf 88859811120685952352403462) (lf 51682885648406) (lf 126453501706256) (lf 88859811120685952352403462)) (node (lf 3288719401) (lf 6913040483) (lf 126458870415456) (lf 3288719401))) (node (node (lf 13758472325) (lf 491568) (lf 679987) (lf 13758472325)) (node (lf 14966595727) (lf 5302181903) (lf 3277119) (lf 14966595727)) (node (lf 8560118009301034123428) (lf 14899962010) (lf 1015843) (lf 8560118009301034123428)) (node (lf 132503030833321) (lf 60480052314150) (lf 17047576702) (lf 132503030833321))))) (node (node (node (node (lf 1204357) (lf 3557187603) (lf 127558852591782) (lf 1204357)) (node (lf 1187857) (lf 5167947781) (lf 8523833435) (lf 1187857)) (node (lf 14966513807) (lf 14966989007) (lf 3342661) (lf 14966513807)) (node (lf 483373) (lf 1567320846287716428) (lf 13087604776) (lf 483373))) (node (node (lf 11074084997) (lf 104465954168982) (lf 13429734148748914294828) (lf 11074084997)) (node (lf 1220629) (lf 127008023044231) (lf 140754603065566) (lf 1220629)) (node (lf 1368227) (lf 7583965261) (lf 3211615) (lf 1368227)) (node (lf 11879686309) (lf 140202833862871) (lf 16107044916) (lf 11879686309))) (node (node (lf 13355786375) (lf 68723570860085) (lf 132507192058031) (lf 13355786375)) (node (lf 14429642899) (lf 1679555) (lf 3326211) (lf 14429642899)) (node (lf 94569074278532) (lf 6107619411) (lf 3252619) (lf 94569074278532)) (node (lf 4058562945784431820814) (lf 6510329948) (lf 16107724912) (lf 4058562945784431820814))) (node (node (lf 335881) (lf 140200551866551) (lf 141303419347177) (lf 335881)) (node (lf 10403094669) (lf 14027432133) (lf 3326247) (lf 10403094669)) (node (lf 127005875298439) (lf 122060287959190) (lf 11275624488) (lf 127005875298439)) (node (lf 62125695672361) (lf 59380406698052) (lf 15435874404) (lf 62125695672361)))) (node (node (node (lf 1597575) (lf 33538661720085) (lf 15638249640) (lf 1597575)) (node (lf 114908697043081) (lf 112163408068740) (lf 68726792364093) (lf 114908697043081)) (node (lf 999903581619568790) (lf 16040714439) (lf 3244363) (lf 999903581619568790)) (node (lf 1925295) (lf 69825498701915) (lf 126455112319016) (lf 1925295))) (node (node (lf 11074183301) (lf 1515702) (lf 69826572574823) (lf 11074183301)) (node (lf 1220755) (lf 4765294601) (lf 140203706269886) (lf 1220755)) (node (lf 55528357437477) (lf 6510223377) (lf 3342687) (lf 55528357437477)) (node (lf 15906218149) (lf 17114603743) (lf 117659958689846) (lf 15906218149))) (node (node (lf 13355901063) (lf 68723570810925) (lf 140203773255855) (lf 13355901063)) (node (lf 14429905047) (lf 1794255) (lf 3293461) (lf 14429905047)) (node (lf 30239321546759) (lf 14564237461) (lf 92368640737296) (lf 30239321546759)) (node (lf 16040468655) (lf 141302345441489) (lf 14362116182) (lf 16040468655))) (node (node (lf 1155085) (lf 17114325175) (lf 9445818464107209818288) (lf 1155085)) (node (lf 103364831690900) (lf 1062963875027648652) (lf 3260715) (lf 103364831690900)) (node (lf 26940786663433) (lf 15101272279) (lf 1597603) (lf 26940786663433)) (node (lf 7583703081) (lf 59380406452260) (lf 17046683748) (lf 7583703081)))) (node (node (node (lf 1089541) (lf 32988905898004) (lf 1941613) (lf 1089541)) (node (lf 7674638247921714299016) (lf 6912925767) (lf 68726725247036) (lf 7674638247921714299016)) (node (lf 1843361) (lf 8781650092566125265038) (lf 3178833) (lf 1843361)) (node (lf 3288703013) (lf 69825364451415) (lf 139649252048936) (lf 3288703013))) (node (node (lf 1543577607) (lf 4094124083) (lf 69826572574767) (lf 1543577607)) (node (lf 5838659603) (lf 4698177544) (lf 17248944352) (lf 5838659603)) (node (lf 55528894341157) (lf 123709085573265) (lf 3309933) (lf 55528894341157)) (node (lf 3288719399) (lf 140202699579599) (lf 15772074038) (lf 3288719399))) (node (node (lf 1140924423) (lf 4228341815) (lf 62129856946225) (lf 1140924423)) (node (lf 180244) (lf 1679437) (lf 3195173) (lf 180244)) (node (lf 56628540137479) (lf 52232641470535) (lf 117657408552976) (lf 56628540137479)) (node (lf 16040452239) (lf 1153045214564909216) (lf 14362312790) (lf 16040452239))) (node (node (lf 11611021453) (lf 4161241136) (lf 1007667) (lf 11611021453)) (node (lf 10805797007) (lf 7449747535) (lf 3211569) (lf 10805797007)) (node (lf 128105521225897) (lf 6241869907) (lf 15436374118) (lf 128105521225897)) (node (lf 132503030849705) (lf 60480052543558) (lf 139653412798566) (lf 132503030849705)))) (node (node (node (lf 2483200005) (lf 34088551858198) (lf 68727060930637) (lf 2483200005)) (node (lf 1204243) (lf 56630687883271) (lf 69827176546398) (lf 1204243)) (node (lf 319523) (lf 5436465169) (lf 3244381) (lf 319523)) (node (lf 4094009381) (lf 123710025195735) (lf 15033172020) (lf 4094009381))) (node (node (lf 4764917767) (lf 12819325083) (lf 13503584177088541343790) (lf 4764917767)) (node (lf 47832446984211) (lf 745549) (lf 3227907) (lf 47832446984211)) (node (lf 95119098552453) (lf 132505178579089) (lf 3244399) (lf 95119098552453)) (node (lf 3154436111) (lf 9371954918371161194702) (lf 14362894422) (lf 3154436111))) (node (node (lf 2751537159) (lf 8523341871) (lf 62129789829168) (lf 2751537159)) (node (lf 155035032051730) (lf 6241755205) (lf 3211559) (lf 155035032051730)) (node (lf 127005338443943) (lf 47834259308566) (lf 15771762704) (lf 127005338443943)) (node (lf 62125695688745) (lf 1594330349893869602) (lf 15772418144) (lf 62125695688745))) (node (node (lf 9731956871) (lf 1614019) (lf 67076786634802) (lf 9731956871)) (node (lf 10403111055) (lf 7449862223) (lf 3350935) (lf 10403111055)) (node (lf 8560081976655523119240) (lf 68725987057755) (lf 1335420) (lf 8560081976655523119240)) (node (lf 132503030833297) (lf 128108608413863) (lf 16107143280) (lf 132503030833297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128a302c29706b5 0x11d425146078902 0x44c02783168c13 0x73e0e581cf075a) (w 0x35a305c29706c1 0x10bc250460d817a 0x184623b821e8c1f 0xe8c16a46138946)) (q (w 0x11f41ae4615875a 0x1866101821e8c2f 0x138a30dc4810929 0xf741fb44e38a82) (w 0x187e2a5850c8c3b 0x89a310c26f0455 0x120424f462384de 0x189e10182148c4b))) (q (q (w 0xd6c314c475093d 0x18b624084a08c57 0x189a317c25d0945 0x87200dc01b0032) (w 0x118a0dfc1c3037e 0x14b428941c3885e 0x18c60c582c309e2 0xbf617e83010c55)) (q (w 0xc060c584c909e5 0xf22279c47b07d5 0x69c0c9462b8716 0x18d612e827a8c67) (w 0x64a31bc0e10149 0xf741f5463984ce 0x18f624384a28c77 0x1292278c4f10315)))) (q (q (q (w 0x97410e463f885e 0x190e0f8827c8c83 0xc341bdc37b077d 0x14f2186c1130216) (w 0x10f41dfc2c30c3e 0x13b42a384be8c8b 0x80c1084647800a 0x192e23983e88c93)) (q (w 0xdf2326c39306b5 0x80c10e464f81ca 0x43411f82728ca3 0x132426342738226) (w 0x13262408490898f 0xfaa329c25d0ca1 0xcb41e546558266 0x196605e82228caf))) (q (q (w 0xd8232dc24b04f9 0x1084249465d817a 0x198622b84928cbf 0x12331c0b301b5) (w 0x43a25fc4c1097e 0x19c15b44c181c6 0x199e12584948ccb 0x35a334c3010a89)) (q (w 0xb84248466b8166 0x19c19682b88cdb 0x191e323818a8cdf 0x84a338c32f0795) (w 0x199c125867388ee 0x13b6276818a8ccf 0xf9a33ac47b0439 0x143c161467788e6))))) (q (q (q (q (w 0x19e623a84948a1f 0x27233dc3b50c9d 0x1942a7467d822a 0x12e4002467f80ce) (w 0x2cc1b044b98976 0x1a0605c80da8977 0x19a2341c0e505a9 0x128c0e2843d04b2)) (q (w 0x80c1104669893e 0x1a1e08a80f48d0b 0x124222cc4590791 0x9bc25746898832) (w 0x1a3605580dc8d17 0x3ba347c13302e1 0x1dc04c469181c2 0x1a56033868e8d27))) (q (q (w 0x12ba31bc0af0c6d 0x394077469784d2 0x108412784928d33 0xb0c30f85268d37) (w 0x8f4129461f873a 0x1a76059835e847b 0x1a0a34fc1ed04f9 0x1854089810f0622)) (q (w 0xa0c1a946158502 0x1a8618283d48d07 0x1a8e10a847b07d1 0xfda352c06702e5) (w 0x1aa61af86a788f2 0x127a355c3310571 0xe941b246ad885e 0x1ac61cf83648d5f)))) (q (q (q (w 0x18c2359c3dd07f1 0xfea35ac4390876 0x11cc1fb46b788f2 0x1aee20c84928d73) (w 0x129a35ec2910815 0xacc1f746bf885a 0x1b0e19882ba8d83 0x1b161ee829707f5)) (q (w 0xd7a363c42d07ed 0xdbc1b346c98d6e 0x1b3607180ee8d97 0x1ade14b86b706b5) (w 0x18ca367c29706bd 0x11c20346338396 0x1b4e14882b88da3 0x1192263c4c70009))) (q (q (w 0x20408946d58662 0x9b613686388daf 0xd9a0e1c3310385 0xf741fd4639874e) (w 0xac0d681428db3 0x1054228402b824a 0x6b614082aa8287 0xa3a154c2810551)) (q (w 0x49c0b4428f84fe 0xaae209842a82d3 0x51a0a2c1250289 0x4940a04147824a) (w 0x10ae09286328283 0x5720acc11f02b1 0x47c0ad415d823e 0x4ee08e813a823f)))))) (q (q (q (q (q (w 0x185209ec11d0279 0xe6417e415b822e 0x73e0e681ce85fb 0x12228c4c50009) (w 0x130c00244bd897a 0x130e274818a800b 0x62a262c4eb0315 0x142c161418b89de)) (q (w 0x13ae28682c289d3 0xb0a277c5110585 0x1454161450b8a26 0xd2e28d834a8587) (w 0x14ea1efc53107bd 0x1524261450d8a92 0x13a62a484e88987 0x12f226bc54b09ad))) (q (q (w 0x152c26244bd8a96 0x13ae2a584ea898b 0x1362266c5470999 0x151c27044d98a8e) (w 0x140e2a3850289c3 0x62a002c5410009 0x1504277418b8a82 0x133e29684ce89df)) (q (w 0x1422282c52d0a09 0x14b428c45098a5a 0x144e29685228a23 0x142a228c52d08a1) (w 0x13fc26e450b8a5a 0x139e27f84e689bb 0x52166c2cd0029 0xa0400a427f84fe)))) (q (q (q (w 0xb1e16380148503 0x52169c2d30029 0x170c00a44ff8b0e 0x14662e480148a2b) (w 0x5228dc5cb0029 0x16fc00a45238b8e 0x14c62d680148a5b 0x5229dc5c50029)) (q (w 0x166c00a45418b82 0x562aa80148a8f 0xb52009c01305a9 0x2c16a45498ade) (w 0x3e00782d48017 0xf7a16ac5790a91 0x159c27f41238246 0x13fe2ba851487bf))) (q (q (w 0x146a28ac57f0a31 0x15ec29145198b02 0x148e2b8852c8a37 0x14ea296c56d0a61) (w 0x15cc2a045318aee 0x15062b585468a77 0x1a8a00ac54d0029 0x4cc1f745478266)) (q (w 0x4cc27982108a93 0x81c10286468a97 0x85c10981310a9b 0x15b60b184068aab) (w 0x1b522b7c2030425 0x168a2b8c1f10832 0xa6425f4577852e 0x15e61ae83610692))))) (q (q (q (q (w 0x161e2d3842f0b45 0xf4a2cdc1f104f5 0x10aa2d6c3ab066a 0x60c0c0822504ce) (w 0x10120c0c163081a 0x99e221818382c6 0x11dc215c1330421 0x11cc24845bf8d76)) (q (w 0xcb415d45c187d2 0x171633984948b87 0x171e0a681530c8d 0x94626184f904a1) (w 0x37227cc0b5097d 0xe3c31e45c980ce 0xc8419482c28b97 0x126e24d847e8643))) (q (q (w 0x30a30ac41b08b9 0xf22061c00509a2 0x7bc13e44d1893a 0x18f61f282ba8c67) (w 0x2d4323c20b043d 0x1a8e23e821e8ce7 0xe1a36ac3bb095d 0xdd436dc4e90a3a)) (q (w 0x1b7e0a883fa8dbb 0x272370c06702e9 0x11dc10e46e380e2 0x1b9e0a782208dcb) (w 0x17f4005800f0a31 0x1bae17f845c8dd3 0x36a27cc0b909f1 0x10641f346ed80ce)))) (q (q (q (w 0x1bc624086ba8ddf 0xa3a379c32d08c5 0x125237ac2eb005a 0x6ec25046f7890a) (w 0x6dc37286f98372 0x13a428b46e58372 0x12e426580ac8a2f 0x6e40db82228997)) (q (w 0x1bf60cc84968df7 0x124237fc2450ded 0x1c0621182d90cee 0x1aca381c03f07f5) (w 0xfa2382c1bb036e 0xbfc1fb470787ba 0xf4381470985f2 0x1c2e1ee83e68e07))) (q (q (w 0x128a386c0cf0459 0xe1a387c2590912 0xf7438147118a3e 0x95412082788e27) (w 0x1c5e03382b88e2b 0xe541e482f7093d 0x10940cc84928e33 0x1c7612c82788e37)) (q (w 0x122e24583e108fd 0x132a33bc6770925 0xc413f471f8142 0x1c8e19782ba8e43) (w 0x192e212864b0e35 0x1bb238dc05b0d01 0xc9416147258166 0x4c00784fe8e4f))))))) (q (q (q (q (q (q (w 0x67437e47298016 0x12bc22184b68dfb 0x1840ba472b8956 0x5240b9472d826a) (w 0x1cc618d83c88e5f 0xdaa092c1250e41 0x10f2390c2910716 0xe5425147338a7e)) (q (w 0x1cde24484a08e6b 0x1ce62858537084d 0x1c7239dc5450879 0x794278473d848a) (w 0x97c13d473f83ba 0x2c00785228e83 0x98a3a1c5d30026 0x1c3c31844fd89fa))) (q (q (w 0x1d1e14482b68e8b 0xe3e1ca838f0a15 0x1ba21cec3750739 0x188a374c5fd0026) (w 0xcac1e54623819e 0x1d2619783c88657 0x1d2e20a84a70bf9 0x2cc3a6c29106d9)) (q (w 0x184e12e86128e9f 0x7e60fc80810131 0xf22391c0650e45 0x4ea3a8c2b505f2) (w 0xc6c3a8475389ba 0x1d5602e80da8ea3 0x9ea3abc6fb04f5 0x108c1f347598e0a)))) (q (q (q (w 0xf74384475b850a 0xad402e82a08ebb 0x1c241e4475f8576 0x14de28285368ec3) (w 0x1d8e12d81550439 0x13e43b2c1570441 0x1d9e27884ed08a2 0x1da617b82f307ed)) (q (w 0x14f421f47618ec2 0x1034221846c8ed7 0x7a60f4827c8edb 0x99a3b7c0c709fd) (w 0x92c2494267881a 0x1dce12e82788ee3 0x19da3bac41908bd 0x11436847778832))) (q (q (w 0x1dde12587768da3 0xfda3bcc32d0791 0xf7a3bdc431052a 0x131a3bec0c50196) (w 0xb0c2bc80b70176 0xbf4181477f8a1e 0xc0e21a829305fb 0x1aaa361c0650d85)) (q (w 0xe341e346ab80ca 0x1bf413e478186fe 0x2f41af46fd849a 0x16fe12585be8f07) (w 0xf52330c6610941 0xd041ec47858232 0x1e2619f82ee8f0f 0x1a823c5c443094d))))) (q (q (q (q (w 0xeac25643a5874a 0xebc25646a18892 0x1e3e0f6827a8f1b 0xd9a3c8c4810c5d) (w 0xf9a3c9c365009e 0x8040bf4795891a 0x3341b6479780aa 0x1e6e03280da8f33)) (q (w 0x88a3cec3930f21 0x73c04d479f8292 0xaae0d982aa839f 0x197a3d0c25d04ed) (w 0x45c1ea465f849a 0x80c12e821e8f47 0x7c419884628f4b 0x1ea612582108f4f))) (q (q (w 0x1eae19f80790139 0x8b23d6c1ad06c9 0x70421f47af84de 0x1ece1d384a68f63) (w 0x1eba3dac4e102b9 0x9e23dbc3fb0292 0x185c11047b98496 0xb8c1ba82c28f77)) (q (w 0x1efe22184088f7b 0xfdc1fd81c102b1 0x2f430b821e8f83 0x15362a682128f87) (w 0x1ac09f81fb02fd 0x1f1e0d084968f8b 0x50e0eb83150285 0x75e12787c70421)))) (q (q (q (w 0x304110804106bd 0x47409087a8862b 0x143421f411d8ad2 0x1436314835c8243) (w 0xd2a2b4c2e10569 0xe2c356434b89de 0x12041c9849e8c53 0x1f261dd86ca8f8f)) (q (w 0x1f2e202830f0551 0x15b23e6c42d08b9 0x29c34147cf8f96 0x1f4e18383da8fa3) (w 0xe1a3eac393078d 0x32c08947d785b6 0xbcc23a864c8fb3 0x4742be47db8e32))) (q (q (w 0x3d437a8352823b 0x1bd61c587788afb 0x16b2155c2ed0555 0x65c32545ad8962) (w 0xc0e1cc83028c97 0xc0a380c2db0e01 0xf7432a4303863a 0x1f7609c82148cab)) (q (w 0xd7a3c3c4b10f0d 0xa5c3efc349016e 0x8d411b821c8fc3 0x6e433a83f8846f) (w 0xa5c1fb46758376 0x3623f2c3dd0fc7 0x17a439447e7817a 0x1fa601c81588e53)))))) (q (q (q (q (q (w 0xe6a3f5c0b706b9 0xf9a3f6c4eb0a4e 0xf9e23c82850836 0x106e05f820b0441) (w 0xf5a3f7c0bd0f75 0xe9c1b647d38fa6 0x1fce19d83d88fe3 0x1fd60db81c108c5)) (q (w 0x127a3fbc24d0929 0x4323fcc487072e 0x184425047fb8232 0xe5c1cc86308c23) (w 0xcdc00547fd823a 0xb6c1e347ff867a 0x47433448018792 0x1ad608e86b48cd3))) (q (q (w 0x171a2aac11d0aa9 0x47425c45c7823a 0x1608e80048973 0x131a25ec11d0979) (w 0x47425f44c7823a 0x114608e8450897f 0xc02278c11d09e1 0x4742764301823a)) (q (w 0x130e08e84c289db 0x62a262c11d0989 0x4742bc418b823a 0x30e08e80c28af3) (w 0x18c23a2c11d0e89 0x47439f4631823a 0x94608e82508e7f 0x1c7a265c11d0995)))) (q (q (q (w 0x47427c471f823a 0x1d9e08e876689f3 0x15323bfc11d0efd 0xc6c318411d823a) (w 0x200e05783de8a9b 0x201622884e5023d 0x13be3eb84ef0a41 0x158a3ebc45109e1)) (q (w 0x114426d4807865e 0x13840ac4809827a 0x3c29d480b89da 0x20362ef80130016) (w 0x1b12407c4c70585 0x11ec1fc481182a2 0x3e407a48138442 0x4cc10a40f981e6))) (q (q (w 0x120c2118630902b 0x205e24a8497090a 0x6ce0d981b101e9 0x1476274851d0705) (w 0x844109801f1011 0x127c17a845c9013 0x62c27e4435886a 0x13f609b82108317)) (q (w 0x5960b282a7080d 0x20661c8838d0a1d 0x87a40dc1bb0879 0x102a40ec203017a) (w 0x524205481f82c6 0x208e09981749043 0x105420280510805 0x209603387e680a3))))) (q (q (q (q (w 0x18c2413c2a70f31 0xa4420448298842 0x8b414884ba9057 0x88423e87828977) (w 0x20be05f835c905b 0x184e1c980bd0c25 0x60a418c24b0bf5 0x1a8c3c14183882a)) (q (w 0x12bc2fe46a3817a 0x20ce20a825504ba 0x207a41ac8310b49 0x92427e481f882a) (w 0xa543b482b489fb 0x97436a85fc906f 0x10541d384ae8dab 0x76c418827c9073))) (q (q (w 0x20ee1d784ae9063 0x1b5620a82550da9 0x1eca418c8310b49 0x81c2e3483d882a) (w 0x92c10b483f840a 0x210e12686309083 0x1b2614f80c10d91 0x211612a84151075)) (q (w 0x10543c6c2550f19 0x212612585a4908f 0x9f2386c2550e19 0xc042a24835906a) (w 0x213614b85d29097 0x9f2427c4330c61 0x4cc3834851841e 0x120424948538832)))) (q (q (q (w 0x215e1c9877890ab 0x21663e0845109c9 0xae242dc04b0359 0xd14032883d109a) (w 0xc6416882cb0abe 0xd1605487668597 0x197241ec36b0ba5 0x28c23f465d8726)) (q (w 0x12fc054820701b2 0x203a426c2bb0512 0x814108485d8152 0xe5421c849e90bf) (w 0x218e12a84ae90c3 0x219620a824b04f2 0x12d41e4838b0b4a 0x8438f48678782))) (q (q (w 0x11b418c886690d3 0x17e44188413082a 0x13dc3a481f290cf 0xdfc43284eb0716) (w 0x192c3ad8761102e 0x6e40b585e907ba 0x103c125827d04f2 0x12d443385a507e2)) (q (w 0x19442d248178782 0x16dc15481490daa 0x60c2018051080a 0x1461688415081a) (w 0x8440f282050315 0x9f413c81b70436 0x36c125868f0266 0x16442f485a500ce)))))))) (q (q (q (q (q (q (q (w 0x126440b85f100a2 0x1462fc83c1096a 0xae414882971079 0x59404282728437) (w 0x60c2db80bd0ba6 0x36c059821b0be2 0xf3c1a0855f00ca 0x11b418c83cd07a2)) (q (w 0x104c168818f082a 0x2132042c4b11062 0x7cc03280db0e26 0x1be427684c509ee) (w 0x10941ee873d04fa 0x596240824b0926 0x60e1d4836f07a9 0x1a340c7c71308a1))) (q (q (w 0xccc103806501b6 0x13c41bb851108fe 0x1cf413e86f90c62 0x92c249842507ba) (w 0x186c0b287690902 0x86e1ee875b0496 0xd6a139c64b0fad 0xb4614b8347072e)) (q (w 0x17c42f4821b0b49 0x17f40b58085081a 0x2162fc85df0962 0x97c00f80a10fad) (w 0x36c06e824d0082 0x1a9413d81750e7a 0x1c5c2af81ed04fa 0x86e03383190682)))) (q (q (q (w 0x30a1bbc4c30a65 0x147430d43cd840e 0xf4228873e879f 0x92c347868d04fa) (w 0x19c06e80db0142 0x4bc0f2817487a3 0x1cf41e885a48a23 0x145c19943d18bd2)) (q (w 0x2141e885908667 0x1442ef84b10bfa 0x31431b40518bf2 0x7b4423827a810b) (w 0xd0410d855f0bfa 0x20c4209841508de 0xe0417c850e83db 0x177c1e583c906fe))) (q (q (w 0x28401084bf03da 0xaec06d80dd007e 0x11bc18c871700ce 0x7b64188413082a) (w 0x17f40b2c1650b49 0x17c418c83410596 0x7b42c885e9081a 0x1054418846b08de)) (q (w 0x1d2a10dc5f90826 0x177c1e4838b02ca 0x10342f885e90436 0x11bc18c81ed0b22) (w 0x104c20a805108d6 0xf2a028c5f91062 0x59619282bb05be 0x18c02e84bd09ed))))) (q (q (q (q (w 0x1442fd41ed83e6 0x86e12c873680a3 0x1442c881ef1069 0x13b40a784be8597) (w 0x104e0f7846487a3 0x17f2235c26f1075 0xdd42484517908a 0xdfc19045338906)) (q (w 0x131a2afc3c70792 0x124a2c8c0b70176 0x207a2fcc485048e 0x1ab41ad85f10522) (w 0xb2c0288487068e 0x2ec40583f8890f 0x10bc356850d08e6 0xc0c1f386308c6f))) (q (q (w 0x207c14885e906b6 0x96424386370be2 0x864165816b00a2 0x33c1d486ca8597) (w 0x16dc32f82ca890f 0x1443c8848104be 0xb2e2ef85fb0a2e 0x16dc235c41508d5)) (q (w 0xb2c30387c30bfa 0x1aea165c5fb0bbe 0x120402885e91092 0x177c12a88390bfa) (w 0x145e2fd82cb0ba6 0x177c303846b0bf9 0x16922f4c5170bf6 0x1b2c059821f0406)))) (q (q (q (w 0x18de2db85f1874e 0x177c30385f10bf9 0x16dc16585d30bf6 0x1443bc85170bd2) (w 0x118c0ce845c8597 0x17a614c84be8a2f 0x20b22f8c0bb0ea9 0x192e05e803b0072)) (q (w 0x82436ac4c509bd 0xe2c4194737823e 0x124c20f851c8e97 0x12041cc83970c36) (w 0x177c165846b0bfa 0x17ec12580510ba6 0x1d2c40e48178b4a 0x174c16588170b6e))) (q (q (w 0xb6c22e45b78b4a 0xad22e9c41f0922 0xf5a3a5c2f505f2 0xe2c22984b306de) (w 0x12642db85df0596 0x1b5408f481780a2 0x177c08b88168dab 0x9542358636902f)) (q (w 0x16dc40b85fd1072 0x12dc256446b8bbe 0x13c22efc5fd0b6f 0xe3c2fec25f04b2) (w 0x120424e869b0ba6 0x177c02885fb0596 0xe2c229841504aa 0x14423583c10596)))))) (q (q (q (q (q (w 0x17ec2d287b90b4a 0x10bc35c860e80a3 0x105623983f88597 0xf2a235c37f0a99) (w 0xcaa2a6c381064a 0x714231432b8702 0x177e06084be8b4b 0xfe22fdc1570d91)) (q (w 0x842307c1bd038a 0x80c13b865102da 0x524094817a82db 0x1ae60d284648c6f) (w 0x4be285812f09e1 0x1b2602d80bb01b1 0x1644263829f06bd 0x207e17d8624902f))) (q (q (w 0x12b2418c3af0f0d 0x110c1d7826f0962 0x20d621284929067 0x5c40ba81b702b9) (w 0xd7c020817082bb 0x124a41cc0bb00b6 0x974250483b890a 0x21163e684ae907b)) (q (w 0x131a423c3f50445 0x85a424c2c30532 0x20d2426c249026e 0x91441d4835849a) (w 0x1ed63da84ec90cb 0x219e00c801f02e9 0x572418c11b1061 0xbec22e486b89be)))) (q (q (q (w 0x92410b486d85e6 0x6740ba486f8256 0x21ce03f805290e3 0x122624482350945) (w 0x77c0b981c108c1 0x79c0ef84ec88c3 0x217e123885e83bf 0x89243ac0370571)) (q (w 0x17c15b4877824e 0x2fc323405f8532 0x64e02881928c8f 0x9b20adc05102b5) (w 0x1440c0426d80a2 0x2e028800a8303 0x4a007c051001d 0x1443ff401380a2))) (q (q (w 0x1ffe16d82b480a3 0x21e6060829906bd 0x8aa43dc00b0a81 0xbe43f6422b8196) (w 0x21fe12d84f090fb 0x13c2440c3750fd9 0x10343df48838372 0x2216148835e8f7f)) (q (w 0x21ea18ac2030629 0xe6a43dc013001e 0xf7a443c2bd057e 0x64a444c00b0026) (w 0x1c0c3e0488b84e2 0x223e1258496911b 0x2022448c4770421 0x65c13b489387ca))))) (q (q (q (q (w 0x13c244ac2111012 0x221a44bc2430492 0x10b425648998a5e 0x227612282789137) (w 0x64a02bc05701b5 0x135409e489f81c6 0x9ac132819289ab 0x137c1ee87c084cb)) (q (w 0x2226007888884d7 0x228612d81e304f5 0x47a366c6cd0325 0x106c32388a3837a) (w 0x8960b182248837 0x1282452c19704f9 0xdc15b48a7886e 0x842454c29906be))) (q (q (w 0x115c13b48ab8342 0x124c34d85fd0942 0x9da456c4810496 0xf62457c4a11036) (w 0x13040c948b1866a 0x1be413b44c184ca 0x22d621b845e9167 0x854109819f0279)) (q (w 0x1f2e3e58406916f 0x2062223c4470809 0x107c41448b9897e 0x1fd63fa88049053) (w 0x22ee0bc81770135 0x36c45ec0650aa1 0x22ca460c11b117f 0x17406c48b384be)))) (q (q (q (w 0x32c28a48c38176 0xddc21348c5818a 0x231e07280ec86ef 0x1f5a464c4e11031) (w 0x7d40c9415782ae 0x95c43f48cb83f6 0x233612080f490ff 0x1aa2467c2650459)) (q (w 0x1ad2468c0bb053e 0x234e251849f04b2 0x89a134c2691115 0xc8c1e4488b84ca) (w 0x235622888968647 0x36a46bc3b51111 0x814318405b80b6 0x236e0f1889691b3))) (q (q (w 0x842427c431109d 0x45c0c148dd8256 0x19d60aa867491bf 0x207220dc0030835) (w 0x19406e48e184ba 0x99436b84c091c7 0x110642584408daf 0xf62472c1310429)) (q (w 0xa4420348e7866e 0x110c20248e98c9a 0x23b6093858111d7 0x23be0c382431011) (w 0x852478c0b30f49 0x4e408e48f3840e 0xd72426c84d042e 0x3142a048f58176))))))) (q (q (q (q (q (q (w 0x23e619b83d491ef 0x1cfa47dc02f06a5 0x49c11448fd8486 0x24060ee874091ff) (w 0x236e13c88db04f5 0x4c40ae49038bfa 0x57647f888a8263 0x222e03880b101e9)) (q (w 0x39407f80510129 0x20c089405181da 0xc1c04d48ff875a 0x64a183c0830226) (w 0x58c3e749058396 0x241e0f585fc8f9f 0x95421684bb0811 0x23a423a8609093e))) (q (q (w 0x241c13e44bb8726 0xa2427948e984f2 0xa3a279c1390fba 0x741f547dd85ce) (w 0x23a40c28896920f 0x240e22888e99206 0x84a484c06910e5 0x20ac351490b840a)) (q (w 0x1e7c05e8611085a 0xd244024611817a 0x20ae05785408f3f 0x1e7a348c0af0d21) (w 0x1f0c3dd835d04c2 0x229410b479f817a 0x227c08848a58492 0x24360208360913f)))) (q (q (q (w 0x15b2487c291056d 0x2ec4814885910a 0x2122488c0a90156 0x212615d82b9050a) (w 0x1cca481c05d1205 0xd84286857905f6 0x1cce25e886a85f7 0xada435c5010515)) (q (w 0x2ec02d491385b2 0xd740e2860880b7 0x1e7a17dc2fb0a1a 0x182605e87bb121a) (w 0x143a3cfc85102e9 0x15e41a383e70526 0x2521f3c35d06c2 0x1eee147802d0052))) (q (q (w 0x21461cb834706b9 0x252417c349105d 0x304373490d80fe 0x152c3e882168dcf) (w 0xc0439d47d18266 0x245623c835a8e77 0xc1c085837b0225 0xd1c16143078102)) (q (w 0x1526141854886f7 0x1e2a461c8c30239 0xa0c33249178742 0x4dc27988c29233) (w 0xe8c32748c3842e 0x1aa412a889a9237 0xd8244dc0bd0d46 0x226e05e889b0716))))) (q (q (q (q (w 0x24761de83b50e51 0x8439f883908a1 0x85c23e8205040e 0x247e099842b0a96) (w 0x1992490c3dd0ec1 0x11d43024923852e 0x7140c546ad8d5a 0x249e1738342924b)) (q (w 0x9f413c81eb10fd 0x24ae03085909253 0xf22030c0610d19 0x1fc3ec47db8fb6) (w 0x1f6e1c987da8fb3 0x10f624f81c50879 0x177a24fc4b90a01 0x7043b540bf817e))) (q (q (w 0x12e63f286c509d6 0xae415a801d0515 0x1be03780f48bbf 0x131a362c2971135) (w 0xfda3b5c0ab0152 0x241a496c47906ae 0xfea483c68d0272 0x1b6a496c92d0f62)) (q (w 0x974351492f9002 0x4642a74931852e 0x24d62c885069267 0x1d1a49bc0cb0459) (w 0xa7c1b0474780c6 0xd243f5429f8176 0xa5c3f088588fd7 0x23be10288ee90b3)))) (q (q (q (w 0x14ac15c84e30fd1 0xfec3f6839b064e 0x182c3678479068e 0x18c15b44e3852e) (w 0x1fb429384bd050e 0xd841a382ff0736 0x2f42fd87830d52 0x138a1cdc7e1052e)) (q (w 0xa5c35484330862 0x138e0b389368867 0x842293c3e502e9 0x137c09c84c50486) (w 0x30427e811f100a 0x80c3288647043e 0x4e61b783648183 0x23e21e8c14b07a1))) (q (q (w 0xb8421344fd875a 0x1da417a891485c3 0xf4427c82208a57 0x17ee10180a90156) (w 0xae23b4c7930359 0xf323a7c0db0e9e 0x84c01b80630406 0x5d201bc0d701ba)) (q (w 0x4cc033868f036e 0xf361d483d682eb 0x23e606880c904fd 0x245621084191011) (w 0x24de06d801901ad 0x24e612682450ff9 0x24ee37e86ff09d9 0xb0a46ec24f11b9)))))) (q (q (q (q (q (w 0xe4c3ea880106fe 0x13ec13184810e32 0xfea131c301098a 0x1c4c06d80390076) (w 0x82401c87d689f7 0x87c111893701b6 0xd9201cc6730eae 0x12d4238493d8502)) (q (w 0x1852238c40d0eda 0x120c41443298652 0xec443d44b5890a 0x92c13b43b1876e) (w 0x49c00687ca876f 0xd1c1ba835a8c2b 0x1f2e16f87fe8edb 0x116e20c845b0bbd))) (q (q (w 0xad23ffc2e30a39 0xbe4318493f852a 0x250e05986189283 0x6b24a2c1ad0271) (w 0x16dc2c04947860a 0x9541c5842d093a 0x15fc20c85748b6f 0xf0422985b708ba)) (q (w 0x18c22dbc779065a 0x22741c0848f0dd6 0x78c0f5837504f2 0x1de432b857f04f6) (w 0xd822dbc5b7065a 0x2a43eb46eb8526 0x23740a782470156 0x5d43478649102a)))) (q (q (q (w 0x53e10180670266 0x1a3e167839f1289 0x1eba44ec67b0965 0x25260938945819e) (w 0x120412e86610f41 0x3d403c82d48cc3 0x29c33d811711fe 0x20742b7858104aa)) (q (w 0xd5429680d311c2 0x44006857f0496 0x10cc29840d38012 0xb5419b88bb0c2a) (w 0x2cc07f816b0cf6 0xd5443b822d0462 0x1e407784990432 0x34c093811b01ea))) (q (q (w 0x94c1258643002a 0x16dc2b98191031a 0x44004857f0a82 0x107c43e40ff801a) (w 0x1254249835f06ea 0x126423b847d0c2e 0x34c137822d0166 0x94c1258643002a)) (q (w 0x15042bf8191031a 0x49c2db85730012 0x3fa16ac00d0022 0x9bc16a8213014e) (w 0x92c321801501a6 0x15fc0c8818d04a6 0x3400880090a82 0x23d2069c5b70ae6))))) (q (q (q (q (w 0xe0c2288347072e 0x3fe28980ab0152 0x120416ac6bb0ae9 0x15fc12580d30b02) (w 0x3400880090a82 0x15bc4a4852c81a7 0x10ce00680090022 0x54053811b0af9)) (q (w 0x15cc1b786430866 0x6440c682530b6e 0x34c291857f0496 0x44004800d0a82) (w 0x120412582d481a7 0x242a080d30b02 0x34e2bf800d0022 0x4e20c6c0cf0dad))) (q (q (w 0x93443f4191874e 0xa040c842539252 0x1bd41b6419181a6 0x150216ac0d30502) (w 0x10ce28a82790496 0x6441dd84b70955 0x646219825508a6 0xea425284591019)) (q (w 0xe4059836d0716 0xb4c12e827b03d6 0x34c16382cd0502 0x20320c8c1910a32) (w 0x33c1b683a905aa 0xb1c166828105a6 0x6460c8852d01a6 0x224216ac0a706a5)))) (q (q (q (w 0x10ce34d824f026e 0xe6a22cc42f0fc5 0xdec18a44a58782 0x117408f8327063a) (w 0x102c208842d02d6 0xa042298531080e 0x145427f84190a82 0xb1c16681910e86)) (q (w 0xc560a480d305a6 0xa5c3f087470ecd 0x13b418084e1062a 0x80c40e8221037a) (w 0x10642fc8433017a 0x1d0c28a854109fe 0xb4c16382cd0322 0x14cc14f431581a6))) (q (q (w 0x1d1c1428859109e 0x214c38587e507ba 0xdee20c85f9052e 0x102c20181630821) (w 0xd1c299835a8ae7 0x18c424187708afb 0x117c193831d03c6 0x14c42b9842d08ba)) (q (w 0x17e418a852d06f6 0x150427f84190866 0x1d0c28a828108a6 0xb4c16382cd0322) (w 0x12c43c542c781a6 0xb4e23a835e859b 0xc5606d886901b9 0x1d621bdc0a90979))))))))) (q (q (q (q (q (q (q (q (w 0x20ba219c3dd0c1e 0x21622dbc41b1192 0xf2a30ac06300ba 0x1a1c2b246f58702) (w 0x1d0e0f786f28d0f 0x24a3acc03111f5 0x1462185c09d0616 0x1ea23d0c0c7019a)) (q (w 0x2bc28c480d8406 0x1d363a682b6905f 0x76c10086e10b2d 0x17401e80da90a7) (w 0x21a6033874e90b3 0x1aba43bc32f0e9d 0x1c942cb46af8546 0x21f631d85f68e4b))) (q (q (w 0xc4437480f706f9 0xbbc2b28097013a 0xa4438b8319065e 0x6bc0d580f906da) (w 0xc40178141034e 0xac2cb8145004e 0xdbc3ac402b8e4a 0xae01585e5028a)) (q (w 0xd9c0a381ab01f1 0x1e84018828f05d6 0x3f404e402f8062 0x1c8c34340f7812e) (w 0xc414181470356 0xdbc14785e505d6 0x17ba017c031005e 0xa9c41740fd90fa)))) (q (q (q (w 0xa0c09480fd06d2 0x1e84017834f0062 0x29c420402f8062 0xbc1a981290b56) (w 0x92c301402f8c06 0x139c3de40318422 0xabc1e583c90f82 0x30a0a0c7610566)) (q (w 0x50406e80db0142 0xf7438384fb0512 0x3f62f785f701fa 0xabc156862b0e9d) (w 0x180442984708283 0xc64197832d0aca 0x1c420a2c5e50572 0x85c103824b097e))) (q (q (w 0x4a406a85ab0062 0xdd402e8289050a 0x17bc15983c90796 0x51e017836f0bca) (w 0x1144102888304f9 0xc412587b9084a 0x35c2d586030152 0x105c0a2805d028e)) (q (w 0xd540b5821901fa 0x17bc0a082890252 0xac017836f0bca 0xc423d83e907d6) (w 0xae2f781290b56 0xbe2d582030061 0x694018c19d04f9 0x16f4094802e81fb))))) (q (q (q (q (w 0x174340402b8056 0x1f9c20d80ac805f 0x137c45180010c96 0x88443f84c5099e) (w 0x2f410f825b04ae 0x2ec02b81f28283 0x13c4262845109ee 0x15e13e82790372)) (q (w 0x81c10282170156 0x180c09485ab0496 0x247c37041458bb2 0x2dc06d41478496) (w 0x51c0338314834f 0x10940a283eb1072 0x176430181290832 0xae23e847b0056))) (q (q (w 0x17ba0a2c1e50dc1 0x1dc42d5402b8056 0xae30184770056 0x4a401587a90b55) (w 0x8f407a402b8c06 0xb64145414781da 0x6be23987948357 0xc3418381c910e5)) (q (w 0xe3c27841c980fe 0xcdc43d423d9202 0x1f342054307867a 0x334063893c861b) (w 0x161c3a1434f86ce 0xdf62c184530b4e 0x102e19a833b10f5 0x216a0e1c1f10385)))) (q (q (q (w 0xcb422e43118622 0x18ae072887a899f 0x16aa0f3c1e708c9 0x33c1b646818776) (w 0x18c02e84be8d0f 0x1c4632b859e8dd3 0x1662392c5870c59 0x104a3a1c0bd04de)) (q (w 0x7ac3a947598832 0x1d6423280230586 0x1c1c385875b0ef6 0x16843a9c3dd0832) (w 0x1d662d483730632 0x1e2a3b2c7030ec9 0xee443d43b18762 0x31c2a047958766))) (q (q (w 0x10f621e84a2818f 0x632205c40b07a5 0x1ac371418d822a 0xd418a87228dc7) (w 0x1241b647a180ca 0xa9c1b440498096 0x32606482288fcf 0xd4c141890f06d1)) (q (w 0x20ae058882a8453 0x169a063c0cd018d 0x3dc2c1832d0402 0xa4402a8067056a) (w 0x154406383690452 0xb9c175828d0e46 0x1e542cf83530506 0x8f41e340f78752)))))) (q (q (q (q (q (w 0x8040c985830466 0x1eec04e81cd03fe 0x1544014802d022a 0xa0c2b58723051e) (w 0x13242d381a50846 0x1684240861b0d12 0xa41e187908053 0x33c2cc82b50632)) (q (w 0xd941b385a90522 0xd4c07b859f0506 0xc643c285508053 0xa4415b82b500ca) (w 0xa41a983650506 0xa34063402981ee 0xa407b836706a6 0x71424488428053))) (q (q (w 0xb624084a30c4a 0xb424980fd0bf9 0x128c1e3837f0a16 0x120416b83670716) (w 0x1f9c41540f78b3e 0x120407b88610b46 0x3de2d4859f0052 0x238c2a8830711bd)) (q (w 0xa416480f7014e 0x3dc066882a81ef 0x193c43d40f78052 0x3341b582a5034b) (w 0x3dc014882b0f2a 0x3de335836c8053 0x3da0e6c13f0065 0x21ec0418095060a)))) (q (q (q (w 0x154408a8055118e 0xa9407b409580ca 0x20c08680e10a82 0x154403880c7022a) (w 0x25604a81a500ca 0x1fc152862b0219 0x25441580f7019a 0x3740328551022a)) (q (w 0x10343e288ce812b 0x20c2a081ad02c6 0x9ea063c56b00fe 0xe43b981a58332) (w 0x1a1c2cc822984ba 0x8f601480b306c6 0x44c08780830c55 0x1dc4668278821f))) (q (q (w 0x9543398599031a 0x174265856b021e 0x1e6c2a8893701b6 0x45404a80a7047a) (w 0xc52175c79b0aa2 0xcbc39182b9007e 0x9542e5850e86d3 0x133408a810f0636)) (q (w 0x401f80ad0572 0x1d32000c0a101aa 0x1544000810f862a 0xbac06a816506d2) (w 0xdbc2cf8095047a 0x2cc08740018052 0x6cc177409581aa 0x4540c683190506))))) (q (q (q (q (w 0xfc2cc82b9056e 0x15ac06a80950172 0x2560008079014e 0x7340c9410f8eaa) (w 0xb9c03f80810a82 0x38c465809d0126 0x1e42b5811501da 0x19c2658583013e)) (q (w 0x43c06d80550032 0x660538001012a 0x1aec20b87890b4d 0xa342d484810926) (w 0x3d407082410a82 0x20ac03c811501da 0x25600082a70b42 0x38c2d388cb06f9))) (q (q (w 0x2434049810d067e 0x6b40258047022a 0x167c2b58363012a 0x1e4162802906de) (w 0x6407b40018002 0x19443b40018002 0xdbc2cf80010aa2 0x181c27740018052)) (q (w 0x93427740198b96 0x67442a85a8812b 0x97c3a2809504fa 0x1e5416b831b0032) (w 0xdbc2cf80010716 0xdfc2d440198052 0xa41b7859f0032 0xa41b7859f078e)))) (q (q (q (w 0xe2c1e480010716 0xa41b7859f0002 0x6637480da8003 0x9e413d81990071) (w 0x25600086808053 0x16ac1b784b10815 0x160a07ac0950002 0x12c33280970402)) (q (w 0x15443cc8291008e 0x1012025c0950e46 0x119c11f819303a2 0x3ce17780f30852) (w 0x1544238878f0b05 0x76c079807905da 0x95413c827b0482 0x6b4221878b0e56))) (q (q (w 0x16ac1b3836d069a 0x25441582c50002 0x3ce16480f50ad6 0x15403c82010cf9) (w 0x1bb406d85510b06 0x3ce07980b30f36 0xc6419f88bd0e9d 0x1afa079c09501e6)) (q (w 0xc6419e845d096e 0xcb43e684a681ef 0x43e2d3859f096e 0x3dc087836f0f09) (w 0x169c20c85710aa2 0x25400085ab01e6 0x43a079c5a10b52 0x25a07bc5a70832))))))) (q (q (q (q (q (q (w 0x19c2c182010092 0xcfc025831500aa 0x1e842a8807901ee 0xd43c9836f0b3e) (w 0x16ac2d485a101e6 0x21ea024c0950002 0x42d582a50cf6 0x12e04a87990092)) (q (w 0xcc09f8115028d 0x132c04f854100e2 0x15442c1805500ba 0x1e6c376893701b6) (w 0xa204bc0b301ae 0x1a2c12a859909f2 0xbc4187850f095e 0xa443a3867b10f6))) (q (q (w 0xd441a6809706da 0x25402480010b56 0x167c025837f0702 0x80408a86e28053) (w 0x199415a85830632 0xa3c39185510522 0xa41a983650506 0x167c024804b1056)) (q (w 0xa62d485a1012a 0x12c43c983b10d1d 0x16ac014836f01ea 0xa604a80490002) (w 0x12e000867b0b55 0xa42d080f70b51 0xa604a80010b56 0x4e41d280b31181)))) (q (q (q (w 0x21ec014836f0c72 0x12400085ab0096 0x18dc1f54029812a 0x16842d183dd0db2) (w 0xacc024c583081a 0x12e06d86ed00aa 0xadc02a80670091 0x10cc25f893a8093)) (q (w 0x10342d085a30e26 0x13e43108598812b 0x77429340978166 0x25c287893b0a66) (w 0x160c2d0840f07fe 0x3740508021012a 0xa4402580490566 0xf1c1e5831b064a))) (q (q (w 0x195c2d385a908d2 0x12600085ab0052 0x2cc06d82b10095 0xf2c234804906da) (w 0x12601486570b4e 0xf7438284fb0fad 0x256055837a8097 0x241204bc2f30a55)) (q (w 0x1a3204fc23b0352 0x4b437040f38036 0x19a429e81e5097a 0xadc02f8293087a) (w 0x15f428e405f80ce 0x14dc0d540f58992 0x8c0d083e505c2 0xd6c23c888c81ef))))) (q (q (q (q (w 0x1d4177410f86c2 0xafc1c24075851a 0xb1c28d412d8712 0x34e069857a835b) (w 0x73607283a30ff5 0x191211dc5330c61 0x6ec22b82ff06ea 0xb8c13b84a30942)) (q (w 0x92c30d84810ee2 0x6e416e8630847b 0x1bfc13e8279092e 0xac41e5423f8dfa) (w 0x169c37785a8854f 0x5bc39b42bf8b42 0xd6401d8223043e 0xb6c16f82bb0f96))) (q (q (w 0x22bc17183be82df 0xdd4240861b0926 0x181c17f8481092a 0x11f443c42c98c5a) (w 0xa44156830c85b7 0xfbc1f4847906be 0xb863dc856a855b 0x1872173c24b0ad5)) (q (w 0x1e1a175c6d90f62 0xb842bf42ed8236 0x11ac1e442e184aa 0x12ba179c801078e) (w 0x1192186c4730d8e 0x20a419384c902de 0x197c33082451272 0xbfc1cb825d086e)))) (q (q (q (w 0x212a0b7c4810c5e 0x196218ac81b0dca 0x914126873b0382 0xbfc12e816f0592) (w 0x16742cc84810c5e 0xa2415a416f8b52 0x142c18182f7084e 0x132416e85688593)) (q (w 0x21d425f434d8f96 0xd2431882c905ee 0x18941b0835b068e 0xc0427687fd0a72) (w 0x71431242c989e2 0x23b406943518c0e 0xd8e08a86d681a7 0x1d5a1b3c0a911e5))) (q (q (w 0x19c30a436984b6 0xaac0d9814686f7 0xdf625889168557 0xb321c2c24d03d1) (w 0x2c0d64389875e 0x120c1ba8494874b 0xefe1d387928763 0x1f4c1ea83350965)) (q (w 0xfae17c881e8787 0x150c1a382870a15 0xa1e21e835d05f6 0xbee17b82f50c49) (w 0x7e40ff8269113d 0x7141fe41f98132 0x6ac15b41ff837a 0x10b434541ab8572)))))) (q (q (q (q (q (w 0xf5e1d183d687df 0x1421b2c76906c9 0x1432028c0710162 0x95c01c43f587ea) (w 0xed42554039830e 0xffe17c86dc876b 0xf2a205c0f311a9 0xa8440d83210f96)) (q (w 0x139c27585090a8a 0x1cd408f84df09ca 0x94411c82370436 0x102c0cc85cb0c26) (w 0x18d437282290172 0xfc43b9825d0ce6 0x20a41c08490823f 0x91439a83150c62))) (q (q (w 0xfc408f84810c5a 0x66412e85cb0dca 0x168a08fc7730c6a 0x1b9411480b90816) (w 0x1dcc12e86730c6a 0xf44352411f823e 0x91411d42298e7e 0x77407b85a9092e)) (q (w 0x1a940b2817103ca 0xa44337866500ce 0xf1c1c582f506da 0x18840a480290796) (w 0x16ac059816b0462 0x114411440f78002 0x28407b85990172 0xa4433285c90042)))) (q (q (q (w 0x1bfc1e3838b06da 0x28601480b30dfa 0x2e606b892b01b9 0xe3416183210de9) (w 0xd4207bc55f0722 0x2b436442298726 0x8de23c892c815b 0xe2c3c1868b0b31)) (q (w 0x8e614b83930b56 0x8e421687e50b41 0x1ba419282b88473 0x8dc29e853f09d6) (w 0xe4c1c8838d0472 0x43a11bc7e1052e 0xadc27080210b92 0xc941bd850f0efe))) (q (q (w 0xd1c1e480bd012e 0x8dc302836108f2 0xb41e7410f852e 0xd1c2d4834d0872) (w 0x8de23c829707ee 0x13ac37489130571 0x8e621f853d0a7e 0x12f426f889b0fd1)) (q (w 0xae438b801d00ba 0x12c411c82f7106e 0x167c2d382370b56 0xfdc0e08349068e) (w 0x8de23c829707f6 0xd4a11dc4810cbd 0x4e441582911232 0x1c441b783a7077e))))) (q (q (q (q (w 0x4bc1f442518052 0x9dc2398483038a 0x1dd417b883b0d76 0x1064209870103de) (w 0xac43978408825f 0xacc0b942a18522 0x18c434481c1035e 0x1044150857d0a3a)) (q (w 0xcb40978245049a 0x104c21682f70e02 0x5ac128859d0eea 0x16a42d1841908a6) (w 0x104415041af83de 0x18c4000859d0afa 0x104c45a842d0e02 0x8ec43284350eea))) (q (q (w 0x5ac0d785ab0902 0x16a42d1841908a6 0x2dc30541af83de 0x14cc34480290b3a) (w 0x213c24186a50b8e 0x7bc1ee872d0eb6 0x8ee2d48419035e 0x1dd2097c12f0b51)) (q (w 0x144409782450476 0x4be2d481ef00ce 0xdbc2d586630c71 0x1f942d1423b8002) (w 0x36a128c42d0886 0x12c41d784ad0e86 0x19c11d859d04a2 0x9462d5812f0b4e)))) (q (q (q (w 0xa8614287010575 0xace2a888310b55 0x4d609a882102e1 0xc7c17d82b30b3d) (w 0xd6c1a3850f0636 0xe5c12841718b52 0xbd440c850f0b3e 0xae409785a702e2)) (q (w 0x5c6332828500ce 0x5c426680ad097d 0xd4a056c7df0e8e 0xe042854171851a) (w 0x131a128c2530cae 0x3f442a42538be2 0x2004131837f005a 0x8a438c8607078e))) (q (q (w 0x8641c984810e7a 0x98e2d585a9005b 0x8b2159c7170b05 0xd8405982b302c6) (w 0x181c1f582fb04aa 0xfb2159c3990b52 0x5c248813b05be 0x3142a084d90846)) (q (w 0x8b427184ed0ffa 0x20d412a825904be 0x11e434e413b8902 0x128412a813b045a) (w 0x15b42028291085a 0xfc42d088350cd2 0x10340b582b30902 0x4ee2d385a902c6)))))))) (q (q (q (q (q (q (q (w 0x65414380b302b9 0xfc43f5866900be 0x1c7c010866480bf 0x172402d80db06b2) (w 0x160c240805f00ce 0xacc09d82310b52 0xa441a680f480bf 0x222c2a080cb1212)) (q (w 0x9042a88117010a 0x167c35d84190ae2 0x58c2d084810606 0x16ac131805f0b52) (w 0xfc40d785a081eb 0x16ac02f80f50b06 0x3d6000859c80bf 0xcca02fc5ab00be))) (q (q (w 0x188402f413b85f6 0x1ac45f41af82c6 0x22fa131c1af0166 0x2cc0b1817b03f6) (w 0x98c47b417b835e 0x5ee0d7817b0086 0x16a2131c04311ed 0xa1e2ce82ad0832)) (q (w 0xa1c06480d10321 0x98c0c085a70166 0x58c0bd8129027e 0x32602f81af0b42) (w 0x15ac064826d0449 0x68c0c540c980be 0x22c13d81c5046a 0x1940f887a70c86)))) (q (q (q (w 0x58c3d740d18662 0x67c360417b80be 0x7ac20e827d08ca 0x5ee067817a8303) (w 0x5fc3a18129050d 0x15b402786d1045a 0x15440fd859d0f9e 0x8642d0849901a2)) (q (w 0x64602f816302f6 0x21141e0831d0fd9 0xf9c1c585330e56 0x12643ad82bf0512) (w 0x16a42d085a70832 0x68c23c88848347 0x644136822d0166 0x58c0bd859d0ad6))) (q (q (w 0x14720c8c5a700be 0x10b439585d30782 0xe2c3a582910ae6 0x1a241ae835f06ea) (w 0x9b4239847907c6 0x8b405982870346 0x58c0bd85a90b3a 0x15ac13685a10b4e)) (q (w 0x1ec33e417b80be 0x78c318837310f6 0x117c18c831d064e 0x654216844b08ba) (w 0x12a41d784b680f7 0x5e40bd807b095e 0x1544432819102ee 0x168420c849901a2))))) (q (q (q (q (w 0x17c06485a90b4e 0x99c02f826f0432 0x132c2e4407b80be 0xa4414c8135034e) (w 0x169c2218067015a 0x17c056c59d025e 0x17e2d0807b0b06 0x8ec2cf80a10dd9)) (q (w 0x160c2d480a180ce 0x12ba02fc07b00be 0x150203dc36d0802 0x70c2a840c980fe) (w 0x45c1ec8759060e 0x16a424085a30c52 0x34624c84b30b4e 0x167a097c5870f8d))) (q (q (w 0x16a42ce812f01a2 0x14743fb40d18002 0x97c2bb834d0ffa 0x18943fc84a10732) (w 0x16a4240859d0436 0x4be02f83c10002 0xf3a09ac2370c09 0x4d40bbc3971272)) (q (w 0xf042298577069a 0x10ec000859d0b52 0x4bc02f85a30872 0x1672068c05f01a2) (w 0xb600085a9005a 0xb601680d10b3d 0x1672068c23f0795 0xf1c3bc8029021e)))) (q (q (q (w 0x4540638112825f 0x16a40508583010a 0x16ac13780cf0d0e 0x169c097838b005a) (w 0xa433885510cae 0x167c02f85a30b3a 0xae43748818818f 0x4d632b832d0702)) (q (w 0xa5c08787e10b52 0x168c2cf812f018e 0x127c2ef40c780be 0xae43a9806300ba) (w 0x169c4188550821f 0x25c15c810f00ca 0xb42d587e11102 0x16a41ba80c70782))) (q (q (w 0xa42ce82970f96 0x12d2087c05f0b46 0x125c0f184730ef6 0x2262097c27d092a) (w 0x5e60f186310602 0x119422f8327109d 0x120c246877b02f2 0x121c2ce417988e6)) (q (w 0x8640c581ff0aee 0x31c2d486fd0dfe 0x43c02f85a3005a 0x15dc09c859c82f7) (w 0x140c49d41918522 0x5ec13d81e308b6 0x4bc0bc8491083e 0x16a437e86ff0782)))))) (q (q (q (q (q (w 0xe2c0c8810f0b46 0x4be02f802d018e 0x5e60db81bb07f9 0x5ee1ee870905d5) (w 0x177c29982f50fd9 0x15140bd8539084e 0x140c37f86fd0602 0xc0429788871276)) (q (w 0x5ee37e86ff0782 0x5e60ff817904f5 0x168c2d4812f02f6 0x31c1c58191021e) (w 0x31a087c05f005a 0xfbc3f1412f890e 0x17c2d1860508f2 0x1674087802d0b56))) (q (q (w 0xb42d583af025e 0xb74248402d818e 0x130a02fc381078a 0x10840f340c784b6) (w 0x204405685a2821f 0x160c050859d0b56 0x2862d0802d0b32 0x284000879d0b39)) (q (w 0x16a4016859f0b32 0xb43ce85988143 0x167c000859d0b52 0xe4405e86ea815b) (w 0x4be2cf802d0b32 0x24dc26382a70fbd 0x1c9c05e80db0c96 0x16642cf8781025e)))) (q (q (q (w 0x167c1e585a9005a 0x132c3f085b6825f 0x36c06b89370c96 0x166405e812f0702) (w 0x16a4050816b005a 0x1b3c2db412f8b3e 0x2fe05f84c70692 0x16742cf8029078d)) (q (w 0x1a44064417b825e 0x21ec03c807503f2 0xe2c05685ab0ad6 0x904299841706e6) (w 0x3260bd83b1022a 0x1124237804908d9 0x187c29984170192 0xcbc2d385510402))) (q (q (w 0x16ac0508657064a 0xc64117838b015a 0x16a40bd83cb05ea 0x167c097859d0052) (w 0x5440b74029805a 0x2f42d4862d0446 0x166412e80010b3a 0x1672024c583005a)) (q (w 0x16641c583a70f86 0xa41668029005a 0xa2050c0490b56 0x110c05080ad8f1a) (w 0xa402485ab0962 0x167414887f08143 0x2cc05e86df0193 0x2b410e822308f6))))) (q (q (q (q (w 0xa4016859902a2 0x2cc05e80c8815b 0x2b4216881307fa 0xb42cc81510052) (w 0x16ac25880a10b46 0x12601485830092 0xa41d381910c39 0x28621685a10b46)) (q (w 0x16642d184a50051 0x284056c02d0b3a 0x126405640a18932 0xa425880a10f66) (w 0x2b642386a28143 0x167405e85a90c5a 0x974000802d0b32 0x16642d180a10b56))) (q (q (w 0x184407a40a1805a 0x1034016859904ba 0x16aa024c0490142 0xa405080490712) (w 0x5040c085a08093 0xbc03384cb0416 0x169c06b80db126e 0xb42cc80bd0092)) (q (w 0xd7419387ec8143 0x120c169846510da 0x197c21081eb08ea 0xf041cd80a08193) (w 0xb42cc859d0052 0x154433d83068143 0x3d601485ab0f36 0xa405081190305)))) (q (q (q (w 0x1f2207ac8bf01ea 0x16ac05080f50166 0x600080298052 0x9742d480490e49) (w 0x126014802d0b32 0xfc4316800102dd 0x16642d4825d0092 0x22c2000c029005a)) (q (w 0xb7c33640298756 0x12605a8766805b 0x1ba050c2db0dcd 0x29c321808b0482) (w 0x1be0f8806501ba 0x42c03f80a509fd 0x41c32787288117 0x13fa052c0790106))) (q (q (w 0x17ba07ac0850196 0x3d42d9891d0c26 0x3ac04580a50222 0x1e4074811500e2) (w 0xe8c1d68728820f 0x173c066876e825f 0x44409785db020e 0x1e408a808b014a)) (q (w 0x22e07480eb00e2 0x2961dc83b30e51 0x2942e7879d0bd9 0x22a074c12f0bb6) (w 0x23c18b408b8e2a 0x7440ea8053011f 0x3340078113054a 0x1a4407784ff01ca))))))) (q (q (q (q (q (q (w 0x2040458071022a 0x73a052c079014a 0x24418b40cd866e 0x184c2f7844f03b2) (w 0x1342d980cd0bb6 0x40407a8043009e 0x20434884ff001e 0x1e4038808b022a)) (q (w 0x11c047404381ca 0x14c182809a809b 0x7440ea81cb009a 0x39400780430226) (w 0x45434880ef09fe 0x204045807100f2 0x16ca021c0a50b9e 0x1140ec404d8c26))) (q (q (w 0x41408181c9011a 0x247405280ef0102 0x1a643948313025e 0x10c03c81150116) (w 0x13fc042804c808b 0x4bc2f785db008a 0x2942e78043123a 0x15d4366807100f2)) (q (w 0x10e08a808b00ee 0x3d42f787a50b65 0x444085891d0166 0x40738079022a) (w 0x10c05784ff00fe 0x250c086404580e2 0x39c03c811501d2 0x2bc27f807f0002)))) (q (q (q (w 0x17bc12a80710086 0x11413285b304d2 0x3b2021c0770aea 0x3840218115015e) (w 0x2c405781ac808b 0x55433a81c6809b 0x13e13081bf0876 0xd4a029c0f309f1)) (q (w 0x55a045c48f0a92 0x80c30c8221037a 0xb0c40c8322811b 0x21540d08216811f) (w 0x2ac42e4091849e 0x84c0548808814b 0x3361848342815f 0x51a072c4770ee1))) (q (q (w 0x1a4416340e7822e 0x2a412940e99116 0xe3c47440eb8156 0x151c053808a81df) (w 0x332045c1330b82 0x39410940cd85d2 0x2e607580b881cb 0xdfc18d80eb8586)) (q (w 0x3d61e383c91002 0x1cca080c5bf0bad 0xa4c164410390b2 0xa8c20441078cd2) (w 0x92c2a5410b888a 0x4460b8800a821b 0xd3a060c1b70181 0x92c0b6412f8776))))) (q (q (q (q (w 0x55e36e83c882a3 0x5be009800f0749 0x1a320bdc1b70da9 0x92c2b7418180c6) (w 0x13b42fd88248307 0x80c05e82210296 0x646149851c8297 0x124a0d1c4e910d5)) (q (w 0x52a0d3c24f1156 0x13b20a5c20311ba 0x80c46e856f0bf6 0x31e12b80c6835f) (w 0xe2c1d786ad0b2d 0x1bec2d241bf8b26 0x36c32580be8387 0x235a05fc0bd126e))) (q (q (w 0x2ac06c41c7877a 0x11c4a341c980c6 0xc4403b86930126 0x72e0588802808f) (w 0x13b4270841b0031 0xfc41b883c10192 0x95c2c480bd0b26 0x162a0e7c25b04ba)) (q (w 0xd1c38484a504a2 0xa5c367836108f2 0x2f42c981cf0b1e 0x20e7c25d0b12) (w 0xe4439841d18496 0x1e408a890c83ab 0xf2418c80890a9e 0x2dc16b86e91032)))) (q (q (q (w 0x107c24b408980aa 0x229446c821283cf 0x7c613c827d0372 0x22420fcc37f078d) (w 0x3f413e8771032e 0x27c04c421b8492 0x4140b7807901e2 0x13f41ea83a30212)) (q (w 0xc9c15d409f8232 0x4ac10b402d805a 0x32c062852281e3 0x41605588e4818b) (w 0xbb2084c38103cd 0xec43ff41e78742 0x1fca10ec61b10aa 0x121c2dd4225822e))) (q (q (w 0x21c211bc5e30bae 0xb8c213423b8256 0x92c24a8771047f 0x94e38c863084a3) (w 0x1942063c0c709a9 0x8fa0e2c1c1038a 0x61c42f85f90266 0x19741fa8608847f)) (q (w 0x2ac1c980bd0fde 0xa74353835a84c3 0x89a131c3910862 0xb4a133c26f0462) (w 0x1aec24b82850322 0x14cc44582410cee 0x20c42c9841907ce 0x16541e0879b0a9e)))))) (q (q (q (q (q (w 0x2cc2c684870b12 0x24ca0c8c77d002e 0x99c05981910f36 0x99e137872b0323) (w 0x163c359842d095d 0x9bc116814904ce 0x196c04483de84cf 0x405880dd01ae)) (q (w 0x163a044c595014e 0x9bc11681490d6e 0x9a61dd85890716 0xbbc0d8823102b9) (w 0xf7c03e828d01f2 0xc64044826902ce 0x71c2c480850792 0x9bc116838b0776))) (q (q (w 0x234a03ec1910b16 0x125442a82e30062 0x2b441e40318902 0x1632044c0bd04ba) (w 0x202c1fd40ad8fca 0x11e41a38031049a 0x127414b829f06b6 0x22412f8259015a)) (q (w 0x24e2018c5950902 0xe6421d821d069a 0x181c31682970726 0x1652018c5950062) (w 0x165410e808983a2 0x1612056c3930732 0x19409d40f98322 0xd4c14182b7056a)))) (q (q (q (w 0x16541a680d7014e 0xdf435885970522 0xdbc22983c106e6 0x23e43d285848277) (w 0xd4c0b885970002 0x35c1e980a70962 0xcec059836f0ace 0x4ec44483a902bb)) (q (w 0x4ee059836f0d5e 0x22220b8c33511bd 0x5761d4817102ba 0x574167839f06c9) (w 0xea4365836f0276 0xdbc3c981ca8277 0x1ddc2c6415d8752 0x16540b8c0010506))) (q (q (w 0x164c1b7815d06a6 0xeb43c2413b8276 0x12c4350415d866e 0xeb408b83c28363) (w 0x74432141c78932 0x165c2d685930b2a 0x5760ae854f038e 0x21542c68835020d)) (q (w 0xb5c22980890062 0x1e8c1c5870f06a2 0x12040ae88890676 0x246c09d85890b2a) (w 0x74410d811c8113 0x1641a98001014e 0xae40bc8283003a 0xdf42c78297056a))))) (q (q (q (w 0xcec1a088890a9e 0x2242cb815d0632 0x16609d85890b2a 0x12c402c83af07a5) (w 0xd4a02cc0890b2e 0x22741eb408982e2 0x153c19e811902de 0x57404480a711c6)) (q (w 0x2262ca80590b26 0x27c27181bf0b1d 0x15bc2a785850f0a 0x74400081cb11c6) (w 0x165402c8567014e 0x27e044813b0b12 0x46c1ed83af0965 0xa0c361854f0f0a))) (q (q (w 0x1642c9809f06a6 0x1eac44440598112 0x15433f81e70236 0x36c05e80f88113) (w 0x41a044c1b10112 0x96405682e301fa 0x1204018861b10aa 0x76c0dc80890b2e)) (q (w 0x114c09d85890b2a 0x1204083408984aa 0x9e4044827c813f 0x1632044c59503a2) (w 0x16542cb81d10de2 0x56c0890b26 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,52),(2,220453289377796),(5,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(12,26642399250),(13,30240126607365),(20,9445881516150522241184),(21,17047003262),(22,563017031214538760),(23,450567),(24,756674563299532840),(27,47283026960404),(28,3959873558),(33,9731940452),(34,9866190948),(35,8486398587000874860689),(36,255033179546539802133392449540),(37,31133566358615309953417220),(38,16107348102),(39,572013781216280623),(40,8301755492132537303173),(41,218256749535255),(43,277324865150372321577427681284),(44,123709555015720),(45,5838807047),(47,563017030140936269),(48,3557105669),(55,87968514179089),(58,1062963875027230853),(61,77077544396111991228653718),(62,9408843880925364404264),(66,1499283),(68,132506252017704),(69,65286606431652692009328681),(70,255033179546553311831286497284),(71,123325043858897201502191633),(72,572025875709927444),(74,216057591799814),(75,56630687965263),(79,172884213855170656118536502856529551409196),(80,47832447131655),(82,3320765255823652986886),(86,139653077598248),(87,30225359338372845508296710),(92,224855966785577),(95,123627312207287356209160232),(96,2069055869756830250668593640701991),(97,3173083187703512612868),(98,963870935705747542),(99,30225470027841188217004036),(100,38085775512838786680987670),(102,1080995317242536077),(104,4612122918174818156604),(105,127558852305022),(114,563009331076177940),(115,123706602061964),(116,846764700607758449),(117,3320805789321354715177),(119,4685981954812808888373),(120,270245117720600596),(121,3691421701),(122,4612122919274128252969),(123,1837537375027994711),(126,892973),(127,1002769818758124531896023425045),(128,7895715425836689956905),(129,252556090025591047795347881988),(130,29140413915141),(132,563012082338471996),(133,8892375605649576943782),(134,563005483322351657),(135,563012081197359145),(136,981903479848206469),(142,18135842856281024290144260),(143,572013234279079976),(144,14352134404479180718126),(145,224307217989731),(146,108312969494662),(150,191323345518685),(151,1148536666665009284),(152,727939572700690847966047551493),(154,37783101264019216564535314),(156,123709958054086),(157,123709487906856),(158,10773348923201055662084),(160,30830818381368439580491816),(161,131957436235919),(162,3020234788),(163,94568738619532),(165,4612077863484497764393),(167,563005482449936425),(168,562984041973194793),(171,4575229430576483778636),(172,10846928735012546469894),(173,1013422079700615318),(178,6510190600),(180,1035923583082487942),(182,279256165937225769),(186,55528894357545),(187,314474552452552298936912150574),(188,6912786479),(189,30829748443186167944634374),(192,434181),(193,68723168157716),(197,4648863265240792809516),(198,8191322743263783567505),(199,14942326625993236824068),(200,1148541612319899688),(201,102266259734690),(209,3689754181594427990020),(210,4161249325),(211,563017027187785773),(213,1459221259547115524),(214,131951194325124),(215,37781145733485025370161193),(216,1148550411231813822),(217,130303739035796),(225,4169324483266855952406),(226,61026586763311),(228,3556950021),(230,1013430322749120654),(231,594276810978659762593098817576),(232,1024061),(234,6510272591),(235,563000534513369133),(239,1783487578738401321),(244,4026900497),(246,277313379838514095941117673481),(248,3320765255824123011092),(252,68725987065947),(255,56629546967087),(269,8389042221),(270,4686035997458581536828),(274,1153054010859307213),(276,572025878663061551),(277,855785096552431751),(283,68176164077622),(284,311994743918447590107106361362),(285,490921499461754888),(286,572025878998401077),(287,110016861775403971802210345),(296,110016861820450416187842604),(297,314473645795058552065656995884),(304,38386973832958183658029077),(305,508963389251969103),(306,105015642783906),(307,77077212179052437781127208),(309,118478530806414892184436742),(313,309515537338333352333466976260),(319,887298196832829572),(320,896305396087570564),(327,13691822212),(336,68726255362056),(340,117661570228358),(341,131957301444756),(353,224306412503116),(355,80273342496881),(356,2576175537620022149189554646925356),(357,572019281995808830),(360,69825901322327),(361,67625804152854),(362,14497120277),(368,1564835),(371,10939768893),(373,110621361578704934185582662),(377,4612122919272182038572),(381,69827377635407),(382,38387453479846891496267846),(384,224854020571180),(385,69826572378191),(389,7637744768020833730696),(390,9408839381171007447110),(392,15436669071),(404,508967237811183693),(405,68725986926609),(418,2089231806845364757556692634476548),(421,3320801288470640820242),(422,69827377602630),(433,8191178622027722571921),(435,3557064723),(436,3691372566),(443,33853944789819433645621292),(445,463924643527835657),(450,8388976657),(452,140203907670241),(461,567510184340676663),(462,12913288357382778961998),(472,68725852823612),(474,140754602909886),(475,68723637919792),(479,1148541614534877319),(486,1153045214162247840),(501,69827377619015),(511,558498586838007879),(522,67627347927078),(533,454896551270432809),(537,6913040431),(544,38085258954455229361668140),(547,1085495069048692902),(552,222652312633348),(556,572019281996038231),(557,97927603583770076916531249),(560,4169450593401734242312),(579,15101255863),(581,37782953708079925550268453),(589,4685972948162437439538),(594,1013379192303837239),(604,311994743623349231121865490508),(605,70126220757660545743331415),(607,218254266122244),(608,67102135280663800927486102),(609,213858904293420),(610,216057927548972),(611,224851335888900),(613,234198726703366148),(615,62129789829217),(616,572018182081609791),(619,3219749),(620,3252517),(622,3350821),(624,3252519),(625,127006345191559),(628,213861052039244),(629,216060075294796),(630,217707194990636),(632,222105241501740),(633,55528894136325),(636,218256749289476),(637,56631627628551),(639,80273342496868),(641,3252549),(642,3318085),(644,3318087),(647,217709342736460),(649,3318109),(650,80273342496892),(651,62129789599789),(652,1143994578694602878),(654,432396697558696012),(657,963850593599782998),(662,819735405523927094),(664,1035908187637710950),(669,1008886589873487968),(678,8389402701),(682,18135842856281025699545094),(695,32989040254996),(700,1787980734951243780),(712,224855966539780),(717,7583809553),(737,62128917086216),(738,563000534983155732),(739,31131979875570177766735876),(740,335892),(751,1459221260218761286),(756,1787976885586771972),(760,712711),(764,68726724976693),(766,222109872152620),(770,56631157776466),(771,69827377741886),(773,56631157776406),(774,5838921748),(775,56631426015279),(779,51682885394454),(780,34088551882774),(781,69827377725500),(782,60480052568134),(783,4649007398023202455628),(784,1148519072331514006),(785,140202162454711),(786,69827377872990),(787,30240126828564),(790,69827377872958),(792,3320765255823988736044),(793,7583793193),(794,8523276336),(797,56631627382820),(798,490947890089598984),(799,572019281996005438),(800,69822679760934),(801,7583793169),(802,33854018585810625662386222),(803,47832917008403),(804,32989040255012),(806,572010484829143110),(808,34088551882790),(809,69822679785510),(810,463926291520200745),(811,7584096348),(813,8389042224),(815,68727664943149),(817,1237000),(818,4698177577),(819,68725651185684),(820,38387896282777701094899756),(823,62128917102633),(825,4161200147),(828,68725651431484),(829,2089179),(833,14496727109),(834,30240126844950),(835,122060220711095),(838,3556835333),(841,7674638263316085088398),(842,55528894308390),(843,140203706269883),(845,563017031214342189),(847,4026867729),(849,47833453936695),(850,3221561382),(852,495452589698629654),(853,7583875089),(855,1040455223477985487),(857,60480052568102),(858,38387490413869084560539692),(860,508950742452011053),(861,563017031214735420),(862,130857387212871),(866,1153061699252314167),(868,47831507435527),(869,123709958054038),(871,56630687973398),(873,13355319304),(874,30829748429675369062522886),(877,558497487125069900),(880,3221561380),(882,69822679752751),(884,26642366473),(886,335894),(888,572025879736918076),(889,62129789739056),(891,68725651243067),(892,69827176046639),(894,8389361709),(897,56631425687559),(899,59380540940324),(900,56631426277455),(901,59380540940356),(902,118209782267967),(903,8523595835),(907,5369282601),(909,3691323399),(910,8523317307),(912,972895727079120967),(913,6510116881),(917,1148544913606688958),(921,252556090025577527100190015492),(924,33853944789827131569438764),(926,8523849787),(927,222105241526313),(928,8523218991),(932,6510329873),(935,122060219744264),(936,6510207044),(942,56631627604047),(943,12027736550504988786756),(944,56631426293839),(945,56628540227631),(946,463924641380319239),(947,255033179546539802133392408580),(949,224853684822022),(950,51133398310982),(952,68727664902197),(953,8523317303),(955,563012082606833717),(956,7584096350),(957,62129319985231),(959,3468393257657849970692),(960,68725987041367),(961,47834259308599),(965,1153061708514517214),(971,72846340682231216505757705),(973,180241),(975,238717171281338376),(979,7584202769),(980,68723033915428),(981,8892253978219376681096),(982,8486502191785355886726),(983,140200014823574),(986,30829748465705265861550086),(987,9408663718793965224006),(988,8389115957),(990,1837528577726980174),(991,9408924972108949561510),(992,88859848212345678522023942),(995,572025879535558743),(996,140202833797270),(997,6241755206),(1000,972833048876195881),(1002,69825498677335),(1004,8191210153272293859463),(1005,69825498636367),(1006,14027366532),(1007,5839044627),(1008,6912925715),(1012,10846928735012546469897),(1013,6308945939),(1014,4649011904371877331020),(1018,279805279438555332391464910852),(1020,69826371084375),(1024,6510329933),(1026,30829305680793252013326340),(1027,79173159493713),(1029,17531416839961858464342022),(1030,68723168157732),(1031,3320765255821304053764),(1034,454892702778335252),(1035,15089900570890291265540),(1036,1783478785128718412),(1038,47832917008437),(1041,454892702644117512),(1042,47832447131668),(1043,127008492937351),(1046,391851654179504150),(1048,140203907621009),(1049,1148550411634614455),(1050,68727664844845),(1051,56631426146372),(1052,391858250309730311),(1053,68726724984891),(1055,31131795439656287464644612),(1060,250091091976681944363867111428),(1062,3726512548007116963846),(1064,69825095983126),(1066,69827377856572),(1067,69826572460119),(1068,319495),(1071,68723436593188),(1073,140203706269759),(1074,8389492795),(1075,26391030702085),(1076,122060219744297),(1079,29140078370836),(1081,7305658333200229924999),(1087,222105577119788),(1093,103364831617157),(1095,68726725247029),(1097,18112131077400955559801738128393388038),(1098,247606748421128088847904817158),(1099,222105442885678),(1104,7583752239),(1106,3557138452),(1107,572024230469156911),(1108,47834259292167),(1110,1819524076835577909),(1113,69827176136751),(1115,88255274419400942389723140),(1116,29319956398883712532529156),(1121,3726634149045816639508),(1122,100615448461436),(1123,120407261872268),(1127,824253300950188182),(1128,60480052453383),(1130,2250741493062791380996),(1133,222108932620341),(1135,15101255888),(1136,69824827285557),(1137,163857),(1139,9445746397715132317841),(1140,222109872562229),(1141,1148550411701772454),(1143,3689614556259667820550),(1144,83021651173429),(1150,1819487788119498793),(1153,4685981930618385145860),(1155,55531914305541),(1157,32989308690452),(1158,7674566190327542120583),(1160,4685981949312431742997),(1162,2535581007850779731441294495596550),(1168,56631627620431),(1169,56630687858729),(1170,4649079440771954163756),(1171,1080987069898670277),(1172,222108932603959),(1175,4575229431127112106062),(1176,69825901289527),(1178,178676478173188),(1179,180229),(1181,217711691661358),(1183,56630218186820),(1184,28715308972093318854197292),(1186,140202162446502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2520914,get4 s2520914 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2520914 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1a8c104804102f5 0x87c11180c904ee 0x161405e84a5039e 0x164c2c483c10322) (w 0x22409d85950932 0x16540e880ad00b2 0x18c432f864480b3 0x1f54018870f06fe)) (q (w 0x17c11487c707d6 0x120402c858b0726 0xcb432240898b2a 0x1f1c01887db0792) (w 0x12041c9805f0452 0x22432683470b2a 0x162a018c0590b16 0x163202fc05903aa))) (q (q (w 0x2f42c2807d04ce 0xec263407d8166 0x1f41b0893701b6 0xf1c400837f0586) (w 0xc42cb85950fd6 0x22602f80590b16 0x62c49d87bd1075 0x2a40dc84bf098e)) (q (w 0x1ee4125821b0cb6 0x22402f85950002 0x36c02e893701ae 0x1d9c36a40ad8062) (w 0x80c342821b0152 0x50201cc3690072 0x2fc16140c9852e 0x32437e83811032)))) (q (q (q (w 0xe4265820b0fbe 0x24dc06d805d015a 0xe3402f859501ae 0x1f402c858b0112) (w 0x1e6a018c0310b2e 0x116c07981f309f2 0xe043de82f90316 0xbcc1258771092a)) (q (w 0x13d427685030602 0x4f201cc1b90986 0x2ac054858f0096 0x11dc3d482130e56) (w 0x13b41c584d90072 0x6e412a859705e6 0x86c3dc824b04fa 0x188c2c240398b16))) (q (q (w 0x8c43dc803904ae 0xc42c480590b2e 0x67439e82528063 0x22cc13e838106fe) (w 0x1204125861b0ee2 0xc402c858b0073 0x1d3a018c5950002 0x117a02cc7490716)) (q (w 0x9240f582110342 0x1be198806e80bf 0x9e203ec31d08b9 0x6dc20a4089834a) (w 0x10ec31640ad8df2 0x194401e8618817f 0x3e61d688e68193 0x17fa083c0c90da9))))) (q (q (q (q (w 0xe6417e413b8cb6 0x8f20a0c2fb0872 0xfc061415d84ba 0xa440a4882c82df) (w 0x5c605e8403080a 0x229a060c0c10ca1 0x1e4486417b84be 0x10ec21c81768323)) (q (w 0x5de24084a10c0e 0xc427f814f0001 0x6763ee88de829f 0x1c3c1648297013d) (w 0x27c1cc821c813f 0xb9c41a88551166 0xb5c16384810782 0x674291851509fe))) (q (q (w 0x20c400a41a584fe 0xb8411680b30f36 0x6942c081ad024e 0x1b1429841b784fe) (w 0x6dc296814f0f7e 0x145416282a9024e 0x1604258819d0a46 0xa3c0d6827f034a)) (q (w 0x67632a8000829f 0xada0d2c57f04fd 0x5433280310f2e 0x6b420387230522) (w 0x9fc09381250506 0x2092c14f0a76 0x4942068031021a 0x69427f8283035a)))) (q (q (q (w 0x4961d881f8821b 0x9f40f984f709d6 0x9fc163843305ce 0x1c2c211863b0342) (w 0xa0c39183dd106e 0x53c29d84ff0a62 0x6940868531033a 0x312086c4ff0506)) (q (w 0x12c401440c5819e 0x2c605881108053 0x3a207cc11901f1 0x6ec05640e9822a) (w 0x44612580e4815b 0x502093c4811165 0x107c22d4141853a 0x6761ee84fa829f))) (q (q (w 0xc2045c08b0fa1 0x7f401841a583f6 0x4fe09f8030836f 0xc20ddc40d0061) (w 0x7dc01841bf8402 0x72e0fa8030838f 0xc2035c06b0061 0x57c018406980d2)) (q (w 0x58e0b1803082bf 0xc20b0c1610061 0x5fc018417d82fa 0x5a60b581688063) (w 0x8c2036c16b00d9 0x8ec42a416b82d6 0xa04201417f849e 0x14640d6844301a6)))))) (q (q (q (q (q (w 0x217c01e827281a7 0x4cc34a81751046 0x2a427f817580ce 0x145403085c90dda) (w 0x6b40dd80d2839f 0x2a41c0880e81a7 0x1d84483884d01a2 0x34c29883dd033a)) (q (w 0x9f413c81b9024a 0x92c0e7803909fe 0x121c29640d18a2a 0x4341a980a70ade) (w 0x92c068853b06de 0x230c1bb40d18a2a 0x8144188519024e 0x85c0d082e3002a))) (q (q (w 0x199c08888e30426 0x14540d682c70496 0x27a086c0d10a46 0x49c42a883505c6) (w 0xebc28c84810c36 0xb1c1ec838b09fe 0x34429185150496 0x17e431e885e813f)) (q (w 0xe1434f84ff00ae 0xc641a0801500ca 0x2a405581ad058e 0x148c28a824b021a) (w 0x5dc11e401581a2 0x186c42a82e30bfa 0x20d427f41778496 0x215417180ff02ee)))) (q (q (q (w 0x12c428c84810c36 0x92c08b8015013e 0xf0428a81ad021a 0x24ea00ac0d10a46) (w 0x114425f873f047e 0x18429c85550152 0x27e12580b900b6 0x24ec0f98381011d)) (q (w 0x25425f84c709ee 0x49442680ab0152 0x23e3dc81b90496 0x23c0ce80d30a61) (w 0x86c0dc809f09fe 0xb1c01c865b0f72 0x148c00a853b0a2a 0x27e000801581a2))) (q (q (w 0xbac1a388170a89 0x2e63f082970972 0x2012022c0450ab5 0x10602082970392) (w 0xc60b181bb0061 0x21404f40d1837e 0x694035809c81a7 0x1ac069410d80e6)) (q (w 0x46404e809900fe 0x1e003806c82ef 0x145401280e301d9 0x64c03f8119000e) (w 0x1cca003c57f0102 0x8142e3806d9072 0x1a54099847d040e 0x6d412085ed0856))))) (q (q (q (q (w 0x40d981950bae 0x86400b8027004a 0x1c069809d00aa 0x26403f809d02ee) (w 0x9bc03d40078232 0x71c0c940178f5e 0x10c403e4025836e 0x1e0c1f98684804f)) (q (w 0x4f203dc479017a 0x217c109807d803e 0x135c2628247040a 0x22e20c808a8133) (w 0x81c41f803d0e65 0x4cc40a84f301b2 0x36201ec69500ce 0x1f4201dc03b007e))) (q (q (w 0x1c84165403f8496 0x30444a40d38c7e 0x32413b86470ec6 0x30612d820302da) (w 0x8601180210c4d 0x1172071c2471215 0xa2a087c10f0882 0x1f2c24841198a06)) (q (w 0x97c05f416d883e 0xc054811c817f 0x5de3f086e88007 0x1874312860f1281) (w 0x12041ee86b50942 0x6ec0af84468343 0x158c032874e8367 0x71e18c8341036b)))) (q (q (q (w 0x7261d383bf0f59 0xdbc09c84ad061e 0x2c04f41cf874e 0xf32005c013001e) (w 0x334049400f86de 0x50c23181db0136 0x114446d4013885a 0xe343e586da8127)) (q (w 0x98c3bc8657052e 0x50e03b830a819b 0x7461dd826f0955 0xa5c3bc87e10269) (w 0x6660cc86b8826b 0x14d2049c6730125 0x12209ec13d09b2 0x1d743184049914a))) (q (q (w 0x49412b80c705e6 0x92c3dc821b0a9a 0x203400f82030ec6 0x248404c41db8306) (w 0x6e40f984f709d6 0x1ee432d821b024a 0x63c04641e78496 0x9e412b887f018e)) (q (w 0x31e406824b0436 0x2a09ec13d04a1 0x63e25881b1076a 0x170a0d8c0830015) (w 0x157200dc0210036 0x14c06b4021822a 0x74625b81d080a7 0x15bc12b81eb0689))))))) (q (q (q (q (q (q (w 0x2284101827904fa 0xddc08841eb81e6 0x4f442f41f581c6 0x2ac0c5848503ef) (w 0x13dc0f9832b03ea 0x9f413c81b90132 0x234204cc24b0436 0x13d40f941f588ae)) (q (w 0x7ee0b1894483f3 0x7f625883a70f15 0x1fd2100c1630809 0x272104c01b065a) (w 0x27608a8077034a 0xca43e5842d0d79 0x50e0d281428417 0x87601784511251))) (q (q (w 0x217c071841900f9 0x78c26e830110ca 0x92c13e80f70436 0x2040e581d880fb) (w 0x206226815f04e2 0x9e207bc38b0efd 0x12aa0afc27b11fa 0x1c0c06141cb84aa)) (q (w 0x5a60e9816883b3 0x43a0e9c2431249 0x894005410f88c2 0x63e112818e843f) (w 0x1bda111c26f0b75 0x92c0d74225848e 0x63a0d7c25b04ae 0x35a0c7c4b104de)))) (q (q (q (w 0x12610187630092 0xa44158866306d9 0x7b603281ec8453 0x6b6034806b0359) (w 0x95408a80130959 0x16ec000832d0f72 0x19402a84b70aa6 0xcb43bc838b0e9e)) (q (w 0x21fc00184508027 0x10b4379805f04ea 0x24c4508255095a 0x17e3bc838b0406) (w 0xe7412282bd070d 0x78c28f852909da 0x9e413d80890dd2 0x1de41ba84990ce6))) (q (q (w 0xe2c3a780130396 0xd5432b832d0ef2 0x76c2ff4013896e 0x400985b90be6) (w 0x31c10d80028027 0x3cc45085e30496 0x4c2d885dd0bc2 0x52009c1d10002)) (q (w 0x1a403580ed01c2 0x560df87ab00f2 0x1d3c00e800303d9 0x122001c31b0ea2) (w 0x76079856f0486 0x9f4324819710fd 0x126228889704f2 0x3cc3b1801d0152))))) (q (q (q (q (w 0x17d42dd802f0406 0xf9439181e681c3 0x2642a6885f0bf2 0x6e410d85b50316) (w 0x1142076c65b0f72 0x3cc43f80a9005e 0x1ee410d80ed0306 0x386229849901c2)) (q (w 0x31e05480ab018d 0x17742d885e30306 0x386000801301c2 0x44004800d013d) (w 0x4e418288de8013 0x36009836f0392 0x463dc82550e55 0x17a009c00d0b76))) (q (q (w 0x82200dc01b005e 0x17e33986510192 0x18c200dc4b70035 0x4942a682570006) (w 0x1ee412581b9032e 0x6c2ff813b101a 0x442f140138026 0x1862008c00d0026)) (q (w 0xa8c1b680b310c6 0x19ec05840138896 0xdbc3578009025e 0x744006c011001a) (w 0x3260ab83ca8023 0x400684870021 0xc6419f81b4801b 0x19ec005842908da)))) (q (q (q (w 0x4622185bb0026 0x187c274874903f1 0x4942a681b90006 0xd5412587b904fa) (w 0x4400684530932 0x64c0ca80250376 0x340d984430d2e 0x1a12001c00901c2)) (q (w 0x524276801189f2 0x1ee40be825b04ae 0x20342b78129003e 0xc2d885e30496) (w 0x8bc0128193032a 0x110c0dd81b30d2e 0x4004800d01c2 0x61c39c85f88007))) (q (q (w 0x1edc1ee85ec8027 0x33c34382910bea 0x1edc3918020804b 0x7c09e83e107ca) (w 0x217c07184850bf2 0x9e40dc821b0316 0x86424c824b04fa 0x44c148800d08a6)) (q (w 0x33c13786870622 0xf740fb401f804a 0x86c18687b70316 0x5e413c80370156) (w 0x9400f85dd0496 0x9bc06786870522 0x86400684530932 0xc0fd83550006)))))) (q (q (q (q (q (w 0x3ec0e740038002 0x12c43e4800f03fa 0x542001c00d0006 0x1e7c2e4400d835e) (w 0x21fc0af400f80ce 0x1c6c0f280b508a2 0x80c082800f0dda 0x86001801f8b76)) (q (w 0x199428781750231 0x153409280a90636 0x172403088690452 0x96001824b0dda) (w 0xd40b440218042 0x188408a8113002e 0x2a440382230186 0x172403088690166))) (q (q (w 0xd5410c816b0dda 0x5e01280210006 0x188a010c0470d0d 0xc00685b102d6) (w 0x5e00080170bc6 0x19c14182d501b1 0x2cc1b780030cca 0x5c09c82910f92)) (q (w 0x171c3da40038776 0x219c11a819f037a 0x18cc35286e104f6 0x3ba00bc5c903de) (w 0x26a012c4cf05c6 0xd608a87ab0362 0x1eac01a83390015 0x21ca01ac115037e)))) (q (q (q (w 0xfea023c06902c2 0x23c4069409b90b2 0x840c640b584ba 0x8600481150766) (w 0x34e19b833d0015 0x87a034c069013d 0xa608b80290962 0x292070c24f01e1)) (q (w 0xa2a052c2950536 0x2ac10a40238046 0x64a076c28b0046 0x2413240f18012) (w 0x41600484c081f7 0xd8a089c009119d 0x240c641198012 0x49618d893e8013))) (q (q (w 0x4be0a680ad02e5 0x206209cc79b0ac9 0x5dc15c40198032 0x5360d48692827b) (w 0x44a014c67b0051 0x7a42fe411382c6 0xa341a1415184f2 0x1cc09f830b0066)) (q (w 0x63a019c1a5021a 0x32c04f4073875e 0x43604e80e68197 0xfea034c06b00d1) (w 0x984306406b8382 0x13b436a8010827f 0x95c0abc02f0023 0x192413c81970372))))) (q (q (q (q (w 0x41a0afc0f304fa 0x97432986350dca 0xbc4508010820f 0x92412181070c02) (w 0x1802083c0f302be 0x114444b81eb0ee6 0x1d8c05580a9005e 0x760838203003a)) (q (w 0xe5428482df0ebd 0x215c3bc88e901de 0x17fa077c32d0cae 0x3be07781078072) (w 0x6b404f804d0065 0x209c04281150012 0x1f432185d90aca 0x1de41c586030496))) (q (q (w 0x3bc30085f70b7a 0x17415c4009803a 0x1de2077c29b0067 0x17fc2178657004a) (w 0x141c0a740258072 0x62c3b580a510ca 0x196c08480370372 0x92c10d87b900fa)) (q (w 0x195c3bc83750c06 0x94300832d01de 0x176a004c01d0012 0x17942f1824b0de2) (w 0xffa004c0090bc2 0x19c3bc865702ca 0x41c300401d8cde 0x96004800f03de)))) (q (q (q (w 0x5d42ed40378bc6 0x36c03085c90152 0x24012803700ce 0x82402080328013) (w 0x2f405482210386 0x175c101805f0c1a 0x9619680030b76 0x754064820b0bd9)) (q (w 0x175c0b1832d0cae 0x2400180250bea 0xc00d85ae804b 0x6e004802500fa) (w 0xbc405880c50f5d 0x174430f81630cf6 0xdc403e80030932 0x153400d80090006))) (q (q (w 0x9432b837f0ef2 0x6f442c88048037 0x207411080ab0152 0x96101860d017a) (w 0x86c04c85f1011d 0xc2ea84990276 0x175401285ff0012 0x6e00480030036)) (q (w 0x38a019c2d50b91 0xa0c019403785aa 0xc1b880338b86 0x17e00d80670012) (w 0x16c07a80a91171 0x1f603085c90a9a 0x6c02f85d50bfe 0x175a00dc0090006)))))))) (q (q (q (q (q (q (q (w 0x6c0048003019a 0x123c057405f8bfe 0x9c28b861d08f6 0x187c14a84310ef6) (w 0x15343bc865706fe 0x9e2ea832d01de 0x140c0bb868d0355 0x7543c0850f0972)) (q (w 0x9c09a82970a9a 0x24001849900be 0x742ea40278036 0x19bc2ff401d8006) (w 0x175200ec01d052e 0x7403e80670066 0xc1b8801b004e 0x50c493401b8012))) (q (q (w 0x8cc01b80f1013a 0x2040428115035a 0x9e40dc85590316 0x92c32d821b0c86) (w 0x173424c80250b62 0x17742f080030bc6 0x6c004800306e2 0x2a405e8016803b)) (q (w 0x17342e4805b01b6 0x1c5a00bc00300ce 0x176a013c293063a 0x178c1b8801d0116) (w 0x6c2f080090006 0xd1c0b682c2803b 0x1e0c3b582d30ef6 0xbc05e860d00f6)))) (q (q (q (w 0x7d448a4033852e 0x9e40c5820510ca 0x92c32d821b02f2 0x1f842f184990066) (w 0x178400185cd052e 0x5c00d8009003a 0x26004801b0bc2 0x24c0cc82350021)) (q (w 0xbc07988a102be 0x237a008c3c1046e 0x4600480110632 0x5e06981910015) (w 0x3a008c0110bad 0x46008800f83de 0x12cc1b781170799 0xfac3de86248037))) (q (q (w 0x14140a784570602 0x196c39e81270c36 0x1a6c12588ad0ee2 0x6c2ec801d8902) (w 0x4600480110067 0xdbc1e080b5046d 0x174031811c806f 0xdc2eb405b81ba)) (q (w 0x4630180110012 0x1b4a01bc0c301b5 0xdbc46f836b0632 0xcc008405f8752) (w 0x54c1fe40118012 0xc2eb40338536 0x44420c85ce8117 0x23e008808b0006))))) (q (q (q (q (w 0x92c05480ab0439 0x51c03880c48127 0x2140d6809d0232 0x155c06980930b5e) (w 0x29c1d7800300de 0x173a037c67b022e 0xc047806f0202 0x4600480110116)) (q (w 0x11dc0bd88c30bd9 0x5a037c6030426 0x3a4462807f039a 0x6b403782411116) (w 0x158c08b808501f2 0x18342dd84b311c6 0x12fa00bc0110012 0x5a037c4e10262))) (q (q (w 0x115415d40178b92 0x8c1c187f90dd2 0x49c282851309da 0x1064210824b115a) (w 0x106410385ef083e 0x4443338213042e 0x8e07183c10496 0x77c35281bd076d)) (q (w 0x36405b806f09da 0x1fe07088250d92 0x1dec22c87ed0c09 0x107c3b6847b08fa) (w 0x92c08886670426 0x8c00b408b852e 0xf6200bc0110012 0x8e18c832701ee)))) (q (q (q (w 0x23e05480ab1205 0x21442f680231091 0x45c259808f1222 0xc0c00b80a90156) (w 0x8e00880090c06 0x68c28785e9056d 0xae2016c02d011f 0xa8428e8293063a)) (q (w 0xc9c20f810e8127 0x19c016808f090a 0x1ba428f4027804e 0x223c24183830126) (w 0x1ddc20c86bb050a 0x742f7802d8496 0x8c05480090782 0x6aa00bc011002e))) (q (q (w 0x144462401d926a 0x34c0d6809d0232 0x45c33d83af010a 0x18342dd88e30ac6) (w 0x172400880170012 0x166c12481d28047 0x2312028c6430f4e 0x27408c814700e2)) (q (w 0x19ec04280d3035a 0x158c049c11b075e 0x126401285bb00a2 0x7bc41140af814e) (w 0x2405780670bda 0x2be00b80110046 0xf041cd80930b75 0x1aac2b1800f0932)))))) (q (q (q (q (q (w 0x8c05380af052e 0x3e00880170012 0x442011c8e30ab5 0x179a011c0230832) (w 0x16ca049c1110832 0x39a057c1110832 0x34c271809d009a 0x19ec1378043035a)) (q (w 0x3a2026c087008a 0x46c1d7826f0fb2 0x13420c80e50482 0x18340118093015e) (w 0x3c00b80110012 0x144016855a8047 0x1361e08499004a 0x10c0d680d30219))) (q (q (w 0x21c01680450cf6 0x8c05380a9009a 0x4400b80090782 0x38c03f4023801e) (w 0x1644091404380ce 0xd1c1d8835d08fe 0x83c10680270906 0x2ac03386e11046)) (q (w 0x8c02181ef0152 0x3c00880170932 0x10c40b6851c802f 0x1aa416983b10cf2) (w 0x8e14b860b0d9e 0x8c00ec0d50039 0x92c016808b0156 0x241e082970fc2)))) (q (q (q (w 0x3e00b800f0022 0x121c2dc40118bfe 0x1804004801102ba 0x185a008c00f0006) (w 0x148405983830762 0x22a430080050f5e 0x13cc46183e5024e 0x11f410381630bd6)) (q (w 0x84c10b85b905c6 0x17cc30686670222 0xada002c5ff0496 0x1743b885eb07ca) (w 0x304020880505a6 0x92c05e880d0d0a 0x1405480ab0bfe 0xf0400780110baa))) (q (q (w 0x10942f540178012 0x215417180ff0bfa 0x92c1e0823d0c36 0xe0a011c5d50bfe) (w 0x894292848b068e 0x1644102885f0bf2 0x1943cd80570542 0x1c406540278496)) (q (w 0x34c04e8147020a 0xebc08b8081035a 0x15841c28026805b 0x17ac042867b005a) (w 0x5c2dc80230c02 0x1405380ab0152 0x242ff85f30782 0x1600780110baa))))) (q (q (q (q (w 0x1dac1128539047d 0x5e41280a10296 0x109c05b806f0a69 0x44406c803d05c6) (w 0x19c364866710de 0xb8c07f4023802e 0x186c0bf88550bfa 0x8aa016c24b047a)) (q (w 0x20c0a6403d82ce 0x222c038800b01ce 0x34c01e809f00ea 0xb4300867b04de) (w 0x158401180a70556 0x92c34f8117010a 0x19c00b85b902d6 0x442ea85ff000a))) (q (q (w 0x3c00483c10be6 0x1754001801a800b 0x18b2008c00f0012 0x24435a863103fe) (w 0xa5c0a082d1069a 0x75c0d0401b81c6 0x1474047847d044a 0xb0c0558177102e)) (q (w 0xb441a6801b0a1e 0xb63f082970282 0x147428f80970279 0x1254171876d0706) (w 0x9bc1d7830d0ee2 0x18041cd824b0b72 0x4414b85ff005a 0x1400780090782)))) (q (q (q (w 0x2608f85dc800b 0x162007c32f00b1 0x21c2f185d7100e 0x47c2ac401180ca) (w 0x5f40a48640805b 0x4a4471802d037e 0xb60dd82030c4e 0xbc31a86e51009)) (q (w 0x2ac05482030c82 0x14004822f005a 0xea40e340098b76 0x242eb800511be) (w 0xb60df817c8013 0xf62fb80030ba1 0x1062eb80030c05 0x10e2d780030b79))) (q (q (w 0x44a004c0090081 0xd9c0948031036e 0x17403180b30186 0x86406e80d700aa) (w 0x36c0b782b6808b 0x54463800a809b 0x44c08a80a700ee 0x442b18045019e)) (q (w 0x17d40dd81630216 0x121c2eb8009000a 0x342004c5d70012 0x238c06e856500aa) (w 0x16ec0b184ba8017 0x16ea008c5f5027e 0x2314089401591c2 0x6fc003807100ee))))))) (q (q (q (q (q (q (w 0x78444b40458682 0x6542fe815104f6 0x2cc05d811308a2 0x238c3cd868d0152) (w 0x1142b1405180ca 0x442f1801500a2 0x141aa85f50376 0x8042dd40118012)) (q (w 0x6ec3018443004a 0x1400480110bea 0x19c03081028013 0x4609983670d2a) (w 0x4200ac01f0011 0x242f680150432 0x5623e806c8013 0x2200fc0f302ad))) (q (q (w 0xd2c245402582ba 0x9401c85b0808b 0x1c3411e40518012 0xe42ee85cd02c6) (w 0x89a02cc00900a2 0x33c11e816b04aa 0x14401c85cd0012 0x154a028c00900b2)) (q (w 0x1b2c1a080b30f36 0x16bc00283a911be 0xada012c051004a 0xf94374884d0076) (w 0x85c2768377040e 0xb8c09380910426 0x92c30d84810ee2 0xb041d886688077)))) (q (q (q (w 0x20d418085250706 0x121c11e82590b9e 0x1dc430d812705c6 0x1422980250496) (w 0x1441e080090902 0x146071803a804b 0xec07f821b0bf9 0x186c171823d04b2)) (q (w 0xe424087710496 0x240028453004a 0x3e032800e804b 0x1ee412b825b003d) (w 0x92c406827d032e 0xc40348564803f 0x44c04281b7001e 0x3e00180cf0056))) (q (q (w 0x58c00788eb0bb1 0xf40dd801f0086 0x173400185e4801f 0xd0409c400f801e) (w 0xea436588df0166 0xf400783890bb2 0xc00885ee801f 0x173a008c00f001a)) (q (w 0x176441983710fa2 0x10c125803d0022 0x24002800f001a 0x6ec0b8400d804a) (w 0x642bc400f8886 0x143c05580a90b22 0x15340f880118586 0x92c2ee878103aa))))) (q (q (q (q (w 0x16f4008800a8033 0x1e0401581d50a9a 0x2e00c85e5003e 0x1dfc0f68357056d) (w 0x29c05486830916 0x217c2fc82250302 0x6e40c5820501c6 0x75410d854d0132)) (q (w 0x7c3dc827d0f02 0x8042d840118496 0x2c2218011001e 0x114c1b880190376) (w 0xd540128009000a 0xebc014400b801a 0xb42b2400f8bee 0x1a14117879b0292))) (q (q (w 0x940028219017a 0x1a40684011801a 0x15c01388ee803f 0xe1434680a90176) (w 0x159403288e30f36 0x442de8085003e 0xf0412584530056 0x24005800f0376)) (q (w 0xe240028025001a 0x94002800b001e 0x3e00780188017 0x461b8803f0bb5) (w 0x5609980150855 0x542f788330b65 0x2a4007807d0022 0x92c00b80230156)))) (q (q (q (w 0x341aa800b00ce 0x142298009004a 0xdfc02280128013 0x81442f85f9044a) (w 0x109c1bf84908017 0x1acc2a68535014a 0x71427c841507fa 0x2ac3b3808d02aa)) (q (w 0x224a006c2030152 0x2c18d812501de 0x217c2fc822505c6 0x80c054800d048e) (w 0xb0c17b85de8017 0x2943b583f70a0e 0x120c1c081370eca 0x69c0eb864908e6))) (q (q (w 0x2e101800b049e 0x67c121805309d9 0x80c02786270ade 0x1acc24d827a801b) (w 0x13dc45b81f307ba 0x13b4262880b09b2 0x460568740801f 0x90c10380a3001d)) (q (w 0x34471805b0186 0x18c02e88a501ae 0x14229801101ba 0xbc46a400d8012) (w 0x4405480ab0ee6 0x12c282828a801f 0x9642fe8165009a 0x2ac13e827903da)))))) (q (q (q (q (q (w 0x4e00780110152 0x1ba414d819d0355 0x56276850508a2 0x2ac0098243112e) (w 0x1342009c0110152 0x5643e083f90562 0x5e02e809509be 0x11ec00b81d901b5)) (q (w 0x22413e81970422 0x2ac00780130492 0x6aa009c0110152 0x5e28284510536) (w 0x9642fe81ed0096 0x6613c827d04be 0x13c200fc0a90156 0x90c0088015802a))) (q (q (w 0x2a4055801f0023 0xb941bc80a4803f 0xfe415782b1093a 0x4b43f487c101be) (w 0x149426f84d301b6 0x1dac04a84bf0186 0x26a011c0a90156 0x11ec23e80230536)) (q (w 0x65c0cd821108ee 0x3c044827d01fa 0x7c1248185030e 0x114c004800d0026) (w 0x1cf400a400d800a 0x14405480ab017e 0x114c004800d0436 0x8401a400d800a)))) (q (q (q (w 0x3e0018565037e 0x17a009c00d0081 0x3c06785e500aa 0x1cc2e6400f8006) (w 0x79c00780158bb2 0x4442e2804305c6 0x114c009824b0306 0x238c00683f1000a)) (q (w 0xbc02440138012 0xda00fc2030ec6 0x86c219819d03da 0x2ac005809904fa) (w 0x17a005c24b0152 0x33c00785e500ca 0x31c02180150006 0x3400980410016))) (q (q (w 0x241f8800508a6 0x1f540ea892e8017 0x56c023400d8726 0x1e407d88c5013e) (w 0xd04003807700e2 0x16ec2b18085037e 0x6c471800d0bc6 0x1e49882d106aa)) (q (w 0x1b3a006c0110031 0x844383847d003a 0x92407e827d032e 0xa5c05587e1001a) (w 0x22da003c453000e 0x114423d83dd09b6 0x37405d806306f6 0x363f0860d01ae))))) (q (q (q (q (w 0x7fc1a387090471 0x1ec3c1860b0d52 0x1f8414b80bd103a 0xbfc0358238801f) (w 0x1b3c3548479068e 0x463f082970c16 0x2ec00e809504d5 0x34055800f0022)) (q (w 0x2c14b8453000e 0x1724003c009000a 0x13c434a80168017 0x2a405580670b8e) (w 0x3e121871c801b 0x34009c12b0289 0x3e033812f001e 0x342e381dd02e5))) (q (q (w 0x3605480ab00ce 0xcc280831b0241 0x13406180ed01de 0x5e03386ed02ca) (w 0x5c00a80030bdd 0x62412182050856 0x114c00f8043001a 0x4c00780a90156)) (q (w 0x1c00480050016 0xb6416880ea8007 0xa5c38b80971246 0x2ac05c801c8017) (w 0xb6400580110b92 0xa5c4918717012e 0x114c00480070006 0x1000a)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  intro h12 h14 h15 h16 h28 h32 h33 h36 h44 h52 h53 h58 h59 h60 h64 h76 h78 h79 h96 h100 h106 h110 h122 h123 h188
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
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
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
  have good : Claims4 f s2520914 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1227,Z2639,Z4164⟩,⟨(R u79 Z334 79),(R u101 (R u65 Z1698 65) 101),(R u57 Z3106 57),(R u79 Z334 79)⟩,⟨(R u79 Z762 79),(R u37 Z1974 37),Z3632,(R u79 Z762 79)⟩,⟨Z1039,Z2343,Z4016,Z1039⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2768,(R u1 Z44 1)⟩,⟨(R u1 Z408 1),(R Z1791 u33 33),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u1 Z408 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2019,Z3746,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1083 21),Z2411,(R (R Z4042 u90 90) u114 114),(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1500,(R Z2832 u53 53),(R u1 Z104 1)⟩,⟨Z532,(R u37 Z1879 37),Z3322,Z532⟩,⟨(R (R Z931 u90 90) u114 114),Z2057,Z3823,(R (R Z931 u90 90) u114 114)⟩,⟨(R u21 Z1142 21),Z2435,Z4086,(R u21 Z1142 21)⟩⟩,⟨⟨(R u12 Z155 12),Z1571,(R (R Z2882 u52 52) u184 184),(R u12 Z155 12)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1911 37),Z3501,(R u79 (R u78 Z645 78) 79)⟩,⟨Z970,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3914,Z970⟩,⟨(R u32 Z1190 32),Z2548,Z4137,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 Z1248 57),(R Z2645 u123 123),(R u65 Z22 65)⟩,⟨Z372,(R u36 Z1728 36),(R u57 Z3118 57),Z372⟩,⟨(R u79 Z770 79),(R u101 Z1987 101),Z3649,(R u79 Z770 79)⟩,⟨(R u21 Z1050 21),(R (R Z2355 u14 14) u42 42),Z4024,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1391 u89 89) u123 123),Z2795,(R u65 Z65 65)⟩,⟨(R u12 Z462 12),(R Z1813 u100 100),(R (R Z3259 u123 123) u125 125),(R u12 Z462 12)⟩,⟨Z883,Z2025,Z3753,Z883⟩,⟨(R u85 Z1104 85),(R u79 Z2415 79),(R (R Z4048 u90 90) u126 126),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u32 Z1511 32),Z2840,(R u65 Z125 65)⟩,⟨Z554,(R u101 Z1891 101),Z3328,Z554⟩,⟨Z936,(R u57 Z2080 57),Z3866,Z936⟩,⟨(R u85 Z1156 85),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R Z4100 u126 126),(R u85 Z1156 85)⟩⟩,⟨⟨Z173,(R u79 Z1595 79),Z2903,Z173⟩,⟨(R u78 Z705 78),(R u101 Z1935 101),Z3517,(R u78 Z705 78)⟩,⟨Z985,(R (R Z2220 u105 105) u123 123),(R Z3983 u90 90),Z985⟩,⟨(R u32 Z1196 32),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z4143 u114 114),(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2699 u100 100) u114 114) u124 124),(R u65 Z31 65)⟩,⟨Z395,Z1765,(R (R (R Z3179 u58 58) u64 64) u190 190),Z395⟩,⟨(R u79 Z774 79),(R u101 Z1997 101),Z3666,(R u79 Z774 79)⟩,⟨(R u85 Z1069 85),Z2387,Z4029,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),Z2812,(R u65 Z71 65)⟩,⟨(R u106 (R u78 Z503 78) 106),(R u36 Z1825 36),Z3298,(R u106 (R u78 Z503 78) 106)⟩,⟨Z897,(R u36 Z2030 36),Z3774,Z897⟩,⟨(R u85 Z1111 85),Z2420,Z4056,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1525 u14 14),Z2855,(R u65 Z130 65)⟩,⟨Z558,(R u101 Z1896 101),Z3427,Z558⟩,⟨Z945,(R u122 (R u106 Z2159 106) 122),(R Z3901 u90 90),Z945⟩,⟨(R u85 Z1166 85),Z2481,Z4126,(R u85 Z1166 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u79 Z1599 79),Z2911,(R u78 Z284 78)⟩,⟨(R (R u78 Z721 78) u110 110),Z1958,Z3524,(R (R u78 Z721 78) u110 110)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z2274 u76 76) u100 100) u124 124),Z3998,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1202 32),Z2594,Z4149,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1341,Z2764,(R u1 Z37 1)⟩,⟨Z403,(R u36 Z1774 36),Z3211,Z403⟩,⟨(R u79 Z812 79),Z2011,Z3694,(R u79 Z812 79)⟩,⟨(R u21 Z1078 21),Z2399,(R Z4034 u90 90),(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1456 21),Z2823,(R u1 Z91 1)⟩,⟨(R u12 Z520 12),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3317,(R u12 Z520 12)⟩,⟨Z903,Z2047,Z3817,Z903⟩,⟨(R u21 Z1131 21),(R u79 Z2426 79),Z4061,(R u21 Z1131 21)⟩⟩,⟨⟨(R u36 Z148 36),(R u32 Z1557 32),Z2869,(R u36 Z148 36)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u37 Z1906 37),Z3491,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z957,Z2188,Z3909,Z957⟩,⟨Z1180,(R Z2485 u110 110),Z4132,Z1180⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R u57 Z2926 57),(R u78 Z288 78)⟩,⟨(R u79 Z754 79),(R u37 Z1969 37),Z3598,(R u79 Z754 79)⟩,⟨Z1035,(R Z2299 u173 173),Z4008,Z1035⟩,⟨Z1218,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4155,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1239 57),(R (R Z2641 u113 113) u123 123),(R Z4167 u126 126)⟩,⟨(R u79 Z335 79),Z1712,(R u57 Z3111 57),(R u79 Z335 79)⟩,⟨(R u79 Z763 79),(R Z1983 u167 167),Z3635,(R u79 Z763 79)⟩,⟨Z1040,(R (R Z2351 u14 14) u42 42),(R Z4017 u90 90),Z1040⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2770,(R u1 Z45 1)⟩,⟨(R u1 Z421 1),Z1808,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u1 Z421 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2020,Z3747,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1084 21),(R u79 Z2412 79),(R Z4043 u90 90),(R u21 Z1084 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1501 32),Z2837,(R u65 Z116 65)⟩,⟨(R Z538 u15 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3323,(R Z538 u15 15)⟩,⟨(R Z932 u114 114),(R Z2058 u100 100),Z3824,(R Z932 u114 114)⟩,⟨(R u21 Z1143 21),Z2437,(R Z4088 u114 114),(R u21 Z1143 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R Z1579 u15 15),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u36 (R u12 Z156 12) 36)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1913 37),Z3503,(R u79 (R u78 Z647 78) 79)⟩,⟨Z971,Z2205,(R Z3916 u126 126),Z971⟩,⟨(R u32 Z1191 32),Z2551,(R Z4139 u126 126),(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1251 57),(R (R Z2646 u113 113) u123 123),(R u65 Z23 65)⟩,⟨(R (R Z379 u16 16) u136 136),(R (R Z1737 u33 33) u42 42),Z3166,(R (R Z379 u16 16) u136 136)⟩,⟨(R u79 Z771 79),(R u101 Z1988 101),Z3661,(R u79 Z771 79)⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2382,Z4025,(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1392 u123 123),(R Z2803 u126 126),(R u65 Z67 65)⟩,⟨(R u12 Z473 12),(R Z1814 u100 100),(R (R Z3260 u123 123) u125 125),(R u12 Z473 12)⟩,⟨Z894,Z2026,Z3754,Z894⟩,⟨(R u85 Z1107 85),Z2416,(R Z4049 u90 90),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1513 32),Z2849,(R u65 Z127 65)⟩,⟨(R u79 Z555 79),(R u101 Z1892 101),Z3412,(R u79 Z555 79)⟩,⟨Z941,(R (R Z2086 u33 33) u42 42),Z3868,Z941⟩,⟨(R u85 Z1157 85),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z4102,(R u85 Z1157 85)⟩⟩,⟨⟨Z179,(R u79 Z1596 79),Z2907,Z179⟩,⟨(R u78 Z714 78),(R u101 Z1938 101),Z3519,(R u78 Z714 78)⟩,⟨Z989,(R Z2221 u123 123),(R Z3984 u90 90),Z989⟩,⟨(R u32 Z1197 32),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z4144 u114 114),(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 (R u85 Z2736 85) 101),(R u65 Z32 65)⟩,⟨Z400,(R u36 Z1770 36),(R (R (R Z3180 u58 58) u64 64) u190 190),Z400⟩,⟨(R u79 Z775 79),(R u101 Z1998 101),Z3668,(R u79 Z775 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2388,Z4030,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z87,Z1447,Z2813,Z87⟩,⟨Z512,(R u36 Z1831 36),(R (R (R Z3312 u96 96) u124 124) u126 126),Z512⟩,⟨Z898,Z2035,Z3810,Z898⟩,⟨(R u85 Z1112 85),(R u79 Z2421 79),(R Z4057 u114 114),(R u85 Z1112 85)⟩⟩,⟨⟨Z139,(R (R (R Z1548 u90 90) u96 96) u126 126),Z2859,Z139⟩,⟨(R Z562 u76 76),(R u101 Z1898 101),Z3445,(R Z562 u76 76)⟩,⟨Z946,(R (R u106 (R Z2165 u105 105) 106) u110 110),Z3902,Z946⟩,⟨(R u85 Z1167 85),(R Z2482 u110 110),Z4128,(R u85 Z1167 85)⟩⟩,⟨⟨Z285,(R Z1601 u96 96),(R u57 Z2923 57),Z285⟩,⟨(R (R u78 Z722 78) u110 110),(R u37 Z1959 37),Z3525,(R (R u78 Z722 78) u110 110)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2276,Z4000,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1205,Z2610,Z4150,Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1358,Z2765,(R u1 Z38 1)⟩,⟨Z404,(R u36 Z1775 36),Z3226,Z404⟩,⟨(R u78 Z818 78),(R u36 Z2016 36),Z3703,(R u78 Z818 78)⟩,⟨(R u21 Z1079 21),(R Z2406 u15 15),(R Z4037 u90 90),(R u21 Z1079 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1475 85),Z2824,(R u1 Z92 1)⟩,⟨(R u12 Z521 12),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3318,(R u12 Z521 12)⟩,⟨Z904,Z2051,Z3818,Z904⟩,⟨(R u21 Z1133 21),(R u79 Z2427 79),(R Z4063 u126 126),(R u21 Z1133 21)⟩⟩,⟨⟨(R u12 Z149 12),(R u32 Z1558 32),Z2875,(R u12 Z149 12)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u37 Z1907 37),Z3495,(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨Z959,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3910 u114 114),Z959⟩,⟨Z1182,(R Z2487 u110 110),(R Z4133 u114 114),Z1182⟩⟩,⟨⟨Z289,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R u57 Z2927 57),Z289⟩,⟨(R u79 Z756 79),(R u37 Z1970 37),Z3608,(R u79 Z756 79)⟩,⟨Z1036,(R u101 Z2317 101),Z4010,Z1036⟩,⟨Z1220,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4159 u126 126),Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u57 Z1242 57),(R (R Z2642 u113 113) u123 123),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R Z349 u69 69),(R u36 Z1724 36),(R u57 Z3112 57),(R Z349 u69 69)⟩,⟨(R u79 Z766 79),(R u101 Z1985 101),Z3639,(R u79 Z766 79)⟩,⟨(R u21 Z1044 21),(R (R Z2352 u14 14) u42 42),Z4018,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1389 u89 89) u123 123),Z2771,(R u65 Z63 65)⟩,⟨(R (R Z455 u89 89) u105 105),Z1809,(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z455 u89 89) u105 105)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z2022 36),Z3749,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1085 21),Z2413,(R Z4045 u90 90),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1504 32),Z2838,(R u65 Z117 65)⟩,⟨(R u79 Z550 79),(R u101 Z1889 101),Z3325,(R u79 Z550 79)⟩,⟨(R (R Z933 u90 90) u114 114),(R Z2059 u100 100),Z3825,(R (R Z933 u90 90) u114 114)⟩,⟨(R u21 Z1144 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4090,(R u21 Z1144 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u79 Z1591 79),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u36 (R u12 Z159 12) 36)⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z1931 u166 166),Z3505,(R u79 (R u78 Z648 78) 79)⟩,⟨Z972,(R (R Z2217 u105 105) u123 123),Z3917,Z972⟩,⟨(R u32 Z1193 32),Z2560,Z4140,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1296,Z2680,(R u65 Z26 65)⟩,⟨Z391,(R u106 Z1756 106),Z3167,Z391⟩,⟨(R u79 Z772 79),(R u101 Z1995 101),Z3663,(R u79 Z772 79)⟩,⟨(R u85 Z1061 85),Z2383,(R Z4026 u114 114),(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1393 u89 89) u123 123),Z2806,(R u65 Z68 65)⟩,⟨(R (R Z484 u14 14) u42 42),(R u36 Z1819 36),(R Z3262 u123 123),(R (R Z484 u14 14) u42 42)⟩,⟨Z895,(R u36 Z2028 36),Z3756,Z895⟩,⟨(R u85 Z1108 85),(R u79 Z2417 79),Z4052,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1515 32),Z2850,(R u65 Z128 65)⟩,⟨(R u79 Z556 79),(R u101 Z1894 101),Z3415,(R u79 Z556 79)⟩,⟨Z943,(R u122 (R u106 Z2157 106) 122),Z3899,Z943⟩,⟨(R u85 Z1158 85),Z2469,Z4124,(R u85 Z1158 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1597,Z2908,(R (R Z191 u76 76) u100 100)⟩,⟨(R (R u78 Z719 78) u110 110),(R u101 Z1941 101),Z3521,(R (R u78 Z719 78) u110 110)⟩,⟨Z990,(R (R Z2222 u105 105) u123 123),Z3986,Z990⟩,⟨(R u32 Z1199 32),(R (R Z2566 u58 58) u178 178),(R (R Z4146 u114 114) u126 126),(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 (R u85 Z2742 85) 101),(R (R u65 Z34 65) u69 69)⟩,⟨Z401,(R u36 Z1771 36),(R (R (R Z3181 u58 58) u64 64) u190 190),Z401⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z2000 101),Z3670,(R u79 (R u78 Z805 78) 79)⟩,⟨Z1076,Z2390,(R Z4032 u126 126),Z1076⟩⟩,⟨⟨Z88,(R u21 Z1449 21),Z2814,Z88⟩,⟨(R u12 Z515 12),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R Z3313 u96 96) u124 124) u126 126),(R u12 Z515 12)⟩,⟨Z899,Z2045,Z3813,Z899⟩,⟨Z1128,(R u79 Z2424 79),Z4058,Z1128⟩⟩,⟨⟨Z141,Z1553,Z2862,Z141⟩,⟨(R u12 Z567 12),(R u101 (R Z1904 u69 69) 101),Z3488,(R u12 Z567 12)⟩,⟨Z954,Z2170,Z3905,Z954⟩,⟨(R u85 Z1170 85),(R Z2483 u110 110),Z4129,(R u85 Z1170 85)⟩⟩,⟨⟨Z286,(R u32 Z1608 32),(R u57 Z2924 57),Z286⟩,⟨(R (R u78 Z723 78) u110 110),(R u37 Z1960 37),Z3545,(R (R u78 Z723 78) u110 110)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z2278 37),(R Z4002 u114 114),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1214,Z2613,(R Z4152 u126 126),Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2766,(R u1 Z39 1)⟩,⟨Z405,Z1782,Z3231,Z405⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z2017 36),Z3742,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1080 21),(R Z2408 u15 15),(R Z4040 u90 90),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1481 85),(R Z2829 u53 53),(R u1 Z102 1)⟩,⟨(R u12 Z522 12),(R u37 Z1873 37),Z3319,(R u12 Z522 12)⟩,⟨Z906,Z2052,Z3820,Z906⟩,⟨(R u21 Z1140 21),(R u79 Z2428 79),Z4064,(R u21 Z1140 21)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u32 Z1560 32),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u36 (R u12 Z150 12) 36)⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u37 Z1908 37),Z3496,(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨Z962,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3911,Z962⟩,⟨(R u32 Z1187 32),(R u57 Z2490 57),Z4134,(R u32 Z1187 32)⟩⟩,⟨⟨(R u78 Z291 78),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R u57 Z2928 57),(R u78 Z291 78)⟩,⟨(R u79 Z759 79),(R u37 Z1971 37),Z3610,(R u79 Z759 79)⟩,⟨Z1037,(R (R (R Z2325 u105 105) u110 110) u125 125),(R Z4013 u126 126),Z1037⟩,⟨Z1221,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4161,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z1245 57),(R (R Z2644 u113 113) u123 123),(R u65 Z21 65)⟩,⟨Z353,(R u36 Z1725 36),(R u57 Z3117 57),Z353⟩,⟨(R u79 Z768 79),(R u101 Z1986 101),Z3641,(R u79 Z768 79)⟩,⟨(R u21 Z1046 21),(R (R Z2354 u14 14) u42 42),Z4021,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1390 u89 89) u123 123),(R Z2776 u53 53),(R u65 Z64 65)⟩,⟨Z459,Z1811,(R (R Z3258 u123 123) u125 125),Z459⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z2023 36),Z3752,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1103 85),Z2414,(R Z4046 u90 90),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1507,Z2839,(R u65 Z118 65)⟩,⟨(R u79 Z551 79),(R u101 Z1890 101),Z3327,(R u79 Z551 79)⟩,⟨(R (R Z934 u90 90) u114 114),(R u57 Z2076 57),Z3854,(R (R Z934 u90 90) u114 114)⟩,⟨(R Z1154 u151 151),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z4096,(R Z1154 u151 151)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1592,Z2896,(R u36 (R u12 Z161 12) 36)⟩,⟨(R u78 Z702 78),(R u101 Z1932 101),Z3506,(R u78 Z702 78)⟩,⟨Z982,(R (R Z2219 u105 105) u123 123),Z3982,Z982⟩,⟨Z1195,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z4141 u114 114),Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1305,(R (R (R Z2697 u100 100) u114 114) u124 124),(R u65 Z27 65)⟩,⟨Z392,(R (R Z1761 u100 100) u114 114),Z3178,Z392⟩,⟨(R u79 Z773 79),(R u101 Z1996 101),Z3665,(R u79 Z773 79)⟩,⟨(R u85 Z1068 85),Z2385,Z4027,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),Z2811,(R u65 Z69 65)⟩,⟨(R u106 (R u78 Z492 78) 106),(R u36 Z1822 36),(R (R Z3263 u123 123) u125 125),(R u106 (R u78 Z492 78) 106)⟩,⟨Z896,(R u36 Z2029 36),Z3757,Z896⟩,⟨(R u85 Z1109 85),(R u79 Z2418 79),Z4055,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1518,Z2852,(R u65 Z129 65)⟩,⟨(R u79 Z557 79),(R u101 Z1895 101),Z3418,(R u79 Z557 79)⟩,⟨Z944,(R u106 Z2158 106),Z3900,Z944⟩,⟨(R u85 Z1159 85),Z2478,(R Z4125 u114 114),(R u85 Z1159 85)⟩⟩,⟨⟨Z247,(R u79 Z1598 79),Z2909,Z247⟩,⟨(R (R u78 Z720 78) u110 110),(R Z1957 u110 110),Z3522,(R (R u78 Z720 78) u110 110)⟩,⟨Z995,(R u106 Z2250 106),Z3992,Z995⟩,⟨(R u32 Z1200 32),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4147 u114 114),(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2753,Z35⟩,⟨Z402,(R u36 Z1773 36),(R (R (R Z3184 u58 58) u64 64) u190 190),Z402⟩,⟨(R u79 (R u78 Z807 78) 79),Z2009,Z3689,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1077 21),Z2394,Z4033,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1452 21),Z2815,(R u1 Z90 1)⟩,⟨(R u12 Z516 12),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R (R Z3316 u96 96) u124 124) u126 126),(R u12 Z516 12)⟩,⟨Z901,Z2046,Z3816,Z901⟩,⟨(R u21 Z1130 21),Z2425,Z4060,(R u21 Z1130 21)⟩⟩,⟨⟨(R u12 Z146 12),(R u32 Z1554 32),Z2863,(R u12 Z146 12)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1905,Z3489,(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨Z956,Z2181,Z3908,Z956⟩,⟨(R u85 Z1171 85),(R Z2484 u110 110),(R Z4131 u126 126),(R u85 Z1171 85)⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u57 Z2925 57),(R u78 Z287 78)⟩,⟨(R u79 Z752 79),(R u37 Z1961 37),Z3546,(R u79 Z752 79)⟩,⟨Z1033,(R u37 Z2281 37),Z4004,Z1033⟩,⟨Z1215,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4153,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2767,(R u1 Z43 1)⟩,⟨Z406,Z1785,(R (R (R Z3232 u59 59) u64 64) u191 191),Z406⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z2018 36),Z3745,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1081 21),Z2409,(R Z4041 u90 90),(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1487 85),(R Z2830 u53 53),(R u1 Z103 1)⟩,⟨Z528,(R u37 Z1875 37),Z3321,Z528⟩,⟨Z921,Z2053,Z3821,Z921⟩,⟨(R u21 Z1141 21),Z2429,Z4084,(R u21 Z1141 21)⟩⟩,⟨⟨(R u36 Z151 36),(R u32 Z1562 32),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u36 Z151 36)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 Z1910 37),Z3500,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨Z969,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3913,Z969⟩,⟨Z1189,(R (R Z2511 u33 33) u53 53),Z4136,Z1189⟩⟩,⟨⟨(R u79 Z331 79),(R u101 (R u65 Z1692 65) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u79 Z331 79)⟩,⟨(R u79 Z761 79),(R u37 Z1972 37),Z3613,(R u79 Z761 79)⟩,⟨Z1038,Z2332,(R Z4014 u126 126),Z1038⟩,⟨Z1224,Z2630,(R Z4163 u126 126),Z1224⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
