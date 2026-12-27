import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2733144 : Store4 := (node (node (node (node (node (node (lf 1161947396767268868) (lf 136350717116456) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1925295) (lf 1761367) (lf 1711436586065690716)) (node (node (lf 95117487743109) (lf 138555109113976) (lf 95117487743109) (lf 95117487743109)) (lf 20669964324) (lf 1826911) (lf 3326235)) (node (lf 18790662152) (lf 17114325175) (lf 1612349146651181126) (lf 3178833)) (node (lf 88253503491431971867082756) (lf 14832771277) (lf 16040960177) (lf 3441023))) (node (node (node (lf 4630814725) (lf 15033876576) (lf 4630814725) (lf 4630814725)) (lf 15906218125) (lf 999917328870719638) (lf 141304358985951)) (node (lf 13892968591) (lf 105015777091751) (lf 140202833862863) (lf 3506473)) (node (lf 121506840682651) (lf 15369609413) (lf 16712016103) (lf 3440993)) (node (lf 1368103) (lf 100949364644900102929432590) (lf 1153051262549885104) (lf 139647641436176))) (node (node (node (lf 4764917767) (lf 123159664394326) (lf 4764917767) (lf 4764917767)) (lf 16040452239) (lf 14967070931) (lf 17249050849)) (node (lf 5570224147) (lf 136351858458792) (lf 193520556818512) (lf 3473717)) (node (lf 14966595727) (lf 963883583311200390) (lf 2056427) (lf 3539303)) (node (lf 8486285992611741450374) (lf 6510223377) (lf 3080313) (lf 12080021539))) (node (node (node (lf 1140924421) (lf 15301697636) (lf 1140924421) (lf 1140924421)) (lf 797232803100295312) (lf 139103322218715) (lf 3547567)) (node (lf 810733704834072708) (lf 139100905971885) (lf 8634112179769926238370) (lf 3260741)) (node (lf 319523) (lf 1794253) (lf 69826438291535) (lf 3449251)) (node (lf 101716168319113) (lf 14698602707) (lf 8389615707) (lf 1925283)))) (node (node (node (node (lf 1597573) (lf 13087703092) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 1540282755446358086) (lf 139104127525053)) (node (lf 112711552868493) (lf 99517816152213) (lf 69825498701911) (lf 3522845)) (node (lf 10537361555) (lf 2621502) (lf 128108608643271) (lf 3424599)) (node (lf 125905692598437) (lf 13758931085) (lf 17248919785) (lf 92368640737296))) (node (node (node (lf 13221568645) (lf 1925302) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 16711950553) (lf 1153061709118554302)) (node (lf 10035389090457605750796) (lf 105015642742935) (lf 14967070935) (lf 3244331)) (node (lf 103914654638229) (lf 1630279) (lf 15638241449) (lf 3539297)) (node (lf 10847144907794593103878) (lf 14027448463) (lf 811091) (lf 98966515908636))) (node (node (node (lf 13355786375) (lf 15772336214) (lf 13355786375) (lf 13355786375)) (lf 3288703017) (lf 9224371956933029675162) (lf 3187075)) (node (lf 14161191059) (lf 12685107355) (lf 141302345490641) (lf 3277119)) (node (lf 999887088542466190) (lf 5436399625) (lf 13429720636300764741676) (lf 3211631)) (node (lf 26940786663461) (lf 14027448465) (lf 3080313) (lf 1597475))) (node (node (node (lf 2751602697) (lf 139653278580836) (lf 2751602697) (lf 2751602697)) (lf 11289668610479358230546) (lf 139103053766813) (lf 3457297)) (node (lf 1252047976952643590) (lf 1135011022429913244) (lf 1603340847750594596) (lf 3424585)) (node (lf 1368227) (lf 1925327) (lf 17114718439) (lf 3187075)) (node (lf 8560118005452542083208) (lf 14564352197) (lf 17114833147) (lf 16912769148)))) (node (node (node (node (lf 1335443) (lf 126455917625396) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 122610110881991) (lf 1139548160517701820)) (node (lf 1215997189231337478) (lf 103915996881045) (lf 12913288357932669026382) (lf 3211559)) (node (lf 14698111123) (lf 1630403) (lf 1071984270166999238) (lf 3178845)) (node (lf 99517413499013) (lf 5436465223) (lf 17248886993) (lf 117657408552976))) (node (node (node (lf 13221666949) (lf 14362894422) (lf 13221666949) (lf 13221666949)) (lf 4228243471) (lf 6241869907) (lf 141304359002361)) (node (lf 6493974569610265067656) (lf 855785096552431766) (lf 17114587351) (lf 3178801)) (node (lf 8117414155484147122316) (lf 5839052807) (lf 1925227) (lf 3457381)) (node (lf 100616656707719) (lf 16040845519) (lf 2056419) (lf 125354795368476))) (node (node (node (lf 13355901063) (lf 125359358771296) (lf 13355901063) (lf 13355901063)) (lf 11215841098488869093392) (lf 68725718605853) (lf 3260675)) (node (lf 7748434236364146507923) (lf 16845889723) (lf 8302034753247350751392) (lf 3408193)) (node (lf 999903581216882830) (lf 180324605132808) (lf 15906676909) (lf 3342703)) (node (lf 1333091880732508168) (lf 15101206673) (lf 136904835801273) (lf 15033172003))) (node (node (node (lf 92918464454791) (lf 138553901154406) (lf 92918464454791) (lf 92918464454791)) (lf 12550856883) (lf 139103322218701) (lf 3326231)) (node (lf 12282159239) (lf 8523341883) (lf 130307497435301) (lf 3162443)) (node (lf 29140078370853) (lf 5436448837) (lf 17114718383) (lf 3416479)) (node (lf 368675) (lf 14832836757) (lf 17114816699) (lf 12215189544)))) (node (node (node (node (lf 872488965) (lf 138550545711156) (lf 872488965) (lf 872488965)) (lf 11611185293) (lf 999917878962176198) (lf 1720444884832075870)) (node (lf 11745239183) (lf 846776247694688404) (lf 15101321435) (lf 3375401)) (node (lf 156132597514252) (lf 6778626117) (lf 1071983720075411622) (lf 3318163)) (node (lf 6641602578041397330052) (lf 7449731143) (lf 1153052362330144944) (lf 9664552976))) (node (node (node (lf 1543577607) (lf 1597547) (lf 1543577607) (lf 1543577607)) (lf 12819226791) (lf 14967087323) (lf 141304358969569)) (node (lf 7674638256168252850312) (lf 136901614297257) (lf 53332690051153) (lf 3227955)) (node (lf 14966595739) (lf 118211393151111) (lf 1007723) (lf 3408231)) (node (lf 127005875364007) (lf 6510223439) (lf 1859763) (lf 138548935098396))) (node (node (node (lf 1140924423) (lf 136354475212896) (lf 1140924423) (lf 1140924423)) (lf 97318390276241) (lf 68725718491165) (lf 3416479)) (node (lf 99516339626117) (lf 103916399665309) (lf 9445746396616225063072) (lf 3522881)) (node (lf 123705863938193) (lf 745549) (lf 139104127590573) (lf 3252619)) (node (lf 128104447402149) (lf 5839151123) (lf 136904768684216) (lf 15435874339))) (node (node (node (lf 92368641532036) (lf 16912449643) (lf 92368641532036) (lf 92368641532036)) (lf 1482805) (lf 14832738461) (lf 3473689)) (node (lf 963870385950048390) (lf 140200551866551) (lf 1062975421309026468) (lf 3293515)) (node (lf 55528894308389) (lf 6241755205) (lf 140203773255855) (lf 3539325)) (node (lf 1532077) (lf 120960776290452) (lf 68727732019293) (lf 125355600674856))))) (node (node (node (node (node (lf 1106053) (lf 138549740404776) (lf 1106053) (lf 1106053)) (lf 1532067) (lf 52232641470535) (lf 208915598770268)) (node (node (lf 112709673787525) (lf 139654620758136) (lf 112709673787525) (lf 112709673787525)) (lf 103916265447603) (lf 53332690034775) (lf 3391773)) (node (lf 2293768) (lf 17114325167) (lf 1612349146651181094) (lf 3211601)) (node (lf 88255274378863047984037892) (lf 15906513101) (lf 16040927441) (lf 3506559))) (node (node (node (lf 9463472261) (lf 15302312036) (lf 9463472261) (lf 9463472261)) (lf 8707709976289488437388) (lf 15101272279) (lf 141304358985919)) (node (lf 927837190414786694) (lf 105015777091735) (lf 15101321423) (lf 3522857)) (node (lf 103914386186381) (lf 13758931077) (lf 15638257833) (lf 3473761)) (node (lf 56628003282983) (lf 14027448519) (lf 1007715) (lf 10469269532))) (node (node (node (lf 4765048839) (lf 125358687682646) (lf 4765048839) (lf 4765048839)) (lf 8781505959783715618958) (lf 16846151899) (lf 17249018081)) (node (lf 10134659219) (lf 4228341811) (lf 193520556802128) (lf 3506485)) (node (lf 14966546583) (lf 1035941177349128326) (lf 1941613) (lf 3178861)) (node (lf 8486322021408760414342) (lf 12396644407632502292496) (lf 3080313) (lf 12080930868))) (node (node (node (lf 2751537157) (lf 15772450916) (lf 2751537157) (lf 2751537157)) (lf 1466419) (lf 123709890977949) (lf 3383707)) (node (lf 1237015) (lf 139100905971869) (lf 1876069) (lf 3342661)) (node (lf 417827) (lf 1925325) (lf 69826438291503) (lf 3473785)) (node (lf 6789194545579406164104) (lf 14430134419) (lf 8389615675) (lf 16643981347)))) (node (node (node (node (lf 1204359) (lf 117659824472116) (lf 1204359) (lf 1204359)) (lf 3288703013) (lf 1540282755446358038) (lf 1153060609606910172)) (node (lf 112710479093893) (lf 103916265447589) (lf 69825498701903) (lf 3227941)) (node (lf 12550643867) (lf 21475344432) (lf 128108608413863) (lf 3473751)) (node (lf 99517145063557) (lf 15906611405) (lf 15906709713) (lf 98965710602256))) (node (node (node (lf 11074117765) (lf 16644489336) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 136354476007638) (lf 1153061709118423230)) (node (lf 10035389090457605750792) (lf 855785096552530086) (lf 17114587355) (lf 3260715)) (node (lf 121508719763613) (lf 5839118407) (lf 136904835899561) (lf 3375461)) (node (lf 100617059377319) (lf 14966972615) (lf 811059) (lf 12215091228))) (node (node (node (lf 11208351879) (lf 136353804124246) (lf 11208351879) (lf 11208351879)) (lf 26941055115281) (lf 1810525) (lf 3195139)) (node (lf 12013723795) (lf 16845873339) (lf 123710025113761) (lf 3326271)) (node (lf 999903581619568790) (lf 5436383241) (lf 13429788191944845393964) (lf 3244399)) (node (lf 26940786647049) (lf 15101206733) (lf 141303956185305) (lf 1597603))) (node (node (node (lf 139273) (lf 15435915366) (lf 139273) (lf 139273)) (lf 12282405043) (lf 15101305037) (lf 3522833)) (node (lf 12282159251) (lf 1135011022429847708) (lf 1603336999258325028) (lf 3457353)) (node (lf 1466531) (lf 1794243) (lf 16040911055) (lf 3219847)) (node (lf 8560118009301034123400) (lf 14564352149) (lf 16980599003) (lf 17046683683)))) (node (node (node (node (lf 1597587) (lf 12080472116) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 122610110881943) (lf 1153060608667254972)) (node (lf 1216014783430647814) (lf 846777897163571364) (lf 12913288357382577635406) (lf 3227943)) (node (lf 14698373275) (lf 1728707) (lf 1071984270166999206) (lf 3277149)) (node (lf 125906229502117) (lf 6376005711) (lf 17248886961) (lf 123154966773776))) (node (node (node (lf 13221798021) (lf 15033983072) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 8255152219) (lf 17249067261)) (node (lf 7674566190327676371080) (lf 855784546461073558) (lf 17114587343) (lf 3211569)) (node (lf 8117414157133615890572) (lf 56630687948871) (lf 893035) (lf 3506533)) (node (lf 127005875314855) (lf 14966972559) (lf 2056403) (lf 126454307012636))) (node (node (node (lf 13356032135) (lf 126458870415456) (lf 13356032135) (lf 13356032135)) (lf 97318524493969) (lf 68725987057741) (lf 3293443)) (node (lf 99516339626131) (lf 12550824091) (lf 9445746397716005191840) (lf 3440961)) (node (lf 10805813393) (lf 180325276237832) (lf 16980484301) (lf 3482023)) (node (lf 1333091880732491784) (lf 1008921229322190992) (lf 140754200363224) (lf 15033720928))) (node (node (node (lf 92918464454789) (lf 139653412798566) (lf 92918464454789) (lf 92918464454789)) (lf 12282388627) (lf 123709890863261) (lf 3375385)) (node (lf 14429642887) (lf 8523341871) (lf 1062977070778040516) (lf 3195211)) (node (lf 24741763391493) (lf 6241787981) (lf 16040714415) (lf 3441021)) (node (lf 10994736881380318609442) (lf 14564237461) (lf 16846119099) (lf 13087604776)))) (node (node (node (node (lf 2483101701) (lf 139650057355316) (lf 2483101701) (lf 2483101701)) (lf 15906218149) (lf 999917878962176150) (lf 1720444884832075838)) (node (lf 13892722831) (lf 846777897163456660) (lf 123710025162959) (lf 3408169)) (node (lf 156136825397274) (lf 5167947781) (lf 15638257893) (lf 3342687)) (node (lf 8412490009117514285188) (lf 5302181903) (lf 1071986469257216176) (lf 15771762704))) (node (node (node (lf 2617319431) (lf 16644595832) (lf 2617319431) (lf 2617319431)) (lf 11745419407) (lf 14832853203) (lf 17249067233)) (node (lf 7674638256168252833928) (lf 136901614280873) (lf 1585320401457348688) (lf 3375413)) (node (lf 10805764239) (lf 127007486173319) (lf 1941739) (lf 3424615)) (node (lf 127005875298439) (lf 6510223437) (lf 1728691) (lf 139648446742556))) (node (node (node (lf 2751537159) (lf 138553498501216) (lf 2751537159) (lf 2751537159)) (lf 11879686313) (lf 12839366271999406604316) (lf 3449251)) (node (lf 10537312389) (lf 139100906021045) (lf 1859683) (lf 3547567)) (node (lf 123156108116112) (lf 1486246157188972620) (lf 130307497500845) (lf 3375481)) (node (lf 101716705222823) (lf 1761491) (lf 1153058409375531192) (lf 15436374118))) (node (node (node (lf 1155085) (lf 16913358972) (lf 1155085) (lf 1155085)) (lf 169328347856932) (lf 16980353181) (lf 3490073)) (node (lf 18790662152) (lf 17114325179) (lf 1062977070777794724) (lf 3342667)) (node (lf 55528088969221) (lf 7315497029) (lf 9372022478413690945710) (lf 3359103)) (node (lf 1925293) (lf 118761350267028) (lf 1711436586065690716) (lf 126455112319016))))) (node (node (node (node (node (lf 1204357) (lf 139649252048936) (lf 1204357) (lf 1204357)) (lf 1925307) (lf 52232641470487) (lf 141304224768221)) (node (node (lf 95118293082253) (lf 139654889193596) (lf 95118293082253) (lf 95118293082253)) (lf 101716973740197) (lf 69825498701915) (lf 3440925)) (node (lf 1269787) (lf 21475344432) (lf 1612345298024710182) (lf 3293521)) (node (lf 99517413531813) (lf 14832738501) (lf 17248936145) (lf 3539327))) (node (node (node (lf 10000343173) (lf 15436529766) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 16711885015) (lf 140204578693311)) (node (lf 1187857) (lf 101717107859607) (lf 17114603743) (lf 3162411)) (node (lf 121506572230797) (lf 15369543813) (lf 136904835915945) (lf 3490145)) (node (lf 56627600613383) (lf 14966989007) (lf 1007699) (lf 10940022812))) (node (node (node (lf 10134560903) (lf 126458199326806) (lf 10134560903) (lf 10134560903)) (lf 1450033) (lf 14967070875) (lf 1157564759124410592)) (node (lf 10403094675) (lf 12819341499) (lf 123710025212065) (lf 3522869)) (node (lf 14966513807) (lf 5436399685) (lf 68726792429645) (lf 3309933)) (node (lf 8486322024707295297670) (lf 15101206735) (lf 3080313) (lf 1490979))) (node (node (node (lf 73733) (lf 136354743648356) (lf 73733) (lf 73733)) (lf 3959857203) (lf 16980353243) (lf 3244303)) (node (lf 5838659603) (lf 139100905906333) (lf 59930162274341) (lf 3375433)) (node (lf 811043) (lf 1695939) (lf 13503516619794991923246) (lf 3506553)) (node (lf 8560118009301034123428) (lf 14698569875) (lf 8523833435) (lf 16644333688)))) (node (node (node (node (lf 1335431) (lf 123157382692916) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 1540278906820018198) (lf 1153060609606910140)) (node (lf 112711552966797) (lf 103916265447573) (lf 69825364451415) (lf 3309861)) (node (lf 14698127515) (lf 2621488) (lf 127008828350631) (lf 3490135)) (node (lf 125906229469349) (lf 8707854109071898083468) (lf 15906709681) (lf 12214992912))) (node (node (node (lf 13221601413) (lf 16912924796) (lf 13221601413) (lf 13221601413)) (lf 4228243495) (lf 1794139) (lf 1153061708313116862)) (node (lf 10035389090457605734408) (lf 855785096552530070) (lf 140202699579599) (lf 3309867)) (node (lf 8117288054694580748428) (lf 6912860231) (lf 16712016041) (lf 3391845)) (node (lf 96218610196615) (lf 16040714439) (lf 679987) (lf 13087506460))) (node (node (node (lf 13355835527) (lf 138552827412566) (lf 13355835527) (lf 13355835527)) (lf 3288702993) (lf 68725987057755) (lf 3227907)) (node (lf 14161207443) (lf 12819325107) (lf 141302345441489) (lf 3350935)) (node (lf 999903581619568782) (lf 180325276237892) (lf 16980484325) (lf 3285391)) (node (lf 1333091880732508196) (lf 123709085556881) (lf 141303956185273) (lf 14362001443))) (node (node (node (lf 2751602697) (lf 15772467302) (lf 2751602697) (lf 2751602697)) (lf 12550840499) (lf 16980386013) (lf 3227927)) (node (lf 14429642899) (lf 1135011022027194524) (lf 13134568224772871192612) (lf 3490121)) (node (lf 1859747) (lf 1053962173398220994) (lf 16040911023) (lf 3375485)) (node (lf 8560118009301034107016) (lf 14832787653) (lf 16980598971) (lf 17046986878)))) (node (node (node (node (lf 873787397950718084) (lf 15772057652) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906250925) (lf 119311441649815) (lf 2089087)) (node (lf 9731956871) (lf 846777897163571348) (lf 123710025195735) (lf 3309863)) (node (lf 981886983818403986) (lf 1859779) (lf 1044962122311188646) (lf 3293533)) (node (lf 125905692565637) (lf 7449747535) (lf 15638077617) (lf 125353990062096))) (node (node (node (lf 7231862348606289805445) (lf 15302418532) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702695) (lf 6376087635) (lf 141304359002337)) (node (lf 7674638247921714299016) (lf 101717107974313) (lf 9371954918371161194702) (lf 3244337)) (node (lf 10805797007) (lf 56630687883271) (lf 909419) (lf 3539301)) (node (lf 127004935774343) (lf 8781650092566125265038) (lf 2056371) (lf 10469859356))) (node (node (node (lf 7305658333200028598407) (lf 15033262176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702697) (lf 53332555702301) (lf 3326211)) (node (lf 10537312403) (lf 16845856923) (lf 9445746397716005126304) (lf 3473729)) (node (lf 15100813469) (lf 180325276221448) (lf 16980484269) (lf 3359091)) (node (lf 97318121824421) (lf 1728595) (lf 140754200363192) (lf 15301640227))) (node (node (node (lf 92368171745412) (lf 16643981419) (lf 92368171745412) (lf 92368171745412)) (lf 12550824083) (lf 139103322218653) (lf 3408153)) (node (lf 14429905047) (lf 1432213954964701230) (lf 1062977070778040484) (lf 3244363)) (node (lf 55528357437477) (lf 7315529805) (lf 140203773452495) (lf 3473789)) (node (lf 1433773) (lf 14832672917) (lf 9372081034554964132026) (lf 117659019165736)))) (node (node (node (node (lf 4630585349) (lf 1597622) (lf 4630585349) (lf 4630585349)) (lf 12684992653) (lf 972895731106496662) (lf 1720444884831944766)) (node (lf 11745222791) (lf 105015777091763) (lf 140202833862871) (lf 3424553)) (node (lf 156136825397260) (lf 6778560517) (lf 136904835916005) (lf 3375457)) (node (lf 8412526037914533249156) (lf 7449862223) (lf 1153052362329948336) (lf 136349106503696))) (node (node (node (lf 4764803079) (lf 16913031292) (lf 4764803079) (lf 4764803079)) (lf 16040452263) (lf 16846135515) (lf 17249050873)) (node (lf 1204243) (lf 101717040857256) (lf 193520556818524) (lf 3391797)) (node (lf 12819112087) (lf 127008023044231) (lf 1958123) (lf 3457383)) (node (lf 6715398561535624495238) (lf 5436448785) (lf 137454121795762) (lf 11274616867))) (node (node (node (lf 73735) (lf 139653010145376) (lf 73735) (lf 73735)) (lf 11879686289) (lf 12839492372788972978204) (lf 3482023)) (node (lf 12147990677) (lf 139100906021021) (lf 6913040483) (lf 3178821)) (node (lf 1335331) (lf 1695949) (lf 9298226494919463764140) (lf 3408249)) (node (lf 128104984289447) (lf 1794259) (lf 2056315) (lf 1925155))) (node (node (node (lf 42333143965709) (lf 17046683755) (lf 42333143965709) (lf 42333143965709)) (lf 20669964338) (lf 139103053652125) (lf 3522841)) (node (lf 2293782) (lf 12819292335) (lf 1892455) (lf 3359055)) (node (lf 55528894341157) (lf 7315628109) (lf 16040960233) (lf 3383707)) (node (lf 1433763) (lf 120960373522580) (lf 208915598884972) (lf 11275165736))))) (node (node (node (node (node (lf 1335429) (lf 12215287860) (lf 1335429) (lf 1335429)) (lf 1053944579064430754) (lf 52232641372183) (lf 139105067049149)) (node (lf 112710479126669) (lf 103915996995749) (lf 53332690001999) (lf 3490077)) (node (lf 1270064576834265106) (lf 21475344432) (lf 1612349146650951718) (lf 3359063)) (node (lf 95119098552453) (lf 15906480325) (lf 17248936113) (lf 10939924496))) (node (node (node (lf 11074084997) (lf 1491051) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 136904298930391) (lf 1153061709118554334)) (node (lf 44533509398537) (lf 105015642841255) (lf 140202699612375) (lf 3195179)) (node (lf 121508719730843) (lf 1026932878448541828) (lf 16712016101) (lf 3514795)) (node (lf 10846892702916925472774) (lf 16040730831) (lf 1007667) (lf 92369446043676))) (node (node (node (lf 11208302727) (lf 14362173526) (lf 11208302727) (lf 11208302727)) (lf 3288719401) (lf 16846119067) (lf 3162371)) (node (lf 12013707411) (lf 12685107379) (lf 141302345490649) (lf 3211583)) (node (lf 855771900466610318) (lf 4765294601) (lf 68726792429613) (lf 3342701)) (node (lf 1384489) (lf 123709085573265) (lf 3080313) (lf 1491107))) (node (node (node (lf 2751537157) (lf 138553766936676) (lf 2751537157) (lf 2751537157)) (lf 3557187603) (lf 14832853149) (lf 3293455)) (node (lf 5838659591) (lf 851282596235411612) (lf 1603340847750594628) (lf 3408201)) (node (lf 1351843) (lf 1794255) (lf 13503584176538449985582) (lf 3539321)) (node (lf 8560081976655523119240) (lf 14832836819) (lf 8523833403) (lf 16912449571)))) (node (node (node (node (lf 1597575) (lf 125356405981236) (lf 1597575) (lf 1597575)) (lf 7315234853) (lf 1540282755446259734) (lf 1153060609606779068)) (node (lf 918828892453707908) (lf 101716973625493) (lf 69825364418639) (lf 3326245)) (node (lf 12550627475) (lf 1614019) (lf 131407143297191) (lf 3539287)) (node (lf 125905424130181) (lf 1695823) (lf 17248919729) (lf 13087408144))) (node (node (node (lf 11074183301) (lf 17047142526) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 6376104027) (lf 1148555359906676926)) (node (lf 114909770817679) (lf 828762948696850582) (lf 14967038159) (lf 3326251)) (node (lf 8117414157133615939732) (lf 6912925767) (lf 1117020816129425576) (lf 3424613)) (node (lf 127005338443943) (lf 13893165199) (lf 1666398938913718322) (lf 117658213859356))) (node (node (node (lf 11208417415) (lf 139652339056726) (lf 11208417415) (lf 11208417415)) (lf 3288670225) (lf 53332555816989) (lf 3252619)) (node (lf 12013756563) (lf 12819325083) (lf 9445746397716005191888) (lf 3375425)) (node (lf 999903581619536014) (lf 1477224662940811272) (lf 15906676941) (lf 3309935)) (node (lf 1333088032240467976) (lf 14027432081) (lf 141303956054201) (lf 14362632278))) (node (node (node (lf 335881) (lf 136354877866086) (lf 335881) (lf 335881)) (lf 12148170899) (lf 15101304989) (lf 3277079)) (node (lf 118209782145171) (lf 1564735) (lf 1603340847750348836) (lf 3539273)) (node (lf 1351717) (lf 1679437) (lf 17114718415) (lf 3391869)) (node (lf 385069) (lf 14832836805) (lf 17114816731) (lf 98967321215016)))) (node (node (node (node (lf 1089541) (lf 136351522422836) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 122609976533143) (lf 69826438225983)) (node (lf 96216999387271) (lf 828761849185206420) (lf 140202833862875) (lf 3326247)) (node (lf 1286173) (lf 1613893) (lf 1071984270166769830) (lf 3211615)) (node (lf 125906229436549) (lf 6375989319) (lf 1153052362330144976) (lf 126453501706256))) (node (node (node (lf 1105927) (lf 15436636262) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 8255168603) (lf 17249067257)) (node (lf 7674638256168252850316) (lf 136901614297269) (lf 1843297) (lf 3326257)) (node (lf 12819112091) (lf 127008023109831) (lf 876643) (lf 3359079)) (node (lf 100617059360903) (lf 1712209) (lf 1859795) (lf 136349911810076))) (node (node (node (lf 1122313) (lf 15772418144) (lf 1122313) (lf 1122313)) (lf 11879702673) (lf 68725987057693) (lf 3350935)) (node (lf 12147925139) (lf 9224227824150620029082) (lf 9445746397715736690848) (lf 3506497)) (node (lf 15100813457) (lf 647245) (lf 15906480301) (lf 3391859)) (node (lf 101716168335525) (lf 6107619411) (lf 140754200232120) (lf 15302156388))) (node (node (node (lf 92368641532038) (lf 16644923512) (lf 92368641532038) (lf 92368641532038)) (lf 6863008549520194945170) (lf 16980353229) (lf 3424537)) (node (lf 118209782145159) (lf 12819325111) (lf 1044961022799544484) (lf 3260747)) (node (lf 29139809902597) (lf 5436448781) (lf 140203773452463) (lf 3506557)) (node (lf 1417379) (lf 120960776290500) (lf 2072701) (lf 123156577386536)))) (node (node (node (node (lf 2483134469) (lf 14362787926) (lf 2483134469) (lf 2483134469)) (lf 15906349229) (lf 999917878962077846) (lf 1720444884026638398)) (node (lf 13892706439) (lf 101717107957927) (lf 15101321431) (lf 3457321)) (node (lf 88521223397525) (lf 1459221259950268420) (lf 128108608659625) (lf 3408225)) (node (lf 8412526040113556504708) (lf 7449731087) (lf 1153052362061512880) (lf 138548129792016))) (node (node (node (lf 2617434119) (lf 17047249022) (lf 2617434119) (lf 2617434119)) (lf 16040583343) (lf 14832853147) (lf 141304224751841)) (node (lf 1812127763) (lf 136351858475176) (lf 1585320401457348688) (lf 3424565)) (node (lf 14966595735) (lf 1035945575865442498) (lf 1925347) (lf 3506535)) (node (lf 8486322024707362447522) (lf 53331750395921) (lf 2039929) (lf 11275624488))) (node (node (node (lf 2751537159) (lf 126459138850916) (lf 2751537159) (lf 2751537159)) (lf 11879653521) (lf 15101305051) (lf 3514795)) (node (lf 12147925125) (lf 103915996946589) (lf 15504023779) (lf 3227973)) (node (lf 303139) (lf 1679555) (lf 1957999) (lf 3424633)) (node (lf 128105521160359) (lf 1728659) (lf 8523849851) (lf 1335403))) (node (node (node (lf 86321394720901) (lf 17047576702) (lf 86321394720901) (lf 86321394720901)) (lf 169328347856932) (lf 9298167940976811278492) (lf 3293467)) (node (lf 18790662152) (lf 140200551833775) (lf 61029808136231) (lf 3457359)) (node (lf 55528894275589) (lf 14027432133) (lf 17248936173) (lf 3408255)) (node (lf 1532079) (lf 120960776175764) (lf 208915598884956) (lf 15771959336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1022443c32f0811 0x1c82444c333090e 0x223633b888b8ec2 0xb7c14d488f897a) (w 0xab2448c0d90322 0x62c14d489384d6 0x177c30e489581b2 0x22662d2861c912f)) (q (w 0x103a44dc7710e59 0x227633986630e0e 0x1df4383489f8202 0x228e3b8876e9143) (w 0x12f42fd88a58e3e 0x22a62a28453114f 0xc9a455c5b90a25 0xfdc1fc854d0062))) (q (q (w 0x22b61ee85eb0c16 0xdb2457c8a10ce5 0x102a458c4a30932 0x35400a48b38b5a) (w 0x22d61fb83f90062 0x182c45bc5b307f1 0x22ee2f4860a9173 0x1db445ec77d0ef5)) (q (w 0x23062d6827c917f 0x230e13982710229 0x231640c854d101d 0x1a0a463c4dd0a01) (w 0x232638f86838ee2 0x17143bd877d0eb5 0x1afc3b086849197 0x23363b886d08d0b)))) (q (q (q (w 0x200c3fc854d1175 0x1dac37948cf900a 0x234e2f4860e91a3 0x1dec46ac77d0e39) (w 0x16ba46cc4c111af 0x81a3aac6630eaa 0x1d8435f48db8606 0x1cf43a9870a91bb)) (q (w 0x238618082b091bf 0x13ca471c3010559 0x1d7c2e248e58a9a 0x235438348e78cb6) (w 0x23a6393872491ab 0x233435e48eb8dae 0x23be24f841a91db 0x1024478c5a50c31))) (q (q (w 0x23d632f878291e7 0x183247bc7710e3d 0x218c10348f98bd2 0x23ee0b38185031a) (w 0x234a47ec77d0d9d 0x1df43b648ff8c6a 0x240e0c282069203 0x169c132861905e9)) (q (w 0x241e2a68612920b 0x1d92343c65f0d0d 0x197e39285c50cbe 0xd6c35687190df1) (w 0x15c4103490983e6 0x6c4157490b8a7a 0x35c1378294921b 0x244606b8014921f))))) (q (q (q (q (w 0xe6e1cd839f11e5 0x1abe0f986570d5d 0x23ce35e87710eb9 0x13aa489c3db07f1) (w 0xb8c30749158b56 0x19b63ac866c922f 0xdb248cc47b07f1 0xc2a48dc46708f2)) (q (w 0x19c248ec4c111d6 0x84410346718cae 0x24863b886bc923f 0x20ee3f2883b0029) (w 0x11f4491c5530c25 0x374171829488fb 0x249e0d582b0924b 0x1dea17cc2f9040d))) (q (q (w 0x24ae185892991fa 0x1d7a496c2bb0ba9 0x24c6369892f8ec2 0x24d618589338b86) (w 0x1cac49bc77d0e6d 0x24ee2f2861c9273 0xaba49ec54d0b2d 0x17ac224493f8b76)) (q (w 0x250e23884ce9283 0x165a356c6ad03e5 0xe141b64945870e 0x96c2d049478872) (w 0x115c08e49498aaa 0x253610d85989297 0x9f446ec8dd0ee5 0x22d24a7c4570bfe)))) (q (q (q (w 0x1d843b948b59236 0x254646e85fe9237 0x166a488c0df1221 0x91418649538aba) (w 0xfec4a383f892ab 0xc941918952928f 0x3b400a80df07f6 0xc224abc3db0622)) (q (w 0x23343b749598d9e 0x1b4a4adc309119b 0x12d24aec69d0ec2 0x17cc2de4445888a) (w 0x115c4a8827a92bf 0x2586150815092a3 0x106c01880c30029 0x10f422183f707f2))) (q (q (w 0x23443a4496387b6 0x259e2b2896586b6 0xf6c45a496985e6 0x14c0b483110682) (w 0x1c263b0870892d7 0x1c844b6c7610dd1 0x13044b8c35312df 0x189a4bac06d12e7)) (q (w 0x1d6432649778bd2 0x81a4bcc0010d52 0x1d8434e497b85c2 0x25ee16d897a92fb) (w 0x225c30c82f30ac9 0x54c461497f8bbe 0x2606156814f02a2 0x17fa4c1c2d50be9)))))) (q (q (q (q (q (w 0x261626188a5914a 0x13a2481c903052d 0x9ac14b49878b46 0x262e24484089313) (w 0x11224c6c07303d9 0x81a4c7c10d08d2 0xb94103499184da 0x5e427542dd85ba)) (q (w 0x265646b861c9327 0x34232ac6570ca9 0x85c103465784de 0x224c14b829505ee) (w 0x34c00a499784d6 0x266e13885bc9333 0x1db20cac19509ed 0x9c4103499d9142))) (q (q (w 0x198c38e84bc933f 0x268e20489a18e0e 0x1af24d2c5df0bf5 0x23ac18448f791ee) (w 0x17fa4d4c4bd134f 0x23b418449ab92b6 0xdb24d6c27d11db 0x167c2cc83a30aae)) (q (w 0x26c60ed89af8622 0x165a452c8a50979 0x174a4d9c59f042a 0x26cc2ae49b5884a) (w 0x26c42ea49b78b2e 0x6f42a085ef040e 0xd024d8c05302d2 0x26c431389b98756)))) (q (q (q (w 0x14c188823905f6 0x26e431649b18802 0x14c18889b11377 0xc444dd49b18802) (w 0x26ec15085d49377 0x142c02984011362 0x17c410349b18a1e 0x26cc31382351377)) (q (w 0xd041d183ab0b3e 0xc444d889b51092 0x143c285805302d2 0x26f646685fc9363) (w 0x9142a189bf861a 0x27062ef859f0b2e 0x27024e1c2350b3d 0xc4442783410746))) (q (q (w 0x2706285850f00a6 0x167a4e2c06f12e5 0xc441a089c78746 0x5a40de82351393) (w 0x25542cf49cb80a6 0x16f24e7c6cf139b 0x10241ea89839306 0x5444e786630e0e)) (q (w 0xd9c1b483a30756 0x17dc19483110682 0xa9414f8341075e 0xc4424489cb0542) (w 0x143c4e0850d00a6 0x228c33a49c18a16 0x1eec22b81030c06 0x81c2a1810b1397))))) (q (q (q (q (w 0x167c4d98597046a 0x1bb24e7c87f02d2 0x274635086ed8e4e 0x8d40de82a512c1) (w 0xeac037859f139e 0x20141a083af0746 0x14c0b483111382 0x27224b0c50b0a1e)) (q (w 0x143c029896103b6 0x54c0a549618a16 0x273e33a81029383 0x19f24e9c76f0cb2) (w 0x2756081867d8cc2 0x275e32d86770205 0x276e18689d98da6 0x258628589b512c1))) (q (q (w 0x25824eec4a90835 0x1bc1a949619362 0x2786071810093bf 0x258628589610ba9) (w 0x24f1c3b70985 0x193e32789e58c9a 0x342447c88f0205 0xe0c2ae49e7888e)) (q (w 0x40a4f4c5990b3e 0x1bc4e749eb80de 0x27be1db859e93db 0x257a4f8c10b0295) (w 0x1bc1a849f387c2 0x27de357875093eb 0xedc4fcc5430b35 0x27f607180fc93f7)))) (q (q (q (w 0x166a4ffc37b0bf5 0x267c1564a01876e 0xd32501c1690372 0x130c390865b0dd2) (w 0x281613582928dd3 0x16f2445c88b0d39 0x280c1388a0785a2 0x28260dc8169040e)) (q (w 0x52351c6610d45 0xa5444a8a0b84de 0x28360d78206912b 0x7ca330c6610d89) (w 0x64c502497992f2 0x284615b8988941f 0x13da509c96f0985 0x16f250ac16f062e))) (q (q (w 0x206a50bc5f104ea 0x1aa40f94a198c6e 0x286e2d184e68d53 0x81a50ec6f506b5) (w 0x225450fc2df05b2 0x62c50548958576 0x180a505c29b052a 0xb2c4814a21919a)) (q (w 0x1e82481c5410b6a 0x18f44424a238782 0x17b44cd4a258c6e 0x8d40ed8207037a) (w 0x289e0b4859f1366 0x1bac32e86790205 0x28ae08684489453 0x40a516c5ef0956))))))) (q (q (q (q (q (q (w 0x153427a4a2f80ae 0x1af43b886749463 0x28d644d86e69467 0x1d251bc02f0529) (w 0x85c14a4a39804e 0x1bae3a986ea9477 0x33c13b4a3d8cf2 0x53c0a98788819f)) (q (w 0x290615b8a04947f 0xb5a521c6d30615 0x1ac3c44a458216 0x22342614a4780de) (w 0x224a525c1031493 0x156427a4a4d856e 0x294631e85d4949f 0x1872529c63d0ba5))) (q (q (w 0x191c0004a558b4e 0x1bc0e746478c92 0x295e19489f48c93 0x266252cc6730201) (w 0x287c5208295005e 0x16f24ccc26b056e 0x1d4c34f40cd819a 0x27aa52ec67914b7)) (q (w 0x19644f64a5f8ce6 0x5e427b886693db 0x38c2074a6182de 0x2996180862e94c7) (w 0x238a533c66104fd 0x26ea534c26b056e 0x58c13f49bb8a82 0x12ac3174a6b82be)))) (q (q (q (w 0x6e44cc4a6d8bde 0x22540de499982d2 0x17dc512489582d2 0x29c63b0867694df) (w 0x26844c54a738da6 0x17a431449a18912 0x29de188834094eb 0x271e4e38a79936a)) (q (w 0x8d4285850f00a6 0x29f610f82e694f7 0x183c30582dd0592 0x27da53fc5bd07ce) (w 0x1874119856505e2 0x10044e449f78c32 0x40c519827e9503 0x2a1603281029507))) (q (q (w 0x289c2d98a7f02a1 0xa8414f82a5144f 0xe8c1d58169037a 0xc441a08369075e) (w 0x1c1a53fc0530802 0x29fa47ec30d11fa 0x6f415b85d30a1a 0x1754029816914f6)) (q (w 0x2a0253fc50f0a16 0x143c0298a7f03b6 0x271a53fc50b0baa 0x1754287805303b6) (w 0xeac51349c78a16 0x29dc42483af0746 0xa94150829f084a 0x29fc4e381bd056e))))) (q (q (q (q (w 0x143c029816914f6 0x142c2ea85d30a1a 0xa400a49c78c7a 0x7b42dd826f07fa) (w 0x282c0c28213052e 0xf7c00a4a279222 0x244414b85bd0316 0x225423f8a271322)) (q (w 0xd041ae836706d2 0x282c2ec8903084a 0x142c0d981af0576 0x5a402989110a1a) (w 0x268440248958622 0xb142de862f07aa 0x85c22b82070596 0x266450882950f4e))) (q (q (w 0xca418881bd04d6 0x1434287805302d2 0x6e43f849918ffe 0x1fd41a083ab1322) (w 0x244428585d9084a 0x200c188816900a6 0x26464e384b7112a 0xfe409581270299)) (q (w 0x266615b87f08257 0x12dc4e388951322 0x18b42e7812a9323 0x271c28785b30bea) (w 0xc441a083ab06ce 0xc9427b412b80a6 0x289e00a89531417 0xbac09585bd07be)))) (q (q (q (w 0x143c28582830516 0x271c0b489110a1a 0x8e411d81ff03ea 0xd041d1835d046a) (w 0x4ae02982010622 0xa5c141c26f144d 0xd041d1835d1222 0x65c4a94a278622)) (q (w 0xf7c53dc01512a7 0xd041d1835d0b7a 0x4ac51382870622 0x271c0fa8201046a) (w 0x14c285850f0a1a 0x1bc0804a2782d2 0x289c31b85f494ff 0x271c285812b0baa))) (q (q (w 0xc441a0836703fe 0xbaa095c0530402 0xcdc21283db116a 0x14c0b483110256) (w 0x8040ff81f5138e 0x130c1db89568257 0x40433b865b0e42 0x106c037844b01c6)) (q (w 0x10941ed894707f2 0x271c287850b066e 0xc440b480531222 0x80411a81f51322) (w 0x142c2e789c8928f 0x29ea4abc0530a1e 0x272614a829b04de 0x166a141c2850505)))))) (q (q (q (q (q (w 0x66c1ef83fb09e2 0xa0c14c8953002a 0x143c28589c912ae 0x22540b489110a1a) (w 0x8d40fa84b7138e 0xd041d1835d0256 0x14c1008311128e 0xc3453981008257)) (q (w 0x166c122806f0507 0x38c00a81970aba 0xb142de8a4d07be 0xda41d182070596) (w 0x85c212834106ba 0x9ac50885d9052a 0x264409581bd056e 0x12dc1888911112a))) (q (q (w 0x143c285805302d2 0x40a095c9c70a1a 0x225633182858ce6 0x13042fe824513f5) (w 0x1b3c38e876d061a 0x251e0bc81ce9223 0x12f407184810835 0x196433a871f01fa)) (q (w 0x1eac22b85ff0ede 0xf6c4168829116a 0x109402981690622 0x22d42ef882c916b) (w 0x4ba45ac9c7066e 0x14c53b49538212 0x17d406785bc92af 0xebc1d581510216)))) (q (q (q (w 0x253c3d5895706ce 0xf542d680e305de 0x1dec4c5840f112e 0x122448886630e0e) (w 0x20b42ef8829103e 0x5a41948615116a 0x271c286850f0a16 0x21405b40cf8256)) (q (w 0x9f42d385fe916b 0x196435e876f129f 0x25aa4e4c71f1323 0x20ba4b5c957084a) (w 0x27e2067c0cf0c6e 0x27e618685fd048a 0x13024fdc06f113d 0x402513c40f11aa))) (q (q (w 0x98c1564a3d947a 0x2a0612e80b694f7 0x26043cf83c112e9 0x65443349758652) (w 0x1c1c3318699128e 0xf7c1f4898b002a 0x17d410385bd07aa 0x17644ba82a705ee)) (q (w 0x6840b483290622 0x2134244887b00a6 0xa9e19283fe832b 0xf544c588950e0d) (w 0x5444c1806f0652 0x38c0ca82a1053e 0x18dc5128489113e 0xd9c1d783ab00de))))) (q (q (q (q (w 0x6e4286850b0652 0x33c0d9880310f6 0x262a0cac9c7109a 0x1c1c35e88959182) (w 0x19cc33a86630cb2 0xc440ca83408cc7 0xc84433419580a6 0x1a7c140894714c2)) (q (w 0xdb432c865d0d7a 0x40c4b186750cf2 0x1764037829f0b7a 0x65419b842507b6) (w 0x5a4188887b1006 0x143428580530342 0x65606781b3138e 0x1ec40818a5d128d))) (q (q (w 0xfdc3d3832100de 0xdb4452844b08ae 0x15042ee896312d6 0xa7c20d85bd0902) (w 0x10941ed85d9054a 0x6840b48311066e 0x6cc286850b00a6 0x12d232ec195019e)) (q (w 0x18861d586210886 0xc400a80c502a1 0x14c0b4831107f2 0x29c0e58a3e8d3f) (w 0x40c18684c30502 0x19d4368871f0d7e 0x1dbc3b986590cb6 0x12dc225847f0bfe)))) (q (q (q (w 0x72c34f83f68397 0x72e2ec82a50542 0xab40fc86230be9 0x16d42d985411412) (w 0x1dbc36989f88d3f 0x19d433b86590cb6 0x173c34f80e301fa 0x17742d9850d0396)) (q (w 0xd9c1ae84b70c42 0x19744ab83a3075e 0x271c06781b3032a 0x53a0e5c50b0a1e) (w 0x21a2090c1510242 0x20140b7817909ee 0x17f42d385df04f6 0xc34122859b0a86))) (q (q (w 0x188635d86cf0eda 0x93c0a781530f41 0x1966184830d05de 0x5232dc06f13b1) (w 0x3ac05b80b90046 0x1e84122865902a6 0x150c4e5830d049e 0x196c18682450b36)) (q (w 0x19660b4880500de 0x1de436d86c51129 0x17f44f6876e8cb7 0x142c122859b0a86) (w 0x6542ef850f0746 0x150c2fe865b0fea 0x1c1c18682450b36 0x19642ef86210efa)))))))) (q (q (q (q (q (q (q (w 0xe8c1d78337019e 0x142c286850f0756 0x654194831100a6 0x12242a389f68cb7) (w 0x177c3de87f50ff2 0x1bc4a346778a66 0x23044c588430d3f 0x17f42a184f30cee)) (q (w 0x1d8435e876f0d3a 0x196c36886d30ee2 0x1c1c3bd86590bbe 0x13f40d086210efa) (w 0x142c02983110652 0xeac1c7850f0a1a 0x33c19b83af0746 0x2012310c637032a))) (q (q (w 0x27d432cc7f50912 0x1b9c38f84bd0c6e 0x188418b83370652 0x20144c988688cb7) (w 0x9ec0b7863709ea 0x169c2d185df0a86 0x1cb43b785ff0c06 0x142c32d87710d7a)) (q (w 0x188418b81950a1a 0xf7c13985bc8cb7 0x27d44e889468cef 0x39c4f2469d80de) (w 0x1bd444f875901ca 0x2184421835b0912 0x1bc34e88690faa 0x1d243bd897e8d3b)))) (q (q (q (w 0x1bcc488876b0efa 0x201432c835b0bbe 0xc9400b869d0ffa 0x72c31b8677002a) (w 0xc5c32d8453089a 0x68406781950c42 0xc4419484fd02d2 0x143c286850b00a6)) (q (w 0x26820cac337071e 0x22920e5c44d07ae 0x342286c4890bbe 0x196e06a86218212) (w 0x5c00a83df04e6 0x1bd43ac864d0002 0x115c22987a906b6 0x39407381cb0a1a))) (q (q (w 0x1224403889f01c6 0x1fbc03786371036 0x202c40c87c11026 0xc441948169032a) (w 0xe3c09589c700a6 0xbec3174195866e 0x6cc06788068397 0x40a067c12b032a)) (q (w 0x18b403788850cc6 0x20b415c82a11006 0x25842ea8819109a 0xca41d58337019e) (w 0x4ac4e3850f0a16 0x6564ea8728819f 0xa860378481111d 0xae415287ef0836))))) (q (q (q (q (w 0xc441a0842507b6 0x1ea422b880700a6 0x197440c881512d6 0xc441a084250bb2) (w 0x33c53c812b138e 0x253a067c0530a16 0x1a62095c7770d86 0x18f42cf43418efa)) (q (w 0x1976086812e8c9b 0x106a331c8ed04f5 0xb4c2de469d87b6 0x105c4dc42d385aa) (w 0x1c9426144178622 0x1b5c35ec7270782 0x1c5a35fc24f061a 0x124e249835b11a2))) (q (q (w 0x28a0e5c5f10395 0x1b5c18640a38476 0x1b1626187250e4e 0xbaa37ac24f0619) (w 0x7e41764707842e 0x16a44c542e985d2 0x1c96252862685db 0x2174396c4290ba5)) (q (w 0x142e28580cf1362 0x21723b7c2b70ba9 0x142c06788958c86 0xfea285c50b0c6e) (w 0x1df439548d187b6 0x3ac087815091db 0xe0c2cc491185ee 0x10942ec494f8b3e)))) (q (q (q (w 0x258e03781d092c3 0x25ae20685a90a01 0x175a4bac4290bad 0x26405c497f884e) (w 0x1dee476877a9303 0x225a476c7610f01 0x190c2ea48f591ea 0x137c28a49838a42)) (q (w 0x246c39749a18a3a 0x26e624d84189363 0x271e1358a371481 0x1cda4e5c4a50c55) (w 0x66c14949019202 0x14024e8c1f904da 0x14c15749019202 0x28d41a849e580a2))) (q (q (w 0x27e610c813293db 0x28262b085631211 0x144a51bc5a90a09 0x1d843974a3f89be) (w 0x23b6476873a8e5f 0x22c640488151161 0x135a39ec7530e79 0x126c26b4a61878a)) (q (w 0xd0439b4a79878a 0x157c19485188683 0x68407182ae8e6f 0x1cc63a98730950f) (w 0x1c1a544c51d0bb1 0x1c1e14b8295058a 0xaaa545c0990485 0x246c3af4a8d8372)))))) (q (q (q (q (q (w 0x246e2e085ff0ebf 0x22843ad4a8f8bbe 0x2a4619785c1081e 0x1a72549c8cb112d) (w 0xc5c2754a958846 0x2a662a6860c952f 0x145248fc237123d 0x16c43144a9b8092)) (q (w 0x2a7e2dc8292953b 0x2550c5b9052d 0x127420f46558caa 0x137c28d85149547) (w 0x2a9e0dd82ae954b 0xbe2554c099029d 0x7fc17542f985fe 0x2ab60cb82969557))) (q (q (w 0x18a4557c23d0555 0xaba558c5e905fe 0x2ace13588930472 0x140a55ac5ed040e) (w 0x28ec14b4ab789ba 0x2ae624e841a9477 0x2aee0d082ef0561 0x224a36cc6db0db1)) (q (w 0xf4405d4abd85f2 0x2b060158132957f 0xcbc561c4dd0a09 0x265e5598996958b) (w 0x17fa563c24f0f39 0x2ac44bd4ac98bbe 0x23d43864acb84d6 0x23d606485bc8e1b)))) (q (q (q (w 0x1cea566c04f0555 0x11b41fc473b8ec2 0x2b3e26f85108ec3 0x26ea568c5df0c35) (w 0x2b4e316862b0ae2 0x236e2b481cb11b6 0x182c56ac5b109f1 0x81c17d862a95af)) (q (w 0x8640cd4ad99376 0x12c0514adb8056 0x2b6e0b38ada8147 0x6fa0e1c1690385) (w 0x5ac13b41bf82d2 0x17d62a085f484ef 0xcfa2bdc53d0af5 0xc441a1433f8622))) (q (q (w 0x138618a84e08687 0x6f2193c30f064d 0x5a40e241bd82d2 0x7060b481c0838b) (w 0x66a2aec53b0ab9 0x59c0cc419b82ce 0x6760b3819c8333 0x247a0cfc167033d)) (q (w 0x14cc2a5491f82ce 0x152629985488a97 0x6a20d3c161034d 0x58c13441a982c2) (w 0x6060af818084d3 0x15922b3c5350acd 0x57c0c145658a6a 0x271e15b89c68307))))) (q (q (q (q (w 0x26ba56ec63f12e9 0x80c4e849af83f6 0x22b61b588ac93a3 0x28221cdc48f0735) (w 0x194c0004a098a6a 0x192e32580008ca7 0x7ca000c6510001 0x1a9c0f946518d4a)) (q (w 0x7ce35581f28d4b 0xd6a134c6b904d1 0x1bcc1ad46a78de2 0x1ae637b835a8d57) (w 0xd6a378c6f906b5 0x1bf41d0435b8df6 0xe8637f83a08de7 0x1bca2d7c7570b5d))) (q (q (w 0x1dc42d746f38efa 0x19a63a986688b5f 0x19ea1d0c7530741 0x1b6c344467b8e4e) (w 0x19ae36d866a8d13 0x1a9a328c7690ca1 0x1dac32546a78ed2 0x1a963b586a48c97)) (q (w 0x1a2a355c76b0d55 0x1d64349468b8eb2 0x1b6e3ac86de8d27 0x1b82134c75904d1) (w 0x1d3400046df8e9a 0x7ce3a681f28003 0x199a35cc74d0d71 0x1c6433f46678e32)))) (q (q (q (w 0x1b8638c87048cff 0x194a37bc7190e29 0x1c6437846538e32 0x1b2e36686ca8de3) (w 0x1a02347c6cd0d1d 0x1b3434b46818d9a 0x1ade36686b68d2f 0x521b2c3650029)) (q (w 0xc3c00a43138626 0x1b363e48014861f 0x5237cc8390029 0xc5400a43118622) (w 0xd7e1af8014862b 0x521b5c36b0029 0x20d400a46fb8fe6 0x1bfe41e80148dfb))) (q (q (w 0x52382c83f0029 0x207400a47159062 0x1c9e41b80148e33 0x523a6c8330029) (w 0x1e3c00a47539012 0x563d680148eaf 0xdb2009c01306d9 0x241b647598f96)) (q (w 0x3e007836c8013 0x13821b6c7e10eb1 0x57436644e182da 0x1be63ef86f88d9b) (w 0x1bea18ac16d0629 0x1f5c37e46fb8f7e 0x1bfe3f486fe8dfb 0x1c52382c7ed0e09))))))) (q (q (q (q (q (q (w 0x1f1c38c47158f9e 0x1c9e3ed87268e33 0x1d4a3a6c7d30e99 0x1e1c3ab47538f86) (w 0x563d280148eaf 0x22b23acca030561 0x16ac13f476986c2 0x1dc6499830c8ed7)) (q (w 0x1df60bc891504f5 0x1e1e133826512f1 0x1e3e140827d02ee 0x20ea3d6c89b0ef9) (w 0x21dc004800f0026 0x1f2e0d985148f93 0x16842f6825b05cd 0x14a42a686130c16))) (q (q (w 0x153c1e585968fc3 0x202610f860e8fe7 0x17c451d82eb0529 0x23cc13e481d8b6a) (w 0xbe415648318b86 0x171449883089067 0x8341bd8908906b 0x20de27484eb0a66)) (q (w 0x193a41cc32f1021 0x102c20783d90662 0x20fe0c58296907b 0xf1426748ad84d6) (w 0x144a498c4a111e7 0x280e2b489338366 0x12f256fc47b0c25 0xc5c1fe4ae18896)))) (q (q (q (w 0x2b96017829295c7 0x4ca4e8c9d104da 0x284c1aa4ae795b6 0x2ba60b784ea9427) (w 0x25e2575c4250bad 0x18aa4bcc1a3034a 0x86c0cd4aed8bd2 0x16d41498295005e)) (q (w 0xa52577c6130c1e 0x24ea4e8c26d13a2 0x16d4308493b890a 0x2bce2d9841c95e3) (w 0x6000866f01d1 0x189a337c26d1489 0x263a57ac55f0902 0x263e2f584a907c2))) (q (q (w 0x2bde1f180ed01a1 0x34e069810904de 0x172457cca5b0ec5 0x2bf624284bc95f7) (w 0xec457fc4a70f91 0x183a580ca7515da 0x113c57e4b038bda 0x2c161c4808e95fb)) (q (w 0xc32583c033064d 0xe1c5834b098db2 0x2c2e06e83f8960f 0xe2c3074b0d88f6) (w 0x17a447c8b010717 0x2c3e06f83f89603 0x2c4625784a90f91 0x1c12589c07f0175))))) (q (q (q (q (w 0x2c5643f8009001e 0x57c0b284e90fa9 0x14e42fe8878962f 0xb41934b198a66) (w 0x37409983fd0712 0x2c7629c85fa9637 0x20ea58fc5e30bfd 0x186a590c0ed01e6)) (q (w 0x187a591c2290456 0xafa592c2290456 0x2c9e14d829904d6 0x18cc594c30115d9) (w 0x2cb607a841c9657 0x2cbe35387430a95 0x2cc6299820d06ea 0x73a597c533165d))) (q (q (w 0x1a9c3804b3382de 0x2cd6106854a8e03 0x25da545c2fd1515 0x19c41ad4b378c66) (w 0x2ce633e89ea8ce3 0x13a259dc5c90ece 0x18cc5764b3d8a6e 0x2d065958826967f)) (q (w 0x9a616182690d51 0xb0e07b80ef0dfd 0x73a58ec5331639 0x1bc5a1c16102be) (w 0x2d1e0b78b26968b 0x2ada5a4c0410a09 0x40a5a5c22b044e 0x1cc43b14b4d80c6)))) (q (q (q (w 0x13742e384e9169f 0xe5c1ce850096a3 0x2d2601f8b4896a7 0x4045aac67d0ecd) (w 0x193c35a4b578b8e 0x2d662b4859e8d6b 0x28725adc4dd09cd 0x16d43074b5d8772)) (q (w 0x1abc3a34b5f8532 0x186259ac533166a 0x18725b0c5390a6a 0x139a5b1c2f10bce) (w 0x2d542e44b6586fa 0x2d9e26e8b4896ab 0x18625b4c3db07f9 0x2dae24584c1072a))) (q (q (w 0x17f259ec5331679 0xbc41844b6d8a8e 0x286e50d85fc96df 0xd4a5b8c4b1105d) (w 0xcc1874b738772 0x2dde1e0835496eb 0x2de62a3898716d9 0xf6c17181531635)) (q (w 0x3c37e4b7b88f6 0x180a5bec0090026 0x15a43174b7f841a 0x5ec03181d29703) (w 0x2e1633d80fc9707 0x74a5c3c0df0dfd 0x1d925c4c10314ba 0x15a428b4b8b8dda)))))) (q (q (q (q (q (w 0x2e3e2d18b6a971b 0xff257dcafb03a5 0x2c9a5c8c3db01ba 0x59c5ba4ae795ce) (w 0x2e4e07a82b296eb 0x2e562e489d50ecd 0x186a5cbc74b0ac9 0xe1423f4b998bce)) (q (w 0x15bc4bb4b9b87f6 0x171c39e8762973b 0xb842aa88f88ec7 0x27464e88206973f) (w 0x2e8604d83c9016d 0xf242b583370769 0x234a5d1c4af0136 0x1d142a448d38c66))) (q (q (w 0x1d442b24ba58de2 0x2ea64468100974f 0x1ab25d5c57112f5 0x144a5d6c2470492) (w 0x2e7a5d7c56d0372 0x54c3ce4bb18c66 0x2b9c51483550782 0x1bc5c88317038e)) (q (w 0x112c22b87b701ba 0xd52573cb3b1096 0x2aa24b7c4c112de 0x1e7425880f502a6) (w 0x20ac44182ff049e 0x2ece42584570f6e 0x1bbc5dac6d916dd 0x12e424583551212)))) (q (q (q (w 0x18725dbc44d08a6 0x2dbc5dcc6cf117a 0x25bc1dc890905e2 0x9245d985df176e) (w 0x2b9c50f822513b6 0x1edc5c8831700de 0x112c22b8453089a 0x21dc43a87e30fca)) (q (w 0x1ca2573cb3b1096 0x2ece2618b399672 0x276a364c6c905e9 0x274c2ff4bb780de) (w 0x1bc1dd84930bc2 0x2cec5d9839310ea 0x2ce659c84bc93a7 0x2dbc48449d393a6))) (q (q (w 0x284c39483190db2 0x2ece242848b0986 0x2eee58f88cd16dd 0x242403783bb1765) (w 0x21d43f182470492 0x2ece242848b1776 0x2eee185895d03a1 0x274c59c8bb3176d)) (q (w 0x274e59d886515ce 0x18ba573c9d50f09 0xbe43154bb38b62 0x2ef62f48633173e) (w 0x10825dfc6d90611 0xd4c1948bc187b6 0x1bc25c89d50dde 0x25c426149d58902))))) (q (q (q (q (w 0x2f0e4ec830892e3 0x25c41dd890905e2 0x1f8c1ed84210652 0x924123806f10ea) (w 0x121407a89d513b6 0x12045de88830916 0x274c44088770fca 0x2cec425882b00de)) (q (w 0x29d45d58b0093ab 0x1f943198b9f05f2 0xc224edc88110ee 0xbc42f38b019772) (w 0x6840e745e79212 0x2ee635182b31757 0x179c2278b7b0f6d 0x13022f3c3730772))) (q (q (w 0x1f8c2f38b7b832a 0x93c3ce888110ea 0x276c44182470492 0x24222f3cbb700de) (w 0x179c44749db96c6 0x274c425882b13aa 0x27422f3cb3b00de 0x1b4c184488f92f6)) (q (w 0xbdc10349d194e2 0x27562f6861093a7 0xd525dec34103a1 0x4041e086790dd6) (w 0x2f1e18e8350978b 0x1f225e4c341039d 0xe141934bcb8bd6 0x35c5e6c3f907f6)))) (q (q (q (w 0x256c5644bcf800a 0x2f462f6860c92b7 0x2bb44bb823f15b1 0x271c0cd4b9f973e) (w 0x145a5e9c2b7140a 0x27641854bd58ada 0x29341778bc297af 0x2f6e52e81ce97b3)) (q (w 0x15543064bdd8206 0x2f625efc20712f6 0xc5c1a84bd981ea 0x19e406f86eb07f6) (w 0x3cc19481010622 0x2f3c20d841901c6 0x2f643e383db084a 0x28425f0c5e700de))) (q (q (w 0x2dd2599ca5b1666 0x115c4524be3801e 0xc9a5f3c7ab17cb 0x112c4524be98012) (w 0x20b25f5c82d07ee 0xe141fc4bed97ce 0x2fac5f68be901ba 0x2fae414882d0bbe)) (q (w 0xfe41fd838517d1 0x3c23b892297db 0x2fb406f828d0e32 0x2dc45f5863d15d6) (w 0x10945e784a9095e 0x2f64414848107b6 0x2dc603785e717c2 0x15a431385b10a25))))))))) (q (q (q (q (q (q (q (q (w 0x14425ecc5210c6e 0x33c5f0c6270b62 0x18dc2908bd90ad2 0x287c1818ad297b3) (w 0x115c4d54beb85be 0x26f64de83089357 0x2fbe24584850de1 0x2fc624584851439)) (q (w 0x2c5643f80131629 0xfe25f9cbdb0201 0x26d25fac3db084a 0x1bac52b4bf78c6e) (w 0x23ae47584bc94af 0x23e25fcc0f511c5 0x29740804bfb8c62 0x2ff61d6862e94bb))) (q (q (w 0x12f21dfc3bf0985 0x189c43f4bff88ae 0x59c1494c018a82 0x14f46004c0382d6) (w 0x301619484209803 0x37c00a4c0781c6 0x35c1884c0981ba 0x2886510830c9817)) (q (w 0x3022466c8cd0619 0x8f40de4c0981ae 0x290a606c5150a22 0x14fc2704a4394e2) (w 0x303e06b83fa89c3 0x17d2572cae50529 0xf8c1894c11887a 0x305633e87409827)))) (q (q (q (w 0x235e25e88d70c31 0x2dea60bc5df0c31 0x15bc4db4c1980de 0x307604381329837) (w 0x307e2a984771175 0x2cca610c6370ba5 0x40438a867901be 0x38c07880eb0342)) (q (w 0xadc18088e30556 0x179c5b8806f04d6 0x95c04c80b69667 0x15c418186289847) (w 0x2dc4599881e984b 0xadc5658bd29667 0x2a3617e8a8c97a7 0x309e06e8a1f0529))) (q (q (w 0x1de4526867d13c1 0x115c4d58ac905de 0x6845ed4c298bbe 0x38c0b782ab0202) (w 0x309c4cb8a1105fa 0xadc61487af01ba 0x1f3c42485e704d6 0x2dc4599884f00de)) (q (w 0x2eaa599cb71103e 0x19e45d5c2ab14b6 0x5bc447810105fa 0x265c5088a3b01c6) (w 0x223e15b826b038e 0x2bbc0788ab312f5 0x35c06f83f10e2a 0x213431e85d7111e))))) (q (q (q (q (w 0x71c40f82b71666 0x1bc3e788490bce 0x25405845e796e2 0x183410d8a40911f) (w 0x18c42f48acb17a6 0x16ec14c4aef856e 0xfd414c4b3395b6 0x2dde0358b7696e3)) (q (w 0x2f4e1a683970981 0x2f6e3fc82b51045 0xc225e9c3b917a5 0x30ae3178c2985de) (w 0x130a616c65f0979 0x2d2c1854c2f8cbe 0xc642a284e69697 0x30ce19484189863))) (q (q (w 0x130261ac387064d 0x15c0f34c3796a6 0xe541c885009873 0x159a61bcc371877) (w 0x8c05b4c3d8e92 0x22442ae4c3f8172 0xc32620c387064e 0x6ac1554c43849a)) (q (w 0x311e0358102988b 0x602624c4a70831 0x148c5014c4b841e 0x31363ae85c49407) (w 0x1854288850b0a25 0x105e02884168a17 0x188e31182d10be9 0x23a627c3c10981)))) (q (q (q (w 0x8e05b80b90046 0x175a047c0e30561 0x19043054c518c72 0x315623683fe98a7) (w 0x180262bc54d0c15 0x11c54d46018a8a 0x316619789729537 0x235625e88d50815)) (q (w 0x70262dc5a51149 0x3176029823d0a1e 0x25ca62fc63d0bad 0xd0a630c41d0652) (w 0x318e20e841b0756 0x28ec0cd4c6587c6 0x21405d4c67852e 0x31ae1ee83fc98d3))) (q (q (w 0x221a636c8ab0555 0x64c27a4a37946e 0x14842ea4c6f8aa2 0x1444067851298e3) (w 0x31d63ad85c098e7 0x175263bc4df09e9 0x31ee31b8c798a4e 0x31f628e84df09e5)) (q (w 0x1bea557c23f155d 0x107263fc0eb01e2 0x35c37d4c8187b6 0x6ec4d04c8381be) (w 0x9ac5668a4c990b 0x321e31e8c78959b 0x32262a183b70b39 0x12f2645c04f0381)))))) (q (q (q (q (q (w 0x137c6394995932a 0x14742ea4c8d8a3a 0x3940738654991f 0x324650e835b107a) (w 0x14021cdc39b0de5 0xfda379c40f11be 0x108c4894c93862e 0x228449b896a992b)) (q (w 0x325e11a81c092d7 0x283a64cc46d0c25 0x3dc6404a0f85be 0x327607882ae9937) (w 0x4b264fc4dd09d1 0x235209fc13f0286 0x50e226848307ae 0x186a46acb7f0619))) (q (q (w 0x1702465c5df1196 0x137c2de4b4f969e 0x2e165c286c296ff 0x32861fb803107f1) (w 0xa6c14a826f16e9 0x4341734ca387fa 0x329e2b8862c994b 0x1352654c15709a1)) (q (w 0x32b63208cab87a2 0x189a657c0a1029d 0x2e2c1a84cb18ad2 0x12843164cb38b8a) (w 0x86c0cc4cb58ade 0x32e627883fc996f 0x18b2657c4a3195d 0x12cc3164cbb894a)))) (q (q (q (w 0x11ec3084cbd8ade 0x33062a9860a997f 0x1cd2661c5e91849 0x22bc07e4cc58cc2) (w 0x106c1d5841c915f 0x3326212841a998f 0x1a1613e86850235 0xfea665c63115d9)) (q (w 0xfe2666c3f9070a 0x1cc42754b9b9736 0xb3c3154ccf8d82 0x1bac1a842cf85aa) (w 0x3346476850085ab 0x334e39f86ed13e9 0x174a66ac5210ba5 0x25f44b14cd78a3a))) (q (q (w 0xffa66cc30b0da6 0x18e42e94cdb88d6 0x337e03789ec99bb 0x135a5dec06f1779) (w 0x14420d4ce182ae 0xce420f4ce38832 0x10946714ce581e6 0x12420e4ce787b6)) (q (w 0x15c12f81e699d3 0x33b6079842099d7 0x33be21386430ba5 0x13d22adc55b0331) (w 0x12042674cf18516 0x33d625184ce99e7 0x33de2a68553064d 0x108267cc06b0201))))) (q (q (q (q (w 0x27c0a74cfb8672 0x33fe24e84ce99fb 0x165a5e8c54d17a1 0x8dc2ce4d018ad2) (w 0x125c2f784489a07 0xe941d3862c9a0b 0xfdc2d9860a9a0f 0x338a1c1c37f0706)) (q (w 0x14942ec4d0987c2 0x343646c861e9a17 0x343e1e780870175 0x2e7a661c6331985) (w 0x15cc2cc4b9f8c66 0x344e0e3852e9a23 0x106268ac56f0b3d 0x341c2ce4d178686))) (q (q (w 0x27761f089dc9a0f 0x13ca68cc3e10835 0x16dc65bc4f7196e 0x347618082b29a37) (w 0x19044834d1f8b76 0x1534319860a9a43 0x8bc2b34d238bd2 0x349e31b85d49a4b)) (q (w 0xd0a694c44b1859 0x93c0e94d2b80a6 0x34be23683f69a5b 0x34c623686351175) (w 0x2942699c1b3055d 0x157c53a4d358a42 0x34e624e86269a6f 0x6a25cec4a11739)))) (q (q (q (w 0x1b8434a4d3b8d26 0x34fe15a82949a7b 0x350615a818d1311 0x306a6a1c3f309ed) (w 0x306e31d835d078a 0x287c337c2fb0cdd 0x97412b82071376 0x106c19e8c129a8b)) (q (w 0x9542cc4c13883e 0x351e30982dd0ada 0x35260d7825503d5 0x352e1be842f06b5) (w 0x85c6a6c0330331 0x16c427a8d4f89e6 0x18f42a689070c16 0x141411781a69aa3))) (q (q (w 0x137c3e54d538a02 0xadc06e82969aab 0xb744ea4d5784d6 0x35c32b49d5840e) (w 0xbe453a4d5987be 0x87c16282069ab7 0x9f26aec60f0c16 0xf8462447878f0e)) (q (w 0x61c12c81e69893 0x147c6aa4d5f80e6 0x2d565aa80fc9aab 0x103a4bfc64312fd) (w 0x237e1978ac511be 0x14b43de806f17b9 0x2d0a5eec15f02c2 0x1bc081867914b6))))))) (q (q (q (q (q (q (w 0x22be457840a9ac3 0xdfc2cd4d638912 0x350412a8c41064e 0xcc5ee8d610f7a) (w 0x2abc452844b07fa 0x57461380dd1aae 0x122415b826b0fba 0x1e8a620c7e70bbe)) (q (w 0x358c1ea8c4117ca 0x310624487e70bbe 0x2f7615b8bdd14a1 0x2efe44b8bbf0f09) (w 0x31040718a4d05de 0x179c2448bdd0fce 0x358e07886cc9883 0x1b3427082d111e9))) (q (q (w 0x6140d881b3040e 0x23d613587dd02ba 0x3f24e9c19313a5 0xbbc07189d193a2) (w 0x1b326b2c2b7159a 0x30c6b28d6781be 0x1bc52e8b429acb 0x2d0e29687bd14bb)) (q (w 0x29725f9c06f17e5 0x29c45174a5d81c6 0xc2448f86d303d6 0x1f7415582ef058a) (w 0x3326b4c2b704d6 0x6cc366890309c2 0x62c6b4804f0356 0x57452e87bd1a82)))) (q (q (q (w 0x359450882951686 0x33613582b701c6 0x293450f80d70e0d 0x2f740ae8ab30fba) (w 0x297615b826b019a 0x1b34012852d03d9 0x1c1c15781b114ba 0x84c5ee826b143e)) (q (w 0x29341628207042e 0xadc0668ab302ba 0x35843de4a5d8fba 0x2d0a52eca5d1687) (w 0x63447a4bdd83b2 0x1a41278bd691eb 0x1f740ae89d297af 0x2acc1358a5d0526))) (q (q (w 0x274e0668a4d056e 0x18dc3e88c410fd5 0x2f742ea89d30c86 0xa4c15788f50f7a) (w 0x9ac52e8295138e 0x33452682b71566 0x5841978504819b 0x14a43de48f582ca)) (q (w 0x274e3b386a3168a 0x2f3c1fd8c9b1acd 0x20fe06f883e94bb 0x35c55989030529) (w 0x240e15a826b01de 0x1b34486c0f71219 0x1f342de883f1206 0x148c3ec84e111ea))))) (q (q (q (q (w 0x2d141ea87bd056a 0x274c35185af126e 0x17043b3875d0eb6 0x5940ae81630bbe) (w 0x240e06687e304d6 0x3bc06b8a3b1579 0x1f740ae890d0d9a 0xaaa486c2b504d6)) (q (w 0xa5c51d81d905f2 0xad413587dd02ba 0x1b340d88c9c83b3 0x9ac15a81d901ae) (w 0x2d124e9c9030fd6 0x2f762e187670d46 0x1f8c4e98c418f7a 0x76462049d3819a))) (q (q (w 0x3343f189d301be 0x1faa0ecc9030fd6 0x243459787a315fa 0x1f341968925107e) (w 0x13ac47a850506f6 0x226c49b88e9162e 0x17043ae875b0eca 0x14a429187d50fb2)) (q (w 0x7c40b2815f02c2 0xad40ec87e704d6 0x1f8c62080cd0fc6 0x2f743f141d9819a) (w 0x17243f141f1819a 0x108c52e47a3819a 0xc5c3e6832907b6 0x1f642758ac50a0a)))) (q (q (q (w 0x58429485230faa 0x7643e8816502be 0x1d6c49b875d1136 0x7660f887bd0f46) (w 0x63410384e1140d 0x1e8e3ee815d030a 0x7b4481c0571729 0xbdc10382930426)) (q (w 0x1f740ae80c90f46 0x6cc4498ab303b2 0x1f8c15a826b055e 0x84c57240c9819a) (w 0x940f682f7040e 0x6c406486cd0316 0x5741578ab31126 0xad40ec826b0fba))) (q (q (w 0x62c01281e88193 0x1e8e0718b5483b3 0x32606687e30192 0x6ac486c2fd0561) (w 0xf5454b83fc924b 0x177c56485af0896 0x5740b1897b0fce 0x226c0b2815f0fba)) (q (w 0x3ac6b1415d9146 0x5740d582fd0562 0x1d7414a82970316 0x1f5415a826b0b8a) (w 0x3343f180c91a82 0x3c445686cc819b 0x3343f588e301d6 0x32606482b504d6)))))) (q (q (q (q (q (w 0x102a066c1b9147d 0x7c43de415d91e2 0x16ec14b40c98192 0x7c60c98a4e82cb) (w 0x29d2366c1c7057d 0xdec1a647dd8ad2 0x23c6240862c915b 0x274e2ef84890c31)) (q (w 0x73a064c0c90f89 0x2f52503c5c515f2 0xeb453b4a3f835e 0x24845354a5d8a26) (w 0x1f2a535c0c90f82 0x1a6c5a24a9794ba 0x2d0e15c8b42962f 0x29ac3ae85c50fc6))) (q (q (w 0x29ac6264bd58f8a 0x6cc1778c6c97bb 0x1f143de83090abe 0x18dc3f58b1713a6) (w 0x14844c185d50fa2 0x1ce436888f50fb2 0x1f8c5ea8a6b0efe 0x15a428547d197ba)) (q (w 0x1fae15c85d88a17 0x1cb23f1cbdd0fc5 0xfbc63e48f58c7e 0x17545a187c49307) (w 0x2c5e2d983fc94d7 0x1f443f3863d14d5 0x2b123f3c5270fa3 0x14843ec8b450682)))) (q (q (q (w 0x1f440b087e70faa 0x2b1453387408fcf 0x14ac29287d50fb2 0x1f040af816302c2) (w 0x1ef2064c7d10192 0x2602064c0c90fce 0xe9426c415f84a6 0x58e24484bc82c3)) (q (w 0x1f8a3e0c37308b9 0x16944c540c98192 0x29123e8cb6b0722 0xedc26047d584e2) (w 0x5723f3c4810fb3 0x31c2522c40f0e6e 0x14842854a6b8c6e 0x14b43f587c48a17))) (q (q (w 0x1f342128d610f7a 0x155430940c98192 0x154c1e585a08f7b 0xf6c21187608f8b) (w 0x32606487e28f9b 0x2b323f1c55f1401 0xf6c6644a01856e 0x1f7631987dc959b)) (q (w 0xe0a498c63b1261 0x148c6a443838702 0x2d162998d4a9687 0x1da251fc523147d) (w 0x17a440e476988ca 0x2f560058c64903b 0x2de25eec3691835 0x148c6a34b798416))))) (q (q (q (q (w 0x1dc00180789837 0x1e61ef8bce80ef 0x264a5e7c5271aa1 0x16cc65c499389ba) (w 0x11ec307861316be 0x2f8a620c0dd05c6 0x2c1c1fe4be38026 0x245c5af86130b66)) (q (w 0x2c1e23d80dd05c6 0x73a5afc17f04fd 0x25da626c1a500b6 0x18ec6554c658c6a) (w 0x31c615c85d498db 0x32ae2aa825d0b41 0x245e2f58469122d 0x175a65cc3870c25))) (q (q (w 0x157c4f74cc9856e 0xf64072840c93df 0x9146444d41865e 0x1cc40e9835309d2) (w 0x31c2644ca5b0dd6 0x333c13f4d478a5a 0x352629581e4999f 0x1ad606486b504a1)) (q (w 0x13746a5c32f0a01 0xd341ea8ae29aa3 0x1bb43ad88a10812 0x218c5be4ae38eca) (w 0x35862f485bc96fb 0x358e2aa82e10c25 0x1186230847116f9 0x15c410f8d5d15a5)))) (q (q (q (w 0x154c5be849712ee 0x2e7423088ff0c16 0x11862f487d710c6 0x102a6b2c03b034d) (w 0x1c5c2484d6781ca 0xcbc20647178d56 0x302e06f8c0a9ad3 0x1526b5c3c1185d)) (q (w 0x35b61208573067e 0x134a6b7c5770c5d 0x18c44bb416182c2 0x35ce24e84209ae3) (w 0x35d61e5847309a9 0x34fa6bbc4231a5d 0x123430c4d3f84d6 0x123c4844d798bca))) (q (q (w 0x9f26bdc0c9091a 0x18d45944d7d84ca 0x16de2db83fc9aff 0x360626083730979) (w 0x28224fbc0c913ed 0x3243c74a098192 0x25e606489788f1f 0x191a41bc0c9106d)) (q (w 0x32432546478192 0x195606486548c97 0x194a327c0c90c9d 0x32435646538192) (w 0x1abe06486ae8d5b 0x1942354c0c90d51 0x32435246518192 0x7ce06481f28d4b)))))))) (q (q (q (q (q (q (q (w 0x241ec0c91079 0x3244ed40018192 0x2426064890893b7 0x2eb2134c0c904d1) (w 0x32459a4bad8192 0x32460648c90966b 0x1682064c0c90f0d 0x24223c3c245076e)) (q (w 0x35437d4d838772 0x361e29587ea9b0b 0x1c4a6c4c63d1a8d 0x1f063e086b98d72) (w 0xcc42b2864f0e95 0x362e443898b0732 0x137c0d9851f0a25 0x210c0bc87f49b1b))) (q (q (w 0x36461e0879e9b1f 0x166a6c9c57b0b35 0x1a326cac21b0422 0x69a0c1c1830ca6) (w 0x20b2346c6a90d26 0x1d326cbc82f1ae2 0x215c0098009001e 0x366e32a835a9b33)) (q (w 0x36761f180ef0835 0x4e609881390265 0x9fa65cc3851971 0x1cc44c94d9f82f2) (w 0x17842a289089b43 0x368e48d86030bc6 0x36960f5802703c9 0x4ca6d3c5b50c15)))) (q (q (q (w 0x2832110c221043e 0x36a628b8a0d82d2 0x116a4f6c9ed09cd 0x107a22dc6a70e22) (w 0xb9a388cc130686 0x1b226d5c1f503fe 0xad450241f383e6 0x6d419e85148d93)) (q (w 0x121c2418a1c836b 0x36be11585649b5b 0xac415681ab133d 0xbe4317499f8572) (w 0x36ce15a883e9b63 0x29da6dac0df07f9 0x146c2894db78092 0x36ee0bc81d29b73))) (q (q (w 0x14f428980530a21 0xcf46764dbd8a7e 0x171c57c81d09b7f 0x339c1ed8d1695f3) (w 0xaac64582ac9b83 0x15041ed85bc9917 0x37161358dc38a7e 0x6cc3ff806f15f1)) (q (w 0x14fc29e85130342 0xacc1948a6295f3 0x13d46a684f294c7 0x14fc29d81fb1a9b) (w 0x190c1e885969b8f 0x14f46398dc990ae 0x16f26e5c53f0a76 0x373629f854107aa))))) (q (q (q (q (w 0x372c43b824515f1 0x36f40de81fb04c2 0x14f429f85130402 0x20540bc8afa837b) (w 0x2be643182450bce 0x215c57dc49f19c1 0x9843ff806f15f2 0x21dc28d85950b26)) (q (w 0x8040fd81bd0a42 0x1bc57c4dbd8802 0x1ffc6de842310ae 0x6f429088770a36) (w 0x3946cd4af98802 0xe4c18c887f091a 0x14468e8409081a 0x37344ef89f5006e))) (q (q (w 0x20541948a7704d6 0x74c0d081790a32 0x14f40378b8303a2 0x91429f853106d2) (w 0x22843b386a30ffe 0x171c3b286ed0eb6 0x146c4318af91092 0x20a40de852110ee)) (q (w 0x13d257cc523037b 0x814100886311f6 0x24ca102c53f0a76 0x23ee414853f0a7a) (w 0x35da0dec1bd15f2 0xf6c650493387b6 0x1b641834af988da 0x1d9c36c89549aef)))) (q (q (q (w 0x27f415949558b8a 0x36f61eb84089b37 0x34e629e85411a71 0x21dc31b8c711051) (w 0x18e43924dcb92aa 0x21da392c53d0a82 0xac26e6c9550852 0x23f42074dcf81ea)) (q (w 0x23f612282b101c6 0x228445e8899110d 0xbbc18586cf1ba3 0xcbc41482b911fa) (w 0x215c21288490912 0x6f443682451b9a 0x372c43f895510ee 0x373632188569b97))) (q (q (w 0x21dc6e587eb1051 0x99c4bc4dcb92aa 0x2e0c0e68dd384ca 0x151c490897d04f6) (w 0xc344df86d10da6 0x21ec43185df02f2 0x914298863d1b8e 0x20543ff81bd10da)) (q (w 0x20a415b85d3137f 0x2e225c1cdcb0bb2 0x1bc4318dd582f2 0x91415b88151b8e) (w 0x31626ebc8290ffe 0x10944244dd98912 0x6f44368dd91bb7 0x24ac44b4ddd80de)))))) (q (q (q (q (q (w 0xcbc41488fd05de 0x18f443d8ddb0912 0x14f46ee83b70b2e 0x6f443682450a76) (w 0x372c5c187ff1bae 0x98429d853d1b92 0x23f610081fb1b96 0x372c495cb3b0ffd)) (q (w 0x23f647e88771707 0xaca6e4c17703a5 0x377e1778ddd81c6 0x14f41e8863b0b2d) (w 0xcbc51b4de18a76 0x378e1808828946f 0xbbc24083b71239 0x18dc31486270b2e))) (q (q (w 0x378442b8b8310ee 0x372c13088fd10fe 0x80429e854103f6 0x18a247ec2450a76) (w 0x247629e85411bc6 0x272a5c1c8fd0b26 0xbbc65d49cb8602 0xc642b08c909977)) (q (w 0x13ac6a883d7063a 0x1c2c44d89370812 0x74c644869b0d32 0xadc40a806f02f2) (w 0x21fc12285310a7a 0x13742c987ff1706 0x23f4197852710c6 0x3382644c1bd10da)))) (q (q (q (w 0x17444148c890902 0x7ec2ca859304c2 0x164c4ba88fd0402 0x299c3c241fb91fa) (w 0x986244898b1132 0x5e41308d770e1d 0xbbc131826b102a 0x20a412282b1055e)) (q (w 0x21b45c1887f065e 0x38c4fd4261837a 0x21fc197848904c2 0x218c0de886d1706) (w 0x23f40fd88570a4e 0x12244148c890ffe 0x2e0c43f81fb10ae 0x9860378dd483f7))) (q (q (w 0x2bac12282b7102a 0x149c43185930ffe 0x20a40fd884911fa 0x20a20fdc8fd0a5a) (w 0x10822cac2ef1b9e 0x74a47ec0f5127e 0x9ac160493f80de 0x2e0e4508d6893f7)) (q (w 0x21da047c2ef011d 0x326a0fdc1fb12aa 0x32260e081bf00a6 0x28de4508937146d) (w 0x14ec0ee81d509e9 0x21220eac1fb0a7e 0x2c243a04ce1865e 0x258443b4b09958a))))) (q (q (q (q (w 0x7ec0ed81dd12aa 0x21b41228b0883b7 0x218c0fd81a1037a 0x7560ed884903aa) (w 0x12240e88a370d31 0x9142ec8ddb00de 0x21fc32188570342 0x7ec2c9886d0c6e)) (q (w 0x1ffc4aa8877037a 0xadc4df41db83aa 0x164c31b887f03b6 0x7540df895510ee) (w 0x6fe0de81fb0402 0x21dc0ea8dd70ba9 0x32220dfc1bf12aa 0x2ef456241db884a))) (q (q (w 0x149c43181db1092 0x6844368245037e 0x7ec10081d50ffe 0x6f64aa8877037a) (w 0x6fe29f853b09e9 0x14ec29e81bd0b31 0x7762ef85fc83ab 0x7520fdc9371a95)) (q (w 0x18dc0ea49bf8c7a 0x2ef632986949613 0x24dc0728c899aa6 0x289c02e806500de) (w 0x13741978dd90e3a 0x122443683b70982 0x215c4248c730b36 0x14ec29e842912c2)))) (q (q (q (w 0x35de43f81bd0a7e 0x25ba6e5cb090bb2 0x166c244806f076e 0x10a44b088571092) (w 0x21fc0de853b0a7a 0x81427987ff062e 0x14fc29d8dcb10c6 0x9ea6e5c5d91612)) (q (w 0x98c1db84c111ee 0x21242de859b0912 0x10a44b083e910ae 0x21fc0de853d0a82) (w 0x5bc29d853f09e6 0x20546bb8863037e 0x6fe58485d91b96 0x35de0df82b71051))) (q (q (w 0xc345bc8a0913a5 0x226c45188bd16de 0x1c7c38e844d0db2 0x130445488a50e52) (w 0x31cc43685df0912 0x166c1db887f0a7e 0x14ec29e81bd1612 0x28226e5c9bf10f6)) (q (w 0x2db42a28dcf889a 0x1de428084e9097e 0xbc449b873111d2 0x1aec36086c30cc2) (w 0x1204194827b0cc6 0x1ffc566841d02f2 0x98c41482b901ea 0x372c42483db0b7a))))))) (q (q (q (q (q (q (w 0x150426e8d77102a 0x21ec2ef81bf0b9e 0x21fc29f8c7310da 0x2c244df859b076e) (w 0x14ec29e81bd03aa 0x371c15c8828937f 0x6fc4df88631aee 0xa020dfc1d51b9a)) (q (w 0x16a46a541d582de 0x1e04384873b110e 0xd324dfc48913a6 0x1ffa51ac4e7146a) (w 0x277a584c1bf0a5a 0x1304584872112da 0xedc48e887f0912 0x6f429d853d0b3a))) (q (q (w 0x14844368849065e 0x25d442b491d837e 0x13aa48ecaeb123a 0x193c0bd831d19be) (w 0x394452844d143a 0x1bc44f88a901ce 0x12244df85610a62 0x21b426e8b09065e)) (q (w 0x177c32188570a42 0x18f443d863710fe 0x6fc2938863123a 0x1654131866299bf) (w 0x5e41ed81db0b7a 0x8042a085e7102a 0x148458481c70a7e 0x218c48e864310ae)))) (q (q (q (w 0x337c42481bf0a4e 0x1656475830c8403 0x352a392c72510ad 0x269c26048eb8e76) (w 0xedc1778c010902 0x18a40de853b0b3a 0x150410085cd10fe 0x21fc39281bf0a7a)) (q (w 0xf6c2408c608e4b 0x179c15e80f51b82 0x17441b48dd91092 0x173429e859d076e) (w 0x1bc0de853b0402 0x1ffc290886d0a4e 0x1c9639281bf0a5a 0x20a415b8dd51029))) (q (q (w 0x215c1e8879b049e 0x1ffc431806f0e4a 0x14f429685270b3a 0x8042e681bd0a76) (w 0x1341a141bf837e 0x34e467083528403 0xd8c3cd83d300d6 0x21221b1c3b706d2)) (q (w 0x2e2c1a94369883e 0x3042d745cd8b8a 0xc74327826701fe 0xbbc49d40c186aa) (w 0x13ac62584e68e4b 0x2c26132827a923b 0x312e24585610c31 0x1b6429e85411855))))) (q (q (q (q (w 0x23a426084811857 0x19142e287670eca 0x6fc43b84b70bee 0x337e4f587fe98c3) (w 0x14f42cd83b718c1 0x942630c1bd0a76 0x1aac24086b3189e 0x30dc6d1844d1856)) (q (w 0x218c26e8b791862 0x226c29881c70a52 0x1d6c49b875d1146 0xc24114876511d2) (w 0x17143b386d9061a 0x19f466f81bf10ee 0x6fc43b85c50ece 0x17dc25b864518c2))) (q (q (w 0x148c47d4b79837e 0x2de4436892b1857 0xda2495c1bf10ee 0xda61a98329065e) (w 0x38c1b488fb10d9 0xf443cd806b0202 0x166c1db84c9099a 0xda60de853b0a7a)) (q (w 0x1ac0808b670181 0x1aa435286b304a2 0x14c45b7830d1646 0x24dc3b3867d0db2) (w 0x1d94376875b117a 0x228c2fe854709ba 0x6fc43b85c50eba 0x108c26840c18bbe)))) (q (q (q (w 0x311c1e144c9893e 0xc3459186ad0dc2 0x19f436c853116de 0x151c3ad88bd0ece) (w 0x17143ae88a30bfa 0x30ec2ef81bf10ee 0x30c43ad89370182 0x17143ae889b09ba)) (q (w 0x20a2266c1bf10ee 0x1b8640a84d19b8a 0xd4c032805d1911 0x1b84424832f1a82) (w 0x1bb43ad89371142 0x6fc43b85c50eca 0x1322370c4dd038e 0x34f46a944c988de))) (q (q (w 0x1ac02e83490786 0x30ec3ae889b1862 0x17143ad893709ba 0x19f408181bf10ee) (w 0x6fc43b85c50ece 0x1234204482990c6 0x1b8247dc32f07ae 0x21b443184cd1052)) (q (w 0x71c1b485230a52 0x1d9437687670cfa 0x215c31d887f0b8a 0x21da1b4c1bf10ee) (w 0x133603781bf172a 0x1ffa414c6510e85 0x99c0004b79899a 0x337e4bc850498c3)))))) (q (q (q (q (q (w 0x74a670c6531759 0xf0a69cc1750492 0xda45bc47018e02 0x3ac32d43699256) (w 0x1b8232dc3df04e6 0xf441b1887f0182 0x17243b286ed076e 0x148c43681bf10ee)) (q (w 0x13343ff852910c6 0x14f40de85990b3a 0x134442443638a76 0x13040608489102a) (w 0x21dc2e4876511d2 0x13042408c01037e 0x21b4431836310ae 0x1ffc47485230a52))) (q (q (w 0xedc2e484cd0eca 0x14f41b485990b3a 0x6fc43b81bd0a76 0xd541bc84c28183) (w 0x30146a943638776 0xf6c5aa869301c6 0x14c45f8810300ba 0x120426e81bf10ee)) (q (w 0x130a1b4c4891092 0x13361dd831916ca 0x13461318dc31091 0x10cc2188755110e) (w 0x354a370c4bd1142 0x1a54081805d0692 0xda426086e10de2 0x14c426e8c37099a)))) (q (q (q (w 0x1d7444d87670cfa 0x1d94474875b126e 0xda60df88770b92 0x130424484d104f5) (w 0x13d41db881502de 0x218c294859b040a 0x6f429f853b0a7a 0x17432586b2840b)) (q (w 0x21b2268c25100ca 0x23a410283691856 0x17243b387650cc2 0x215c319887f038e) (w 0x6fc43b887b0c82 0xcbc4998848840b 0x1ac1aa8353062e 0xda61db83d10f36))) (q (q (w 0x215c261844b0c15 0x1d9437688e906d2 0x148c1db886d0b8e 0x2de410285990b3a) (w 0x14f42a080c110f6 0x6fc43b81bd0a76 0x6f61788b988183 0x6fe08180630ca5)) (q (w 0x193a102c06f06a9 0x10bc2fd436987b2 0x39c32a45318bc2 0x178c2fe453b81ca) (w 0x14fe18c834c8a7b 0x1ab22a0c0f51529 0x2fbc2f1c2f305e2 0xa9e06d82a68dc3))))) (q (q (q (q (w 0x9ea3cdc1a10a0d 0xdd430147ff8416 0x21262268d82902b 0x215e22983bb0985) (w 0x23c21dfc453077d 0x8cc281486385de 0x72413d486d845a 0x16c07380fe90ef)) (q (w 0x21fe2528d7e90f7 0x14ec32a83350819 0x10ce219875491e3 0x10243aac399182d) (w 0x1294636492b891e 0xc0431d862c96cb 0x2e662b484a516f3 0x6a2600c3010fb9))) (q (q (w 0x6a60e781d3044e 0x16c2068043039d 0x14e42fe404381ce 0x2eb43b8405b8a66) (w 0x203443f881a980b 0xa02615c8071032 0x5f41404c6d82f2 0x35de69c85e29a7b)) (q (w 0x35fe2bb830314e9 0x1aa20e4c1c9156d 0x16e41594d3b9a76 0x2ad60608ab49b07) (w 0x6a26d1c1bb0a29 0x5c41404dc38d22 0x371e2f2835a9b8b 0x2b3a6e5c09500a9)))) (q (q (q (w 0x13e26e6c51b0ad2 0x8c404946098c12 0x8c669188188127 0x37562a681d515ad) (w 0xaaa6ebc03906a5 0x36e26ecc16b02d2 0xd426dcc4df0ad2 0x74a02fc33100be)) (q (w 0x16c42794ddb841e 0x378e28d84f29bc3 0x203c40d8db91021 0x379e2ac81989bcb) (w 0x23146f1c4df1bc5 0x81a6f4c80f1022 0x3043ac42078182 0x265e06089968eb3))) (q (q (w 0xb724f4c0c113d1 0x30450f42dd8182 0x26de06089b6943f 0x247a46dc0c111b5) (w 0x30417c491f8182 0x25ee060897a85f3 0x2b2a56cc0c115b1 0x30455e4acb8182)) (q (w 0x20ce0608832957b 0x3a004c0c10011 0x304009400f8182 0x2e7e0608b9e8027) (w 0x2fb25efc0c117bd 0x3045f54bed8182 0x2fa60608be897d7 0x2bba613c0c1184d)))))))))) (q (q (q (q (w 0x3046ae4aef8182 0x356e0608d5a9abb 0x351260dc0c11835 0x3044ea4d458182) (w 0x2f8e0608be293ab 0x36c24cfc0c1133d 0x3046d44db18182 0x3060608a0c9b53)) (q (w 0xac2506c0090ea5 0x4c38c4deb81e2 0x32b43c64ded8012 0x4c00787269bdf) (w 0x3c5064df18012 0x13d26f9c013141b 0x37de0c48df58aa2 0x59c14b4df98a52))) (q (q (w 0x154427d4dfb82d6 0x12426fec5290312 0x1bea1abc35706b2 0x2b621acc0090026) (w 0xc0c6534491984a 0x81a700c97b1bff 0x242c3174e038606 0x354a485c5b504da)) (q (w 0x1fc01a4b499692 0x38162d3827a806b 0x1bf2703c569136d 0x38142ff4e0981d6) (w 0x38362b8897a9c17 0x13aa707c3310819 0xc0c6b74e1189ba 0x18cc70088d29adf)))) (q (q (q (w 0x311617c8c449c03 0x2c23b1c763156d 0x10bc38b4e138132 0x95412d82069c2b) (w 0x386608582069c2f 0xb74099812f010a 0x38760c686c89c37 0x387e17e82f7040d)) (q (w 0x1672710c4dd1aa5 0xb6c4bd8e170ae2 0x154c305860d0702 0x3c00a4e238bd2) (w 0x12cc712c0090026 0x18cc7118e010956 0x12cc6cc47a58f4a 0x5f413d4e238956))) (q (q (w 0x15a412d85989c4f 0x3c1ac4e298a46 0x37b60078dec86b3 0xaaa715c26b1a65) (w 0x30c3a94e2d8366 0x38c60d88dea9c5f 0x1d32719c05703c5 0x1dc271ac0eb01e2)) (q (w 0xdcc1a64e378416 0x1b240c28e1e9c73 0x83c13d4e3b92f6 0x186c6d783069c7b) (w 0x38fe1e284d49b5f 0xe418c82 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,387322213545590788),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(17,515044718053547161499015979150),(26,59243416400319521383055493),(33,103374078441400680801665031),(45,25502392427),(47,1477228511097069575),(59,11275468937),(60,125358822563987),(71,828762947890700311),(73,1216014784571498502),(81,113260906021007),(96,1040433780048076967),(100,93091199058786144848232452),(102,8781695141208258961583),(103,1121523314164293729),(105,118209647976595),(144,8191349768708831756430),(149,235303877705781),(156,8228238752157111845004),(159,8228238735114278961292),(161,563003285842878486),(174,115465033918161135642271766),(175,7674633757517434462344),(176,9445746396616225054880),(177,1585336894333091927),(178,950360688592978068),(192,10773132750418941878276),(193,30224768984008543076139012),(202,2891784),(204,810742502202318980),(205,1026915284316102788),(206,1026919682362613892),(207,1026919682631049348),(211,1324083581899038726),(212,89471357796387604540751878),(218,8560329705974398263431),(222,210015244632123),(223,1824111783464550406),(224,1035923583082487942),(225,1035927981128999046),(226,1035927981531652230),(228,108202919603131817482592293),(229,140203706269883),(234,20670881845),(236,70124486754712069675851909),(237,9187514494830830223527),(238,208915733127276),(248,9335097462319832539309),(249,4649056922773817245740),(253,1860047126156558423),(256,126457663250575),(258,180325276221481),(259,102266259734690),(272,8744747577974843482260),(280,9408870922864898834484),(304,55528894365737),(308,32038858743756181790359570),(315,837769598330101906),(321,3221405704),(322,3375112),(336,122602056810537),(339,1031445275443699845),(353,9298127387684947132540),(359,1153061707239088283),(361,124258908332187),(362,233650919079944),(366,1139514621251829917),(372,138551150149788),(374,12618144958002345205830),(380,1148522920622260386),(391,887298196832829572),(392,896305396087570564),(393,950348591616016516),(394,124804368744580),(403,125358017388676),(415,126458200178887),(416,2941225),(417,126457663250566),(427,1576329145255452749),(428,981897982156013608),(429,1837526928123871308),(431,923326993851793540),(433,1585447395251560456),(434,932334193106534532),(436,1787976886391980036),(437,986377388634980484),(438,119860593524899),(449,1153060607324987597),(453,9445872513899875115196),(461,68629144009654251201440942259461283910),(464,128452427041132916653998094),(479,1585335794821341201),(523,14966907031),(537,15237452008780970213426),(546,9371954918370892693659),(557,32040076413534073967443996),(560,9445881522747793481828),(574,1153060606586618013),(584,9445881521098122952866),(585,38085074455495893823635532),(612,1013428127618302109),(614,13135667103081949831245),(616,14811038588914363713847305),(624,15436906723),(645,140204444541154),(646,572025878663102551),(664,1711436585126060123),(669,224855966539780),(670,208915598770235),(671,1477236208484065350),(672,123709958054071),(676,1639370194458083372),(677,1639378441399271468),(685,71637304344289428509073540),(686,1135037413527748780),(690,1648378493358686254),(691,1648386740299874350),(701,1144045712428351662),(714,53332622934064),(727,1878068121400131634),(731,124809335308436),(742,66525822763016),(753,1819524075560099884),(755,1026920227353051177),(762,1144052860663316666),(768,14020088513049668583501),(772,76473007717346079250292900),(784,7748434238013413949587),(785,1157563659545428159),(803,213856219611140),(804,162730472685604),(805,216055242866692),(806,9335174028461703037104),(807,218254266122244),(808,1751958533056086060),(809,222652312633348),(810,224851335888900),(811,7748447747163028619411),(812,9371909852130196578344),(813,12282208403),(814,8117553784115428565140),(815,2891897),(816,3547445),(817,34088417640484),(819,3318031),(820,3481873),(821,3547409),(822,3252503),(823,9408965480865357799581),(824,1256562576193077324),(827,137454121574547),(829,3514649),(830,3547417),(831,3318043),(832,3350811),(833,3416349),(834,414360306131902490),(835,3514653),(836,3547421),(837,3252517),(838,32038674249289998237229062),(839,3350821),(841,3252519),(843,3350823),(846,122060287959190),(847,1333121018595975206),(849,3547433),(850,1769972931565568044),(851,1751958535203831884),(852,1783483730447679532),(853,1769972933713313868),(854,1819512527466643500),(855,1842030525603495980),(858,121332028120386467543837097988),(859,3350833),(860,1571814550109012044),(862,235851754471441),(863,53332488298513),(866,53332488618032),(868,846777347407683748),(869,3350847),(870,136351858475049),(876,3547457),(877,3252549),(879,3285317),(880,38387305919409498479910956),(884,436899746759098436),(885,3481929),(886,3514697),(888,1824016129241759820),(889,33249260510085932839911446),(890,21475172369),(891,3318109),(892,80273342496875),(893,756685010740740136),(894,1026900988382969956),(895,1134987379439861884),(896,32040076400018327283007504),(898,1143994578694602878),(899,76169374120719644240347284),(900,3449175),(902,1544804499565822014),(904,549710667369995814319500083332),(906,963850593599782998),(907,38085074460002242498510924),(908,100065357119620),(914,1720480069539602523),(915,1035908187637710950),(918,140754200363233),(919,3449189),(920,3481957),(923,1040455769877504071),(925,3449191),(926,3481959),(934,1008886589873487968),(937,810728206269186100),(938,14093884498192559104071),(939,657604719426961424),(940,8523251547150365327510),(943,3121529),(944,1139534415280095380),(945,544996034964398118),(948,140754468692184),(949,169331434889252),(951,1153058409375260853),(952,991280),(957,3137893),(958,13135468944696331903017),(963,1153051262548844593),(967,93091199058786144848519174),(973,1612380483202375750),(977,1237113),(978,77078356043825342087135260),(982,15385971721688897200169),(990,1153060607593250989),(992,307041169708493862060008505372),(994,9445872504003465158832),(996,1117012568181407864),(997,8560329705973257527465),(998,139103322169492),(1000,945892588104301574292467490895),(1002,9224227824150620070045),(1004,193528073035870),(1006,140204712976574),(1008,633901773121805018081938186396),(1009,1062977067220328529),(1011,193529013477473),(1013,1121523865061089449),(1017,9445804950009323200717),(1023,1387137825644093485),(1028,9445872513899875238061),(1034,1711436584052203597),(1038,9408969982265559056532),(1044,1643872141999194156),(1048,8120606770),(1049,77075810226508334890238102),(1050,991294),(1051,7220787912409933663545093641322532),(1052,1035926876180766772),(1053,1116972980930379896),(1054,14648255077280829849604),(1055,828761849185247365),(1060,2535563673064669888497507639869484),(1067,193522435891277),(1073,1153061708312076351),(1078,1612345298024652847),(1083,11363433067676413796391),(1085,153937466695687),(1087,140204712927415),(1091,1540287703718486098),(1092,12618036870511105556559),(1093,2892073),(1094,2892057),(1095,6493974569610130817159),(1096,828761848849604741),(1097,855785096552554646),(1098,1157564758922084448),(1099,1720444885033271358),(1100,1720444882952806462),(1101,3416421),(1102,1265563178176659478),(1103,423386198426435592),(1104,3383639),(1105,3416445),(1106,563017030140936284),(1107,4612235516962065334364),(1108,4612235513113774637133),(1109,1071984270166614182),(1110,1477240606530576454),(1111,51682885648406),(1112,1013432525396541492),(1113,1540282755446104086),(1114,62870636653085369849487502),(1115,138003475005588),(1116,9445872506202152960148),(1117,1153061709319864540),(1118,3383679),(1119,3137917),(1120,20670210101),(1121,981885336094474395),(1122,1067452076055625780),(1123,1612349146651205702),(1124,2892061),(1125,572025880273862718),(1126,3121200),(1127,77379369779402714337017896),(1128,118761685811348),(1129,140204712886460),(1130,1711543788650594349),(1131,4686022494356415168604),(1132,210562987049040),(1133,9445881510652762488994),(1134,3121461),(1135,3800484194429417340950),(1136,1148519072331514006),(1137,1148519072331612310),(1138,1139538264443338948),(1139,3448953),(1140,3514721),(1141,1896075923175522391),(1142,3137895),(1143,1013428677844287638),(1144,123625283092460846325055492),(1145,9445746397716005191887),(1146,139104932921569),(1147,2892085),(1148,1153061709319864508),(1149,1540300898462031959),(1150,8191322751510926254246),(1151,1148557008301686972),(1152,1715931938080702534),(1153,1122425),(1154,945882303675396962261567692846),(1155,1153060608197492924),(1156,32039854985043497118449708),(1157,77077212210584783945040034),(1158,828762948495523990),(1159,103366442524819),(1160,999901933895573646),(1161,120960776331412),(1162,1603336997244919844),(1163,1153060607526084765),(1164,1139529467074683028),(1165,68727665008732),(1166,881501563282706316697627066372),(1167,105015844151461),(1168,3416373),(1169,1153060607593390268),(1170,828762948495548566),(1171,7010591510958125162646),(1172,3137857),(1173,115465033918169381509677135),(1174,1153058409375244457),(1175,3449209),(1176,1148541614803321039),(1177,139103322169540),(1178,8120680496),(1179,3383655),(1180,2941285),(1181,1720444883154198590),(1182,9445872507302470000848),(1183,162730942472228),(1184,9335052421375286984858),(1185,77380587521269540660576461),(1186,9445804950007913750725),(1187,10920927384338228887560),(1188,9445872504002324045993),(1189,1279091020159754252),(1190,9445804950005766004901),(1191,1153052362061488304),(1192,37783433305389451108974621),(1193,8117414157133615890579),(1194,1450105),(1195,117661570228391),(1196,3375166),(1197,69827377725502),(1198,2629929),(1199,1017933926403367090),(1200,136904768676024),(1201,162730942472230),(1202,1652879343401680972),(1203,33551602663466231273193518),(1204,314470321581150056055650746431),(1205,15237506057473788264470),(1206,3449161),(1207,436900846270709768),(1208,436899746759098376),(1209,436900846270726152),(1210,140754200305848),(1211,1153061709319880926),(1212,262474420308376188456381071364),(1213,1139514621721690274),(1214,3449129),(1215,136904298913976),(1216,7674638264415596716168),(1217,9187541525228378890457),(1218,563017030140919888),(1219,1603349094557589540),(1220,828762948898160788),(1221,12618144956902162448454),(1222,70124486732194071404748933),(1223,139102919516317),(1224,229256563753013),(1225,13134545706772720951337),(1226,4686022487209388245054),(1227,6789226077373598974100),(1228,1121498024188903464),(1229,1126024165750956215),(1230,3121495),(1231,75262642858011976906588310),(1232,1121523316177813670),(1233,3579091739247999860806),(1234,1711437685778645084),(1235,2891838),(1236,53332622934078),(1237,563017030140674077),(1238,4161183794),(1239,77380034150470326601253037),(1240,3121509),(1241,1153052362061512877),(1242,140754200363223),(1243,77380550686333686760734924),(1244,8302007728900404797638),(1245,1148555905367113890),(1246,68727664902206),(1247,4686036005155699957847),(1248,8191210138978240086161),(1249,9445804950007913504935),(1250,436900846270726185),(1251,1121499673590669445),(1252,194072191664181),(1253,1153061709118447799),(1254,1441292634220724432),(1255,3407880),(1256,507926),(1257,14093884498193632993367),(1258,76473265944715673285705885),(1259,3448840),(1260,2629640),(1261,7748194937404919201578057411706924),(1262,120411020517526),(1263,180325276237865),(1264,18791718920),(1265,193528073035868),(1266,896317493198864519),(1267,75868175800576053846638739),(1268,77380550686333686760472748),(1269,2293801),(1270,3984951637364395507720),(1271,1153049059767738449),(1272,8191210155471317213334),(1273,1017933926738911410),(1274,180324605132841),(1275,945824577910286286126261583916),(1276,66497856833789775383339156),(1277,1116994424695840936),(1278,2293911),(1279,14020088513049064480837),(1280,1121500773102297223),(1281,1148544913740587177),(1282,846777897297813668),(1283,544958097450631176),(1284,38387490413869084560539692),(1285,1044961022799282309),(1286,8043708269822869651508),(1287,8449437548707872874653),(1288,1121496924677243028),(1289,436899746759081992),(1290,1044961022798503973),(1291,1148542163887808659),(1292,1157562005512503348),(1293,14021128846213328445508),(1294,1783483732595425356),(1295,851279847053607069),(1296,68726725247024),(1297,1143993478645817425),(1298,141303955308668),(1299,3579091736498750930966),(1300,2695176),(1301,9224371956933029675165),(1302,1148538865957093533),(1303,2293897),(1304,1139538264443338916),(1305,2531609),(1306,3984951637365066612804),(1307,1860043277261791270),(1308,92370050818182),(1309,828761849185280148),(1310,22078996488),(1311,127006881996969),(1312,1121499673590669476),(1313,18858098736),(1314,7748727289405614060789395989651478),(1315,11275468809),(1316,154487894016080),(1317,53332488617992),(1318,1121500773102297238),(1319,9335097462319832473764),(1320,139104932921528),(1321,139104932921560),(1322,1720444882952634419),(1323,233659576123433),(1324,27649032200),(1325,3481897),(1326,70126220951341722831732870),(1327,3375145),(1328,9445746397715736682656),(1329,846811137941312940441556729943),(1330,1148555359906676919),(1331,238047824592932),(1332,1148554806459539606),(1333,140204444541112),(1334,140203706245310),(1335,141304224751742),(1336,3449113),(1337,2629913),(1338,1153061709319880894),(1339,117661570228358),(1340,9445746394417134690464),(1341,855785096552300595),(1342,1067457028019355804),(1343,18790817814),(1344,7674624745369370738828),(1345,29140413874184),(1346,2293765),(1347,828762948695810071),(1348,1121523316177961144),(1349,8781474434586324025489),(1350,1040432681274720431),(1351,69827377963100),(1352,544992186069606422),(1353,572025880273731646),(1354,123709958054038),(1355,574474002033391384641664237702),(1356,1153060609606852796),(1357,1044962122310688903),(1358,1153061708313157822),(1359,1022420481855627428),(1360,1022418282630906004),(1361,9408852906269715513494),(1362,127008962560166),(1363,8523224525002509566087),(1364,8191210148874247389329),(1365,1135011021691650204),(1366,8449437547608159715461),(1367,1076461478293684399),(1368,77380661434325732129390767),(1369,828762948898250902),(1370,626473526762809314453939830934),(1371,1612349146651205670),(1372,9408852906269715611798),(1373,828762946816958503),(1374,77075810226509984157679766),(1375,8301827554674377588872),(1376,66497856797758229383905413),(1377,1612345298226036774),(1378,1612345298226176038),(1379,1116971880478548009),(1380,208915733127260),(1381,633902378470018916152197423266),(1382,136904097587350),(1383,1071984270167023814),(1384,1720444885033402430),(1385,9445881505702812680354),(1386,1130533264211607716),(1387,77380587570812985120686244),(1388,9445881505701738938530),(1389,125355601207437),(1390,139104932864184),(1391,1153060608666992797),(1392,193528878342238),(1393,113949375732655659655233606),(1394,846777897163571333),(1395,3137544),(1396,1603372183831986244),(1397,140754200223928),(1398,1153061709319749822),(1399,631425893781140035533712720034),(1400,1139540462862303411),(1401,1130522268155822230),(1402,1153061709117513823),(1403,968371786755506323),(1404,1139534415280136325),(1405,9445746394417134698641),(1406,1585336894333083677),(1407,77078171589914098054824056),(1408,69827176415294),(1409,1153060607593251003),(1410,887303695062114436),(1411,1153060608130064541),(1412,169328750534692),(1413,990910679371653277),(1414,1139529467074879645),(1415,990910679371653253),(1416,1117015317564457080),(1417,62870636594536924620849285),(1418,1144034165945630846),(1419,138003474841748),(1420,25503432811),(1421,68916889231285583149793437),(1422,208915598762076),(1423,208915598639163),(1424,1117010915222388856),(1425,1720444884831576111),(1426,1720444882952527919),(1427,9150431836806961201300),(1428,1153061709319749815),(1429,140204712902839),(1430,972895731106496695),(1431,4575283472122610548780),(1432,4575283472122811891761),(1433,68916557090809215412502669),(1434,37480722140567033904218156),(1435,140204713033950),(1436,53332622934057),(1437,991273),(1438,195720251220004),(1439,140204712902846),(1440,140204712902763),(1441,1040432680737775752),(1442,1837528577726980174),(1443,9150431836806961070117),(1444,108209708004949294739423255),(1445,13209309965288424849455),(1446,18790817797),(1447,2924665),(1448,544994935452770340),(1449,1612345298024915023),(1450,991254),(1451,8120352776),(1452,9445881511203122577584),(1453,1603340847884836932),(1454,14610298741270820560972),(1455,1387164214124494853),(1456,210015244607582),(1457,210015244501051),(1458,1148541614802862225),(1459,1612345298225651719),(1460,120960709066900),(1461,14094897809210108289103),(1462,1711436586065633325),(1463,21475876923),(1464,8154348193072454975652),(1465,1477234009393643528),(1466,108312969494662),(1467,180326417072145),(1468,1148548761964495031),(1469,53332622835720),(1470,1026940575633997924),(1471,1126026915805282482),(1472,1148555359436914878),(1473,1860043276791988246),(1474,2531350),(1475,9297974246605583335548),(1476,26391030824968),(1477,3088713),(1478,1148545463832068262),(1479,14094897809208564785231),(1480,990910128676315293),(1481,968378385771675814),(1482,991240),(1483,1783486482179801134),(1484,140203236532407),(1485,76170591758970140002320532),(1486,1153061709319774415),(1487,1148557008100040866),(1488,932341890627543180),(1489,127008023109777),(1490,32947139744651717431099436),(1491,1837529677708247086),(1492,23689609224),(1493,1052306464158231004266264559624),(1494,1819512527466668073),(1495,1044962122311065775),(1496,140204712566957),(1497,1148548762098712766),(1498,29059178555),(1499,393257),(1500,1072113504749881067125931802632),(1501,279249567927812104),(1502,162179173105668),(1503,69827377741886),(1504,122060220711062),(1505,507912),(1506,436886548726816776),(1507,1477236207812411397),(1508,1616814808764809224),(1509,9335183041156771053688),(1510,1026939476390346884),(1511,9335174023513095176360),(1512,1153060608197230779),(1513,1585447395251576900),(1514,1035946675980648595),(1515,4161085457),(1516,1148554809681100897),(1517,1026922432013565992),(1518,9408974512256620175567),(1519,77380587633839737786450082),(1520,77380661366798129219485894),(1521,981897982156251301),(1522,563017030140936221),(1523,6715317473099811397726),(1524,1026940575633998021),(1525,77380661294716892325626013),(1526,8412697201091672653972),(1527,14942434715138039472204),(1528,14610393321811267543116),(1529,22542538801174),(1530,136903963369620),(1531,140204444549335),(1532,1148536114828992690),(1533,1148557009912430780),(1534,9408965499558397796542),(1535,1585335794821480477),(1536,140204712976567),(1537,103366442524835),(1538,1819520777025175593),(1539,999917328869679127),(1540,99515802632220),(1541,896315842521899142),(1542,70126220951332925597876358),(1543,972892981387763859),(1544,1144052860663341242),(1545,69823657410009289765077124),(1546,2941209),(1547,1720444885033402462),(1548,53332622835753),(1549,633901773380108981306104496285),(1550,66498484090639526938181777),(1551,140754603188429),(1552,140204444549336),(1553,936844940499099788),(1554,140754603163823),(1555,6789217068525882196125),(1556,2621631),(1557,810717210481524788),(1558,66526963810396),(1559,66526963794000),(1560,1603350193599430733),(1561,999917878962176071),(1562,130307430326404),(1563,13209454080476299665487),(1564,8560081976655523119113),(1565,1612345298024800335),(1566,1765480330611507246),(1567,7674638256168252850309),(1568,1153060608197173405),(1569,21475205137),(1570,631405037375556281070769217698),(1571,2293777),(1572,1148538315999994054),(1573,14093884496543895789647),(1574,1333122117302255623),(1575,193520556818449),(1576,1148554809278398648),(1577,1139548160517742812),(1578,1139534415279980692),(1579,1153060609606852828),(1580,3800466180030908203016),(1581,563003286044246099),(1582,131404995559591),(1583,139104932790456),(1584,3173078699497383575556),(1585,8486475169637499846790),(1586,1148557009174143198),(1587,68915560935102388437680260),(1588,62870636653085369849487496),(1589,120960977502356),(1590,169331569106985),(1591,1044961022799421613),(1592,1153058409375260841),(1593,9187550532977523703905),(1594,3375225),(1595,1062977070912282788),(1596,140754200338616),(1597,140204444524728),(1598,1121526065091354820),(1599,824251100920053800),(1600,118761685827734),(1601,815243901531111464),(1602,9187519006128649724039),(1603,139104932896952),(1604,886396201584064465941450244100),(1605,69520245219352135872135336),(1606,1121527164602982497),(1607,1153058409308528824),(1608,846783026873813153361980653572),(1609,120960776290373),(1610,123709823836308),(1611,1035925232349929606),(1612,1153060608667295932),(1613,972895730301067399),(1614,828762948696850567),(1615,1603340847884836900),(1616,120960776290437),(1617,66498668558093459783843974),(1618,8080525186881019019419),(1619,1153061707239112879),(1620,8302034753247350751377),(1621,9445872504002324045969),(1622,9335065933273747423377),(1623,8301967182757513920662),(1624,1153061709118496990),(1625,66525151657992),(1626,1153061707440578750),(1627,70126147164355531113824388),(1628,1153060606586691772),(1629,1153061708313141311),(1630,140754602811582),(1631,1139548160517439645),(1632,1153060609606779085),(1633,17114833071),(1634,2924853),(1635,972895731106570390),(1636,1153058408301519029),(1637,1148557009912316094),(1638,118761350340756),(1639,3726683693039764258852),(1640,1724939137335443526),(1641,197367035363369),(1642,140754200355032),(1643,1153058409308528856),(1644,34088082022438),(1645,1013428677173084308),(1646,1148554809748234456),(1647,59485103001838241747684602689913765892),(1648,32038674262799146375233540),(1649,999917878962176135),(1650,999917878962151559),(1651,136904097587335),(1652,7969961829221199323271),(1653,8560050449808729710601),(1654,999917328870719623),(1655,136904768757975),(1656,71335183677961894706487477),(1657,9445746396616225063007),(1658,9445746396616225063119),(1659,139104127328388),(1660,18790662161),(1661,8191322758109539254407),(1662,8191286718314249896071),(1663,77380661308244735987212496),(1664,9445881513402213130448),(1665,9445804952206936891567),(1666,9408852908469007302810),(1667,77380661366800326631866544),(1668,999919528296767623),(1669,1121523315305283753),(1670,4685968444013859700798),(1671,7563957791726800871560),(1672,9445795942808591663279),(1673,1117020816129425449),(1674,9445881511201579065520),(1675,69521425955105635693084806),(1676,999919528296767638),(1677,70126147096801536703266948),(1678,1148518522240155798),(1679,1148533915738488982),(1680,1139536614907412668),(1681,140204712960220),(1682,1648386740299874343),(1683,140204444549304),(1684,121504155836510),(1685,126457663250599),(1686,1333088032106094600),(1687,1139534415280095428),(1688,140204713017569),(1689,8523224525002509721750),(1690,139104932913336),(1691,1153061709319487599),(1692,1333121018059104264),(1693,32040297616812779986280454),(1694,169331569106989),(1695,846777347407683732),(1696,188023401275411),(1697,8560320698775277699221),(1698,9408654726442077364369),(1699,140754199961769),(1700,75264081708555524902273188),(1701,1612349146651181143),(1702,71335183677961894102401192),(1703,584377824689863841435209760933),(1704,1612349146651205719),(1705,108209708004949294739423238),(1706,1040457421293019305),(1707,1121496924677243037),(1708,99516138307731),(1709,77380661434355418943291554),(1710,77380587633858430155210914),(1711,8560068465856640852101),(1712,1148557008368713906),(1713,1153060607593193645),(1714,1324083581899038729),(1715,1540282755446358035),(1716,1540287703248683030),(1717,66526963793937),(1718,591804859909034297331337461895),(1719,1148555359436914863),(1720,1148557009912447198),(1721,9408852905719624155286),(1722,9445746397714998100125),(1723,1000345016939189176489713410056),(1724,1720444884026613847),(1725,314468810017979606455237853228),(1726,20670013493),(1727,1153061709319823535),(1728,193520556818509),(1729,1022421581300023446),(1730,6198813155830516449320),(1731,1121522215793647785),(1732,139104932520105),(1733,56827072960676825969641413021031088132),(1734,1071983720276615337),(1735,8412679160296561352741),(1736,1134986279256858705),(1737,628944875140655635248625090734),(1738,1071984268623061157),(1739,9187550527476676411516),(1740,1008926177124515936),(1741,1261112361550758054),(1742,999917878961954963),(1743,1387164214124494889),(1744,15680196388944639074345),(1745,8560329705973257527431),(1746,8560118009301034123397),(1747,1153060608667254963),(1748,71939646596761015184359593),(1749,103915929854108),(1750,14610298741271156154444),(1751,945896818533013499996260646974),(1752,77078245444448234050519202),(1753,824258249557876869),(1754,990907379897245829),(1755,117661570228361),(1756,140203236565158),(1757,10920927384338698674184),(1758,1540282755714834502),(1759,1040453574143393927),(1760,9187514498681939878094),(1761,118485651254114999571906566),(1762,169328347815977),(1763,15053115188926749458508),(1764,10920711208807335788549),(1765,7305658333200229924999),(1766,140203236565190),(1767,2576175538225075449395465706487852),(1768,15237582618667923464254),(1769,262474420123940274566078980100),(1770,93096733982828800314474549),(1771,1477224662940442631),(1772,104465954168995),(1773,10920963410386737242120),(1774,855784546461073431),(1775,824256599484260375),(1776,1130533264413204676),(1777,129757876101316),(1778,6641575533349660557364),(1779,76473302878739515617616004),(1780,7231934393003637768244),(1781,855785096552431751),(1782,119860593524918),(1783,76472860125378540368822288),(1784,1035947774888738918),(1785,981897982156111924),(1786,1044961022799356068),(1787,1044961022799356073),(1788,125909249401001),(1789,101167217795220),(1790,125907236135081),(1791,140754602934447),(1792,9408979010358152175778),(1793,1148522920823586978),(1794,169333045501988),(1795,633902378433319108630298624204),(1796,8412539539365485903972),(1797,14020912673430140526628),(1798,9408979019701920637090),(1799,1540278906819624967),(1800,1603338098971279396),(1801,6494042131851214160008),(1802,38085074460002242699837516),(1803,102266461036706),(1804,783720904035377307),(1805,626464157218677832465591206033),(1806,1031427681043259561),(1807,105015642783906),(1808,108209708004950944006864902),(1809,1148541065248735328),(1810,981897982155915292),(1811,1387164214124494893),(1812,9445881513402145546409),(1813,8523224525002711048342),(1814,8523251547150365376681),(1815,6641507992001781465140),(1816,855785096552456327),(1817,6789194545579406163977),(1818,1008906931979452512),(1819,8120541221),(1820,1477231810236170308),(1821,76471605571119701638324386),(1822,1387168612171005997),(1823,9445746397716005118112),(1824,9335065933273747808416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733144,get4 s2733144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c670f89f1040d 0x1f6a721cb23060d 0x3782722c16b1a66 0x378662b85290a9a) (w 0x6840d9850310d5 0x20ea723c5370a6a 0x1452724c0f101d6 0x392e2928a5d94ba)) (q (w 0x18aa726c52b0bb1 0xbf41554e4f8c6e 0x96c6db81ea9ca3 0x1f2c11f83ad040e) (w 0x16e415885251156 0x205a729c2af04e2 0x14942ea4e559b12 0x293e0c48a4e9caf))) (q (q (w 0x144a72cc06b0f39 0x26ec3374e5b8ada 0xf4426c466f840e 0x397e25187c89cbb) (w 0x1f22730c4a31c81 0x190462b4e638956 0x153429484f49ccb 0x19be50f866e9ccf)) (q (w 0x1d1632987450a95 0x81a734c2f3112d 0xa5414d826d030a 0x4a736ca1f1cd7) (w 0x402239c46308e6 0x15e43174a439486 0x39be37583528af3 0x2832731c4b31cc5)))) (q (q (q (w 0xd4a231c46308e6 0x30472d447380d6 0xbcc7214a0d840e 0x39c02e80fe9c87) (w 0x39ce0d98e529ce3 0x39d624783330de5 0x9f273bc53b06b5 0x6cc72548b39166)) (q (w 0x23ae47587809cf3 0xc4273dce1f133d 0x101c2824e7d93ca 0x3ac07886fe9cff) (w 0x20a641485489d03 0xaca741c3c50f91 0xf2c26c4e8585fa 0x39e60788e789d0f))) (q (q (w 0x4b2638c52b18e1 0xae472b4e89821a 0x2094535882e9caf 0x59c0b481e49d17) (w 0x3a3e00d83509d1b 0x81a748c09b0171 0x2162129c25904a6 0xd242604e938c82)) (q (w 0x39942d88e669d2b 0x273e03589ce9d2f 0x16e41388e5b040d 0x2f8a74cce1f0566) (w 0x37842f583c50796 0x3a5e7328e970fc2 0x220a74dc01b0501 0x3a7624084891652))))) (q (q (q (q (w 0x39ca74fc3c106a5 0x12cc6f64e738572 0xb743074ea18956 0x3a960a980b09d47) (w 0x74a753c1671ccd 0x149c42f488b9116 0xec45764ea98a42 0xac2755c5e90c52)) (q (w 0x37143c74ead847a 0x3ac633082809d5f 0x1f22759c09d040d 0x379c27b4eb58872) (w 0x13c28a4de789e6 0x15de2bb85129d6f 0xa0275cc55306b1 0x15547144ebb9466))) (q (q (w 0x81c06085769c53 0x3af62aa82068aef 0x16c42f68baf0c26 0xbec1034ebf8c1e) (w 0x155410985989d83 0x260612b89809d87 0x145c74c80f114ed 0xb740aa81b91cc2)) (q (w 0x396c11a85989d8b 0x8f44e14ec78ada 0x270e1038e1f0566 0xb94764c5711ab5) (w 0x24a452a4ecb85ba 0x15bc75a862a94ab 0x15542a98d5b05f2 0x17a43f288f90c1e)))) (q (q (q (w 0x398c5944eb58c66 0x15f62be8d5a9d9b 0x8466a6821109e9 0x337a2bec5550af9) (w 0x282266fc26704ca 0x3b3e30e861905e2 0x81a701c2fb1c05 0x3b462d885ed175e)) (q (w 0xb74172856d1d89 0x3b4e70f814e9d8b 0x1d6263bc51b18ed 0x1a45c447599c3e) (w 0x388e7118b289dab 0x178a76bc4ab06b1 0x12ac6f84ed98de2 0x3b7613289089db7))) (q (q (w 0xb9a76fc87f1049 0x6e47424ee1858a 0x295652a89ac9dc7 0x36ca582c02d1609) (w 0x108c57c4db384d6 0x38ae15a8e2a95f3 0x1f125cec6351739 0x55c5b247c58c82)) (q (w 0x13260aa84c896cb 0x2e7a753c16d1d4d 0x83459a4b9f8962 0x37062128dc0966b) (w 0x39b26f4c5f71bd1 0x300c7354e6d9bf6 0x3b2e3198eca9cd7 0x388a2bec5890af9)))))) (q (q (q (q (q (w 0x37ec4cb4e2390fe 0x118631984609bf7 0x27da6b6c56d1ad9 0xc61a49f796c2) (w 0x16ec1fe84f11946 0x11ec14a85b50c22 0x13c617180dd0536 0x242a583cc41160d)) (q (w 0x8f46b6490b82d6 0x31060dd8c9c847b 0x142a64ec9e51909 0xc046454ca389be) (w 0x9ac15b86311562 0x124675084909563 0x25ea645c2fb17bd 0xe8c2884d6d82d2))) (q (q (w 0x3b9e0fd86e49dcb 0x3af2774ce1f0555 0xb7430786130bda 0x399e0c68e669d7b) (w 0x397a775c5b50565 0x37fc75e4e5f8932 0x3bbe4f588009ddb 0x2aa670f8aa913e1)) (q (w 0x1f9475a8e0d1ab5 0x152a706cbb10c66 0x12947004eb58e8e 0x35fc64587dc9de3) (w 0x23e2779c6330bd2 0x2954184438b8716 0x290e0348a4294ab 0x15bc2b8836d15b1)))) (q (q (q (w 0x15e277ac63112ee 0x13522bcc4b30606 0x397c26a4ef7878e 0x18f466a4ef982aa) (w 0x39ae4bd8e6a9df7 0xbe42aa8ec30c19 0x17a431987dd0ad2 0x3bfe2dc82ac9dfb)) (q (w 0x353e26f8d4f18ed 0x18cc3ee8e2905f1 0x385c4d785769c53 0x32c417d85110956) (w 0x17a431987dd0ad2 0x3c0e08984489e03 0x38a6714816d1405 0x157c15982ef0c3d))) (q (q (w 0x38c28a85170b72 0x22f44c5840b0652 0x1c12782c4891142 0x1f1c7794f0781e2) (w 0x25ec58182069e13 0x1fb42b485129607 0x36a2785c16902da 0x7fc2b68b431b6e)) (q (w 0x4c00483149687 0x16c43074da9801e 0x299e0bc8a669e1b 0x40a787c9210501) (w 0x3c460bc8ebb9d76 0x21a440d8f1380de 0x19cc6cd4f15900a 0x29542dc8f0505de))))) (q (q (q (q (w 0x122475e8baf0372 0x19844604d9b88f6 0x18645b589689e2f 0x36045b089699132) (w 0xa1278cc7290f0a 0x1fbc0dc806f1e0a 0x366e23d8d9b1d7a 0x22844748e951315)) (q (w 0x178c69e86bb0d86 0x1ff43fc865314aa 0x394073806f00ca 0x3a5624480fd0206) (w 0xc342d3820b13ed 0x262c195827d0502 0x248445088bd0dae 0x3a5433a86730cf6))) (q (q (w 0x276a74ac48909fa 0x34e40e88afd048e 0x3c1452d87290342 0x19cc33c867d117a) (w 0x306408183b90776 0x204c40787a900de 0x12246cd8e950fde 0x366e2d28f1883a3)) (q (w 0x3a56081806f0fdd 0xf5c6cd867d1e2e 0x3c5424484fd03a2 0x169c4fb41d19dfa) (w 0x92449088bd04fe 0xee45c486750ce6 0x1bc60c81790206 0x18f440b880110ca)))) (q (q (q (w 0x13f478a848903a2 0x99469d41d19dfa 0x296c13f89470086 0x91c12489211142) (w 0x2e2433a86730cf2 0x215403781790206 0x3c3a021c7f710a2 0x219433a8f1582f2)) (q (w 0x1cb4777ceef1002 0x10e27e80431e2f 0x10c40b872d1019 0x2a0e0bc8a828087) (w 0x1fdc428880d00de 0x1cb478b88169e33 0x10e02185ad1e32 0x744021863d1d25))) (q (q (w 0x148477788168087 0x3c4c3e140438086 0x10e02187bf0fae 0x10c41582bd1a69) (w 0x74607188ae8087 0x99c0728b8504fd 0x3a4e5b589f6970b 0x22be1ec80e5115d)) (q (w 0x3f2310c3df0c41 0x5fc064489d913a 0xc2278bcd3d0502 0x260c5e74f198bc6) (w 0x3b624c1cefb0a9a 0x187c6c08ed98772 0x22f42448d791832 0x40c33e87290ce6))))))) (q (q (q (q (q (q (w 0x260c0214f1b80de 0x3c6c3f18c189e3b 0x3bf410888830912 0x21d426f851b0a9a) (w 0x19d44908dc50fca 0x1f8e415806f0206 0x146c2a68d4f1a41 0x3c743f1885908da)) (q (w 0x11dc1ac47e38086 0x260c4004efd88ca 0x205a3f1c0430fc6 0x10e02187e31306) (w 0x1f8e06a83df1231 0x3f248cc72915c1 0x15b42cf488d911a 0x3c6e01783fe9307))) (q (q (w 0x22ea78ec3251416 0x262a404c5e91012 0xee41a48c9107ae 0x15d43174f1f80ca) (w 0xaba791c3011e43 0x10a792c16b02d2 0xbbc53d4f279676 0x3f4071830904fa)) (q (w 0x1d9c36c867d0cc2 0xb0479387ef0b8a 0x1fc2793c0430b7e 0x10c7938f299676) (w 0x3c9e13182b28087 0xbe42408ae11011 0x2b862f487dd1962 0x3cae320863310b9)))) (q (q (q (w 0x1d62796c0650ca5 0x36c09947599e4a 0x26c0a74f2f80fe 0x53c1d280b89e63) (w 0x3841fc4f338136 0xbbc7934f359942 0x3a744d4827d1e4f 0xc2279bc1b31cae)) (q (w 0x6cc36c827d1e4e 0xae47228e529e4f 0x220a722c1b309fa 0x122472287c91e46) (w 0x3c9c39484bd0902 0x10040718f370c0a 0x394e23b84650896 0x3c82791ce571d39))) (q (q (w 0x1f24790c8831852 0x1224791860514de 0x1b5c39484bd0902 0x394c07e867b0cfa) (w 0x29be225846508ee 0xae43f285551c3d 0x6cc0718eeb1a66 0x22f45224e538b6a)) (q (w 0x220c07e86731142 0x3c8c2f48e531cae 0x6cc78686130c1e 0x369410d819e948b) (w 0x85470f4e5383ca 0x137c30882ab1ca6 0x39e42d885b902da 0x100429282b91c8a))))) (q (q (q (q (w 0x98c13e42158366 0x122452a4e538566 0x394c17783011106 0x366a729c1b301c6) (w 0x12242058d9b87ae 0x228471488831e4f 0x394c07e86730cfa 0x10c27e8a6f042a)) (q (w 0x119423b87c8842b 0xbbc52a888294df 0x16b40e882b31a3a 0x81a0e8c27d04c6) (w 0xaac1628237846e 0x39e410985b902da 0x149415c8e4503ca 0x38a44414e538366))) (q (q (w 0x394c0d981d10912 0x100410a828102de 0x54c0af41d18086 0x369c10f820705ce) (w 0xbbc3ce82b304e2 0x29141868309014e 0x15c071844b076e 0x40c07e84bd0982)) (q (w 0x6cc7918e570fca 0x10044fe8e44842b 0x12042448f20948b 0x112c3028a6f097a) (w 0x148c6cd8f048c0b 0x38a40d984fd1106 0xb942158f349b37 0x9cc10385550c22)))) (q (q (q (w 0x34746b785bb04e2 0x120424488830bd2 0x3f407186051b36 0x1b4410a8a450fca) (w 0x2484330867b11d2 0x10040e886bb0d86 0x21620e8c0430366 0x395402181d11b12)) (q (w 0x157c0ae41d18086 0x1c7428b88a1117a 0x122451384c10652 0x19540bf8822842b) (w 0xee4225835b0fc2 0x130425e8afd076e 0x1eac41388071b02 0x82c03286b48c0b))) (q (q (w 0xc346238103164a 0x1c7436c867d117a 0x18160e386050e52 0x357423284771bd9) (w 0x17dc6cb8aed0aea 0x1ad641785e90f8e 0x1ad475084771981 0x1f8641785e91afe)) (q (w 0x15341128f171045 0x181423d8c1b1d7a 0x201c41387c70502 0xd246de8c908c0b) (w 0x360426080650772 0x228433d88e90206 0x122430286bb0d86 0x209c07280e70fc2)))))) (q (q (q (q (q (w 0x112c6ae87dc8693 0x1ad42f48481097a 0x20bc6bf87c7105e 0x19f445087291e4e) (w 0x13f41a480fd0ce6 0x19f44508f268693 0x18f41a446058ce6 0x10c0e8882b1042)) (q (w 0xd2631f8e5683a3 0x182c3e283c51795 0x3a6410f825b1292 0xd243f281b31d7e) (w 0x1ad629180e308da 0x228478b88c11c1d 0x19cc17988651242 0x3f44e88e970cea))) (q (q (w 0x21d42008ebf1d8a 0x1ad440b846d0fca 0xd261a4887f1106 0xd2235ac1b3152d) (w 0x15c4ec43498a46 0x276673786788fc3 0x23d21a4c6410691 0x7441a4882b0a4a)) (q (w 0x11dc71241d18086 0xc221a4c47b08ca 0x9f413180fd1bbe 0x40c1228c38948b) (w 0x1984140816f061a 0x17143b386d90cfa 0x1e8c74c4a978366 0x197c26083b71292)))) (q (q (q (w 0x1f0c406881b0912 0x2c9671481b3152e 0x3c142d283d712d1 0x36042e2875b117a) (w 0x203440d84890cbe 0x13f43198a971026 0x63c50549698366 0x25a45924bcb89be)) (q (w 0x298a4b4c04303a2 0xbbc2af85171156 0x3c142d288990c32 0x298e45e88a10912) (w 0x2c962d8816d1ab9 0x306e18a83110f95 0x252462383d10f15 0x19043e181b31d32))) (q (q (w 0x17143b3867d13fa 0x25a402181d1152e 0xcee19d800e9293 0x25264a485230085) (w 0x5fc5af831d1229 0x25a61bf8326922b 0x37b254bc4771d41 0x398412f84990f8a)) (q (w 0x311c3c681571bde 0x17143b3846d0cfa 0x30e600e84ea96bf 0x3c7a5afc52316bd) (w 0x209c24484c11b02 0x1d94474875b1142 0x17143b3867d0206 0x32c454b8b249983))))) (q (q (q (q (w 0x18cc78087dd184a 0x2084660882f0bd2 0x252429187c716be 0xaaa021c04303a2) (w 0x157c17785190b72 0x103c0ae88990652 0x74645088bd0816 0x254a4a4c0d50ea5)) (q (w 0x82c186495381aa 0x38640a64a978502 0x5361d383a50486 0x32b2592c47b1d45) (w 0x4c1874b5f82ae 0xc94190836d001e 0x33060dd82b0995b 0x2fa4009831307f9))) (q (q (w 0x2fa61b6800f0012 0x148c6bfc1b314c5 0x20f41cc8b969b2f 0xac25cbc40f02ba) (w 0xcc444f4d9b80a2 0xbcc6c5433180ba 0x32441eb8d791276 0x370a6c5c4890772)) (q (w 0x38c55d4dbd8c96 0x370e1b883509577 0x2262198c0e70661 0x2e5c0ae840b0466) (w 0x17ac1ee8a2a972f 0x3a0c77c4ddf88f6 0xd8c6c584c09bdf 0x12245b086ed11d2)))) (q (q (q (w 0x228445e8b969c1f 0x38662148efa972f 0x2962712c31713e9 0xbc45d64a59972e) (w 0x11f2714c30d0612 0x12cc6b84e539d96 0x39be23b8df29cab 0x30946ae84ab0966)) (q (w 0x1f0c31987dd1962 0x11947374e838bd2 0x3a5e1eb840a9cdf 0x2d7270dc1531c35) (w 0x2d766c084c115fa 0x29f239bc7370811 0xacc307860b04e2 0x1cdc30f4a7d9dd6))) (q (q (w 0x254059461f9132 0x2e9e3578ba68e6f 0xfda751c3271a5d 0x29da75fc46507ba) (w 0x5a40b685190756 0x22844594ec5801a 0x3f433a86731242 0x353e28d8d4e9167)) (q (w 0x39c7574ef98a9a 0x1e841e4859c9d5f 0x19847578b549e03 0x53a757c5c70ece) (w 0x2647998147088a 0x2dc65b884f8888b 0x81c782c2fb1979 0x398c7008dff14de)))))))) (q (q (q (q (q (q (q (w 0x29be3f28c1f1762 0xdb4790c3dd0b79 0x16f2791c16b02da 0x84c2ce4f27858e) (w 0x3c9a799c3a50aaa 0x2400782070626 0x12ac270836d0026 0x17a466587dd197a)) (q (w 0x12cc77a4f279986 0x3c9c6ae8f2306ce 0x17a469188090c1e 0x1aea661ccc3183e) (w 0x157c26e8d9f03f6 0x2df42938de683f7 0xc542de826303f6 0x37c41ac8313061e))) (q (q (w 0xdb40098009001e 0x17a43ee8cbd14ea 0x7ee6618465183e 0x9da6f3c56f1ca9) (w 0x37b217dc2fb0602 0x16f417d81fb1a8e 0x3c18a836d0626 0x379c00985e90012)) (q (w 0x7ee60f8cc308ca 0xbee2f483031ab9 0x182c6508c3507ed 0x39562d6898a8607) (w 0xab40d080e311bd 0x276408148df8556 0x2b141a0894693b3 0x3bd61f784f28683)))) (q (q (q (w 0x32b251eca3d06a5 0x378662b8de10bd6 0xfbc65685eb18ad 0x15346468c7d0ad6) (w 0xfbc27d4f279df6 0x2a64610828b1e6b 0x17a4691854d0a4e 0x5b428587da9e6f)) (q (w 0x3cde79b8c7a9e73 0x13f455887c70921 0x2092248cbb10bd2 0x124479c8aef1e12) (w 0x1d72248cc1f1e6e 0x39c40644ab19e2a 0x1da41e583589ce3 0x58623684d902c2))) (q (q (w 0x20e46a889ef13bd 0x203c3f7852f1022 0x3cde2d983f693df 0x171a662ccc50501) (w 0x3cf63eb8f3b9562 0x25da711cc1f1c45 0x3cce2b78d5b1e66 0x34141648ddf05cd)) (q (w 0xf742368805092e 0x3cec23088689e7f 0x125c65844619e7e 0x11862aa84609e7f) (w 0x3d065be8f3b06b1 0x3d0e4348f3b1009 0x154c2308f41173a 0x11b445d8f4288c3))))) (q (q (q (q (w 0x3d0c40d446188c2 0x1bb47128dd49e83 0x171c3b387650cc2 0x12cc6ff4e25865e) (w 0x16741e487929e87 0x2c0a7a2c245049e 0x11b47784ec99d92 0x2e747918ec89e8f)) (q (w 0x307c2f4846d1ac6 0x3b243e38ef09d93 0x2cec4024ec988da 0xc742754ec99d92) (w 0x2a1c5624ef182f6 0xcbc4508937081e 0x388e7118820950f 0x3d2623284771b31))) (q (q (w 0x293c70b8d11040d 0x14a42a685b10bda 0x5f448a8e70949f 0x154c5f44d118502) (w 0x81a738c7691172 0x125c68282c91bfe 0x11b440488ff07ba 0x4c76580e0892f)) (q (w 0x125c6f6800917d2 0x125e2368c1f11fe 0x126422482c91949 0xf74629860f0aaa) (w 0x21ca164c46d0bd6 0x1674291855f1aa2 0x17b470b8ca58f8a 0x2c542a983cb18a6)))) (q (q (q (w 0x171c3ad89370592 0xb26236849710d2 0xff41488e330205 0x36cc15a81ab064e) (w 0x17ac1ee860f105e 0x19f412a846d06c2 0x329224bc5c70ece 0x125c58a85530796)) (q (w 0x21a42e3875b126e 0x358c58182551e8e 0x311c3d0449788da 0x19f42518e4102ae) (w 0x11b45ce85c70ece 0x11b46508ea2973b 0x293e5278de0994b 0x16f26f0c0c301c1))) (q (q (w 0x33c2719c2950c0e 0x321c4838bcf0b62 0x33c6293854d18ae 0x34ba720c5b31949) (w 0x32643078c350b66 0x34c2751c28d01be 0xc5c6d04d318afa 0x1e226d0c3f70d82)) (q (w 0xb41d9806b016a 0x30d426789ed0052 0xf142a1858d062e 0x11b473888b918aa) (w 0x162c67a835893db 0x31563b4846d0aa6 0xe0c109857b0b39 0x36ac65282e706ba)))))) (q (q (q (q (q (w 0x314c09485b30bda 0xcbc4f68c551932 0x11b43df81611a62 0x331464f416189ba) (w 0xa021c1c1790a86 0xe0c62985b31b42 0x11b42e9816102f2 0x10a477d8add057a)) (q (w 0x58478987fa82c3 0x33d20b0c4291df6 0x11b47388383878a 0x31562368ea293db) (w 0x34bc24083d5110d 0xd441db8317099e 0x19e445086eb13be 0xcbc03781030ce6))) (q (q (w 0x10a423685d31d52 0x149c47a4ca58ff2 0x34be1b6831299eb 0x7aa698cd631605) (w 0x3d0c7604da184be 0x34dc6a84e71997a 0x3cec3f88d378602 0x3a8e2e2875b126e)) (q (w 0x12cc760c4ab16f9 0x307c75188231652 0x3d1e6cf87fa9d47 0x150c6f88f3311f1) (w 0x16ac6b084e907ba 0x3d1c412817904c6 0x307c27087fb0fb6 0x31b460087f09e8f)))) (q (q (q (w 0x3a8c3ae889b1e8e 0x30062e287670cc2 0x1f5c42f8ae11045 0x23a47518c0110a2) (w 0x322a570c5c50eca 0x3b6a600c62d1bfe 0x3c146f84c6d8966 0x38046ff846517be)) (q (w 0x17a43ed881118da 0x3bcc7414bdf983e 0x2f7c65885691d8a 0x31b669b880697bf) (w 0x17a46ad8ea11801 0x157c6a84c019762 0x12cc7914c019802 0x31b460087c71652))) (q (q (w 0x24dc5708c1f0bd2 0x10045ef85c50eb6 0x2df25efcae10bd2 0x10ac17c87691d56) (w 0x1f5c411880f1762 0x100460f8ae117be 0x16b46cf4ae18b7e 0xedc4ef4bdf910e)) (q (w 0x2d442af85430b2e 0x20140bc832f1aa2 0x1d94376875b126e 0x389c3464c6d8b8a) (w 0x221c2b18b670b5a 0x19845628d511522 0x2d8449b88a10ece 0x17143ad88bd16c6))))) (q (q (q (q (w 0x14bc636848917be 0x1d9c33085bf09fa 0x2f7e2e2875b1142 0x3cec13c80430ff5) (w 0x1fda5efcae117be 0x2f7e2e28bdf1562 0x226417782c10561 0x221c41181a101c6)) (q (w 0x9e42df8a371522 0x1d6c45e84891142 0x10c42f48998b8a 0x2f7c42888691132) (w 0x8a44ccae104f2 0x130a011c1f504ae 0xc2a5efc3bb08aa 0x1bc46024c6d848e))) (q (q (w 0x27da6adcafd1a6f 0x276c1eb85e5110e 0x26405c80571a72 0x54c75e822504ae) (w 0x112c3c58d5b0f52 0x36041db83b90782 0x228435184c1097a 0x12245b188130f86)) (q (w 0x1d6c45e876511d2 0x1fbc40d85c50ece 0x13a41a282ec9ab7 0x1dc459a820b09de) (w 0x358c58182251212 0x130425e83b90896 0x1e9c5b18afd17be 0x1efc3fe88050cb2)))) (q (q (q (w 0x1d7444d84010bee 0x23a43ad88bd1142 0x2c1c59d85c50eca 0xbb657088991ab6) (w 0x34b2581c0671a71 0x2cec3fb4b3580da 0x34da176c2ed1a5b 0x36042608afd0772)) (q (w 0x1d9445e88e916c6 0x12243d885c90eb6 0x1fe44078869160e 0x2264176885110c2) (w 0x3d0c64542ed95c2 0x380244cc5e9197a 0x22663eb88991d82 0x21ec570c8af037d))) (q (q (w 0x1d9c33e8b63180a 0x30162e2875b117a 0xbc430b81c9106d 0x1d9c36c87710612) (w 0x1d6c49b875d1136 0x123424784dd0b8a 0xbcc63641c9980a 0x30160d08eea906f)) (q (w 0x28dc17787f101c6 0x19643fd861d1522 0x22f42ee8401119e 0x322e19789f498db) (w 0x17143b286ed10e6 0xedc122859c9a6f 0x18642af84c10ee2 0xc5c6368d370912))))))) (q (q (q (q (q (q (w 0x198445e88e91baa 0x3be43b3875b0eca 0x138c2fb82790b8a 0x315c2ee854d1a46) (w 0xa441fe4c6d920e 0x93c7804ad795ae 0x32b42b98771048a 0x206c3f68d3115ae)) (q (w 0x153427185f7119e 0x315c2f585b31a46 0x1f642ce48cf920e 0x1dc43b2824511d2) (w 0x18642af87d98b92 0x12242e4875b117a 0x315c2ee8c6d119e 0x30a465e48cf8a9a))) (q (q (w 0x2c52636c8051dfa 0x21f47574d378c56 0xedc2ce8d370ade 0x91412382ef0902) (w 0x1dc441a84bd185e 0x31b42e2876511d2 0x11dc232854d0c0e 0x112c2e287670db2)) (q (w 0x91c7574607919e 0x23e4402887d061a 0x1d9c36c854d0c0e 0x1d9447481630b8a) (w 0x181e467844b0b8a 0x20d412282ef1a0d 0x206c6f9856f0ee2 0x218c3ec4c6d8a9a)))) (q (q (q (w 0xdb44bd8571106a 0x25ea3ecc54d162a 0x218e2b9856f0fda 0x91447489e30b39) (w 0x278e2e487710eca 0x153463687d910c6 0x181c23b84650896 0xeec48447d9919e)) (q (w 0x81c2b989e290c7 0x2c5440d8b710326 0x23e42d885b50fda 0x15343ec8a9917a2) (w 0x233c23b84650896 0x122461646078c0e 0xbb4467844b0c0e 0x3d2479988208c0f))) (q (q (w 0xbb42a68d2311f2 0x81a3ecc6070fa6 0xc5c64548cf84ae 0x3be4712885291f3) (w 0xbb430387f704f2 0x1b647a2830c93c7 0x30b62b985c90ece 0x20344bd8ad7195a)) (q (w 0x315c2d985eb13c6 0x1fdc3e982ed0a9a 0x20dc75749e38c0e 0x170c3b386d910aa) (w 0x25ea636c7f7101a 0x278c7a48c6d185a 0x1fdc3e982ed0a9a 0x1f6630387d910ba))))) (q (q (q (q (w 0x352c28385ab10ed 0x157c2b58853065e 0x1d6c7a28661126e 0x15342e187710ece) (w 0x208471a82b290ef 0x7340d0830b05de 0x15cc36c86a31e8a 0x64c2e482070ece)) (q (w 0x20345b8816f032e 0x16c42da8f4910ee 0x1f6454c8bd1120e 0x153430387d30fee) (w 0xc5430442ed85da 0x3c0048cad0026 0x183a303c47708ca 0x300c3e146099e6e))) (q (q (w 0x21de78f81028fb3 0x201432c8d810982 0x19f43fe84010c66 0x23a43ad88a10ece) (w 0x6408c49078eca 0x278e344867d0206 0x171425b890705d9 0x2c6c599813285db)) (q (w 0x1ae635c845c920f 0x1302599c0630a75 0x1f4645e88a10fa2 0x8a5b8cb6110f9) (w 0x2cec17640238132 0x30b61dc84c085db 0x262a636c53b0ea1 0x2dac1c887810e12)))) (q (q (q (w 0x34de124830c9a0f 0x130a6adc07f064d 0x8cc2b24d9f86fa 0x191c36e45658c32) (w 0xf5464983508c8f 0x103a649c887065e 0x221c19785a91692 0x120c22784bc9c03)) (q (w 0x3a0e12b84449c4f 0x2a42751c00f0625 0x312c50e4eaf81c6 0x38042d283d70d26) (w 0x2d8449b88a1110e 0x1f744354e01917a 0x24143ff47dd90fa 0x354443547ff84a2))) (q (q (w 0x8bc61e49058a6a 0x24146a88ac50d56 0x130c3c38770920b 0x153469186330896) (w 0xd3400e831e8f0f 0x197c3c34c3d86a6 0x24145ef87aa8cbf 0x208c3e38825164a)) (q (w 0x18cc6588b291bfe 0x14a432f47878bd2 0x30f436d8dac8cbf 0x1bb4617834d06f2) (w 0x2412592c5c10eca 0x1d6c49b832f0a7e 0x3bb229fc7650dda 0x31144bd4b298c66)))))) (q (q (q (q (q (w 0x311613582b505c2 0x100e2d484030a01 0x3a8a760c3f31c35 0xb1c25585bd0012) (w 0x3aac2b88f23040e 0x19dc1778aed0c52 0x348c40484e1106a 0x10c3198c1f11a6)) (q (w 0x230444342c78bd2 0x1d9c3308ea39142 0x201a762c5c90eb6 0x12f42258ec5058e) (w 0x3b6e2e4876511d2 0x30e6081817f1871 0x1d944748d811c01 0x206c0e385c90eb6))) (q (q (w 0x3b6e1768edb1d8a 0x23a425e844b058d 0x3b6c41285c90eca 0x19f443b42c78086) (w 0x13043ad88a10ece 0x17243b288e91b02 0xb1c776c87310ef 0xb1e0218edb10d6)) (q (w 0x14ec00d876b1691 0x19f45aa8103080e 0x1d6c49b87670cc2 0x1e1a3b5c6970b8e) (w 0x121c24484811a46 0x1d6c49b82c70906 0x112c2e4876511d2 0x100c69285048f0f)))) (q (q (q (w 0x1dae3b5835a8807 0x71c3c384c30776 0xb1c241848705da 0x2d042e4876511d2) (w 0x2c923c3c2c70902 0x121c244832f0a7e 0x21f42e480430906 0x1dac1dd82c70912)) (q (w 0xbb40e3878710fa 0xb1c24184870912 0x201c595881a8a7f 0xb1c24484810a7e) (w 0x209459588728a7f 0xb1c24084890a7e 0x8473b42c78086 0x13745a884e7186e))) (q (q (w 0x1d7444d8e271132 0x1d94474875b126e 0x150c3d286330b92 0x307c32f8b071176) (w 0x3f417682c70c66 0x112c6c087670cfa 0x17243b288e9097a 0x209c62288d28a7f)) (q (w 0x12f4225853f0fbe 0xbb42e4876511d2 0x3804417453f858e 0x1d6c3b288e91b02) (w 0xbb40e3853f0b92 0x249c6b682b08a7f 0x1dae15a883505de 0x7ac0d88e1d0df9))))) (q (q (q (q (w 0x150c2c4858f16a2 0x40c307861100ae 0x35c0b78185156a 0x1dac69f8a051806) (w 0x1d9c33e82b51b66 0x38c29f85898b92 0x23a425e8b550896 0xb1c17685c90eca)) (q (w 0x1e1e06b87048a7f 0x307c32f8c011045 0x17243ad89370c66 0x197e3e382ed058e) (w 0x311441a82ef1bb1 0x27f441947a5856a 0x1e945028c03030a 0x197c419c2b504d6))) (q (q (w 0xb1c2e487670cfa 0x3ac783465f85da 0x22ee70f8e309133 0x2c5406b818506ca) (w 0x119423b8d3f140a 0x36cc44c85890ed6 0x197c3f6882f056a 0xb1c176853f0912)) (q (w 0x209478482c68a7f 0x209c43b45898a7e 0x20ba2c4c589105e 0x14fc41282c71e12) (w 0x234a2c4c5890912 0x38ac776465f8f4a 0x197c5b88b5501c6 0x12f4225875b117a)))) (q (q (q (w 0x197e2e4876511d2 0x17243b3867d1065 0x162429f865e8ed7 0x38aa32fc2ed058e) (w 0x12243b588731132 0xbb42c48db30cbe 0x37ca163c53f058e 0x9544c142ed88ca)) (q (w 0x38c4704453f9a62 0x358c6988e1f124e 0x75c1594589856a 0x60a32fc5b91dfe) (w 0x2a5c140826701ce 0x19f436c827d01fa 0x60e2e287670cc2 0x19f40c18e9b0205))) (q (q (w 0x60e2e287670cc2 0x201c3f88ab11045 0xb1c410476b8b86 0x20940e488228f4b) (w 0x190476487f1104e 0x34c4112876b0f4a 0x1dac3d2846d0c82 0x389440341c98f8e)) (q (w 0x72432087f1104a 0x20923b5c7a508da 0x1d9437687f11916 0x1dac56b83170b92) (w 0x190464c8c530b66 0x7242a687a508da 0xc7c1278dc88393 0x287438186db0786))))))))) (q (q (q (q (q (q (q (q (w 0xd441a983710d56 0x1c0e247848d0787 0x34423b5c2c71a59 0x226c3b386610cfa) (w 0x8bc3f787fd0eba 0x24dc3fc8d51158a 0x1e963fd85c90eb6 0x16a41eb8c3b0785)) (q (w 0x1bc4ef8703110e 0x3c542308861065e 0x1a8c3ae8641058e 0x1d6c49b88a10ece) (w 0xf0e2e487650dda 0xc1c61582f112f1 0x34e44fa8245063a 0x27bc0378d411586))) (q (q (w 0xf0c4098839101e 0x190416385bf0bee 0x22843b386a30db2 0x1d94376875b126e) (w 0xf0e3b585c90f4a 0x11864088f1510bd 0xf144e187031d5d 0x21845be832f00de)) (q (w 0x19041638f151e7a 0x1bb43b386a30eba 0x3ba2381c5c90eca 0x1f0c4f78207046a) (w 0x17b42f58f410e06 0x183c2a985550b6a 0x11841e18c9911fe 0x1904236852f0f4a)))) (q (q (q (w 0x24dc3ae85bf0582 0x17243b286ed0eb6 0x1e221e1c76b0392 0xd44730806b02ae) (w 0xcbc6ea8317195a 0x17ac32087fb0fde 0xf0c59d846d1cca 0x1d9c3b286610dda)) (q (w 0x1e221e1c76b0b92 0x167c54583b708e6 0x95c623878888c3 0x2b142af81a108c2) (w 0x1fe4698832f1aa2 0x190423687bf0ff6 0x1d6c49b87670cfa 0xf0c2e487650dda))) (q (q (w 0x16fc297876b0392 0x8d42ce44619676 0x34c470f8eeb0ae6 0x2cec6b187bf18fe) (w 0x2b5c1928cad078a 0x348473285b30bd6 0x7241e184610a9a 0x7263b5864108da)) (q (w 0x28b21e1c55f1975 0x3c4159446187ba 0x354430b8a9088e7 0x19045ce84968e07) (w 0x17a460f8f22892f 0x2d2438147a58fda 0x2172419c4dd065e 0x21de1638f2b1c46))))) (q (q (q (q (w 0x1d3449380d71cd5 0xad46d98e311c6a 0x158c68848ff8fa6 0x1d9c330867d1aa2) (w 0x1d6c49b875d1136 0x260e16385c910aa 0x1f4c47f82fd1c75 0x23fc4c1880c91ff)) (q (w 0xb1c42888771042 0x2e7413c82c890ef 0x1e9424b8c2b0c82 0x19045ce82c70bee) (w 0x3542164c1c910ee 0x2d9c5de44978c2e 0x1c0e6a087031066 0x1c0c3d2c065178d))) (q (q (w 0x1bb449b81c7065e 0x17243ad88a10eca 0x1c0e0e482c9106a 0x1e540738c430d19) (w 0x185c5af896b0a0e 0x1b641978ec50902 0x17243ad89370ece 0x1a3617982f110c2)) (q (w 0x16263eb8db30b11 0x1624407868d1069 0x190416487031046 0x7240e3887708da) (w 0x39c19a840e8593 0x1a361ec8d668b13 0x1c0e1978d411911 0x25aa419c8bb0e09)))) (q (q (q (w 0x399219ac0e7066a 0x21de753846d149e 0x260e2b78ec31dc1 0x60a43bc64110ed) (w 0x20820c1c1c709c6 0x60c40688ff91fe 0x7241648877058e 0x214c76f88728307)) (q (w 0x3c5a164c2c70306 0x2d5417989ef81ce 0x17043b38661106a 0x60c42f82c910d6) (w 0xf440ab815e8593 0x33e4080879700ae 0x11b43ed86411a62 0x61445d872682bf))) (q (q (w 0x25ec73586c901ae 0x20946d982b5124a 0x20440af87db01c6 0x17043b3867d0592) (w 0xb1c0c188530392 0x60c42981c910ee 0x255c289415f858e 0x57a0c1c5b70a22)) (q (w 0x23fc3b541c98086 0x2732163c1c9058e 0x30d40018a77078a 0x2ebc28b8c530b6e) (w 0x190423684011da2 0x1e22164c1b90ada 0x3b8c54580e319f2 0x51412146c98372)))))) (q (q (q (q (q (w 0x5160dc8ee305fa 0xbbc159813b0485 0x51426a413b906a 0x314c2c5858d0276) (w 0x4ee0dc856d0c82 0x1d9c33e89550d91 0xca418b89f50b92 0x16c42d9851907fa)) (q (w 0x15b40dc82c90276 0x1bb43b386d91a62 0x57c6b185c90eca 0x11b43208f2904d6) (w 0x1efa09dc1c9058e 0x4ee09d81459676 0xb26135828d1519 0x154c28c833b0621))) (q (q (w 0x183c3098f0d0bd6 0x34c42b681b90592 0x35c06f8f29028a 0x11b40af86410276) (w 0x194a09dc2c70392 0x6ec23942c9950a 0x80c0ff8d308677 0x36dc14581e689ab)) (q (w 0x15b41e285171686 0x148c698853f1c2e 0x19046b184d50182 0x5b435a87c68a33) (w 0x3c34289453f801a 0x14fc69885190ada 0x19046b184d50182 0x11b40af84010a46)))) (q (q (q (w 0x30609d81c9058e 0x137c28d854d1d8d 0x3040af897b0c82 0x11b469082c70392) (w 0x21dc0a280c1058e 0x3b32060c0c1058e 0x516060813b983e 0x57e45089370e05)) (q (w 0x130402e80650e3a 0x20aa0e4c32f12e6 0x5160fd80c1028a 0x7ee12886510d61) (w 0xc340be82f105e6 0x182c2a184e90612 0x16842b98eb882fb 0x32ac10382570c9a))) (q (q (w 0x14ec75a42c78f7e 0xc5c5ad80fd1a7a 0x146626e8c3907ee 0x14642e88c2911bd) (w 0x16d42f685eb058e 0x12f4225817d0b66 0x19cc35d871d0e56 0xf0470087890d9e)) (q (w 0x13740e483b70776 0x1fe43f88659100a 0x17dc40087fb0ffa 0x208a0bec0c10802) (w 0x1b941a842c79e26 0x178c3718dd1063e 0x5dc0b8853b0ca6 0x394073806f065e))))) (q (q (q (q (w 0x6dc775860e8a33 0x308c0a380750246 0x26412b8981187e 0x11ec0a98ebd05fa) (w 0xeec28c8eba8247 0x21a42448973113e 0xcbc0378f1310c2 0x1464789885e8a33)) (q (w 0x3c4c3fb417d82fa 0x5160a2817d10a2 0x514060863d1ddd 0x330c6f382ec828b) (w 0x28220bec63d183e 0x35441788d3915fa 0x24dc6e88a5b0e52 0x40c33986790cfa))) (q (q (w 0x1e2c09187a905db 0xedc1dd83c101c6 0x206c2448973113e 0x30440b863d02fa) (w 0x201c3f7806f0f86 0x2044407880d1072 0x5843fc4123828a 0x51632080c11002)) (q (w 0x1bc3208f111949 0x584788886482c3 0x48c060814500de 0xf2c6798c92828b) (w 0x19e46f988a10dd6 0x1bc08183830ce6 0x1fbc31f84290ed2 0x11b40a288171022)))) (q (q (q (w 0x29ba091c0c10246 0xbbc4ac41458182 0x5f646f8a8702c3 0x228445e8ef11b15) (w 0x40c33a86731136 0x25cc1dd889f01ca 0x20ac7068e9d1106 0x219440084dd00de)) (q (w 0xcbc060885910ea 0x124440243838246 0xadc135817c8a33 0x1fe428c84890fe2) (w 0x3054562417d8fee 0xaac07181a10202 0x358c6988e1f1566 0xf9c719451984d6))) (q (q (w 0x3324135851907e2 0x20bc3f683e7856e 0x1eaa29fc06f0922 0x12244b983bb05da) (w 0x265a176c06f065e 0x3324792851907e2 0x227c07182ed056e 0xcbc270853f0912)) (q (w 0xbb60378123160e 0xbb43e983e71041 0xe0c0be806f09c2 0xfc469842ed8246) (w 0x227c0718ab3132e 0x332457788690912 0x21443eb8823056e 0xe0c0be806f05da))))))) (q (q (q (q (q (q (w 0x324a0bec32f0246 0x19cc33c88a10dd6 0x1bc081867d1232 0x200444184890856) (w 0x100431e863310b2 0x276a0bec0c102fa 0x20dc57e82ed8772 0x296c36b87291a72)) (q (w 0x19ec33e83bb117a 0x40c5bd86730cf2 0x209457788730912 0x214c42f87db10d6) (w 0x21bc0378b070f66 0x5f409187fb0182 0x3040be886f0c7a 0xe0e178890882fb))) (q (q (w 0x1a8c6e88ae11aed 0x39c37786e50cfa 0xf9e037832f113e 0xf9c4ef83b71385) (w 0x135443a889f01c6 0x220c13587e51ac6 0x304197806f1c1a 0x24dc24b830a87cf)) (q (w 0x125e37786e50db2 0xc741ad853b0505 0x93c24b8c8b0632 0x123c2468b5f0f3a) (w 0x383444183e70902 0x5f4236806f1056 0x2194091852f10ea 0xf9e060886f1002)))) (q (q (q (w 0x10a456e8c5513d9 0x19040be812307ce 0x222c260412382fa 0x10c091417d80da) (w 0x125e302810087cf 0x2b8469c85e31351 0x12f4394867d0d46 0x39c7718d310896)) (q (w 0x9ac037849701c6 0x51444184891056 0x21943f2887509fa 0x48c1f380c11002) (w 0x5f20a2c0c110b2 0x276a0bec24f0782 0x10a1f3c9f70bca 0x146609184d584f2))) (q (q (w 0x54c3ce8b4702f9 0x11ec06e82e3120e 0x14be24480c11002 0x1b6445e883707cd) (w 0x1c7418c832b07cf 0x13044b789730e52 0xf9c38e453f8912 0x91c17643e78e52)) (q (w 0x34e45ef84c115fa 0x22f44be88e903a6 0xbb636786d30dae 0xf9c57e86f11e31) (w 0x122429f83b90776 0x5ec70743e79a6e 0x1b5c17688a1117a 0xf9c03784890d9e))))) (q (q (q (q (w 0x1bc24b80e505db 0x48c27e852f0f6e 0x220c400886510ea 0x18cc28c88170182) (w 0x5160608859028a 0x1eaa1f3c06f092d 0x394411882705da 0x1dbc27e83e700de)) (q (w 0x1fc431e85210086 0x1484021876f160e 0x1dbc410863d0246 0x18f409185210086) (w 0x124441742ed828a 0x1484021876f05da 0x51609181450c7a 0xbb60a28e190245))) (q (q (w 0x12041868b5f158d 0x5c33d8a590dae 0x3b8c0718e490202 0x20ac03784fd04d6) (w 0x11b43f28d311002 0x10c0608a6f1106 0x19040a282ed0246 0x1f7458c4123828a)) (q (w 0x124615a81e487cf 0x1d74451830107cd 0xf9e413887d0b92 0x109424bc5211841) (w 0x109c66e451990fa 0x146628c88468a5f 0x21ac28c83e710e9 0x1cc43ba85fc87cf)))) (q (q (q (w 0x14e42998179167a 0x14fe3af85c28a33 0x23f22c5c0f51571 0x140428183290342) (w 0x14d42e3875b126e 0x163624e88270a6e 0x211c2e8c0f5104d 0x18fe06f8aac8c0b)) (q (w 0x28144d582e110f1 0x283c0c982ef0f6a 0x14e43ef8abd1126 0x1ac645185fc8c9b) (w 0x14cc43c85c50eba 0x68452246c98a72 0x19f433089370a06 0x17143b3875b0db2))) (q (q (w 0x14dc29a864d1026 0x391c470464d90fa 0x1d6c0bc89370ffa 0x209c29985c716a2) (w 0xabc0d087628ed7 0x21843b5881304d6 0x209c29a86050c9a 0x21f41f3858d10aa)) (q (w 0x18dc575458d908e 0x15f45fd460590fa 0x21d22bec76f1596 0x1636423858d0c0a) (w 0x2cf41318a670e69 0x218427081791ac2 0xadc40982b90ffa 0x181428c88788c0b)))))) (q (q (q (q (q (w 0xf6c4da852710c2 0xadc3fe88130c6e 0x1b2443a45198572 0x13f42c685190c0b) (w 0xf9c413884710fa 0x315c5ad88608c9b 0x12f4260844b068a 0xbbc3198b3f0902)) (q (w 0x14d42998501106a 0x226c32685e90a6e 0x23a43ad89370eba 0x146443a85c50eca) (w 0x209c423887d09fa 0x1be21a2c58d07ce 0x3574238800f0012 0x17a43ef8d9d1a32))) (q (q (w 0x35ca28cc49d15da 0x140c19481a11a3e 0x171c3ad89370a02 0x14dc29a842710ea) (w 0x1462281c855104e 0x18d457683ad05fe 0x1466551849d18ca 0x146443c89010bf9)) (q (w 0x14cc2818aa30652 0x215429b85350a72 0x108c20c4503904e 0x1744281451987b6) (w 0xf9c43e8847068a 0xf9e494861a868b 0x2b3a281caaf0b39 0x1504423458d8ad6)))) (q (q (q (w 0x22fc2fe45d1904e 0x1b261a184208c9b 0x1746423849f0ba1 0x1cd607780f70df1) (w 0x186c17780f50559 0x16f23b1c5350a72 0x137c28d81f11da2 0x1d6c49b850110d6)) (q (w 0x14dc29a87df0b8a 0x14ac0ed41f184d6 0x258455982af1512 0x76e13582b7084a) (w 0x22f4210848116e1 0x17140f8875b0652 0x18541ed81db10ea 0x20fc39a41f181ea))) (q (q (w 0x1d8a39ac2b504d6 0x21ac0d08ab711da 0x1cd43b1cd33055e 0x21842f387fd056a) (w 0x2154135853503e2 0x14d43b141f1908e 0x179c3fe82b501ea 0x1cd6135884710c2)) (q (w 0x1cd407a81db0c09 0x76e423885503e2 0xacc13188c10b5d 0x1d9c33085371c8e) (w 0x186c17789370eba 0x22f407a85350a72 0x1ff20f8c5c50eb6 0x76c40981f11676))))) (q (q (q (q (w 0x209c1a288470ba2 0xf6c2128b2c83e3 0x3d456645af90ea 0x18f479346058902) (w 0x2f3c22588d68e6b 0x1d8e29a85391b12 0x1d8c43c864d16c1 0x2d6a3b1c5390a66)) (q (w 0xcf44358b610ef6 0xfdc06a8317061e 0xf6c2128bf51942 0x229c22b844b0f6a) (w 0x14e629c87df0a66 0x14dc29a8cd116c1 0x21ac2128efa8ed7 0x218429c88790ed6))) (q (q (w 0x16bc19486050ec6 0x24e459e453990ea 0x16be29a8179118e 0x21540ed81f10a71) (w 0x209c42383450ba2 0x7c62a185fc83b7 0x10221a2c64310b5 0x174661d83930b52)) (q (w 0x29da302c25d040d 0xabc2b5841513ca 0x2d6a3b1c5130a2a 0x301c1a9476b969e) (w 0x1d9433e86ed0202 0x19463047758ece 0x2d545ca88310072 0x1f6e01c81028ef7)))) (q (q (q (w 0x1f760b5816d0b79 0x1f3a3efc0530565 0x89c0e9483f8182 0x222e0bc806f128e) (w 0x3532284c50909c1 0x2e52453c4f50432 0x3c1a148bb948e 0x1bc5d448bf8746)) (q (w 0x1186233846091db 0x23f62ba83370a21 0x23fe07b80ef061d 0x1aa2480c2491711) (w 0x36e248cc8d5163e 0xfda49ccdcd00a6 0x282a4a3ccad08d6 0xbaa4abc1971542))) (q (q (w 0x11341ad496f821e 0x12240b18d811387 0x1b1c17a85df16d6 0x141217ac6af0d4a) (w 0x2d9c080803b007a 0x1b1e06e8c948077 0x273618883130831 0x2e524f2c64319a9)) (q (w 0x19142d049ed8696 0x1dcc5a78a1a941f 0x147427b48e791ce 0x291622b89a8945b) (w 0x103a527c3c112e5 0x25ae450896b15ea 0x30c46b484351209 0xe4c44d88a1126e)))))))) (q (q (q (q (q (q (q (w 0x40451e86750ce6 0xcbc26e84fd113e 0x299e29687ea886b 0x29be1778dd10509) (w 0x3694542c25b1c3d 0xd741bf8d929517 0x22844608d689543 0x3f433a86731242)) (q (w 0x15762ae859a9547 0x2ab60b4816d0a29 0x2abe25684a71be5 0x32da558c0c11015) (w 0x8340e64abd8a4e 0x1d9c3518175193e 0x31da0bac75d1136 0xf6c3ee41cd8a9a))) (q (q (w 0x5a40068a5c958f 0xde471c4a5d82da 0x116e1be845a9597 0x3c8a567c5e9158d) (w 0x59c27a4ae18bde 0xcb41a64aed82da 0x18cc54c4aef9876 0x153427c4af58bd2)) (q (w 0x24220b6c16d02ce 0xd0c28c4b15872e 0x2cae2408c32964b 0x18b42d9856f0d91) (w 0xe8c1a146c98c56 0x445c98718965b 0x5a4006800702d6 0xd845704b3d85de)))) (q (q (q (w 0x127454a4ae186ce 0xa5c06e82ea9683 0x59c0b581f70fb2 0x133a0fbc7c30406) (w 0x117c2694203894a 0x2c923ecc49505d7 0x3472592c367092a 0x311c3ab4b4781ea)) (q (w 0x1b1e23786c6969f 0xfea5a8c0f51551 0x108c1fb4b71884a 0x115c60483fc9713) (w 0x10a46284b9d8896 0x13e410b89f89753 0x10140e442218442 0x169c48d44058b52))) (q (q (w 0x27e622588319062 0x338a5dec44b151d 0x16942064bc7892a 0x2f3e2f78f20881b) (w 0x92e1258ddb0bf9 0x2d2a5fdccf105d9 0x382a5a5c4dd10da 0x1c0a600c9211146)) (q (w 0x228449b86ed0f4a 0xcbc26e872b0e66 0x300e22c89088e07 0x368260ac899055d) (w 0x1740af4c2b8a5a 0x226473d415f80ca 0x614619c82f0fda 0x3116441881b0316))))) (q (q (q (q (w 0x40433c8e1f1755 0xa2c10b816f0fda 0x38c402806f050e 0xa2c14887ed132e) (w 0x190c2eb4217905e 0x17744d5428b8852 0x51427088850b7a 0x28041778e1f0326)) (q (w 0x3741f587050f76 0xadc4e38295121e 0x1fb427e882f04d6 0x1094427842910ba) (w 0x2eae0dd882e828b 0x1c145d58c15105d 0x35c06f828f0512 0x2eae15b882e8513))) (q (q (w 0x2eac14a826b105d 0x5160a288730512 0x2d2144c3370b19 0x2eac40d458d812a) (w 0x11c02580b49757 0x2b6c5eb8c150f42 0xbbc29385910b26 0x33242ec87051402)) (q (w 0x2014417826b138e 0x85c5d5890f028a 0x516441881b188a 0x1cb210bc6430e59) (w 0x2b6e32185918a4e 0x5bc5d5c06f1d75 0x3aea60ac80517af 0xcc78d4c4582de)))) (q (q (q (w 0x31562a784f298a3 0x351c4174c618a4e 0x121c1dc8a2698cb 0x225644a8c649913) (w 0x10d264ac3db16e1 0x30e461b856718da 0x24dc0e38d5102be 0x369444c4c3989ba)) (q (w 0x20bc15c81b31ce6 0x1fb44278c3910e6 0x3cc3824c398a5a 0xbc5b84c6d81da) (w 0x20ba5b8c3db0066 0x21a461c842514ce 0xc241868229048a 0x19ec47486d1144a))) (q (q (w 0x1b0436189210e62 0x305444a8c650d76 0x5140ea8883028a 0x63c0c48c3283ab) (w 0x220c0a28c1503aa 0x117c23588be828b 0x32b20eac4d309ae 0x304c20e84390756)) (q (w 0xec420c489587b6 0x2f432748bf8a22 0x34260ac05d00ca 0x3adc6064c338b6a) (w 0x11e42338008981b 0x26e619b89b89873 0x2ea477c3db11dd 0x20d20a0c0b50282)))))) (q (q (q (q (q (w 0x11ac7434c6585de 0x32961068770993f 0x2d12607c3df181d 0x35c4194cab8d5e) (w 0x265a419c2b50fda 0x20cc15a87ed1132 0x206c0c2818b1036 0x19840b788050502)) (q (w 0x19f44f585c50ece 0x20bc0a285c50ece 0x20ce0d08ddc828b 0xc7a4cbc4571ad5) (w 0x125468c4cb786e2 0xf1432184ce9987 0x28b626f8a2c99a3 0xfe266ec4a91959))) (q (q (w 0x149c5294cf388ce 0x347e24f87109a23 0x162a5acc63b16b1 0x18e44e584270b66) (w 0x18e62e288168b17 0x11fa497c721125e 0x37ca690c35d06ce 0x34b621c83a50702)) (q (w 0x336a476c8ed0981 0xf1c6f94cdb8642 0x149c4da43c7879a 0x9da69fc8190c62) (w 0x37cc1668cc701da 0x138423b84650b7a 0x17a415e85250606 0x20643188aeb136a)))) (q (q (q (w 0x9de69f83db084a 0xa8c2de85090839 0x26d42f48277053a 0x109440c863115d6) (w 0xc0a13bcd3f07b6 0x3aac2538df308ee 0xf6c69f82771996 0x206431885e9084a)) (q (w 0x38c4cf880684ef 0x204441c84dd0de6 0x39bc40482ed0086 0x29d475584810abe) (w 0x206431887c31996 0x9de40782771016 0x39ba14ec7c305f5 0x2064318829d1bce))) (q (q (w 0xc04403427784ee 0x8c61188276853b 0x3aac29389831531 0x17a4118847b1cde) (w 0x8c613b88190c62 0x14bc2c5852d0579 0xa8e474873284ef 0xbb217dcc871031)) (q (w 0x201c40c82fb1b12 0x33c42258b3885db 0x8c440d84890c7a 0x8c640c81230fde) (w 0xbb411882b9100d 0x10942968a528463 0x2064118880b05db 0x1bbc33e8c4685f7))))) (q (q (q (q (w 0xf0403583550a13 0x14be5d0857a86ab 0x162e1e08a49188d 0x2732399c0f51a65) (w 0x202660980f301da 0x2fb44c1c00301c1 0x10746638bd50686 0x201a4cfc3db084a)) (q (w 0x1da44cf89cd81ea 0x109477d8d110c7a 0x267e40c82311016 0x202a524c0f50579) (w 0x304e1188a99884a 0x19e2699c8191a22 0x23fc0818af314ae 0xfdc6508303062e))) (q (q (w 0x1bc15e83db08f6 0x267c17d87ef0f86 0x304c62f863d1a66 0x8c640c82311016) (w 0xbee26e8cd30a09 0xc0e1e283cb1be5 0xaf407b80ef0ea5 0x2b7440588ef15f2)) (q (w 0x20340e381230852 0x23be27188190462 0x23bc3f7852d11e9 0x23be118880d1032) (w 0x8c44068cf51031 0x174a118c8ef101e 0x118c26948ef8a4e 0x127c0aa8a791aea)))) (q (q (q (w 0x3846f08bd488c7 0xf6c5fa8ca113ca 0x2bec3c5499f8896 0x1fbc661824f0606) (w 0x1b6415c80f5061a 0x267c5648779100e 0x8c413b881b08c6 0x118e19e8c9a84ef)) (q (w 0x37ca4cfca9d18e5 0x251c6f94a57821a 0x106c22185bc928f 0x16f2063c0c3018e) (w 0xfec21e88950196 0x137c1ed80c707f2 0x32b42a78de2818f 0x44461984488197))) (q (q (w 0xfcc1f78cad0952 0x3543d4411187b6 0x17ec225845707fa 0x17142ef875d1146) (w 0x37a427988190a86 0x225650b85768893 0x2f1c1fc8ca11c5d 0x26e44a3845f1986)) (q (w 0x14063494787b6 0x44607681109373 0x138c211880d0892 0x225440d828909fa) (w 0x6d45e5875307b6 0x1f0c26f851b1bee 0x20346568448942f 0x138c50b8947018e))))))) (w 0x225440d828909fa 0x6d45e5875307b6 0x1f0c26f851b1bee 0x36b))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,387322213545590788),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(17,7674764365205163180177),(26,59243416400319521383055493),(29,13209129821303330324487),(33,139103724535895),(45,25502392427),(47,1477228511097069575),(59,11275468937),(60,125358822563987),(71,828762947890700311),(73,1216014784571498502),(81,113260906021007),(96,16979533911),(99,571997517233665424536315781252),(100,93091199058786144848232452),(101,1040457422635385037),(102,8781695141208258961583),(103,1121523314164293729),(105,118209647976595),(136,8449586185089440063635),(144,8191349768708831756430),(145,139103523110999),(149,235303877705781),(156,8228238752157111845004),(157,9445881522749135315064),(159,8228238735114278961292),(160,8228184702363708260488),(161,563003285842878486),(162,17047003262),(166,34730280319139297086324912641604296846),(174,115465033918161135642271766),(175,15237474529527617355785),(176,3375295),(177,1585336894333091927),(178,950360688592978068),(182,139103590449315),(186,13909308957866978517030),(190,436900843653201937),(192,10773132750418941878276),(193,589329584920765330977520648340),(202,2891784),(204,810742502202318980),(205,1026915284316102788),(206,1026919682362613892),(207,1026919682631049348),(211,1324083581899038726),(212,89471357796387604540751878),(218,69823915659903481087467572),(222,210015244632123),(223,1824111783464550406),(224,1035923583082487942),(225,1035927981128999046),(226,1035927981531652230),(228,31133455853815995061370920),(229,140203706269883),(230,139103724937380),(232,8377207150223629689048501349703702),(234,77379738971042150021128352),(236,70124486754712069675851909),(237,876630),(238,208915733127276),(248,208923115102330),(249,4649056922773817245740),(251,138550814466100),(253,32038674262801896899411984),(256,126457663250575),(257,9445881507354093748432),(258,180325276221481),(259,102266259734690),(264,71335183677961894102442152),(266,574473999819390235344433184790),(267,16712007905),(272,567044850418962585529831628948),(280,136901278269492),(283,860289795288826018),(286,8818507533770757832839),(293,940923894979775973805952999432),(297,837766848812695697),(304,55528894365737),(308,32038858743756181790359570),(315,633900564048393440313203916852),(321,3221405704),(322,3375112),(324,1044962122512654543),(325,16711950520),(334,140200551809076),(336,122602056810537),(337,2924897),(339,1031445275443699845),(353,9298127387684947132540),(355,125356539813929),(356,222669895254022),(359,1153061707239088283),(361,124258908332187),(362,233650919079944),(366,1139514621251829917),(372,138551150149788),(373,9445746397715938082976),(374,139104932782249),(378,63477776516427268253771071064493113388),(380,1148522920622260386),(381,3800484181234002763814),(385,1013429776953016372),(391,887298196832829572),(392,896305396087570564),(393,950348591616016516),(394,124804368744580),(403,125358017388676),(408,6308945927),(410,1860047126156468231),(413,1040435979809603719),(415,126458200178887),(416,31133566489221897969254408),(417,126457663250566),(418,1157563659410440288),(420,139103053660188),(426,6510116881),(427,1576329145255452749),(428,981897982156013608),(429,1837526928123871308),(431,923326993851793540),(433,1585447395251560456),(434,932334193106534532),(436,1787976886391980036),(437,986377388634980484),(438,119860593524899),(449,314468809833471633321831546924),(453,9445881522749269713084),(461,68629144009654251201440942259461283910),(464,128452427041132916653998094),(479,1585335794821341201),(481,1153061707439792191),(483,8302016732799110881332),(499,1445725307562475582),(513,60819442221790031839121580345612943430),(514,31133418915285803584520215),(518,1540298698364862486),(523,14966907031),(537,15237452008780970213426),(538,38085775467805539186163720),(546,42207532655818064223487422742362464392),(557,32947139726638968994381852),(560,17114554525),(561,1040450275608289415),(569,855784546461073543),(574,1153060606586618013),(584,70124449861227770748911780),(585,38085074455495893823635532),(587,140204444541144),(612,123709488234653),(614,13135667103081949831245),(616,14811038588914363713847305),(618,139103723774005),(624,15436906723),(632,139100570427549),(641,633896634412146261481529671855),(644,2695185),(645,140204444541154),(646,572025878663102551),(652,123709958054086),(663,628945781760990156851004973196),(664,1711436585126060123),(668,64986515123335055805341793),(669,224855966539780),(670,208915598770235),(671,3121273),(672,123709958054071),(676,1639370194458083372),(677,1639378441399271468),(685,71637304344289428509073540),(686,623993719446414914264226988204),(690,945896811412547758550583722047),(691,1648386740299874350),(699,631419546256495266526410383522),(700,140204511453359),(701,1144045712428351662),(702,633902378470289132129839653026),(708,1540287703718486023),(709,6510313489),(710,7674638247921580048519),(712,140754200338657),(714,53332622934064),(727,3948067158065498464297),(731,124809335308436),(742,66525822763016),(744,108211478892374324280942662),(753,1819524075560099884),(755,1026920227353051177),(762,1144052860663316666),(768,14020088513049668583501),(770,837766849148240017),(771,9335083947121561804964),(772,9445872497405791338684),(783,7748727289405614060789395989651518),(784,801727055402270867),(785,1157563659545428159),(796,206724830494772),(799,1031425481885761669),(803,178671847522308),(804,162730472685604),(805,216055242866692),(806,210564866326636),(807,218254266122244),(808,1751958533056086060),(809,222652312633348),(810,224851335888900),(811,7748447747163028619411),(812,9371909852130196578344),(813,12282208403),(814,8117553784115428565140),(815,8375677594009993519254),(816,3547445),(817,34088417640484),(819,3318031),(820,3481873),(821,3547409),(822,3252503),(823,9408654724793481052317),(824,1256562576193077324),(827,137454121574547),(829,3514649),(830,3547417),(831,3318043),(832,3350811),(833,3416349),(834,414360306131902490),(835,3514653),(836,3547421),(837,3252517),(838,188022797295635),(839,3350821),(841,3252519),(843,3350823),(846,122060287959190),(847,1333121018595975206),(849,3547433),(850,1769972931565568044),(851,1751958535203831884),(852,1783483730447679532),(853,1769972933713313868),(854,1819512527466643500),(855,1842030525603495980),(856,229256563998828),(858,70126220951341721758015622),(859,3350833),(860,37480611536681379444654108),(862,235851754471441),(863,53332488298513),(866,53332488618032),(867,123709488013469),(868,633902377621617324592161013894),(869,3350847),(870,136351858475049),(876,3547457),(877,3252549),(879,3285317),(880,38387305919409498479910956),(884,436899746759098436),(885,3481929),(886,3514697),(888,1824016129241759820),(889,33249260510085932839911446),(890,21475172369),(891,3318109),(892,80273342496875),(893,756685010740740136),(894,1026900988382969956),(895,1134987379439861884),(896,32040076400018327283007504),(897,13171439194921415016454),(898,1143994578694602878),(899,76169374120719644240347284),(900,3449175),(902,1544804499565822014),(904,549710667369995814319500083332),(906,963850593599782998),(907,38085074460002242498510924),(908,100065357119620),(914,1720480069539602523),(915,1035908187637710950),(918,140754200363233),(919,3449189),(920,3481957),(921,8523364137141049639081),(922,1139547610426417249),(923,7674566190327542120583),(925,3449191),(926,3481959),(930,37480722140559335242121220),(934,1008886589873487968),(937,810728206269186100),(938,14093884498192559104071),(939,657604719426961424),(940,1040432681274671254),(943,3121529),(944,1139534415280095380),(945,574474002033404895991241785510),(948,140754468692184),(949,544994935452770372),(951,1153058409375260853),(952,991280),(954,13909844948905871671304),(957,8120877109),(958,13135468944696331903017),(963,9371761222899616219262),(967,93091199058786144848519174),(973,1612380483202375750),(977,1237113),(978,180326685523973),(982,15385971721688897200169),(990,1153060607593250989),(992,307041169708493862060008505372),(994,1139538264174731440),(996,1117012568181407864),(997,8560329705973257527465),(998,139103322169492),(1000,124834577955048839111696463),(1002,9224227824150620070045),(1004,9445746396066469306528),(1005,18790670343),(1006,16778936483),(1007,7342659925882862485639),(1008,2629769),(1009,139102717714579),(1011,193529013477473),(1013,1121523865061089449),(1017,9445804950009323200717),(1023,4259875223271516416372839541255017314180726800),(1028,8523395679932774629508),(1034,1711436584052203597),(1038,9408969982265559056532),(1044,32947139744644019507281964),(1048,68727597662261),(1049,855784546460033047),(1050,991294),(1051,175930383654953),(1052,1035926876180766772),(1053,1116972980930379896),(1054,14648255077280829849604),(1055,139102583545977),(1060,2535563673064669888497507639869484),(1067,193522435891277),(1073,262472608100405040758483435564),(1078,1612345298024652847),(1083,139103590686889),(1085,153937466695687),(1087,140204712927415),(1091,1540287703718486098),(1092,12618036870511105556559),(1093,1333121018596024361),(1094,2891798),(1095,6493974569610130817159),(1096,828761848849604741),(1097,855785096552554646),(1099,1720444885033271358),(1100,1144014920800567422),(1101,3416421),(1102,51682885550102),(1103,423386198426435592),(1104,3383639),(1105,3416445),(1106,563017030140936284),(1107,71335183677961894102368397),(1108,4612235513113774637133),(1109,1071984270166614182),(1110,1477240606530576454),(1111,6308945939),(1112,1013432525396541492),(1113,51682885410838),(1114,62870636653085369849487502),(1115,138003475005588),(1116,9445872506202152960148),(1117,11275468921),(1118,3383679),(1119,574474002033400409435856822470),(1120,20670210101),(1121,981885336094474395),(1122,1067452076055625780),(1123,1612349146651205702),(1124,2892061),(1125,572025880273862718),(1126,3121200),(1127,837766849014022289),(1128,118761685811348),(1129,140204712886460),(1130,1711543788650594349),(1131,4686022494356415168604),(1132,210562987049040),(1133,9445881510652762488994),(1134,3121461),(1135,470472832268456805746699124823),(1136,1148519072331514006),(1137,1148519072331612310),(1138,1139538264443338948),(1139,563016481123377220),(1140,3514721),(1141,1724939137335443543),(1142,436900846270488598),(1143,140754200338648),(1144,123625283092460846325055492),(1145,9445746397716005191887),(1146,139104932921569),(1147,2892085),(1148,1477288986585784361),(1149,1540300898462031959),(1150,9408884439714182652111),(1151,7932987261437885997188),(1152,24741763383304),(1153,1122425),(1154,7261672128610333088752618955194444),(1155,564567155771003225575670390932),(1156,32039854985043497118449708),(1157,9408839381174900383916),(1158,828762948495523990),(1159,103366442524819),(1160,999901933895573646),(1161,120960776331412),(1162,1603450798913003525),(1163,1153060607526084765),(1164,119697677108564914904727598),(1165,68727665008732),(1166,881501563282706316697627066372),(1167,105015844151461),(1168,3416373),(1169,1153060607593390268),(1170,828762948495548566),(1171,7010591510958125162646),(1172,3137857),(1173,115465033918169381509677135),(1174,1153058409375244457),(1175,194080446775348),(1176,1148541614803321039),(1177,139103322169540),(1178,8120680496),(1179,3383655),(1180,140203236565127),(1181,1720444883154198590),(1182,9445872507302470000848),(1183,162730942472228),(1184,9335052421375286984858),(1185,77380587521269540660576461),(1186,9445804950007913750725),(1188,6641535013599545688116),(1189,1279091020159754252),(1190,9445804950005766004901),(1191,1153052362061488304),(1192,37783433305389451108974621),(1193,990895282853224595),(1194,1450105),(1195,8560320675683117465733),(1196,3375166),(1197,69827377725502),(1198,2629929),(1199,1017933926403367090),(1200,136904768676024),(1201,162730942472230),(1202,1652879343401680972),(1203,33551602663466231273193518),(1204,125358352932996),(1205,1022615853111144877463259627542),(1206,3449161),(1207,9298010288047657279635),(1208,436899746759098376),(1209,436900846270726152),(1210,140754200305848),(1211,1153061709319880926),(1212,262474420308376188456381071364),(1213,1139514621721690274),(1214,3449129),(1215,136904298913976),(1216,936844940499099784),(1217,810733704834072711),(1218,563017030140919888),(1219,1603349094557589540),(1220,828762948898160788),(1221,12618144956902162448454),(1222,70124486732194071404748933),(1223,139102919516317),(1224,229256563753013),(1225,13134545706772720951337),(1226,4686022487209388245054),(1227,563016480384589841),(1228,1121498024188903464),(1229,1126024165750956215),(1230,3121495),(1231,633902378322665666335762530401),(1232,1121523316177813670),(1233,3579091739247999860806),(1234,1711437685778645084),(1235,2891838),(1236,53332622934078),(1237,563017030140674077),(1238,4161183794),(1239,77380034150470326601253037),(1240,3121509),(1241,1153052362061512877),(1242,140754200363223),(1243,77380550686333686760734924),(1244,69823915677937673893593235),(1245,1148555905367113890),(1246,68727664902206),(1247,4686036005155699957847),(1248,8191210138978240086161),(1249,123315045764145496264917068),(1250,436900846270726185),(1251,1121499673590669445),(1252,194072191664181),(1253,1153061709118447799),(1254,118209580818484),(1255,3407889),(1256,507926),(1257,14093884498193632993367),(1258,76473265944715673285705885),(1259,3448840),(1260,5369282568),(1261,7748194937404919201578057411706924),(1262,120411020517526),(1263,180325276237865),(1264,18791718920),(1265,238046213783557),(1266,136904701649112),(1267,75868175800576053846638739),(1268,77380550686333686760472748),(1269,2293801),(1270,8120836165),(1271,93091199274981467554693143),(1272,549700692219197857197966205078),(1273,1017933926738911410),(1274,180324605132841),(1275,115457101795687044351639596),(1276,121504424468533),(1277,1116994424695840936),(1278,2293911),(1279,14020088513049064480837),(1280,1121500773102297223),(1281,1148544913740587177),(1282,846777897297813668),(1283,544958097450631176),(1284,38387490413869084560539692),(1285,1044961022799282309),(1286,70126220951326327857029282),(1287,628949711434256938917141545136),(1288,1121496924677243028),(1289,436899746759081992),(1290,1044961022798503973),(1292,1157562005512503348),(1293,14021128846213328445508),(1294,1783483732595425356),(1295,851279847053607069),(1296,68726725247024),(1297,1143993478645817425),(1298,141303955308668),(1299,3579091736498750930966),(1300,2695176),(1301,9224371956933029675165),(1302,1121523316177797284),(1303,2293897),(1304,1139538264443338916),(1305,2531609),(1306,3984951637365066612804),(1307,1860043277261791270),(1308,92370050818182),(1309,828761849185280148),(1310,43985162911752),(1311,127006881996969),(1312,1121499673590669476),(1313,279249567927681041),(1314,563003286044000285),(1315,11275468809),(1316,968375636791197847),(1317,53332488617992),(1318,1121500773102297238),(1319,436900845599203336),(1320,139104932921528),(1321,139104932921560),(1322,69825297104949),(1323,7600977391658902708276),(1324,38387158331941708250546180),(1325,3481897),(1326,127558852722851),(1327,3375145),(1328,9445746397715736682656),(1329,1022608598670481767612419940439),(1330,1148555359906676919),(1331,136903694672041),(1332,1148554806459539606),(1333,140204444541112),(1334,140203706245310),(1335,7047228249940882546696),(1336,3449113),(1337,2629913),(1338,1153061709319880894),(1339,117661570228358),(1340,9445746394417134690464),(1341,855785096552300595),(1342,5192923322692636696759908521181334),(1343,18790817814),(1344,7674624745369370738828),(1345,454892702778335240),(1346,860288146021359778),(1347,1022594089789736408351708528727),(1348,1121523316177961144),(1349,574461911225529116873083601029),(1350,1040432681274720431),(1351,69827377963100),(1352,544992186069606422),(1353,572025880273731646),(1354,123709958054038),(1355,175942530408493),(1356,1121515616307167284),(1357,1044962122310688903),(1359,1022420481855627428),(1360,628944875140655633598753669294),(1361,56630687735830),(1362,127008962560166),(1363,8523224525002509566087),(1364,549700692145365843807141281937),(1365,1135011021691650204),(1366,127558852591779),(1367,9408843898519966613556),(1368,1139528365549494324),(1369,828762948898250902),(1370,626473526762809314453939830934),(1371,1612349146651205670),(1372,9408852906269715611798),(1373,828762940978290711),(1374,75264081897717705106325636),(1375,8301827554674377588872),(1376,66497856797758229383905413),(1377,1612345298226036774),(1378,1612345298226176038),(1379,16778977443),(1380,208915733127260),(1381,180326148710470),(1382,136904097587350),(1383,140204712845475),(1384,1720444885033402430),(1385,9445881505702812680354),(1386,1130533264211607716),(1387,5192923327529778987905855465693365),(1388,9445881505701738938530),(1389,16711983329),(1390,139104932864184),(1391,1153060608666992797),(1392,17114554531),(1393,113949375732655659655233606),(1394,846777897163571333),(1395,3137544),(1396,1603372183831986244),(1397,140754200223928),(1398,129757943210147),(1399,13209345994085242626116),(1400,1139540462862303411),(1402,140204712960188),(1403,968371786755506323),(1404,139103322169477),(1406,1585336894333083677),(1407,77078171589914098054824056),(1408,69827176415294),(1409,1333121018059104261),(1410,108313439338637),(1411,140754468380829),(1412,169328750534692),(1413,990910679371653277),(1414,1139529467074879645),(1415,990910679371653253),(1416,1117015317564457080),(1417,62870636594536924620849285),(1418,262472003637472711597468532780),(1419,138003474841748),(1420,25503432811),(1421,68916889231285583149793437),(1422,208915598762076),(1423,208915598639163),(1424,1117010915222388856),(1425,1720444884831576111),(1426,1035951624051941510),(1427,9150431836806961201300),(1428,9408979010358152020125),(1429,972895731105652807),(1430,126457864577158),(1431,4575283472122610548780),(1432,4575283472122811891761),(1433,1842020079101992969),(1434,162730472669201),(1435,140204713033950),(1436,53332622934057),(1437,991273),(1438,14429741119),(1439,140204712902846),(1440,140202833797270),(1441,574474001590633498625774551209),(1442,1837528577726980174),(1443,1148536114761842854),(1444,108209708004949294739423255),(1445,1612464595372122159),(1446,18790817797),(1447,1261088169677340804),(1448,549710363957796167558135783569),(1449,1612345298024915023),(1450,991254),(1451,8120352776),(1452,9408884439714115485872),(1453,1603340847884836932),(1454,119696643221691613122904093),(1455,1139534415682830481),(1456,210015244607582),(1457,210015244501051),(1458,140202833838225),(1459,1612345298225651719),(1460,120960709066900),(1461,14094897809210108289103),(1462,1711436586065633325),(1463,21475876923),(1464,136903627415685),(1465,1477234009393643528),(1466,108312969494662),(1467,180326417072145),(1468,1148548761964495031),(1469,53332622835720),(1470,1026940575633997924),(1471,1126026915805282482),(1472,1148555359436914878),(1473,1860043276791988246),(1474,47832312872979),(1475,9297974246605583335548),(1476,1013430876867543236),(1477,3088713),(1478,1148545463832068262),(1479,14094897809208564785231),(1480,990910128676315293),(1481,968378385771675814),(1482,991240),(1483,124826276807624029391470596),(1484,140203236532407),(1485,76170591758970140002320532),(1486,63475837468670134038831197),(1487,1148557007630278818),(1488,932341890627543180),(1489,127008023109777),(1490,32947139744651717431099436),(1491,33551602663459632861003820),(1492,140204444491960),(1493,3557105700),(1494,1819512527466668073),(1495,1044962122311065775),(1496,140204712566957),(1497,1148548762098712766),(1498,29059178555),(1499,393257),(1500,1072113504749881067125931802632),(1501,279249567927812104),(1502,121504558719097),(1503,69827377741886),(1504,122060220711062),(1505,507912),(1506,436886548726816776),(1508,1616814808764809224),(1509,1044962122512277637),(1510,1026939476390346884),(1511,140202900938930),(1512,1153060608197230779),(1513,1585447395251576900),(1515,11073396777),(1516,1148554809681100897),(1517,1026922432013565992),(1518,9408974512256620175567),(1519,193520556679197),(1520,77380661366798129219485894),(1521,981897982156251301),(1522,563017030140936221),(1523,6715317473099811397726),(1524,8412706209390170570900),(1525,77380661294716892325626013),(1526,8412697201091672653972),(1527,14942434715138039472204),(1528,14610393321811267543116),(1529,22542538801174),(1530,136903963369620),(1531,140204444549335),(1532,1148536114828992690),(1533,9445872513348978147415),(1534,9408965499558397796542),(1535,1585335794821480477),(1536,1878069770264682532),(1537,2535563671855633374897740915769373),(1538,1130507972356784167),(1539,999917328869679127),(1540,99515802632220),(1541,896315842521899142),(1542,70126220951332925597876375),(1543,118760410620051),(1544,1144052860663341242),(1546,26643423241),(1547,1720444885033402462),(1548,53332622835753),(1549,574474000446768720772995268740),(1550,66498484090639526938181777),(1551,140754603188429),(1552,140204444549336),(1553,936844940499099788),(1554,140754603163823),(1555,6789217068525882196125),(1556,2621631),(1557,9187307303958666682504),(1558,193520556818511),(1559,66526963794000),(1560,1603350193599430733),(1562,130307430326404),(1563,13209454080476299665487),(1564,121509860581509),(1565,1612345298024800335),(1566,12102523333613684621382),(1567,7674638256168252850309),(1568,1040432681274720391),(1569,21475205137),(1570,11073396744),(1571,2293777),(1572,1148538315999994054),(1573,14093884496543895789647),(1574,1333122117302255623),(1575,193520556818449),(1576,120960775921797),(1577,1139548160517742812),(1578,1044961022799618244),(1579,1153060609606852828),(1580,3800466180030908203016),(1581,563003286044246099),(1582,131404995559591),(1583,139104932790456),(1584,1121522216464916676),(1585,8486475169637499846790),(1586,1564793),(1587,68915560935102388437680260),(1588,62870636653085369849487496),(1589,120960977502356),(1590,1144032512986611838),(1591,1044961022799421613),(1592,1153058409173934249),(1593,9187550532977523703905),(1594,3375225),(1595,129757876101284),(1596,140754200338616),(1597,140204444524728),(1598,1121526065091354820),(1599,824251100920053800),(1600,118761685827734),(1601,815243901531111464),(1602,9187519006128649724039),(1603,139104932896952),(1604,436896997912920086),(1605,1477237308465381417),(1606,1121527164602982497),(1607,1153058409308528824),(1608,846783026873813153361980653572),(1609,846850126905948734206199390216),(1610,136903627669652),(1611,1035925232349929606),(1612,1153060608667295932),(1613,972895730301067399),(1614,75264155698198201958285447),(1615,1153045214162165920),(1616,120960776290437),(1617,140204444541157),(1618,8121065517),(1619,1153061707239112879),(1620,8302034753247350751377),(1621,269902968603732939256145231916),(1622,125908712800453),(1623,8301967182757513920662),(1624,1153061709118496990),(1625,66525151657992),(1626,1153061707440578750),(1627,1459221260285812740),(1628,1153060606586691772),(1629,1153061708313141311),(1630,140754602811582),(1631,1139548160517439645),(1632,8523251547150365147271),(1633,1013430327178879126),(1634,23958298660),(1635,972895731106570390),(1636,1153058408301519029),(1637,1148557009912316094),(1638,118761350340756),(1639,3726683693039764258852),(1640,9187491980684071469263),(1642,140754200355032),(1643,1153058409308528856),(1644,34088082022438),(1645,1031448024223162516),(1646,1031446924644434117),(1647,59485103001838241747662088540269125636),(1648,32038674262799146375233540),(1649,999917878962176135),(1650,999917878962151559),(1651,136904097587335),(1652,7969961829221199323271),(1653,8560050449808729710601),(1654,999917328870719623),(1655,136904768757975),(1656,9445872513349582553256),(1657,986407079744086164),(1658,139104932896993),(1659,139104127328388),(1660,18790662161),(1661,8191322758109539254407),(1662,8191286718314249896071),(1663,77380661308244735987212496),(1664,9445881513402213130448),(1665,9445804952206936891567),(1666,9408852908469007302810),(1667,871548175553122928988525305935),(1668,999919528296767623),(1669,1121523315305283753),(1670,4685968444013859700798),(1671,7563957791726800871560),(1672,139104932896984),(1673,1117020816129425449),(1674,9445881511201579065520),(1675,69521425955105635693084806),(1676,999919528296767638),(1677,70126147096801536703266948),(1678,1148518522240155798),(1679,557138307605708095968894828676),(1680,1135030266232430748),(1681,140204712960220),(1682,1648386740299874343),(1683,140204444549304),(1684,121504155836510),(1685,126457663250599),(1686,1004424226965717044),(1687,65894242622850078675615876),(1688,9445872497403442348194),(1690,139104932913336),(1691,21475205161),(1692,1333121018059104264),(1693,32040297616812779986280454),(1694,169331569106989),(1696,188023401275411),(1697,8560320698775277699221),(1698,9408654726442077364369),(1699,140754199961769),(1700,75264081708555524902273188),(1701,1612349146651181143),(1702,71335183677961894102401192),(1703,8707903660211597377704),(1704,1612349146651205719),(1705,108209708004949294739423238),(1706,1040457421293019305),(1707,1121496924677243037),(1708,99516138307731),(1709,8412634140247971733645),(1710,77380587633858430155210914),(1711,8560068465856640852101),(1714,1324083581899038729),(1716,1540287703248683030),(1717,66526963793937),(1719,1148555359436914863),(1720,1148557009912447198),(1722,9445746397714998100125),(1724,1720444884026613847),(1725,314468810017979606455237853228),(1726,20670013493),(1727,1022608598670481769261687382103),(1728,193520556818509),(1729,1022421581300023446),(1730,6198813155830516449320),(1731,1121522215793647785),(1732,139104932520105),(1734,1071983720276615337),(1735,8412679160296561352741),(1736,1134986279256858705),(1737,628944875140655635248625090734),(1738,1071984268623061157),(1739,124830114095224165166227543),(1740,1008926177124515936),(1741,7342659926432953974919),(1742,999917878961954963),(1743,1585326998728343629),(1745,8560329705973257527431),(1746,8560118009301034123397),(1747,1153060608667254963),(1748,124809201172684),(1749,103915929854108),(1750,14610298741271156154444),(1751,945896818533013499996260646974),(1752,77078245444448234050519202),(1754,990907379897245829),(1757,10920927384338698674184),(1758,732891332378140449311146688516),(1759,1040453574143393927),(1760,1121522765952377038),(1761,1477225213166403592),(1762,169328347815977),(1763,15053115188926749458508),(1765,7305658333200229924999),(1766,140203236565190),(1767,2576175538225075449395465706487852),(1768,15237582618667923464254),(1769,262474420123940274566078980100),(1771,1477224662940442631),(1775,139103120875677),(1776,810733704968315012),(1777,129757876101316),(1778,6641575533349660557364),(1779,140204713124047),(1780,9334935305786890158132),(1781,855785096552431751),(1782,119860593524918),(1783,633900261816956552704962044024),(1784,1035947774888738918),(1785,981897982156111924),(1786,1044961022799356068),(1788,125909249401001),(1789,828762948898046100),(1790,125907236135081),(1791,140754602934447),(1793,140200551743650),(1794,169333045501988),(1795,633902378433319108630298624204),(1800,1603338098971279396),(1801,6494042131851214160008),(1802,38085074460002242699837516),(1805,76472675441733133644497041),(1806,1031427681043259561),(1807,105015642783906),(1808,108209708004950944006864902),(1812,1819630179841818665),(1813,1040432131384615062),(1814,8523251547150365376681),(1818,1008906931979452512),(1819,8120541221),(1822,1387168612171005997),(1823,9445746397716005118112),(1824,9335183030162929942732),(1825,1720550988039798831),(1826,9187518997881305768086),(1828,1116993323036344440),(1829,75264155684703894810968198),(1830,1121522215793655977),(1831,1148555360644874430),(1832,828762948696924326),(1833,77380661434337277001351325),(1834,12618144956902162350131),(1835,1153058409308151977),(1836,136349106503689),(1837,1044962122311000230),(1838,9445746396616224669841),(1839,1117016417612955768),(1840,1139534415548506272),(1841,1148554259388268664),(1842,1139548160047980764),(1843,1139536614974202025),(1844,1720444885033271343),(1846,6789217066326523355284),(1847,1139532215585505332),(1848,1153061706232332450),(1849,75264155630643656852258966),(1850,38387453520385335926317078),(1852,75264155684703895750516887),(1853,9187302802008508219542),(1854,60150848751903525773131908),(1855,108202661326193491427246103),(1856,1135007721545826428),(1857,5152286701149666038394332898271368),(1858,824256600089084054),(1860,8117553768722064375948),(1861,1121497474499854438),(1862,1044936280432255139),(1863,1477219165248200709),(1864,7674777876553801015432),(1865,945892580172179107348673708076),(1866,153943708860468),(1867,1540282755714834454),(1868,70126220757663846895992982),(1871,1477234008789229576),(1872,140202699489462),(1873,15238397770200477524021),(1874,6493961058811382956168),(1876,136904834859108),(1878,8818399452329718177942),(1880,29058572324),(1881,837764099563708551),(1885,3557064712),(1886,9445872497402972487837),(1887,139102919524548),(1888,626464158805255456488487624849),(1893,9408978992213727133853),(1895,945824577910272770929064509484),(1897,67102135271651103980306574),(1898,26391030824977),(1899,9408843893572164190248),(1900,314468810091780096298945339436),(1902,262470492037476325645896499244),(1906,8781695141208057848015),(1907,1481744757457436759),(1909,1130507972356915350),(1912,1603336999258103813),(1914,8707908163813708112089),(1915,77379554490089513927573649),(1917,139104932913368),(1918,1139532215585407016),(1919,1022421581367271574),(1921,9224371956933029675195),(1925,127558852305022),(1927,27984830500),(1928,55528894308360),(1929,6778429481),(1930,229254952820777),(1931,11363671786494479417350),(1934,8560320698775479451781),(1936,137454121869490),(1942,222652312657926),(1943,8117414157133615865989),(1944,8191286718314249896081),(1946,8707908163813372534948),(1948,140204443983974),(1951,9445881521098727366875),(1953,140754602811567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733144 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37cc088c1111371 0x35340cc854f09ee 0x146c14484df0f86 0x32b2002c005036a) (w 0x142a884f30222 0x146c14484df0f86 0x73c50a8350800b 0x1d9c3b286a30dda)) (q (w 0x684194806f0b92 0x138c40d8de51b9a 0x44628d84df09fa 0x664225802f07f9) (w 0x20642a18551134a 0x138c6f48de309ee 0x112628d84df09fa 0xcf455281bb100d))) (q (q (w 0x228c22483250ea6 0x141ed85c90eba 0x160da87ef0222 0x4466248d090685) (w 0x107a0dac0ed0ea5 0x1bb41a8832913c2 0x17243b387650cfa 0x1082224c06f062e)) (q (w 0x251e403889581ea 0x97c1e4859b075a 0x1d943768b770f16 0xf6c43b880d0b92) (w 0x21de29484af062e 0x26e6032805d0c9d 0x203422583b7185d 0x373449c8a76942b)))) (q (q (q (w 0x2a7604a8148942f 0x285650a845f0605 0x203213bc2770bad 0x175e406830308be) (w 0xbbc22589a70985 0xedc696843d0c56 0x109440b443d8bae 0x273468c49a7942a)) (q (w 0x2b224d3cd2d134e 0x12fc38f88a30896 0xedc4d3880b0912 0x10f440d85d70896) (w 0x10f650a88170462 0x106621283db0831 0x20e426e815f06a5 0x31c472b880f1022))) (q (q (w 0x25b474a8807038e 0x1ca438e87210cfa 0xe8c20c880b0986 0x112c1db843d1be6) (w 0x205c2eb83811a5a 0x19f474a443d942a 0x17fa25fc4c30e52 0x228c4b8815f0b46)) (q (w 0x20e4261871d0e3e 0x12fc0e389a79022 0x285440b82310bae 0x2862579c3b70896) (w 0x201c25f8af31afe 0xedc22584c30e3a 0x285440b85cb0bae 0x222448444bf887a))))) (q (q (q (q (w 0xea40908d208b97 0x544057814a8243 0x4846f983d3087e 0x206c244889705de) (w 0x34b453f80e30c6e 0x10f425b85f70702 0x1c7445e87290cfa 0x175c1db844b0986)) (q (w 0x2be50a88170462 0x1fbc15c8d0b134d 0x112c1db84bf015e 0x285440b82310bae) (w 0x273456640af900e 0x285440b8d2d0243 0x30f2057c0af1016 0x12546e0443d8db6))) (q (q (w 0x2abc658443f86ce 0x18442bf860e897f 0x12a42578df28baf 0x2736258881a934f) (w 0x28562b784ad166d 0x1872144c51b0511 0xe641a645658aca 0xe6624583b90c32)) (q (w 0x2d42181c303099d 0xee425d4a1982a6 0x38dc2774aaf8916 0x17043ae889b194a) (w 0x2bee0398b1295e7 0x2c4e26b80af09a5 0x201a59bc33d0839 0x231443b4b519936)))) (q (q (q (w 0x9cc07782ae90ef 0x221c1b48a1c918b 0x25ca1b4c4890ac2 0x107420d83290902) (w 0x2f56236860e978f 0x26d4566852d1491 0x11347674a4995d6 0x296c3948d39097a)) (q (w 0x19cc33c867d117a 0x1bc08185df1152 0x149c40887ef101e 0x26d41188cd50a5a) (w 0x29242408277101a 0x54c674873684ef 0xc9c3a9838901e6 0x32845fa83f701aa))) (q (q (w 0x1e2c3d483b70896 0x313c5ff84c1097a 0x2034240823107b6 0x201c5338e949493) (w 0x2924609c7290cfa 0x2522524c2770c86 0x2924090494981b6 0x2b3406183109493)) (q (w 0x1fba619c41919ce 0x12f2624c80714ce 0x25246904c139826 0x304c2408ce71b82) (w 0x190c40682310bee 0xc42669c44b04ee 0x10646738acd01da 0xfec19289a70f86)))))) (q (q (q (q (q (w 0x29241ed8cd3199a 0x30cc19089a699a7 0x334c6508bf507ee 0x29261ed87c31492) (w 0xf6c669c0f3166d 0x1ea422b8c1299d3 0x20341188ce91292 0x120452482770c86)) (q (w 0x269c09042778242 0x9de1ed8277199a 0x120413b8d29102d 0x126c2358df29493) (w 0x10e621c8a49101a 0x2bda0dac0f30369 0x10e4489410f821e 0x206443b8e6e8873))) (q (q (w 0x14a4507487789c6 0x150c2fb861504be 0x1fbc3c58877134a 0x9dc40b844916ee) (w 0x2034057844b062e 0x2d6c5798b2e815f 0x2bf41dd8ba31022 0x11ec73787a9185e)) (q (w 0x2abc3c58a8f1032 0x112c057880f16ee 0x1bb43ae88a31136 0x20342e1876511d2) (w 0xc5c13b88170872 0xf6c1fd83db07f2 0x10e65478818815f 0xf6c13b88170ec2)))) (q (q (q (w 0xf6c1fc80af0896 0x112c23b8438815f 0x1cda21cc277102e 0x25245a881530092) (w 0x28bc0a04449815e 0x2cec38887ef04be 0x1e2c22480e10016 0x1d9433e86ed16ee)) (q (w 0xdfc1c485c10ece 0x20341fb8ca1062e 0x9dc40b83db0f86 0x112621c835d015e) (w 0xc4070800b1a3d 0xfdc08b835d0f86 0xf6c2248439015e 0x1e2c1e384c88063))) (q (q (w 0x17043b3867d188e 0xc43d483610892 0x205a018c277102e 0x38c13b80af96aa) (w 0x119c51540318062 0x10e60058982878f 0x205c5aa80e30d39 0xc601889a704ee)) (q (w 0xca413bc3db128d 0x17243b286ed069a 0x11260188425102e 0x94c29181b303cd) (w 0xcdc6f989410226 0x3840178e211022 0x2f4403889516d2 0x193c3c58819063e))))) (q (q (q (q (w 0x112c22b86930db6 0x15c0358065068e 0x13043f7803917e2 0x2d545ef8103185e) (w 0x1f0c40981171676 0x24dc3b3867d07b6 0x17243b288e90eb6 0x108c4068425102e)) (q (w 0xbe22483170062 0x9da129c4671d11 0x37cc04d80b30746 0x1e2c0a9805704a6) (w 0xc7e01787a900d6 0x4243a9833904ed 0x6d40a9809b0292 0x1326035878b00fe))) (q (q (w 0x13246f9846716d1 0x1ea42248317063e 0x295c0a4431f805e 0x9dc07980950672) (w 0x1e2c0a9831f1292 0x40c01787a900d6 0x205c2e487670cfa 0x2ca017c031084a)) (q (w 0x6d407f807f00ae 0x1812059c15301c6 0x1d4c03f8c3f1846 0x1084084810b0672) (w 0x1f0c04d80b30292 0x17243b3867d07b6 0x54c0188425102e 0x54c0598148836b)))) (q (q (q (w 0x81c04282528167 0x2cc04a80991292 0x37cc08683c70be6 0xf6c3e18153036a) (w 0x205c2e487670cfa 0xf043c583b7084a 0xc4211880d005e 0x148c6af8e988167)) (q (w 0x1d4c1a181498366 0x6d63e180950136 0x6d405a807b0231 0x2f405f8807112a) (w 0x15c032825f0c9e 0x28743f780e30072 0x2bf459d8b550206 0xf6c40980b30f52))) (q (q (w 0x23a43b386890cfa 0x109440b85c90eca 0x1e2c1dc83bb076e 0x108c406802f0782) (w 0x2fc45ae402f8062 0x10945ca88168167 0x2fc44dc81b58062 0xc4211880d1026)) (q (w 0x24ba18fc02f06de 0x2d741e3c031084a 0x6d4409831f1372 0xc7e0188423101a) (w 0xdbc40983c70165 0xc4211880d005e 0xd0c21c8b688167 0x109440b80050642))))))) (q (q (q (q (q (q (w 0x2062002c47706ba 0xc840028b69177a 0xd0c7108439101e 0xc421288171022) (w 0x16194811706ba 0x1419e81490ea5 0x38c49b8807112a 0x1a4c2e48b550eb6)) (q (w 0x17418f80bd0166 0x1f0c59d87ef036a 0xc4212881707b6 0xc8c5b44005805e) (w 0x54c09681090ea6 0xcf44a4808708f2 0x2ce01780050f52 0x1240a983cf0e6d))) (q (q (w 0x21c1ae80b30686 0x9dc01780050f52 0x1e2c03581b4800b 0x197c2794005800a) (w 0xbe2948cad09f6 0xbc40789ed15e5 0x1fbc0ee88190aa6 0x276c186820d175a)) (q (w 0x228c3b386d90de2 0x201c25784a90eba 0x17243ad88bd16c6 0xee441a82f305de) (w 0x120420989a706de 0x205c211880d000a 0xbe4098031084a 0x154c6118ec10719)))) (q (q (q (w 0x1ea440c8153010e 0x112c3e18afd089a 0xf1c627878b005e 0xedc00289a70902) (w 0x12f40188423101a 0x12040188423101a 0xf1c2608005078e 0x108c40680050902)) (q (w 0xc945b440058062 0xc600289cc805f 0x25da059c633183d 0x17a43158d5d047e) (w 0x14059881a825b 0x30cc5fa41499032 0x6d61ed84251942 0x206c211863b0605))) (q (q (w 0x9de018844b000a 0xf3c043804d0169 0x15c3c5825f0842 0x2e5462387ef01c6) (w 0x1ea44a48b3b16aa 0x17243b3867d08ae 0xf6c1b08277101a 0xc40da88170292)) (q (w 0x1fba181c7c30896 0x1344fa80b504be 0xf6c67683290092 0xc7e0188b770f16) (w 0x26e40808c0706a1 0xc7c3a980bd078f 0xe241bf8bd3143a 0xc0c5b483170646))))) (q (q (q (q (w 0x1d9433e86ed11d2 0x203422685c90ece 0xdbc1ed881304ee 0xc40da881706c2) (w 0x5260a487c30896 0xc0e19c84611be5 0x33b40a480051036 0x2bea18fc03107b6)) (q (w 0x1fbc1db825f02a6 0x112619489f5069a 0x11840a98ba11be5 0x38c53f87ef04be) (w 0x2ddc3c584490842 0x2da418b8327005a 0x524002881b07b6 0x1d9437687670cfa))) (q (q (w 0xc40da88170b92 0x252427187c30896 0x4b2016c80d063e 0xf1c50e431f8c66) (w 0x1d4c18b80bd17a6 0x204c4a4802f16d2 0x1bb43b3867d07b6 0x205c2e4876511d2)) (q (w 0x1f0c2258031036a 0x3cc1818420878f 0x1134016880f078e 0x5241ed880d08a6) (w 0x112c018831f1032 0xb63e180051036 0x338c2f784bf1649 0xb421182770c76)))) (q (q (q (w 0x524002881b07b6 0x3cc67d402d8062 0x115c18f88188293 0xc4002881b101a) (w 0xb43d487c30896 0x9de4dc8a1c805b 0x1f0c22581b5015d 0x206c55c80e30062)) (q (w 0xb421183db000a 0x2be610881a805b 0x286a181c4110c5d 0x17421e3c89b1146) (w 0x12243e844498722 0xb141098236897f 0x14940ec8a108427 0x7660c581b3056a))) (q (q (w 0x22ac28b84170565 0x241211bc5230366 0xe8c2ae42c589fa 0x95451f8b4306ba) (w 0x258463985b9184e 0xda220bc2bb0a5a 0x103c18e83d716ce 0x1cec61884eb110e)) (q (w 0x1dfc3c0889b0e12 0x26fc19784dd0912 0xda418e8e8e8993 0x103c618803f07ae) (w 0x132456288871aa2 0x1dfc44d8489065e 0x1e0439d896d0e12 0x16a45a4403f89ba)))))) (q (q (q (q (q (w 0x24dc450840f0812 0x29dc1d58bfc8993 0xc8c041838c89d7 0xf961f2895e8107) (w 0x9ac14a82a50cad 0x33411f82b28abb 0x3bc53b45d18372 0x145428982b3075a)) (q (w 0xf7c2de82d10016 0x1572302c4df04d6 0xb4c165860501ae 0x9ac26f83df0b7a) (w 0x87c06b82988abb 0x6e4103819309ea 0x1574008826b09be 0x81c1478df48c0b))) (q (q (w 0x9ac06185d1055e 0x137c302855d0022 0x13d410f82988187 0x3ac2e846058326) (w 0x15740618605040e 0x30e13584df0022 0x15763f481670399 0xf746568c55001d)) (q (w 0x14415982d10b7a 0x81c135850f14ee 0x297426f8baf18de 0x1a8c32442d18ad6) (w 0x1bec41d85c70ece 0x6ec0d0816f032e 0x13dc505830e8ba3 0x15fc3b785d08c0b)))) (q (q (q (w 0x14540dd86051aaa 0x297426f80c305a2 0x6ec3028b7509e6 0x30c26f82d10a2a) (w 0x65c30242d194ba 0x144c28881bb0622 0xb4452e80c309be 0x1dbc503883a85a3)) (q (w 0x14442bf81a100de 0x1bec18884f3154a 0x5bc0c6819716ea 0x65e26f80c30c0a) (w 0x1bea2e8c06f1965 0x1dbc3f285d10922 0x15fc2c08329062e 0x2bb455684f70a26))) (q (q (w 0x65c003816702d2 0x368a061c4df0186 0xb440618197867a 0x2f3c00740c389be) (w 0x146c06142d18aea 0x124665684f28187 0x32b4248855b1459 0xac22adc51d09be)) (q (w 0x259a2bac2b313f6 0x186c115839d085e 0x1d9c36c83070c3a 0x17dc58c875b117a) (w 0x2b242ef85fd06fa 0xd62183c75d1146 0x247a302c45f08d6 0xdd4484464984e2))))) (q (q (q (q (w 0xc3418486030452 0x12d232bc8d5163e 0x193a32fc35d06c2 0x2592344cb4d10f6) (w 0x2a3c2fe8daf06fa 0x177c2ff842f0bbe 0x1d7445187670db2 0xe742e1875b117a)) (q (w 0xff21cec8cb1526 0x1a7640d8db50f0e 0x440608acf0e29 0x231a388c00d000e) (w 0x13023b0cac31a4a 0x1e1e6c084bd1092 0x141a31ac6350259 0xc741a647d1834e))) (q (q (w 0x14d437883950a92 0x26941ba88ac9093 0x1bb43ae88a31596 0x193a43bc5c10eca) (w 0x242442483951bae 0x103c20483d707b2 0x1aa46bd8747182e 0x22f445086ad0d5e)) (q (w 0x117c23587c89093 0x232e28f8bca915b 0x25222a0c49f0a81 0x9d4087490581ba) (w 0x244e06f8956821f 0x22fa2bec6310af9 0x14d45d348bf866e 0x24be2b08e74923f)))) (q (q (q (w 0x2a824a3c1531551 0xcac6444949870e 0x257e1278ed492af 0x184a4b2c24f1485) (w 0xdcc3e0497795ae 0x5361d4814c86e7 0x57a1d4c0dd120d 0x2c7448c415f80de)) (q (w 0x195e58e86568f83 0x241e31d85ef1e7d 0x2b4a48cc54303b9 0x16c1ad498385f2) (w 0x25144db49a58a76 0x26ec11a8512928b 0x12342b249a78b62 0x26de6e3875106b6))) (q (q (w 0x17fa4e6c1f51555 0x39724f6c5e1085e 0x26e408149fb8c86 0x2342ab838c940f) (w 0x13a610584e8941f 0x326250dc49d19c5 0x149c6774a2b8c82 0xe5e1cb8754945f)) (q (w 0x1d3c1eb831b0de1 0x22842b2840b172e 0xe4c60b440b917a 0x37e4103474f872a) (w 0x249e77f89270eab 0x1d562dc82710ea9 0x249e1568271124d 0x141a51fc0c11005)))))))) (q (q (q (q (q (q (q (w 0xd42116c22d0466 0x2992119c353196e 0x290e2af8505180a 0x20b2175c49905d5) (w 0xd1439644998a82 0x2926401852d096e 0x238a52bc42913c9 0x2062549c9cb0b6a)) (q (w 0x1bc1a28cc91e22 0x20b421488671492 0x191c1194a49896e 0x2a8615b8dfa8c8f) (w 0x10a4524834511dd 0x1cc7404345896e 0x1d8e0d9876291df 0x19cc33e8729097d))) (q (q (w 0x2a965468a1e9493 0x267a554c24f1775 0x18aa4cfc6370ad2 0x1762555c5ef0956) (w 0x2aec2074aad856e 0x12244508dd1146e 0x2ae663a8aaf865e 0x2e4255dc26b055d)) (q (w 0x31741814ad388f6 0x2b5e59d88168607 0x2bce07e8b330205 0x288612485471441) (w 0x100a57bc4891cd1 0x177453244038b52 0xdec2fd880715f7 0x1aac22983bb069a)))) (q (q (q (w 0x121c24088130e92 0xdee244881b0906 0x2b0a58ec2110b31 0x37e43ad880f126e) (w 0x68440b82c10b82 0x26ec775863711c6 0x299431685b10b6a 0x12043e188070602)) (q (w 0x89419784891036 0x1fba592cd6901c6 0x68c40782b30eaa 0x157c2838d510342) (w 0xcbc3e18225164a 0x23843aa82c08347 0x35440d0880f0566 0x1f0c2af85710a0e))) (q (q (w 0x35a407189370b7e 0x228419788070602 0x122440d85c10eb6 0x159c3cd8eea964b) (w 0x68c592837b14ca 0x35a440380e30602 0x1bb449b875d1146 0x17043ad88a10eca)) (q (w 0xcbc2008ab11032 0x122440d84870902 0x26e41dd83528347 0x100c3a4874b0d56) (w 0x122424384830346 0x1bb449b832f1026 0x1d6c4508d410eca 0x2cec26441a38b82))))) (q (q (q (q (w 0x11241dd8a1d0d26 0x68c44383d70982 0x1d94450893711d2 0xcbc40985c10eb6) (w 0x1c041258ba48347 0x13241a987a503ba 0x26e432786a31146 0x1d743ad80e70d26)) (q (w 0x17045488a1d0ece 0x206440988770ac2 0xf5c2d284011562 0x16a4197850107b2) (w 0x26e46e183528497 0x159c3a4874b0d56 0x192c3488d6486f7 0xd4c4ef801d00ba))) (q (q (w 0x92c1bd839515de 0x8bc1ec83d71026 0x16a419785050a02 0x1e2c1278bb6803b) (w 0x327c458422f82ae 0x15a46a888108497 0xcac5b944038abe 0x192e19183fe8a0b)) (q (w 0x1a463218d47100d 0x92a3cdc25d119d 0x1a443f78643045e 0x8bc3f7424b8852) (w 0x10a41258b130d22 0x160c267422f8c86 0xc601881208497 0x2ba090c3c112e1)))) (q (q (q (w 0xc44058b390912 0x2b12057c22f101a 0x24dc58f8d4112f2 0x19d433988a31142) (w 0x2044510831d13d6 0x2bc2938521101e 0x8c4018880b1026 0x324c2908810815f)) (q (w 0x228422583530972 0x40c33c86eb0ce6 0x2034018880b00de 0x148441c4583845e) (w 0xc440580af0b06 0x177c244840a8b07 0x308429d881b1ad2 0x203c18e850506b6))) (q (q (w 0x228437585831a36 0x36c08186730cf2 0xfdc1ff87a907aa 0x112c226845308ae) (w 0x202c409806f015e 0x8c401881c7062e 0x201a057c22f101a 0x2bc624440b94ce)) (q (w 0x2db449589da815f 0x228c45088bd106e 0x1ca438f871d0db2 0x2ed43c245838bbe) (w 0x1302348c9db1212 0x2db2458c4891a0e 0x20da466c249119a 0x178c34888971252)))))) (q (q (q (q (q (w 0x11342c188b10de2 0x122445488130a1a 0x8bc40685df119a 0x24a457b48cf8462) (w 0x23a425f49eb906e 0x193a510c6cf0dae 0x28845b786a9169a 0x27ac3488a4910f6)) (q (w 0x233446783d707b2 0x204c2ef84891152 0xc420587ef1016 0xf66118822f101a) (w 0x24dc77584030c51 0x1b940d080e3053a 0x1bc4fa82fb086a 0x18dc24b88111072))) (q (q (w 0x201c05783d91036 0xc420587ef1016 0x5cc48040af8462 0xeec484836902e7) (w 0xf5c244858912e6 0x27ac40982fb9316 0x312c44b82f11142 0x305c2af8c8d1022)) (q (w 0x22f42ef880b0912 0x203c2938c211036 0xc420587ef015e 0x20e4117880d0462) (w 0x22f460b855f191a 0x149c610881b0912 0x203411880af101e 0xa14018880b045e)))) (q (q (q (w 0x2be20587ef00de 0x1b121ecc5271841 0x16c458e440388ae 0x3d0c56c86270aa2) (w 0x39ca205c56f0966 0xd6c57987ef1cf2 0x19f447484c10772 0x1e143c1844d08a6)) (q (w 0x31cc2af89d311ae 0x177c24488070a42 0x1f0c405850b1036 0x8bc40682311026) (w 0x2ba40f246c58062 0x1c2441e825f063a 0xf043c08a1d0f16 0x225c0a188a90e56))) (q (q (w 0x177c2448d7f042a 0x38c40d82ef12ae 0x6cc73986371c5a 0x204c3e18e570572) (w 0x1484118822f101a 0xcac4b942159016 0x2ba6348883d8772 0x27ac46688a907ae)) (q (w 0x204c2ef8489119e 0x1bc117880d0462 0x206c14e899e919f 0x203410a87ef119e) (w 0x202c290880f045e 0x136c26f8425100e 0x85605786c50b72 0x201c44b82ef11bd))))) (q (q (q (q (w 0x144058489007e 0x8c4117880d1026 0x1b1640782151022 0x233c4038d470fdd) (w 0x2bc36285cf1532 0xcb437446c5901e 0x24dc16246e98772 0x1c0c48e48cf8dca)) (q (w 0x322c1a887a500ba 0x203437484dd119e 0x151451a4703845e 0xf5c4d14a358776) (w 0x1a3c3814b138906 0x204c3748a3506b6 0x20341188b1309ba 0x57c38e46e9845e))) (q (q (w 0x121c1dc84bd12e2 0x1cf4162470389ba 0x26e421a470b8e16 0x287429d870b1a82) (w 0xc6418e870306b6 0x8c44098b130dd2 0x28f2381c22f101a 0x26e4198873d8972)) (q (w 0x350258ec53b0caa 0xd6c50e8b1d0e16 0x1c0c226881308a6 0x1c2e118822f101a) (w 0x113438588cf0f49 0x2034118870308a6 0x27140e4470b845e 0x20e438584870772)))) (q (q (q (w 0x8bc40680311016 0x854408880f09ba 0x1ba2362c6c50e17 0x8c4117880d0a1a) (w 0x2db44d88b5a8dd3 0x122401f8ecf0a8e 0x1ba4226870b0bbe 0x20341188813146a)) (q (w 0x20e440784dd045e 0x85440880311016 0x141651485048a8f 0x3b3c1b4899d16d9) (w 0x177c244803f137e 0x1ea448280370e16 0x112c226845707fa 0x2044118880d1026))) (q (q (w 0x202c36285bb042a 0xc6418b822f0062 0xfe4078547063a 0x8c401f850d0e05) (w 0x202c41c822f101a 0x203c10a88110062 0x31842d8896a8063 0x29fc6568df30ce6)) (q (w 0xc043f7840b1556 0x18dc29387c318e2 0x2f246a5403f900e 0x18a468e855f0342) (w 0x16c42dc84db02de 0x153c630806f09f6 0x31c46568df30fde 0xa744038cbd1556))))))) (q (q (q (q (q (q (w 0x149c31b803f01c6 0x374417882fa807f 0x26fc1dc8a5f1142 0x1fbc03789eb12e6) (w 0x203424482311026 0x196c3d442fb845e 0x26540d884570ea6 0x37f417782af064a)) (q (w 0x249473d89270eaa 0x177c117880d0f86 0x2632118c2b90462 0xf040c7878b04be) (w 0x3c40758a270ea6 0x2034244823101c6 0xbec15c8527045e 0x20e401f881b100e))) (q (q (w 0x2a6401882151022 0x32940ee4031815e 0x2bdc44b82f5007f 0x228c45e88e916de) (w 0x1d743ad87650db2 0x204c24485c50ece 0x8564ef87ee815f 0x148c0d988ab0565)) (q (w 0x157c20780e3042a 0x305c1cb874f05de 0x228445e86ed112e 0x10c40c875b0eca) (w 0xc440b85c5091e 0x8be0188638842b 0x178c378854503b9 0x35e430d8209101e)))) (q (q (q (w 0x396c2af82070eaa 0x1f0c2dc82711156 0x148c10a85df1026 0x22f43ae88a30366) (w 0x10c40c822f0eb6 0xbbc19d86b48463 0x1004289855f0c36 0x13b217ac1b30a46)) (q (w 0x5c2fd818106f2 0x3ac3a9868b0a8a 0xacc19d86a91af6 0x204c17782f105e6) (w 0x136c18485df16da 0x1b640d981c705ea 0x27dc118889b0ece 0x1d74451880f16da))) (q (q (w 0x8bc3ad88bd042a 0x10c40c85df09fa 0x60426f82f48303 0x8bc3ad88bd0bbe) (w 0x60611880431032 0x2a0210ac03115ad 0x8543f74231810a 0x60640d8181042b)) (q (w 0x206c0c080051015 0xc0411b862e8303 0x60450185690b62 0x143c3174181842a) (w 0x83418642158842 0x20e443b8d7b03ba 0x6f460b861b05e6 0x20642ef880b1026))))) (q (q (q (q (w 0xc440b80051562 0x1d7445187670db2 0x604117875b117a 0x205c00e8886846f) (w 0x185c184401d8062 0x202c25b801d05eb 0x8dc0c08811000a 0x1b6445089370dda)) (q (w 0x8bc3b3875b0eca 0x2064057880a803b 0xc440b80051562 0x1400e880c800b) (w 0x7632b84c2800b 0x68c40540af88ae 0x1d9447484bd005a 0x8be01888170b92))) (q (q (w 0x2cfc21b891b1031 0x206c40983010926 0xeec1178481000a 0x202c01684c30772) (w 0x20442e4876511d2 0x203401888170302 0xc440b880d0346 0x1e2a0d1c1811022)) (q (w 0x11241a9806b16ca 0x1440d88131c2a 0x24dc45081a3096e 0xcbc565844b0eb6) (w 0x1d94376802d1016 0x204401888170b92 0x11b431a402d8302 0x20e428c880a845f)))) (q (q (q (w 0x8ac28342378652 0x2d4c3b04227844e 0xe4c38b422b89ba 0x1bb42a48c3d0a62) (w 0x1d4411587470eca 0x24dc58f88d50d5e 0x228c3e086db0eb6 0x17243b386d90eba)) (q (w 0x204c357871b06ae 0x1b6446a8b1f096e 0x17243ae88a30ece 0x24d2115c031102e) (w 0x1d6c49b822d044e 0x205c11582278b92 0x1f0c11788190062 0x120411b802d1022))) (q (q (w 0x604002881b0346 0x8ae2a081a2805b 0x38c14e8a431a95 0xcbc4438a910b52) (w 0xc440b81811022 0x202c01680051036 0x17143ad89371142 0x129401888170456)) (q (w 0x160d180051036 0x114c25d83750bf5 0xc62da8302805b 0x201a0c0c44d12cd) (w 0x120c0574005800a 0x8ae63482068347 0x28320e2c0470389 0x8b626f85f31bf2)))))) (q (q (q (q (q (w 0x24f2100c3af0401 0x177c4a8422f8c82 0xa762508e3e846f 0x2e1a17dc37913fd) (w 0x146c637430381ae 0x108c3ec435789be 0x2a7c6a1829a8817 0x12ee2b48b78886f)) (q (w 0x1972276c6411285 0x154c1c6450f88ce 0x19ac3774547879e 0x12b62568afe8b53) (w 0x84231ac81d0009 0x28cc08142118b02 0x325c709458184fa 0xecc0a346398382))) (q (q (w 0x14fc0ee43b38296 0x11c02282b08cbb 0x6dc04b82428cd7 0x7741078280812f) (w 0x1d407883b28d17 0x2e8405c8c3f024a 0x2112092c3c90136 0x30442146b58182)) (q (w 0x1b6e2298dce8d8b 0x207a374c4df1bf1 0x1aec19e88bd13a6 0x98c13a827b0e32) (w 0x8b41ee89a10b7a 0x1244465816f03ae 0x157c2bf856b09ea 0x20bc416882118e6)))) (q (q (q (w 0x18dc31e8643141a 0x137c15d80050dd2 0x2a2466b87c70a3a 0x9d415e8a8884eb) (w 0xfe41ee84908dd3 0x235c27a844b051e 0x31cc2af857f0ad6 0x20bc41085df0912)) (q (w 0x207c37486370c86 0x335c544851d09be 0x303459b46e9905a 0x303c2ad4703867a) (w 0x1c640638ded195a 0xf6c38188bf0f8e 0x31e26f851d04ea 0x137c0638b711415))) (q (q (w 0x335c31e86e90a3a 0x9d62148820818f 0x53a2adc0c70e6a 0x9d406346e980a2) (w 0x14131827a84eb 0x5bc0c6822d16fe 0x13d4248866107d2 0x15ac2bf878509e6)) (q (w 0x20b43e3882f13a6 0x9d4639855f0ab6 0x109440f851d09be 0x31c2e78a6b018e) (w 0x177c32689d2845b 0x20b42a1850b105e 0x1c2472a827a8c9b 0x274c3c287810cc2))))) (q (q (q (q (w 0xb441668aaa8e07 0x3c381882f0aee 0x26847258329075a 0xc840b7818903ae) (w 0x1432684f309ea 0x207c1168c8f125a 0x20b406387c7084a 0x9d4639855f0ab6)) (q (w 0x207a116c51d09be 0x2b9c4e942cd884a 0x207c0378ca3105e 0x156c41680c7084a) (w 0x137c13a8c730abe 0x31e11687f10a3a 0x1aba116c3b91831 0x26dc6e281bd106e))) (q (q (w 0xeec49088bd0dae 0x19d4339867b1492 0x122403781031832 0x21e4212884d037b) (w 0x395c66b880304eb 0x157c061800509fa 0x142c442851d18e6 0x2f5c27a42d189be)) (q (w 0x31cc168857f0ab7 0x30c002851d09be 0x1d543b142d19006 0xb4415c8d870aef) (w 0x137c28e8baf0aba 0x161c746857685a3 0x14745d782b918e2 0x366c642455d89be)))) (q (q (q (w 0x198c5ba82ef0376 0x30c002826304e6 0xf9c184457782de 0xc3c07582ad05de) (w 0x5142ef8577193a 0x173c27984f50066 0x31cc285855f0afe 0x19da1f3c51d09be)) (q (w 0x2f8c1f983e913ce 0x16845ba837f01d6 0x1574108856b09ea 0x147426f8c730186) (w 0xf961f280128aef 0x81c1f28325061d 0x2ebc2bb85510a9e 0x147426f8c730ad6))) (q (q (w 0x4c438187ae87cb 0x353c453816f028a 0x26f44d5854309ea 0x32b45bf85dd088e) (w 0xbbc1f983ef07d2 0x321402882b30652 0x157c1f281bb032e 0x31cc2ae856b0a16)) (q (w 0x30c002851d09be 0x17cc79043e587ce 0x31842a88009040e 0x2ebc1f28c7d157a) (w 0x137c639855d0ad6 0x1eba1f2c0c30a3a 0x1c0c11b80b102a6 0xf4c0cb8a9b009a))))))))) (q (q (q (q (q (q (q (q (w 0x2dd40b7814506fe 0x13cc27a85a1114e 0x81c4d085510652 0x98c1398271053e) (w 0x12dc1f38c8f07ca 0x15ac5d7850b0abe 0x137c639855d0422 0x13606180050a3a)) (q (w 0x1474026842514b9 0xe445d2404d85a2 0x23a458c85fd0982 0x1e0c22684531146) (w 0x1224381850d0efe 0x1fd2108c5df13a6 0x8de27a816f1756 0x2dfc20d84430be9))) (q (q (w 0x23fc5ba827307c6 0x5141088237032e 0x5bc01981f90412 0x13cc27a8d4d02ce) (w 0x1346c38cd70afe 0x14271850b05a2 0x137c639855f0186 0x39e4722404d8a3a)) (q (w 0x31c39a804c8423 0x8de2ae8d86809b 0x17f214fc2a50839 0xd1442d42d18b4e) (w 0x3bec77a8cf08723 0x147426f863d0a9a 0x137c62284f487a7 0xf963fb806f000a)))) (q (q (q (w 0xb4c0dd80d1061d 0x2ebc1038e9904e2 0x3442a883e481a3 0xfcc1f483251c6a) (w 0x30c28e84df0fa6 0x311451640d18852 0x10a43fb806f01a2 0x17f2068c0c3000a)) (q (w 0x10ec5bf43e591ba 0x251c17443e78be6 0x17cc4cd82d70882 0xba61388e1f0226) (w 0xebc4888f1d0e99 0x1e4c1748d990756 0x1de415286d90dea 0x17f428985110676))) (q (q (w 0x150c2a7857f04e2 0x2ebc6a682071c3e 0x30c3fb87d309be 0xa942a8855a854b) (w 0x177c3fb8cd71512 0xe4426f850b10ba 0x30c002851d07a6 0x16f2152c0d113ca)) (q (w 0x5bc13d826307da 0x154460884f309ea 0x2b243bc866103f2 0xba61c8885d0896) (w 0x366423f81530249 0x153c2c7827107ce 0xba46a682071c3e 0x1de436c86f50f26))))) (q (q (q (q (w 0x2174152844b1592 0x335c4f287d30fee 0x2ebc1e9839101a2 0x1428e84df0a16) (w 0x13602680c70186 0x31c02682371b19 0x1f2c20a8210809b 0xae415582b10b72)) (q (w 0x31e29287eb0366 0x1a22068c9ef01f9 0x9e415e41258d1a 0x8de168827c8423) (w 0xa9613582b71881 0x27ac454844d15d1 0xb4624485df0a1a 0x2fd2174cb0903e5))) (q (q (w 0x2cac51e43d388f6 0x1bc5e380e311da 0xfb62f3800487cf 0xf3c0a0802500e9) (w 0x2cdc6cc8bed0112 0x27745d18e99159a 0x1e4c12281a101ea 0x1a6c37a893f039e)) (q (w 0x1f4c0378f150da2 0x10941ed81c702f2 0x1484410804d10a2 0x99426d8cce804b) (w 0x17c1948d3b0a2a 0x68444584fd13ea 0x17e0bc806f039e 0x3fc43d80e51b79)))) (q (q (q (w 0x1b9c69c805f063a 0x215427e86750d36 0x3c3c037884102f2 0x94428852102f2) (w 0x14844b04025809a 0x38d20a0c2b900bf 0x50473980c71516 0xae40d987d30a42)) (q (w 0x9641080250fee 0x5060ec8e351c55 0x2fca0ecce351041 0x1c1c15581a101c6) (w 0xadc0a087f71a6a 0x2a94508816f04d6 0x1f4c0ec89c701be 0x9400282b704d6))) (q (q (w 0x35c3a641419042 0xadc6fd8aa701be 0x94002814104d6 0x287c09940259042) (w 0x9652b80248283 0x71c27e82bd1d15 0x240416841d984f2 0x208c0bc882700de)) (q (w 0x7660ec8025009a 0x76440f82bd12c1 0x7660e3852104f2 0x113434885831161) (w 0x14344f588cd1152 0x19ba15ec5df0912 0x25cc1db8c251366 0x25344f443ef8f8e)))))) (q (q (q (q (q (w 0x336450f82450532 0xca428b81a10472 0x1bc3e380dd07de 0x1eaa1f7c2ef0ad2) (w 0x16e417783ef148a 0x142c4cf84810c4a 0x209c15e882f17b2 0x1341f685f71046)) (q (w 0x9429081d9000a 0x20bc41382bc8877 0x7641f6843b0c6e 0xaf60268823004a) (w 0x12244f588a915d1 0xfbc3d5443b919a 0x120431285b917ca 0x2f6431b850b133e))) (q (q (w 0xf5c037843b105e 0x94290800507da 0x13441185f7104e 0x7660ec82bd0b4a) (w 0xbc478b88f70f0d 0x12241988a5505e6 0x274c5b58966857b 0x1db43bb88bd11d2)) (q (w 0x113415e81ef16da 0x7be244850d1152 0x177c4138961103e 0x12f44548180857b) (w 0x12244e98af7097e 0x23a43b688bd0bbe 0x15b420b43ef8eee 0x1eac06e8e6d03ea)))) (q (q (q (w 0x17c40f848917ca 0x3a2c2ef82bd000a 0x17dc3e3852109fa 0x7643f8804d1046) (w 0xedc680405f804a 0x1b5c2a188e90982 0x12041778309137a 0x20bc5ec8637133e)) (q (w 0x209c29084fd03de 0x14012804d1046 0x7643f8805f0576 0x23a46168c90857b) (w 0x1b5c229817f1142 0xc244d486630d9e 0x2f644cf848105de 0x169c2ef85e1105e))) (q (q (w 0x208c4138521057a 0xaec0028025009a 0x17e0ec87f100be 0x1c6424080d517cd) (w 0x334c3e38809179a 0x1cc0f3417f87b6 0x10643c680cf04be 0x22944c284810782)) (q (w 0x5fc6508b710896 0xf6c24b882f0bbe 0x1fc402f881f084a 0x134012852103b2) (w 0x48c15d804280bf 0x20b42908a51009a 0x1ac5bd417f80be 0x3bec0bf82cc83b3))))) (q (q (q (q (w 0x395c02fc05f105a 0x1e1c1b18bee82ff 0x24047148837057b 0x33c14f42cd80de) (w 0x3352067c05f004a 0x3c4c421429f884a 0x13402183638fea 0x5fc290876f000a)) (q (w 0xedc60c404380be 0x157c13082450b3e 0x1427e848904ea 0x200c0268867109a) (w 0x14843b7804302fe 0x9402f829f19aa 0x10ee180899e882f 0xa7c0218417110a))) (q (q (w 0x10e02f8521004a 0x222c18482cd03e5 0x1bac36b87291612 0x19ec33e892114b6) (w 0x1bc48086750cf2 0x5fc0268362853f 0x148402f876f000a 0x10ea166ccd5084a)) (q (w 0xd8e02f80250a42 0x105e4fb832b1091 0x3c3c38f877f1d25 0x5e424485df119a) (w 0x24a44e9443b800a 0x27ac37889671c52 0x2184229844d045a 0x12242ef843b114a)))) (q (q (q (w 0x1ff40f787f88877 0x5fc02684fd03df 0x1402182cd0bbe 0x1484012805f0ede) (w 0x9402684fd0876 0x10c02f85210ede 0xa7c08142cd859a 0x21f40bc806f053f)) (q (w 0x5fc026880510d2 0x10c290876f000a 0xd8c012805f059a 0x15ac19b85168087) (w 0x9ac5468c2682ff 0x161c6d28310859b 0x148463987cb032e 0xae44628043004a))) (q (q (w 0x65e39985b900be 0x306452a844d1db1 0x1204104836f114a 0x331c20d8e9916fa) (w 0xf6c07a80cf13ba 0x3c4c3eb8961084a 0x148402685e7000a 0x942ef81db00be)) (q (w 0x196c06d831086c7 0x2fb42408be50f4e 0x3d44ee8acd083a 0xf6c067846302fe) (w 0xd8c3df8961084a 0x17c0128521009a 0x3c4c1f640cf8bbe 0x33c42187f502ff))))))) (q (q (q (q (q (q (w 0x306a067c025009a 0x3ac07880c71516 0xae429087cf1ce6 0xae44b0805f0366) (w 0x33e067805f0a42 0xd8e0378f110009 0x18f4026817f10cd 0x65a220c0250086)) (q (w 0x110440182b90366 0x17c06787e9109a 0x30aa067c0430c7a 0x1c74627879f11de) (w 0xae40d98d971ce6 0x33c2008a5d0912 0x10c31e805f0a42 0x5c52c4197804a))) (q (q (w 0xc0c6fd8c6701c6 0x13427e826b054a 0x200c03780250912 0x18f402f80cf032e) (w 0xbc44d644418086 0x924123891f04ca 0x1104002827504c2 0x219c41e84fd0bb2)) (q (w 0x65c401806f009a 0x18f406784890a42 0x247a13ac0250086 0x20f40de8a8304ca) (w 0x91c124848900de 0x9d415b800504c2 0x219c43c81971006 0x18f402f804d09fa)))) (q (q (q (w 0x65e01280cf0086 0x31a0dec5df03dd 0x17c0128d9702c2 0x13f421d81bd019e) (w 0x33c13c8197009a 0x29741664161804a 0x6f6290805f056e 0x9ac6fd8aa71811)) (q (w 0x1a344dc80fa83df 0x1e143c0867d0e12 0x255c0a18a1d13ee 0xfbc5b681ef01c6) (w 0x13f43d887b51152 0x6f45f285df0912 0x177c0b08005056e 0x33c2008489032e))) (q (q (w 0x33e02f8025009a 0x201207dc489177d 0x1fac2ec82b706c6 0x134434805f0a42) (w 0x5860218637019e 0xfcc1f883eb0d39 0x17c13c8a11054a 0x10c31b80cf028a)) (q (w 0x5e414f419782c2 0x21f40378197000a 0x33c0268869144a 0x9601280430c6e) (w 0x5140f28a85018d 0x5842e785211e16 0x33c01288050366 0x9602f80430c6e))))) (q (q (q (q (w 0xa0a021c9ed015d 0x3a5a026c069049e 0x10941fb405f8906 0x30e432540c787b6) (w 0x4dc09840cf8012 0x23623c808d0266 0x19ec45186d711a9 0xf7467941318cea)) (q (w 0x5864c385fc826f 0xf745bf82870c21 0x34ba0cbc5eb08ca 0x31440b241bd8012) (w 0x120b2cb0f01be 0x3c0de41ef81ba 0x193c18c8a1c837b 0x9d62408acc84c3))) (q (q (w 0x1802141c4a91b31 0x1de40b0428788a6 0x9ec36086610e62 0xa7e71e85fc82c3) (w 0x210a152c2bb0009 0x3b420d42bb893e 0x18e415542cd87c6 0x31fc70f8a3900fe)) (q (w 0x28446fd8a3b01e2 0x54c13580250f7e 0xf8e3cd8c3e86c7 0xfbe3c48a471d3d) (w 0xfc61f084a91e05 0x10ee3c48a471789 0x17d2220c4a706b1 0x328437d42cb8596)))) (q (q (q (w 0x70e02781c28887 0x1062223ccad07ed 0x120eac02503aa 0x14ec07e4463973a) (w 0x142e2598ed6892f 0x3cc228bcae50009 0x16cc1fd451d8966 0x1bec06d82528a43)) (q (w 0x2c41e7809506b2 0x21412e8ba10176 0x2f40a987f11432 0x40c02b89b9148e) (w 0x185432c84810f7e 0xf8a292c7fd17e2 0x54c50c86fb03f2 0x4522adc7bf0cb6))) (q (q (w 0x2b0c0ff8233182a 0x6840e0810513c6 0xc24177857502a2 0x2bf43538a1d0dba) (w 0xd9c2df87fd17be 0x24dc3b386d9071e 0x1d9447486ed0eb6 0x156c3d387fb0b92)) (q (w 0xce41d183af07de 0x3d444a8329066e 0x12bc2e487650dda 0x30fc03a433987b6) (w 0x124596455b8172 0x80404288b50162 0x3cbc4a986fa8abb 0x1b2c35b87fe8ad7)))))) (q (q (q (q (q (w 0x14226835b12ce 0x26416e8a1f1006 0x13041db83b90ab6 0x54c05287bf0ffa) (w 0x178a2b6c229048a 0x1ae4378803f807e 0xd62217c42f0926 0x122c40284611a1e)) (q (w 0x12e41a98057085e 0x1dc441a82450ada 0x1ff408b81530ad6 0x228c3b3866109fa) (w 0x23a43ad88bd0eba 0xca4565844b07de 0x20042e487650dda 0xcf419b8401004a))) (q (q (w 0x15ae3bd8004885f 0x1dec48e456d9816 0x1bec2d1802f0ff2 0x1d2440280bd0aca) (w 0x1aac18f868f0caa 0x19402e84b906b6 0x10441a8834d17a6 0x15b45b483f9062e)) (q (w 0x226c27e87bf0ffa 0x23a43ad88bd0eba 0x1bb41948acb0896 0x9440085c90eca) (w 0x113c1ed833d0802 0x10bc3d384571006 0x2e43f3814e885f 0x15de04a804900a2)))) (q (q (q (w 0x29dc1d183af0ab5 0x1dc417782450aee 0x1e9c0a983a38612 0x10bc3fa8a3f08ae) (w 0xfbc47487670db2 0x20042e487650dda 0x2fa21d7c329004a 0x2da4017832304a6)) (q (w 0xbe0a98c3900fe 0x43c4c0879b0455 0x54c3df86fb00ea 0x8ae4f68656821f) (w 0xcdc19e802f021d 0x36c6c2410f876e 0x54c1d1833d021e 0x1bb41f787670db2))) (q (q (w 0x23a41d784c30652 0x9440085c90eca 0x82c27787f8821f 0x178c06183171662) (w 0x1fc45b4848517de 0x200c5cf8efd100a 0x1ff43b888350086 0x226c3b386d90f7e)) (q (w 0x1d94474875d1146 0x15b401288010b92 0xcdc19e877b000a 0xeec25e87bf0802) (w 0x130c1dc810f0f4e 0x17243b288e9075e 0x28fa19ec0251002 0x1e9c19e87f50346))))) (q (q (q (q (w 0x228c3b386d9021e 0x130c1dc84bd0eba 0x17243b288e9075e 0x1102087c0251002) (w 0x1efc50a831f0166 0x2f7c17a84928347 0xafc0fa894685eb 0x37427884151c36)) (q (w 0x15ac1ed847b161a 0x1bb41f785bf0f7e 0x200c19485c90eca 0xcf62408a3f0fea) (w 0x14c3f88c290ae9 0xfdc5b484151816 0x1efc1a584c30896 0x1dec00286d90b7e))) (q (q (w 0x1d9c3b288e907b6 0xc5c51f87f50b92 0x17243b3867d0206 0x1a5411387d08747) (w 0x20142428bef05ea 0xd445e9805d173e 0x2f7c3bd80050746 0x1efc3fe833d0f4e)) (q (w 0x1d9c36c810f0ff6 0x1bb4474875b126e 0x200c19485c90eca 0x34aa19eca3f0fea) (w 0x1fc407185750672 0xc245aa880505de 0x1b6408785bf0346 0x28fc3fa88030ece)))) (q (q (q (w 0x23a419e84bd0896 0x157219ec5c90eca 0xbbc701830b048a 0x54c292814f100a) (w 0x1efc56584570f4e 0x19f436c810f0402 0x1d9437683ef0ece 0x120419e83290b92)) (q (w 0x15221d1cb5501c6 0x1a4c29887471c42 0xee41dd89090d5e 0x130c58f88d50f82) (w 0x228c3b386d90746 0x23a43ad89370eba 0x17411385c90eca 0x43c3fd833d172a))) (q (q (w 0x2e21d1c7fd0652 0xedc3d3815312aa 0x15c1d184c117fe 0x23a41f7833d172a) (w 0xca42e487650dda 0x17f2087c10f0402 0xcbc264433d9c0a 0xebe36380048747)) (q (w 0x32f431686050495 0x13b2125c4a50602 0x32b46f143ef8796 0x340c314442f8a9a) (w 0x12c46e044418ae2 0x1fe2249c35d004a 0x1b6c0638b6d0642 0x1e1456486190896)))))))) (q (q (q (q (q (w 0x177c01287fb0ef2 0x2b342408a5505e2 0xaca276c7f101ea 0x198413e82631a56) (w 0x120452a82ef09da 0x1fc407a8c81159a 0x124c402835d004a 0x1fc2276c4251006)) (q (w 0x115c4ca82ef149a 0x37464187a701e6 0xf6c6e08ccd0902 0x20142ef802506ba) (w 0x13b421280050926 0x29a432c44939006 0x3f45ff87f101c6 0x1b4c36b8a7111d2))) (q (q (w 0xbbc50087f089db 0x320c3d384ed0612 0xd8a277c00501ba 0x1e243f88363856e) (w 0x145ff87a7189e 0x2a843f844f189de 0x2234278452581c6 0x13c600284ef0a4a)) (q (w 0x207418482ef1c9d 0x10d40a98a468a63 0x31ec5f587f90752 0x1efc29884790c6e) (w 0x943fd85250912 0x13bc27884810cb2 0x124c3fa80051006 0x9da1d4c0051332)))) (q (q (q (w 0x50c08089571a82 0x1b4c4508a710a4a 0x1427783a90d9e 0x1fd41b788030ffa) (w 0x9de01287fb0926 0x28742ff89b90e79 0x1ff44ab840f081a 0xea66a0832f06de)) (q (w 0x3aec33c802105a9 0x287429d89b90206 0xb561b787fd06b6 0xb5444483b90809) (w 0x1fec6a0832f0752 0x113458943a9804a 0x10365038a1c880b 0x1034278c4871859))) (q (q (w 0x1de43bb867d11d2 0xdbc3fe8d410752 0x943fd832f080a 0x3f407282d48753) (w 0x228433e871d09e2 0xcbc20283a90e1e 0x193a16ac0250ff6 0x39c0728dad0032)) (q (w 0x3f40818bff1296 0x4ac33a871f0d0e 0x1cda00cc4571322 0x29c3c4808702a6) (w 0x26e46d684c1076e 0x15c072836f0ffa 0x6c44489a4814f 0x9f4140844d0b5a))))) (q (w 0x228449088a31322 0x172a1d4c6cf0da2 0xc342d682650452 0x9f454b844d0612) (w 0x24844c888a10dae 0x103633a86730cf6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,387322213545590788),(2,1474612),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,37782843009597785845964829),(14,940940827135494306750731599950),(17,7674764365205163180177),(18,2040039),(22,114860939934234693262360653),(23,7933027779539941597317),(24,631415012194254306317853589671),(26,59243416400319521383055493),(29,13209129821303330324487),(31,122115527878599446178381887),(33,940940827135494306750932828189),(38,2751643665),(45,25502392427),(47,1540284404982276118),(59,11275468937),(60,125358822563987),(65,8707854109071897665669),(70,7564025361115448058004),(71,828762947890700311),(73,1216014784571498502),(75,71938096854073946101915783),(81,113260906021007),(83,479151637499906912416316320133448466620425),(87,940940827135494306750597283869),(89,17114833101),(96,16979533911),(97,127008962437301),(99,136903963369668),(100,93091199058786144848232452),(101,1040457422635385037),(102,8781695141208258961583),(103,8043753306917111496837),(104,93097618764444815478661166),(105,118209647976595),(125,572025878663061566),(135,896308692944429096),(136,77077507502626044578029774),(144,436899746087575560),(145,139103523110999),(146,14648255179535881527337),(149,235303877705781),(150,9445881522747390787746),(152,154489773064237),(155,120411020042388),(156,8228238752157111845004),(157,9445881522749135315064),(159,8228238735114278961292),(160,544748327599101491687795622028),(161,563003285842878486),(162,17047003262),(164,999917328870793351),(166,4239536171769933726358021562695837),(174,115465033918161135642271766),(175,1860043277530226697),(176,4612172462716038299684),(177,1585336894333091927),(178,990910677626822789),(182,139103590449315),(185,24741763153925),(186,13909308957866978517030),(190,436900843653201937),(191,1026876246887940137),(192,2535576055185477949893440275316782),(193,589329584920765330977520648340),(202,2891784),(203,76473265994285508910817445),(204,810742502202318980),(205,1026915284316102788),(206,1026919682362613892),(207,1026919682631049348),(209,9408979009258304897064),(211,1324083581899038726),(212,89471357796387604540751878),(218,1121518367771648162),(222,981900731069595794),(223,1824111783464550406),(224,1035923583082487942),(225,1035927981128999063),(226,1035927981531652233),(228,31133455853815995061370920),(229,140203706269883),(230,139103724937380),(232,8377207150223629689048501349703702),(234,77380439947316950984220832),(236,53332622835729),(237,876630),(238,208915733127276),(247,10537312308),(248,208923115102330),(249,4649056922773817245740),(251,138550814466100),(253,32038674262801896899411984),(256,15436669071),(257,9445881507354093748432),(258,180325276221481),(259,102266259734690),(264,101717040758837),(265,105016045478050),(266,5172633488774476053746941877870742),(267,16712007905),(272,567044850418962585529831628948),(275,66527366266927),(277,114859759342599132108431438),(278,53332622827561),(279,9335124485567065891024),(280,7674624745370176069774),(281,12102523333613012975620),(283,1711537191580958773),(286,8818507533770757832839),(293,633902377732311300382586634280),(297,986376289861664908),(304,262473817026211139638289022980),(308,32038858743756181790359570),(314,136903627292767),(315,76171514037600634460864552),(321,8265145765950108827744),(322,3375112),(323,14020088513049668624461),(324,127008962699471),(325,16711950520),(334,9445881507354093674656),(335,114859316620756203868667949),(336,122602056810537),(337,2924897),(338,136901614182452),(339,1031445275443699845),(349,1026944425064693846),(350,551315927096679671659644026776480551108616),(353,9298127387684947132540),(354,886403153092134329877170602060),(355,125356539813929),(356,222669895254022),(357,1144052860663316669),(358,122060287959187),(359,1153061707239088283),(360,2576175536713844387897583717392392),(361,124258908332187),(362,616556103211043638696951062568),(366,1139514621251829917),(372,762609149274105609699958554660),(373,1153045214363582624),(374,139104932782249),(378,58492522460464195776973624221530439709),(380,1148522920622260386),(381,1711436586065436741),(385,1135006621899997308),(387,1697926886896484414),(391,887298196832829572),(392,896305396087570564),(393,950348591616016516),(394,124804368744580),(399,1148557008100360354),(403,125358017388676),(408,6308945927),(410,1860047126156468231),(412,532376785556143580808617926696),(413,1040435979809603719),(414,14020912673431214268452),(415,126458200178887),(416,31133566489221897969254408),(417,126457663250566),(418,138555177050236),(420,139103053660188),(426,6510116881),(427,127008962420909),(428,981897982156013608),(429,1837526928123871308),(431,923326993851793540),(433,616549454598844791926358679592),(434,932334193106534532),(436,465527381693886843984461657378965591998468),(437,986377388634980484),(438,119860593524899),(441,37480611536681379645997084),(445,6652942344439250424300411138981906),(449,314468809833471633321831546924),(453,9445881522749269713084),(456,138555176222816),(459,1720444885033148487),(460,115464517409333669045854276),(461,68629144009654251201440942259461283910),(462,4686036011203215278142),(464,128452427041132916653998094),(465,15238334719805694337064),(468,6510962998915426466437745925611529),(471,123709487816756),(473,932349587209011350),(479,1585335794821341201),(481,1153061707439792191),(483,1878069771338817604),(489,1139547609352085652),(492,140204444524760),(497,62871005538427247334113413),(498,169882936098924),(499,7969961829217642086441),(502,1026874047126208553),(503,1139534415682797773),(504,1126020867820282043),(513,563003285104361501),(514,563003285842878534),(517,1153045214363574432),(518,695760084921420339375214526517),(523,2531968509808883954089416154541731957816832005596695085100),(524,136904097587398),(535,1139537714687459534),(537,15237452008780970213426),(538,38085775467805539186163720),(539,70126147123818736689520804),(540,98966516703367),(541,6198754580443628371990),(542,14648192030184112226374),(543,1121522766153736407),(544,9445881521099062771887),(545,66498890018092737658667048),(546,42207532655818064223487422742362464392),(547,8449599697538260811982),(548,13209409044479287631951),(557,32947139726638968994381852),(560,17114554525),(561,63475837256996001871011892),(569,855784546461073543),(574,1153060606586618013),(584,8707908163813708087502),(585,76171514082656976464781352),(587,224868919074820),(588,138553566355580),(598,9408956492909435781240),(605,1148544913673797815),(607,15238595941778422685775),(612,124832438024648248009474088),(614,13135667103081949831245),(616,14811038588914363713847305),(618,139103723774005),(624,15436906723),(628,13134568224772871036973),(629,9408965495159814340742),(630,6511270041595960152874774516006941),(631,616558823294245873397484912680),(632,193520556761167),(641,633896634412146261481529671855),(642,53332153065480),(644,2695185),(645,1148540514217558056),(646,572025878663102551),(647,986391683225854100),(651,846777896961876020),(652,123709958054086),(654,9408771827179080302737),(656,138003206406292),(658,9187293792608819937303),(663,628945781760990156851004973196),(668,64986515123335055805341793),(669,224855966539780),(670,208915598770235),(671,3121273),(672,15101255863),(675,9335043405928150999180),(676,1639370194458083372),(677,1639378441399271468),(686,69520577224711166858862737),(690,115465919361883271307444302),(691,1648386740299874350),(698,9150440845105727586454),(700,140204511453359),(701,1144045712428351662),(702,77078356174431381488050338),(704,3557179400),(708,1540287703718486023),(709,6510313489),(710,7674638247921580048519),(712,140754200338657),(714,53332622934064),(724,2695441),(727,3948067158065498464297),(731,124809335308436),(742,66525822763016),(744,66525151658025),(747,1139548160719028412),(753,1819524075560099884),(762,1144052860663316666),(770,1013431426019033128),(771,9335083947121561804964),(772,9445872497405791338684),(783,7748727289405614060789395989651518),(784,801727055402270867),(785,1157563659545428159),(794,9408969982263881269300),(799,1031425481885761669),(803,99135606872476204293734404),(804,860288146155643045),(807,218254266122244),(808,1751958533056086060),(809,222652312633348),(810,224851335888900),(812,9371909852130196578344),(813,12282208403),(814,69827377963116),(815,1144037465621446861),(816,3547445),(819,3318031),(820,3481873),(821,855785096552194183),(822,3252503),(823,9408654724793481052317),(824,1256562576193077324),(827,137454121574547),(829,3514649),(830,3547417),(831,3318043),(832,3350811),(833,3416349),(834,414360306131902490),(835,3514653),(836,1788082989532782610),(837,14020912674531866746925),(838,188022797295635),(839,3350821),(841,3252519),(843,3350823),(847,1333121018595975206),(849,3547433),(850,1769972931565568044),(851,1751958535203831884),(852,1783483730447679532),(853,1769972933713313868),(854,1819512527466643500),(855,1842030525603495980),(856,229256563998828),(858,1139537163924217958),(860,37480611536681379444654108),(862,235851754471441),(863,53332488298513),(866,1139536064412590180),(868,633902377621617324592161013894),(870,136351858475049),(876,3547457),(877,314474553005990655443782287404),(879,3285317),(880,38387305919409498479910956),(884,8191250689517230866567),(885,3481929),(886,3514697),(888,1824016129241759820),(889,33249260510085932839911446),(890,21475172369),(891,3318109),(892,80273342496875),(893,756685010740740136),(894,1026900988382969956),(895,1134987379439861884),(896,32040076400018327283007504),(897,314474552969070140199497277476),(898,1143994578694602878),(899,76169374120719644240347284),(900,3449175),(902,1544804499565822014),(904,140204712419449),(906,963850593599782998),(908,100065357119620),(914,1720480069539602523),(915,1035908187637710950),(918,140754200363233),(919,3449189),(925,3449191),(930,37480722140559335242121220),(934,1008886589873487968),(935,1720444885033164879),(939,657604719426961424),(940,1040432681274671254),(943,3121529),(944,110629920931005530200719430),(948,140754468692184),(949,544994935452770372),(951,1153058409375260853),(952,991280),(954,13909844948905871671304),(957,8120877109),(958,13135468944696331903017),(963,871547570499917315161912098860),(967,93091199058786144848519174),(973,102266460979345),(977,1237113),(978,180326685523973),(982,15385971721688897200169),(990,1153060607593250989),(994,1139538264174731440),(996,1117012568181407864),(998,139103322169492),(1002,9224227824150620070045),(1005,18790670343),(1006,16778936483),(1007,7342659925882862485639),(1008,2629769),(1009,139102717714579),(1017,9445804950009323200717),(1034,1711436584052203597),(1044,32947139744644019507281964),(1048,68727597662261),(1049,855784546460033047),(1050,991294),(1051,175930383654953),(1053,1116972980930379896),(1055,139102583545977),(1060,4605550355066003954180154020446236104320204844),(1067,193522435891277),(1073,262472608100405040758483435564),(1078,1612345298024652847),(1083,572025880273592390),(1085,153937466695687),(1087,140204712927415),(1091,1540287703718486098),(1095,6493974569610130817159),(1096,828761848849604741),(1097,855785096552554646),(1098,999917328870719671),(1099,1720444885033271358),(1100,1144014920800567422),(1101,3416421),(1102,51682885550102),(1103,423386198426435592),(1104,3383639),(1105,3416445),(1106,563017030140936284),(1108,4612235513113774637133),(1109,1071984270166614182),(1110,1117016417478754424),(1111,6308945939),(1113,51682885410838),(1115,138003475005588),(1116,9445872506202152960148),(1117,11275468921),(1118,3383679),(1120,20670210101),(1121,981885336094474395),(1122,968375087236694163),(1123,1612349146651205702),(1124,2892061),(1126,563017030408970281),(1128,118761685811348),(1129,140204712886460),(1132,210562987049040),(1133,9445881510652762488994),(1135,470472832268456805746699124823),(1136,1148519072331514006),(1137,1148519072331612310),(1138,1139538264443338948),(1139,563016481123377220),(1140,3514721),(1141,1724939137335443543),(1142,436900846270488598),(1144,123625283092460846325055492),(1145,9445746397716005191887),(1146,139104932921569),(1148,1477288986585784361),(1149,1540300898462031959),(1150,9408884439714182652111),(1151,7932987261437885997188),(1152,24741763383304),(1153,1122425),(1155,140203236532443),(1156,32039854985043497118449708),(1157,9408839381174900383916),(1158,828762948495523990),(1159,103366442524819),(1161,1044961019980849285),(1162,1603450798913003525),(1163,1153060607526084765),(1164,208923115118717),(1165,68727665008732),(1166,881501563282706316697627066372),(1167,4095636594410358423596),(1168,3416373),(1169,1153060607593390268),(1173,115465033918169381509677135),(1175,4685936919365754150934),(1176,1148541614803321039),(1177,139103322169540),(1178,8120680496),(1179,3383655),(1180,140203236565127),(1181,1720444883154198590),(1184,9335052421375286984858),(1186,77380550686333686760734917),(1187,67102135271651103778979985),(1188,76775349870719781284741294),(1191,1153052362061488304),(1195,53332153065494),(1196,3375166),(1197,69827377725502),(1198,2629929),(1199,2751758353),(1200,136904768676024),(1201,162730942472230),(1202,34087612104721),(1203,33551602663466231273193518),(1204,125358352932996),(1206,3449161),(1207,9298010288047657279635),(1208,436899746759098376),(1209,436900846270726152),(1210,140754200305848),(1211,633901773380099974109601497269),(1212,262474420308376188456381071364),(1213,1139514621721690274),(1214,3449129),(1215,136904298913976),(1216,936844940499099784),(1217,9445881505702342918306),(1218,563017030140919888),(1220,828762948898160788),(1221,12618144956902162448454),(1223,139102919516317),(1224,229256563753013),(1225,13134545706772720951337),(1227,563016480384589841),(1233,3579091739247999860806),(1235,631425288912419899384035377314),(1236,53332622934078),(1238,4161183794),(1239,77380034150470326601253037),(1241,1153052362061512877),(1242,140754200363223),(1244,26642366473),(1245,1148555905367113890),(1246,68727664902206),(1247,4686036005155699957847),(1248,8191210138978240086161),(1249,123315045764145496264917068),(1252,194072191664181),(1253,1153061709118447799),(1254,138551150108828),(1255,3407889),(1256,507926),(1257,14093884498193632993367),(1258,76473265944715673285705885),(1259,3448840),(1260,5369282568),(1261,7748194937404919201578057411706924),(1262,120411020517526),(1264,18791718920),(1265,238046213783557),(1270,208915598663771),(1272,549700692219197857197966205078),(1273,1017933926738911410),(1275,115457101795687044351639596),(1276,121504424468533),(1277,9187491979584290947217),(1278,2293911),(1280,1121500773102297223),(1282,846777897297813668),(1284,38387490413869084560539692),(1285,1044961022799282309),(1287,8117504253867792375965),(1288,1121496924677243028),(1289,436899746759081992),(1290,140204712845519),(1291,1148544913942167758),(1292,67103315912816914985099409),(1293,9408852906269715611783),(1294,1783483732595425356),(1295,851279847053607069),(1296,1445725305884565583),(1297,1143993478645817425),(1298,141303955308668),(1299,3579091736498750930966),(1300,2695176),(1301,139104060448956),(1303,136904567431383),(1304,1139538264443338916),(1307,1860043277261791270),(1309,828761849185280148),(1310,43985162911752),(1311,756672915240050728),(1312,1121499673590669476),(1315,11275468809),(1316,1265581320789745743),(1317,53332488617992),(1318,1121500773102297238),(1319,436900845599203336),(1320,139104932921528),(1321,139104932921560),(1322,69825297104949),(1325,3481897),(1328,9445746397715736682656),(1329,1022608598670481767612419940439),(1330,1148555359906676919),(1331,136903694672041),(1334,140203706245310),(1335,7047228249940882546696),(1336,3449113),(1337,2629913),(1338,1153061709319880894),(1340,9445746394417134690464),(1341,855785096552300595),(1342,5192923322692636696759908521181334),(1343,18790817814),(1347,1022594089789736408351708528727),(1351,69827377963100),(1353,9445881507351677558934),(1354,123709958054038),(1355,175942530408493),(1358,8191075029339883053191),(1361,56630687735830),(1364,279245719435616264),(1365,140754602909886),(1366,1121523865061089461),(1367,124828380101258145113579607),(1369,828762948898250902),(1370,626473526762809314453939830934),(1371,1612349146651205670),(1372,55617339782627599774916695),(1373,828762948898177174),(1374,75264081897717705106325636),(1375,8301827554674377588872),(1376,66497856797758229383905413),(1378,1612345298226176038),(1379,16778977443),(1380,208915733127260),(1382,136904097587350),(1383,140204712845475),(1384,1720444885033402430),(1385,1139528916379541661),(1386,1130533264211607716),(1388,9445881505701738938530),(1389,16711983329),(1390,139104932864184),(1391,1153060608666992797),(1392,17114554531),(1393,113949375732655659655233606),(1397,140754200223928),(1398,129757943210147),(1399,13209345994085242626116),(1400,1139540462862303411),(1401,224868919074857),(1402,140204712960188),(1403,14093884498192760496175),(1404,139103322169477),(1405,1148548761762848891),(1406,1585336894333083677),(1408,69827176415294),(1409,1333121018059104261),(1410,108313439338637),(1411,140754468380829),(1412,169328750534692),(1413,990910679371653277),(1414,1139529467074879645),(1416,1117015317564457080),(1418,262472003637472711597468532780),(1419,138003474841748),(1420,25503432811),(1421,68916889231285583149793437),(1423,208915598639163),(1424,1117010915222388856),(1425,1720444884831576111),(1427,9150431836806961201300),(1428,9408979010358152020125),(1430,126457864577158),(1431,4575283472122610548780),(1434,162730472669201),(1436,53332622934057),(1437,991273),(1438,14429741119),(1440,140202833797270),(1442,1837528577726980174),(1443,1148536114761842854),(1445,1612464595372122159),(1446,18790817797),(1447,1261088169677340804),(1450,991254),(1451,8120352776),(1452,9408884439714115485872),(1453,1603340847884836932),(1454,119696643221691613122904093),(1455,1139534415682830481),(1456,210015244607582),(1457,210015244501051),(1458,140202833838225),(1460,120960709066900),(1461,14094897809210108289103),(1462,1711436586065633325),(1463,21475876923),(1464,136903627415685),(1466,108312969494662),(1467,180326417072145),(1469,53332622835720),(1472,1148555359436914878),(1473,1860043276791988246),(1474,47832312872979),(1476,1013430876867543236),(1477,3088713),(1478,1148545463832068262),(1479,14094897809208564785231),(1480,990910128676315293),(1481,968378385771675814),(1482,991240),(1484,140203236532407),(1485,76170591758970140002320532),(1488,932341890627543180),(1490,32947139744651717431099436),(1492,140204444491960),(1493,3557105700),(1494,1819512527466668073),(1495,1044962122311065775),(1496,140204712566957),(1497,1148548762098712766),(1499,393257),(1500,1072113504749881067125931802632),(1503,69827377741886),(1504,122060220711062),(1505,507912),(1510,1026939476390346884),(1512,1153060608197230779),(1514,1153060609606820028),(1517,1026922432013565992),(1518,9408974512256620175567),(1519,193520556679197),(1520,77380661366798129219485894),(1522,563017030140936221),(1523,6715317473099811397726),(1527,14942434715138039472204),(1528,14610393321811267543116),(1529,22542538801174),(1530,136903963369620),(1531,140204444549335),(1532,1148536114828992690),(1533,9445872513348978147415),(1535,1585335794821480477),(1536,1878069770264682532),(1537,2535563671855633374897740915769373),(1540,99515802632220),(1541,896315842521899142),(1547,1720444885033402462),(1548,53332622835753),(1550,66498484090639526938181777),(1552,140204444549336),(1553,936844940499099788),(1554,140754603163823),(1555,6789217068525882196125),(1558,193520556818511),(1559,66526963794000),(1560,1603350193599430733),(1562,130307430326404),(1563,13209454080476299665487),(1564,121509860581509),(1565,1612345298024800335),(1566,12102523333613684621382),(1567,7674638256168252850309),(1569,21475205137),(1570,11073396744),(1571,2293777),(1573,14093884496543895789647),(1574,1333122117302255623),(1575,193520556818449),(1577,1139548160517742812),(1579,1153060609606852828),(1580,3800466180030908203016),(1581,563003286044246099),(1583,139104932790456),(1584,1121522216464916676),(1585,8486475169637499846790),(1586,1564793),(1589,120960977502356),(1590,1144032512986611838),(1591,1044961022799421613),(1592,1153058409173934249),(1594,3375225),(1595,129757876101284),(1596,140754200338616),(1597,140204444524728),(1599,824251100920053800),(1600,118761685827734),(1601,815243901531111464),(1603,139104932896952),(1605,1477237308465381417),(1610,136903627669652),(1613,972895730301067399),(1615,1153045214162165920),(1616,120960776290437),(1618,8121065517),(1619,1153061707239112879),(1620,8302034753247350751377),(1621,269902968603732939256145231916),(1622,125908712800453),(1623,8301967182757513920662),(1624,1153061709118496990),(1626,1153061707440578750),(1628,1153060606586691772),(1629,1153061708313141311),(1630,140754602811582),(1631,1139548160517439645),(1632,8523251547150365147271),(1633,1013430327178879126),(1634,23958298660),(1635,972895731106570390),(1636,1153058408301519029),(1637,1148557009912316094),(1638,118761350340756),(1640,9187491980684071469263),(1645,1031448024223162516),(1646,1031446924644434117),(1647,59485103001838241747662088540269125636),(1648,32038674262799146375233540),(1650,999917878962151559),(1651,136904097587335),(1653,8560050449808729710601),(1655,136904768757975),(1656,9445872513349582553256),(1658,139104932896993),(1659,139104127328388),(1660,18790662161),(1662,8191286718314249896071),(1663,77380661308244735987212496),(1666,9408852908469007302810),(1670,4685968444013859700798),(1671,7563957791726800871560),(1672,139104932896984),(1673,1117020816129425449),(1674,9445881511201579065520),(1675,69521425955105635693084806),(1678,1148518522240155798),(1680,1135030266232430748),(1681,140204712960220),(1683,140204444549304),(1685,126457663250599),(1688,9445872497403442348194),(1691,21475205161),(1692,1333121018059104264),(1694,169331569106989),(1696,188023401275411),(1698,9408654726442077364369),(1699,140754199961769),(1700,75264081708555524902273188),(1701,1612349146651181143),(1704,1612349146651205719),(1705,108209708004949294739423238),(1707,1121496924677243037),(1708,99516138307731),(1709,8412634140247971733645),(1717,66526963793937),(1719,1148555359436914863),(1720,1148557009912447198),(1722,9445746397714998100125),(1724,1720444884026613847),(1725,314468810017979606455237853228),(1726,20670013493),(1728,193520556818509),(1729,1022421581300023446),(1732,139104932520105),(1735,8412679160296561352741),(1736,1134986279256858705),(1737,628944875140655635248625090734),(1738,1071984268623061157),(1742,999917878961954963),(1743,1585326998728343629),(1747,1153060608667254963),(1748,124809201172684),(1749,103915929854108),(1750,14610298741271156154444),(1752,77078245444448234050519202),(1754,990907379897245829),(1757,10920927384338698674184),(1759,1040453574143393927),(1765,7305658333200229924999),(1766,140203236565190),(1768,15237582618667923464254),(1769,262474420123940274566078980100),(1775,139103120875677),(1776,810733704968315012),(1779,140204713124047),(1781,855785096552431751),(1783,633900261816956552704962044024),(1784,1035947774888738918),(1789,828762948898046100),(1791,140754602934447),(1793,140200551743650),(1794,169333045501988),(1795,633902378433319108630298624204),(1800,1603338098971279396),(1805,76472675441733133644497041),(1806,1031427681043259561),(1807,105015642783906),(1812,1819630179841818665),(1813,1040432131384615062),(1818,1008906931979452512),(1824,9335183030162929942732),(1825,1720550988039798831),(1828,1116993323036344440),(1830,1121522215793655977),(1832,828762948696924326),(1833,77380661434337277001351325),(1836,136349106503689),(1837,1044962122311000230),(1839,1117016417612955768),(1840,1139534415548506272),(1841,1148554259388268664),(1842,1139548160047980764),(1843,1139536614974202025),(1848,1153061706232332450),(1854,60150848751903525773131908),(1855,108202661326193491427246103),(1856,1135007721545826428),(1857,5152286701149666038394332898271368),(1858,824256600089084054),(1864,7674777876553801015432),(1868,70126220757663846895992982),(1872,140202699489462),(1873,15238397770200477524021),(1874,6493961058811382956168),(1876,136904834859108),(1878,8818399452329718177942),(1880,29058572324),(1881,837764099563708551),(1885,3557064712),(1886,9445872497402972487837),(1887,139102919524548),(1893,9408978992213727133853),(1895,945824577910272770929064509484),(1897,67102135271651103980306574),(1902,262470492037476325645896499244),(1906,8781695141208057848015),(1907,1481744757457436759),(1909,1130507972356915350),(1912,1603336999258103813),(1915,77379554490089513927573649),(1918,1139532215585407016),(1919,1022421581367271574),(1925,127558852305022),(1928,55528894308360),(1929,6778429481),(1930,229254952820777),(1931,11363671786494479417350),(1942,222652312657926),(1946,8707908163813372534948),(1948,140204443983974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733144 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fd440182d504ed 0xddc08e42778926 0x4ac38f86870986 0x12a41ac42d59322) (w 0xdde1ed8acd198e 0xddc249c0f50fe1 0x2934002437784ee 0xbbc31b8aaa8a63)) (q (w 0x1e9c00284ed0612 0xb5400c455b88c2 0x1e9c22b855b0033 0xb563fa87fd08c2) (w 0x53a00cc4570031 0x1fc208fc151023e 0x27c08f855b8602 0x1e9c06d80d50df6))) (q (q (w 0x6625987fd0032 0x54408a8637059d 0x27c276830905de 0x37464180d70f4e) (w 0xd642598019000a 0x264200cc7f505aa 0x27e33a840d08a6 0x943fd87fd09de)) (q (w 0xf9454b42cf8fea 0x6c38142d5841a 0x242436d86530666 0xea418682d50bc6) (w 0xbc4179844d08a6 0x177c27780fb0a1a 0x39c0728019100a 0xb3c07e810301c6)))) (q (q (q (w 0x943fd87fd0fea 0x3ee21283768033 0x6613b88030032 0xb3e65e8aab06b1) (w 0x4461b384a70221 0x201216ac4af06b1 0x9bc00243778a1a 0xf9662d89a284df)) (q (w 0x14292832f1139 0x13b624080250ff6 0x114c277c40d0205 0x15b6197856b87ca) (w 0x12ac45083691009 0xd6438e87230742 0xe3c1dc84f10122 0xc343328a1d0452))) (q (q (w 0xea403589b90612 0x22cc072856d00ca 0x10141f2833108a6 0x943fd87fd065e) (w 0x3b7413e40918902 0xc241868229152e 0x178422688a486d3 0x200c04884ec8743)) (q (w 0x3ec3fa801904ee 0x13bc03284968123 0xd6c01287fb081a 0xe3c3fe8453089a) (w 0x115c3d3846106b2 0x10366e889588753 0x228c44385ad053d 0x1b3c36888a11242))))) (q (q (q (q (w 0x251c61f8c7e853f 0x1e240a9809b0792 0xa7c1868245049a 0xe3c37885e30412) (w 0x114c22687bf0ffa 0x10342ef84570f4e 0x2702126c0250ff6 0x15b44598a4701c6)) (q (w 0x1fc41268359021a 0x201432c840d05de 0x115c3d387fd0752 0x9363fa80250ff6) (w 0x227c3f88363148d 0x943fd832f0cb2 0x3514748429f8fea 0x15c52383b702a6))) (q (q (w 0xcbc3df889f144e 0x53463f81c286c7 0x2c405c807f010a 0xc3417782450a3a) (w 0x350438786d90612 0x1fec3df80571372 0xcbc51e809b004a 0x28f2058c0250ff6)) (q (w 0x943fd832f148e 0x2c20a6c0fb0fea 0xd8c25c814d02a6 0x287414f846106b2) (w 0x934002852512ae 0x9dc01287fb0ffa 0x6407d87f50122 0x115c3d38453089a)))) (q (q (q (w 0x18dc65e40199006 0x18dc2ad82ce8123 0x3ec00c87f506ee 0x50200cc80304ee) (w 0x18ec10140b181ba 0x19d44908f1681bb 0x1e2462383310283 0xbcc2a081570fea)) (q (w 0x149c24087f914aa 0x190c39684d9099e 0x37606e88050ffa 0x21e20a6c3011555) (w 0x82c70241c38182 0x80e652830d0bfa 0x12105c2df0009 0x61400241918322))) (q (q (w 0x9361498004830b 0x1213bc2970009 0x224c00242939122 0xa5614a8004852f) (w 0x1214fc2b70009 0xa6c00242998532 0x38613c80e08537 0x1206cc0d90009)) (q (w 0xa3400240d781ae 0x37e06f8004851b 0x12147c28f0009 0xad4002418b8316) (w 0x9ae1358004856b 0x1215bc27905cd 0xb64002426d84da 0xb6616d8004859f)))))) (q (q (q (q (q (w 0x120c6c18d0009 0x9e416041938326 0x66613c81988583 0x67a0cec2790339) (w 0xa44002419f84f2 0xb6e17180048523 0x1216fc2e10009 0x290400242e1940a)) (q (w 0xb9e6fd800485c7 0x121b1ca1f0009 0x1dbc00243779422 0x125e51d80048753) (w 0x12276c7070009 0x2acc002452592f6 0x15b658680048ab7 0x12069c0d30009))) (q (q (w 0x2e4400245779762 0x160e59380048aff 0x122c3cb1b0009 0x309c002407980f2) (w 0x168e60480048b3f 0x122e5ca010009 0x356400245cf97b6 0x179e4c480048bb3)) (q (w 0x12300cd570009 0x245c00246259a8a 0x192e58380048c73 0x12326cc0b0009) (w 0x9e46d546579b6a 0x199655a80048cc7 0x12348c90b0009 0x19bc002469d9c56)))) (q (q (q (w 0x1ade70e80048cdf 0x29f2363ce670009 0x25dc00246cb84f2 0x1c1e69880048db7) (w 0x12385c9130009 0x3324002457d8afa 0x1c6e13c8abc8e2f 0x378229cc2790a71)) (q (w 0x243c002473184f2 0x1cd663780048e67 0x1213cc2790871 0x30c00244398c7e) (w 0x18fe55d80048187 0x1239bcad30009 0x10dc002473d955a 0xc0e1818004886f))) (q (q (w 0x121abc3570009 0x5940024197832e 0x1d4e585800482cb 0xd4a002c0b10009) (w 0x1c52058c74f072e 0x13ea075c0f101d6 0x1d562a785a106fe 0x17c62f8826d0b79)) (q (w 0x1d8e13682cf0531 0x111e21183db088d 0x1b4c4508a710249 0x287471481258d9e) (w 0x115422784890de2 0x21ec457864e8edf 0x20dc5a682f10d52 0x288452483091a6e))))) (q (q (q (q (w 0x276a3b7c4890ede 0x22f43948afd1b02 0x34dc339867d1492 0x348c091477f906e) (w 0x220425e844b038e 0x1dfc394888317fe 0x21d409286890cfa 0x16945f24125915e)) (q (w 0x248445182368b4b 0x1dfe0aa8d74846f 0x189a274c20d09d1 0x2e92313c5ef094e) (w 0x17f46258453089a 0x24ca3c1c5df0bfe 0x1e2e5158af919ee 0x126642d84991099))) (q (q (w 0x1b4445e88a30f05 0xdf42a447838d9e 0x1e1a2a4c5ff0bfa 0x23a415e479397de) (w 0x15243b9877712da 0x38a45b786af0e8e 0x2eac0b88783106e 0x242215ec5df00de)) (q (w 0xf7c5e6454996d6 0x29d410985988e8f 0x20dc69b83828eef 0xc9432b43838612) (w 0x188613786208f07 0x1e9c25e84870085 0x2642021c7f50fee 0x153424847a988ae)))) (q (q (q (w 0x6f223fc47f1b52 0x81a0dec3df07ba 0x12cc1da81cb0142 0x1443ef43dd8ade) (w 0x15440c984fa80a3 0x1f065388af287bf 0x195433c8a5b1899 0x2304204465595e6)) (q (w 0x12f4464811a8f87 0x46400f82808f97 0x57200fc6831242 0x46645e88a10912) (w 0x1b6445188e90085 0x17143b3875d0eca 0x1fdc40180191002 0x57614f857c8087))) (q (q (w 0x45c40184570085 0x2cc2854043896e 0x17dc51f88011996 0x92a2bec7f50602) (w 0x1fdc31d872d0852 0x22ea125c57d0086 0x92c400860516ca 0x1fdc180863b197a)) (q (w 0x1e22125c57d0086 0x1d9c33e8cf916ca 0x15f607188010b8a 0x702125c5410495) (w 0x53c11d804b0976 0x1294180857d0aea 0x92c3d3815508de 0xd8c0c885828497))))))) (q (q (q (q (q (q (w 0x16d406d88e30582 0x6ec5c089bb0df6 0x1e9c32d87bf0372 0x20043fa80c10086) (w 0xc042ba824b0fee 0xa1c22686aa8977 0x159c3a486a5163e 0x157c31785dd16da)) (q (w 0x137455b8b4b186e 0x28fc3fe84bb0ff6 0x1d7445187670db2 0x1d94474875b126e) (w 0x1fdc40087f50b8a 0xc042ba81a10496 0x29c37d42878c2a 0x36c5ca8b550ee2))) (q (q (w 0x29e2e2876511d2 0x15d40d08a370ff5 0x17143ad84810602 0x12ee40084b10fea) (w 0xd8c10f82c10eb1 0x22c1918139071a 0x12ec0dc81bb0df6 0x11e426083b7014e)) (q (w 0x1d943d388e90cb6 0x1fd406085c50086 0x1efc24084b10a16 0x1fdc18085751002) (w 0x29ec13e408b8496 0x329476740a78582 0x1d7445181dd06fa 0x1d6c45e85df1236)))) (q (q (q (w 0x329465541398b8a 0x177c3fe891b03ba 0xbcc2e2875d1146 0x305c24781bb85e2) (w 0x28fc2e2875b117a 0x10241eb8138843f 0x228410f8617065e 0x20d451f85c50eb6)) (q (w 0x123c0dd83088273 0x28fc2e287670db2 0x1d74451803e8377 0x17143b386d90612) (w 0x87e12587f0807f 0x32a2125cc9f06b1 0xd441a68a47076e 0x200a25dc3f7062e))) (q (q (w 0x12ec225846d151e 0x108c1ed841f0652 0x20142e487650dda 0x107e24f87a31682) (w 0x92a25dc63b1969 0x329420b424b85d6 0x197417881bb06fa 0x20142ef8139151e)) (q (w 0x16fc3fe8229043e 0x1d94376875b117a 0x107c3fa8a3f0b8a 0x177c45e84168377) (w 0x20d40dd8770843f 0x58c09c81808377 0x2bdc4e987fd072e 0x1224016875b117a))))) (q (q (q (q (w 0x1d94474875d1146 0x177c0dd87f70b8a 0x12fc4b34181947e 0x2bdc4e987fd0272) (w 0x1224016875b117a 0x1d94474875d1146 0xf5c51f85df0b8a 0x1d6c45081811316)) (q (w 0x4e60dd87f70b8a 0x17143b288e909e1 0x19ba0c0c1bb0fee 0x7bc1b182990326) (w 0x29c3fc81b704d6 0x22c14386fb0aea 0x1fc400b83010cb6 0x10043df80e30a76))) (q (q (w 0x11341ad80fd0117 0x16fc3fe84bd1b02 0x1d9c330867d147e 0x20142e2876511d2) (w 0x100409c80430f4e 0x60406081bb0fee 0x82c0c88298814f 0xa1e0c982988323)) (q (w 0x2d54045885706b5 0x1e9c0c080a70906 0x1ff409c88050086 0x30451f84010b7e) (w 0x1d9447487670cc2 0x10e0dd87f70b8a 0x22e312807f1741 0x225420d80310ae9)))) (q (q (q (w 0x1fc425880f517f2 0x1b64160830905de 0x16fc40285c50ece 0xc602187f507b6) (w 0x11341068b6f0a91 0x17f4721877108a6 0x1d9c36c85df1592 0x1d94474875b117a)) (q (w 0x113425e40a78b8a 0x12a416a4139890a 0x1fdc3fe80a68303 0x3072018c0310376) (w 0x1bc401f42d588f2 0x23a409c8453007f 0x177c2ff85c50eca 0x1e2220bc7fd072f))) (q (q (w 0xedc1e083b50136 0x1fdc2b7810f185e 0x10c3fa81810376 0x3cc67e43b586b2) (w 0x15fc10c8b751c06 0x20141da844b0266 0x16fc3df8583082e 0x34c0f781bb0fee)) (q (w 0x10c3fa81810062 0x10ea099c359071e 0x105418b83dd0792 0x53c1fc857f01c6) (w 0x1efc1da8e030896 0x7bc0dd87f707b6 0x28402187f50302 0xe5c402421986b2)))))) (q (q (q (q (q (w 0x4cc10583630432 0x1efc3fe8359071e 0x4ce0dd87f70062 0x1bb405b8b770f11) (w 0x1dc404e8765048a 0xdfc37d80050b92 0x15fc18b83230712 0x1fdc3df813308f2)) (q (w 0x1fd401880d30376 0x2e2c5bb40058086 0x15fc18b81338b92 0x10c3fa81bb0fee) (w 0x8642258d6a8433 0xc400281530f12 0x1e22002c1bb0fee 0x8660dd87f70266))) (q (q (w 0xbc37d80f31539 0x31ac18b821902a6 0xd9c23384a9021a 0x10c3fa80d3000a) (w 0x2ffa002c03103de 0x1b6447480af0726 0x171461787670eca 0x1e9c22b85ff0bc2)) (q (w 0x14fc0dd87f7000a 0x60444a87f0800b 0x36c1fe8323021e 0x11ec0dd87f707b6) (w 0x10c3fa80051006 0x154c12e89d48063 0x21c1db80b71846 0x225424081810982)))) (q (q (q (w 0x54c37d8095021e 0x1efc3b288e90cb6 0x200c018847b07b6 0x1fdc02187f5000a) (w 0x1dd2018c5c50376 0x23a405bcc4f0902 0x1fd452383db0eca 0xc43c483c10086)) (q (w 0x17140dd87f70fe2 0x68c50a8efc8063 0x866021877a8347 0x200c02181a30fe9) (w 0x82410341a3800a 0xc2430885e30bda 0x1bec6e581b70a4a 0x2f41dc80830de2))) (q (q (w 0x426083cf0aa6 0x291c02e84810302 0x3d45aa805700ca 0x3bf40818bdf112a) (w 0x19f4474833915fa 0x1d9c3b287f10db2 0x68c40285c9021e 0xf6c3df87fd0432)) (q (w 0x1440180430fea 0xc43d381bb0fee 0x3b477e8442800b 0x106420e84af01e6) (w 0x14400842507b6 0x139c13387448063 0x1cac13e8d3d122a 0xbbc02840438d76))))) (q (q (q (q (w 0x10c45e861d0fe2 0x184c305828d0bba 0x137431e8c5f1b4e 0xc5c65683870ff2) (w 0xdbc66683f7006e 0x6044028efd0686 0x120425884a9095e 0x17dc21283db0ff6)) (q (w 0x1440080250062 0xc4249841a8063 0x14400842507b6 0x1fdc2a087f08063) (w 0xc4002880101f6 0xc5c284834e8063 0x291c0de832f07ee 0x55c1db83cb0f12))) (q (q (w 0x1fec66884d3099e 0x10a401887f5004a 0x10e00288010c86 0x273c4c887170fe1) (w 0x1440086430852 0xf1426b81570f12 0x190c021844b0c0a 0x3b600288010852)) (q (w 0x3b41a2846d0085 0x3bf2021c0051002 0x18c46b8812d0ade 0x10c3fb80190f7e) (w 0x542076c0051002 0x4143c482ef0136 0x1f2c2c589a901c6 0x33c4459844b1dfa)))) (q (q (q (w 0x1fc4293863d0752 0x200400c87f50246 0xc40768659000a 0x48a076c0430fee) (w 0x3ce31e85d30a4e 0x11ec0188bfb0fe9 0x1fdc00c80ed0f4e 0x18f400288010086)) (q (w 0x200402187f70032 0xec42cb4043800a 0x15346788efd074a 0x200431e80430a4e) (w 0xc43fa8123000a 0x181426580dc8063 0x1fc438b84a30496 0x643fb84290086))) (q (q (w 0x190c00288010062 0x200401880190fee 0x18f46784005800a 0xc6012843e8033) (w 0x3c5a021c3930455 0x20d43b880dd8452 0x3ee238892281db 0x37c2082c4a31ded)) (q (w 0x3b92087c7c9004a 0x32e47204181874e 0x68e23686090c1e 0x38a20ddc5530b39) (w 0x20ea10ccb4d0ca6 0x8ae002807300e2 0x87a017c0db005d 0x1c0421e424b9af6)))))))) (q (q (q (q (q (q (q (w 0x123c1cd4339943a 0x22f4450874f0ac2 0x3dc0db8e8486b3 0xe6e35b8004872f) (w 0x18321d3c06d1551 0x149c31e84f50b62 0x55c4fd43b58a9a 0x1a6c6dd824f0f22)) (q (w 0x10a4236829f1e2a 0x149c421806f15ba 0x207c6c4800511ea 0x1056020800087bb) (w 0x149c1f68d8f1d75 0xf74420806f038e 0x18e0318eba87bb 0x363c2a68f350031))) (q (q (w 0x18f42e98bab02de 0x207a20bc3dd038e 0x18f41ee84170752 0x146c4881e87bb) (w 0x2cec00243dd87ba 0x1d9c36c801c882f 0x1d94474875d1146 0xefc09c803e803b)) (q (w 0xfe2e2876511d2 0x120f6c1ed0009 0x3934002418d831a 0x123c3a78ae28833) (w 0x1220dc75b117a 0x12bc14141e983d2 0x2a5c11480c88507 0xe436c86610612)))) (q (q (q (w 0x2e545aa87710ece 0x30e409f40c98b8a 0xa7c5d4413f8966 0x107e07a8296883b) (w 0x51a111c25d0445 0xcac20d443b812a 0x3ee32080fa8837 0x207a1c5c5e90715)) (q (w 0x14a4472443d8182 0x110e31d8cfe887f 0x1f1a238c5410e31 0x30409187e51b12) (w 0x2124197821e8927 0x35ea10fc8bd16c6 0x1974721821f16de 0x1d9c36c85df16da))) (q (q (w 0x1d6c45e875d1146 0x87e2e387650dda 0x146458f150dcd 0x299c39387170997) (w 0x1f9401286430852 0xc5c37c8719043e 0x124c37f86fd06de 0xc3c23887150642)) (q (w 0x299c2658f38843f 0x1d5a249c41d0852 0x38c33e8cf916ca 0x31942e282b30ece) (w 0x5ac18b84931076 0xc8437e838502d2 0x1c54187821f0fda 0x174210fc71908e2))))) (q (q (q (q (w 0x20ec0028727065e 0xc5c29385290a36 0x132e10f83268927 0x1d7457688a31231) (w 0x30437f85c50926 0x2b6c3f24493861e 0xc3c23887150926 0x18ec2c844938996)) (q (w 0x12ec570836c89a7 0x1fb4269883b18ca 0xc3c10f84cb0926 0xdb64c983ec843f) (w 0x1d0c2428b630ca1 0x367a249c54b165e 0x2d2c61b849306ea 0x13743b58e11041e))) (q (q (w 0x1b6418b86f90e4e 0x24dc3ae889b0ece 0x1d94474875b117a 0x2b3c38286fd0b8a) (w 0x1fa410f874d0e2a 0x2c8c4b34375861e 0x2cf449a861b1276 0xc9c2ee839906de)) (q (w 0x1be41ba84fd158e 0x1bb43ad88bd062e 0x2b3c38285c50eca 0x1fa410f874d0e2a) (w 0x33ac1a84375861e 0x1d5c2e886ed000a 0x172409983290eca 0x2dd418b83150a2a)))) (q (q (q (w 0x87c3a6830f02d2 0x1d7433087ac8267 0x142e383ed0ece 0x1bf418b81330a46) (w 0xe82099c21f0e9a 0x94435986ab13da 0x1d9c36c8b4b0ee2 0x1d6c49b875d1146)) (q (w 0x1be45778b770b82 0x1bb43ad893709ba 0x1514708820f0eca 0x17043ae889b16b6) (w 0x1c9c18b821f0e9a 0x1d7444d836d0dfa 0xdd409987270b82 0x1bf410f874d062e))) (q (q (w 0x109453387188267 0x264c0bc8cc486db 0xdb400283ed06eb 0x1bf410f874d062e) (w 0x4cc3f280250e4e 0x276a099c30f0e2a 0x122409ccb6b0272 0xa7c0fb436d8bbe)) (q (w 0x1b9c3e3889b1326 0xc5c01287271916 0xe6609986fd061e 0xbbc07182b3057d) (w 0x1df441a8a7f03ee 0x198433e816902d6 0x17143ae889b0ece 0x48c1cc883b038e)))))) (q (q (q (q (q (w 0x1bf41878317038e 0xacc3e342bf8266 0x5ae0b4816b01c6 0x1c9c26e8aef0589) (w 0x2d5c02b81e70a46 0x15141b6816b00be 0xbbc122820d0452 0x23a441a877111ce)) (q (w 0x228449b88bd0dda 0x1bfc2e0875b0eca 0x2dd418b86f90182 0x1d3437e830f02d2) (w 0xafc0028133043e 0x97c035875680bf 0x5a45ba805703ce 0x1f9415f80050a5a))) (q (q (w 0x1c620b5c30f00be 0x143f686371a8e 0xc3c02f87e5057e 0x1d5c3918c4e86db) (w 0x25241a8825f0dd6 0x7f418b8327065e 0x1c9c15f80050a5a 0xc3c02f87e5004a)) (q (w 0x1d34244861502d6 0x17e1b68133043e 0x31c415c858f1a91 0x13d418781690f8e) (w 0x2dd418a805f0a4e 0x177435886e68267 0xfa438a87dd1916 0x1fb431b8c21136a)))) (q (q (q (w 0x1d3418b86f9057a 0x9439384e3043e 0x13d42a18a310dfe 0xc3c5ba83150a4e) (w 0x4ce099800500be 0x4cc0fb829f0f8d 0x149c18a8b751462 0x79a099c30f00be)) (q (w 0x14294825f1206 0x2ddc3ab81691676 0x17c1878b75062e 0x4cc41d821f0e9a) (w 0x20ec2e087650dda 0x2cec41d405f8266 0x24cc0bf874c8267 0x17c0b686fd0802))) (q (q (w 0x5b4091871482d7 0x1bfc002816b00be 0x5fe02f893282d7 0x1d6c45e8ca50925) (w 0xbd435c41fd8b8a 0x130c2608501090a 0x7f4273834b068e 0x13745a58c37099a)) (q (w 0x97c0f385230e4e 0x311c5ca875700ae 0x1b64200816902ce 0x1d7444d87670cfa) (w 0x1d94474875b126e 0x1be40bf874d0b8a 0x1bf40b587110e0a 0x5a637f805f02da))))) (q (q (q (q (w 0x1bfc0b482ed0fc9 0x362438c416982d6 0x5a441f87e502db 0x11fa0b4c6ff02d6) (w 0x5b409180190a4e 0x1f2431e864b0852 0xd7c1b2836b0182 0x3ca00cc6ff02d2)) (q (w 0x3043e4801902da 0xd941b5835f0dfe 0x1c6c091401982d2 0xfdc23d80e081e7) (w 0x5b4079412387f6 0xc5406087c90032 0xd7c1b5836500be 0x1200cc6ff02d2))) (q (q (w 0x149c296812307da 0x3ce31e89b5084a 0x5ae18983110841 0x1c6426e869d1be1) (w 0xd2c1ad868f123a 0x12f4260844f0772 0x23a45ef816b0902 0x1d9407180651136)) (q (w 0x17245aa8b950eba 0x2cec00286c70dfa 0xdac1b283150df2 0xc4c079883b06be) (w 0x54499874d02d2 0x1c5437f805f0e6e 0x10fc20b416b8032 0x3b20b6c05f062a)))) (q (q (q (w 0x19845ca8b550072 0x5b437e85c90ece 0x1d34079883b0df2 0x5ac00c87151266) (w 0x17c37f81690626 0x3b61f6874c8033 0x3392079c5f307e1 0x3d40754169895e)) (q (w 0x5ae24f828281d7 0x33a0b6c63b0539 0xd7406540cf81b6 0x4160ab81048197) (w 0x20a20bfc00707c5 0x14d44b341fd8a66 0xa0e2998ba4843f 0x390a09fc0db027d))) (q (q (w 0x1c045429d8bbe 0xafe31987768117 0xea176c33306b1 0x14b4002403b89ba) (w 0x96612c800485eb 0x1212dc25b0009 0x6140024187830e 0xc3e2958004830b)) (q (w 0x121a3c5290009 0x148c002434b8a3e 0xae615c800486b3 0x1212fc25f0009) (w 0x1cc002425584aa 0x1c6038800480e7 0x120c5c18b0009 0x77c00242b5856a))))))) (q (q (q (q (q (q (w 0x6ae0d5800483bf 0x120d6c1ad0009 0x6cc00241af835e 0x6260c480048367) (w 0x120c7c18f0009 0x78400241d783ae 0x6c60d8800483c3 0x12152c2a50009)) (q (w 0x78c00241e583ca 0x7ae0f5800483c7 0x702002c1e70009 0x71c0cd41c1838e) (w 0x6660e381988337 0x1da0cec1c70339 0x71c03a4077838e 0x79e0e382c080eb))) (q (q (w 0xdea0e3c1c70421 0x2cec1a342118a6a 0x2f02160c5271076 0x112c2bf436d8962) (w 0x86c00a85fb0332 0x2ffc2ef84f70a86 0x5ac25887050922 0x23a438c88950902)) (q (w 0x171c3ae87651146 0xc4c188805f062a 0xb041b2836b06be 0x63427b40158032) (w 0x1984451833c86f7 0x5bc2e487670eba 0xdac24884f70a86 0xb041bd801906ca)))) (q (q (q (w 0x5600a831500be 0x3ac70f82b90559 0x198413d82630e32 0x1c142ef85fd0ef2) (w 0xdec4da80190c6e 0x13cc10d85430802 0x5441d84f702de 0x9ee160805f062a)) (q (w 0x66464a828f12c1 0x13cc27b821b04f6 0x17c18a80151076 0x86c0cc40158582) (w 0x145210dc4f309ee 0xd1c27b427b8366 0xbd40eb85d4851f 0x118c28642c19076))) (q (q (w 0x59c189801900be 0xe664dc84ee867b 0x1c0c2298561143a 0x101419e8b850a1a) (w 0x1d34382833d865e 0x1c5416086430c6e 0x6437c81d712c2 0xd941b5810f02de)) (q (w 0x20ec17a816706be 0x1c1419e8714821f 0xbd431b89610e4e 0x5bc00c86f9004a) (w 0x198417441d78e9a 0x1dc42e482290ece 0x1be40cf8209106a 0x112c600419f82de))))) (q (q (q (q (w 0x10ac2e283f70eba 0x5bc02f819f002a 0x59c41d80190626 0xf042e6419f8c2a) (w 0xba61a3837a8583 0x13da10dc5270435 0xc44288416782ce 0x1c1418a85691e16)) (q (w 0xd7e15c8718867b 0x1bf21bdc2f512c2 0xdec10d83e39e26 0x4cc1f4c31500be) (w 0x17143af80a68267 0xcf61ac833c814f 0xcf4393803b1e2d 0x8a433e8661126e))) (q (q (w 0x1dc441a87670eb6 0x67c14786fd0b92 0x12dc09980a70e0a 0x6418a805f0df2) (w 0x1d32099c3e91076 0xbd2099c13308e2 0x190c2e9852707c6 0x112c418883b07c7)) (q (w 0x17c00c80e107fe 0x13641e88b4e87e3 0x3c5c2c489f687ef 0xa744958d7b03fa) (w 0x5541fb863b0e0a 0x17e41be85ad04ca 0x22f413e8281041e 0x19f433082371142)))) (q (q (q (w 0x1d9c3ae875b0db2 0xf8c41d88310b8a 0x6437c83f108de 0x7f21f1c1330e2a) (w 0x2d94382829d01a2 0x83c1be875704ca 0x22f4623827d0502 0x1b6433e8661046e)) (q (w 0x17143b3875d0eb6 0x1c5400c86f91062 0xf8c214883b0266 0xf8c214883b13f2) (w 0x15140b040d18032 0xd04282835b1ba6 0xcbc03784051202 0x5e40318b850caa))) (q (q (w 0x1be40b0c21b0dfa 0x4cc38a831500be 0x1c9c00c80d10e9a 0x1db40f8420f804a) (w 0x97c264859b03e3 0x157c1ad87570d2e 0x26fc1db83b90782 0xa3c37e84dd0392)) (q (w 0x143422985d503ae 0x349c38285df0912 0x83c17a832f080a 0x1d3418a805f0df2) (w 0x94393801901a2 0x5841af81330e2a 0x17c37c80250e4e 0x1d340998715062a)))))) (q (q (q (q (q (w 0x1e3a0b0c01901a2 0x1d9c330867d10f6 0x37606e830883af 0x37401d833d0e4d) (w 0x8a40eb828f0dfa 0x24dc0cf83090406 0x1b6433e86611146 0x1d9c3ae875b0e0a)) (q (w 0x20ec2e280a70ee2 0x17c00c86f902c2 0x1c54068874d062a 0x1224162403b8266) (w 0x19cc1dd8937150e 0xc4c231810312e2 0x17c0fb84050a0a 0x1d3413580190bee))) (q (q (w 0xcbc63c86fd0516 0xa7c03780250e4e 0xec38c83a905ea 0xb8c0e0810e814f) (w 0x17d416582ab03fe 0xc4c1b585bd0c46 0xa7c053863703ee 0x17dc18a871904d6)) (q (w 0xec41d80250032 0x29c1bd8714814f 0x149c0b340d19076 0x20ec18a805f002a) (w 0x3b200ac0a70e2a 0xec41d829f12fe 0x5406880a70e2a 0x29e5ca80158e32)))) (q (q (q (w 0x7ea068c5c90029 0xbbc20f40dd9646 0x2dbc5b680dd126a 0x1bf400c86f90bbe) (w 0x5402f831505d2 0x1c12076c03b056a 0x9ac15a80ed17f2 0x29c037803b00d6)) (q (w 0x1d7445187670db2 0x1c64068875b117a 0x228c4f6801c814f 0x23a426183930eba) (w 0x7dc188401d8eca 0xc5438c82b504f6 0xd6401d80190bee 0xf5c478875081a3))) (q (q (w 0xcbc49b82c50ec2 0x33e2076c8a11a82 0x23ec380835b0a76 0xd4c61d80ed155e) (w 0x1e9438c815f056a 0xec37c832f1862 0x1d7444d87670cfa 0x1d9437689371142)) (q (w 0x1d6c068872709ba 0x29c38a80190b8e 0x2cec00a4019802a 0xba200cc6fd0032) (w 0xc5401d80191676 0x2afa00cc01500be 0x17e03f825f02b2 0x29e0d983590009))))) (q (q (q (q (w 0x34612d81890009 0x20412c80730175 0x1d9c00d8eb08103 0x6e2e280c9172a) (w 0x19dc064c1b10031 0x43e15c8eff0562 0x64200dc8790035 0x166a099c5b501b2)) (q (w 0x15844634161868e 0x96c12a820682cf 0x67e3198e528323 0x756213864303a9) (w 0x75e2a7832109f5 0x5420fbc3db1711 0x3142638241047e 0x1cc42cd85a10af6))) (q (q (w 0x21c12f8b6501c2 0x1b0c33d8c470f3a 0x3161e5835d0502 0xd4c22884490671) (w 0x228449b86eb023a 0x19cc33c88810d06 0xa4408180fb0cea 0xcbc43a84b706de)) (q (w 0xe4c19c40fb80de 0x474443835308a2 0x19e434188a10dd6 0xcbc08186750ce6) (w 0x314c1ea888103f7 0x66407d8b1707fa 0x21d427184b706de 0x7dc425886f00de)))) (q (q (q (w 0x3ee214846b0642 0x352c1a983950671 0x7ec49b86eb07ae 0x220408186730cf2) (w 0x13e456a84db18a6 0x21c04487b701f6 0xdbc041838d00f6 0xcbc43a84e3096e)) (q (w 0xc840fb884b10de 0x294214806f08d6 0x8432340a5879a 0x35044b181d3034a) (w 0x1bc197870912fa 0x29207dc96d1916 0x1b4c37a40a58a9e 0x1e740e9c24f01f6))) (q (q (w 0x212c43784e3014a 0x10a4235832103ee 0x63c062818c814b 0x124427d85b702de) (w 0xf2c2a78347071a 0x11ac190836106ba 0xd8406580a50852 0xbbc2dc861e814b)) (q (w 0x74407182b1055e 0x31645e88a10366 0x9fa065cd7d0d49 0x10407f418f84ce) (w 0xc841ff403d807a 0x97c0f6404188f2 0x333413c834281ff 0xc9446841d186ba))))))))) (q (q (q (q (q (q (q (q (w 0x39f464d801483ef 0x37c5b8837683f7 0x317c0e382f4841f 0x369c1cb421b94a6) (w 0xe141c382791d7a 0xc0918bcd064e 0x294c29383db0016 0x36c00a41238c7a)) (q (w 0x318a11fc3d30fc6 0x8e40e0424187b6 0x9cc07788c5055a 0x9961778a548473) (w 0xac4157864903d5 0x9fe0d5820684f7 0x52147c2f51a4d 0x53c084810b1d66))) (q (q (w 0x6342f3414b8296 0x6cc1ac81ea8523 0xc461be81fc8597 0x223a189c2f514a1) (w 0x84c0f2431580e2 0x158c568433d8556 0xae4189434185e6 0x305c4368b1486bb)) (q (w 0x1374504861b118e 0xe04220435f8bbe 0x154c1c5860b0a4a 0x6140f643618bd2) (w 0x11e0d68047040e 0xdae656847916d1 0x6be1ac81af1cb5 0x260a1bdc49b11e5)))) (q (q (q (w 0xcc0cc43818f7a 0x154412d85a0870b 0x63427d4387868e 0x286c68b438b868e) (w 0x1124076438d893a 0x1bb461887a506a6 0x226c450893702be 0xcbc3ae875b0eca)) (q (w 0x153c1c540ed89ba 0x146c3f94353995a 0x2d644d989a68727 0xeb41c643cd8ad2) (w 0xf6c21185190c5a 0x11c0f2438d893a 0x3c0048018808f 0x3e1e280098026))) (q (q (w 0x44003800d0075 0x102c64f80088027 0x2201dc42314f2 0x31da1e9c2eb0946) (w 0x13d21f1c1890aa2 0x3221f8c5590312 0xb82064c27b030e 0x62c13b427b830a)) (q (w 0x6c407b863e87ef 0xb7c13d43fb856a 0x10c4219427b856a 0x94406586b285bf) (w 0xc243b882030452 0x228c3b386610db2 0xa621fec5c90eba 0x2aac004440b8b76))))) (q (q (q (q (w 0x2220bc63b0976 0xf1468a441f8136 0xd1c0c687550012 0x11a41c044318c76) (w 0x67c7658009094e 0x8da0cfc633142a 0xefc1c0cd7d03fa 0x8a406586b304a2)) (q (w 0x1d9447487710612 0x1d7445186610406 0x32e2e287670db2 0xaa6154821303c5) (w 0xefe0d988ab168d 0xf3447e83cb0011 0x18ec24e8cb10b62 0x189c0044433920e))) (q (q (w 0xd8650a863306c2 0x54c04282590175 0x6bc2d88d6e84b3 0x6cc18082aa887f) (w 0x2f840c889ae8883 0x15a425281cb11b6 0x11a631d890706b2 0x7d417f8ead1b61)) (q (w 0x11fe11d81c088e3 0x16d447085bb0429 0xa6210acbf901ea 0xa1a06cc0d91582) (w 0x9b44f9420b8416 0x12e025847e850f 0x2223fc3011059 0x18ec25d862b0bde)))) (q (q (q (w 0x15c42924493893a 0x1dc21b0caf506c2 0xe4c004449d8492 0xe4e2b4863b120e) (w 0x9e2253c06b09a1 0x119400444bb823e 0x2cc50a831f08cb 0x2ffc22b801c898f)) (q (w 0xc5200ec76511d2 0xbc0048019010e 0x13945bb83fc862b 0x7cc0658b090a7a) (w 0x228c10187650dda 0xc2411486610eba 0x1dc42e287670db2 0x228c58c8615105a))) (q (q (w 0x131c41085c50eba 0x1c4426340138026 0x13c21040cb905a 0xd1c002404f9a56) (w 0x16343c64005831a 0x2e545bb801900ae 0xdfc1c483230322 0x13842bf85f1062e)) (q (w 0xf6c004835308f2 0x34c23087650dda 0x54c04543238f56 0x645ca806b0f1a) (w 0x1eac06983230292 0x54c18a408b87b6 0x171400e808a862b 0x22e41080130196)))))) (q (q (q (q (q (w 0x44003800d0031 0x3603582c0800f 0x4610086e90685 0x32e122805703c5) (w 0x20604081350169 0x452045c0070115 0x26ea08ac1510016 0x15a45c08bb3035e)) (q (w 0x2340044135800e 0x4cc2dc8b8111fa 0x11841b180190532 0x743d585a301a6) (w 0x1c1ed8dbf0b92 0x72c1038185105a 0x22c1ac843f0ad2 0x208400384c70026))) (q (q (w 0x22e6be81f28027 0xb0a046c4010ef5 0xc0c17382770316 0x7ce1fd82b504d6) (w 0xf6c173864d0841 0x37c1fb42c1800e 0xfec16080ef0032 0x4c046826b056a)) (q (w 0x2d0409e838c8027 0x10ca046c63b0076 0x4c046800706b2 0x157444a40139676) (w 0x11c410a81c0811b 0x2fe447085b500a6 0x14e18080f5112a 0x2da2009c4b10025)))) (q (q (q (w 0x107c05c4215995a 0x2205cc1531a1e 0x97c68780b90792 0x8c42578ed28583) (w 0x54c07a83c90136 0xeec1c142c3800e 0x42c1d94323890a 0x824138827e86a7)) (q (w 0x2a5a13fc2ad0562 0xb021bfc6d90cc2 0xe3602b82c182a6 0xfde62381030f1a) (w 0x19ec49086d706d1 0xe343ce43fd8cea 0x34321c6cc470206 0x107e24583b90ac2))) (q (q (w 0x1d043c28b8f186d 0x29c43ed44338e52 0x274413386d301d2 0xfc2074c9ad0612) (w 0x153430889d50b62 0xfc600382dd10ca 0x76c20f867101d1 0xc7c05984ac883f)) (q (w 0x19f41c6443f800e 0xcb40b38c3c871b 0x3d41048e98865b 0x1c43a83090bc6) (w 0xcb443783590366 0x1c8436c893712da 0x130436f87290e3a 0x122c1dc87130dee))))) (q (q (q (q (w 0xcb643a86b908ba 0x196c12f82c30629 0x39641e08b7a862b 0x11c618a845d8f3a) (w 0x10fc441842d090a 0xc541aa879c885b 0x10b41968379131e 0x220c08b85f71056)) (q (w 0x26d2196c44b087e 0xcb6196863d05ea 0xab40d581df1b25 0x19dc52a82ef1dd6) (w 0x77e139888309c2 0x16c42bd86630bad 0xd561a3849102c2 0x10b603881b11b95))) (q (q (w 0x2e4a0efc35503bd 0x9cc0ef81b304ca 0x97c041842d0032 0x104c22e8553079e) (w 0x2c4425484af0822 0x10fc441882b0902 0x81c0d582b283bf 0x54410488c305a6)) (q (w 0x138420f82ef0bc6 0x21bc41580f50802 0x21d41c786f106ce 0x56c7694265800e) (w 0xd56003825f04b6 0xeb4132854d02c1 0x22541008343165a 0x56c00842659056)))) (q (q (q (w 0xe2420f80b505de 0x21bc25b8969064e 0xadc30840118402 0x85406885eb01e6) (w 0x2da400883470a9a 0x9e40a481b10092 0x8041aa82650006 0x225407a84b70802)) (q (w 0x10fc44183db1056 0x641398b928023 0x29541e7808305de 0x19b4074404988ba) (w 0x20e5f78bf10bc6 0x161410e80730101 0x9cc4558af1002a 0x1f243658b931282))) (q (q (w 0x117452a804905de 0x82412d85550106 0x6cc6df83371d32 0x3d444a801106b2) (w 0x21d4200882b03be 0x1c21f888307b6 0x6cc2a980488023 0x367412084811622)) (q (w 0x2c8413c80e11056 0xf6c0088ca107f2 0x1154227843f1106 0x46196844b0f6e) (w 0x902024c2f514a5 0x2fd4650873104f2 0x20601283db084a 0x46225832d0022))))))) (q (q (q (q (q (q (w 0xc5c1a7838d0ddd 0x1e7472c83c116d2 0x8040a7811f02a6 0xc0407a88950652) (w 0x220c1ed84610962 0x220422b87b71056 0x20aa041c44b0022 0x20c1ac8569077e)) (q (w 0x12a423840839106 0xbbc20f40d18902 0x1c8c621854881c3 0x1b9437586d9117a) (w 0x2da418b834f0dde 0xf0420f82f105e6 0x47c0a9879d1cb2 0xca410080e1029e))) (q (q (w 0x20ac07a80d10842 0xf6c43a840110de 0x39645bd40d18bbe 0x155c2d083b7079e) (w 0x2da2070c4811622 0x36c0c380a70052 0x96c0708dbf002a 0x6cc32d80f51d32)) (q (w 0xf6c06883591056 0x20c30a8645000e 0x113422984b70896 0x4444084570f6e) (w 0xa61a584f4802b 0x25845fb82b9105d 0x208a041c01505ea 0x32b41fb80370282)))) (q (q (q (w 0x35425784a907d2 0x295417981db0f56 0x258415c84810802 0x10945fa8ca105ea) (w 0x1c1ed81b5018e 0xbbc13f85e2814f 0x29c04140d1800e 0x20e22b80150896)) (q (w 0x29e4b082b91059 0x387c10382710559 0xbd405340e1800e 0x4600880150106) (w 0x20ac00384b100a5 0x275a00ac1e707b6 0x9243c9405380de 0x2dbc1868e29106e))) (q (q (w 0x220c02986d30e42 0xda200ac875002a 0x5e449086d710c2 0x3aec1dc86750cf6) (w 0x32b40378c190206 0x31c24084af0952 0x3baa029c007036a 0x18ac36485b3009e)) (q (w 0x9418080f50122 0x14c00a404f8c6e 0x112c0088453089a 0x14e2578cdc802b) (w 0x5443a822d0d71 0x1c18f40838022 0x1b6433e8218814f 0x27540ce822281d3))))) (q (q (q (q (w 0x151c611805305ba 0xbc0438553079e 0x11742578b1102a6 0x54440844b0902) (w 0xbe00380110f6e 0x54440844b087d 0x12ec45e8724810f 0x2c8400c8673012a)) (q (w 0x25606d80d50206 0x386c0fa8a191055 0xeec04140d5800e 0x117406a80951832) (w 0x1bc3db88810896 0x5401780871106 0x28a4102402f8022 0x12e424586b906f2))) (q (q (w 0x21c441802f090a 0x5443a801100de 0x5bc0e68864805f 0x20e0378ebb1e22) (w 0x1b5c44184330705 0x40c33d867d087e 0x20c437887500de 0x112c0178455089e)) (q (w 0xbe00a88810022 0x16c4518838509e5 0x42041c54d18ae 0x48c11f40119e26) (w 0x6d402980c6810f 0x256003844b10ce 0x21e0038425010d 0x25404384250435)))) (q (q (q (w 0x460088015005e 0x4400ac44b0101 0x149c0414011805e 0x12c4027402f8c7a) (w 0x4a43c5404f838e 0x20e42887cd0076 0xaea043c05310a1 0x21e2008087145e)) (q (w 0x296c0ac8b350f2d 0x214c36086430076 0x21c0bc83750502 0x940da80c7062e) (w 0xae44104087800e 0x25617a896119de 0x442258087810e 0x94005823881ab))) (q (q (w 0x12a40468a188017 0x236003815307c2 0x52079c7e10611 0x1504415401581aa) (w 0x47e038801881ab 0x5b431d877f0011 0x35442c412982aa 0x22008c0150022)) (q (w 0x19041f7876906f6 0x244838110802b 0x44622189310796 0x312a0a0c3c103b1) (w 0x293a0a4c3b911b2 0x111a0acc79d1cb2 0x220b6c4950936 0x292a0c3c47908ce)))))) (q (q (q (q (q (w 0x6763ce8e590782 0xc2425e8bdf0dc1 0x248436b8729152e 0x76633a867b0cfa) (w 0x413380bf0d09 0x3f4081803900ca 0x120426341d983b2 0x1ea43948881097a)) (q (w 0x1c00886750cfa 0x2204343812a83bf 0x12c405f84c70236 0x1c00884010002) (w 0x3f4081803900ca 0x10040ec888303be 0x21643db88750022 0x2fe23d843e8003))) (q (q (w 0x1ca425e80430985 0x19ec33e88a30dae 0x263c18a40438cea 0x121424588628237) (w 0x261417982f106fe 0x177c4ad8779114a 0x67408d88811592 0x20ac42c88750022)) (q (w 0xedc12c8a188237 0x15c25e84c30902 0x6744c881030e3e 0x220400380110086) (w 0x216408d8883033e 0x46e00080071056 0x2fc1dc83231105 0x1b5c39488810986)))) (q (q (q (w 0x40c33d867d0086 0x21d4008806f1672 0x6000811b10b2 0x1de41dc86d90645) (w 0x177c5648985114a 0x46e1b58008817f 0xaca0cec9dd0011 0x80444a85bb0096)) (q (w 0x67e00382068097 0xb720ecc0071375 0x1c1b141df800e 0x81e00382f88403) (w 0x2b6210ac0070a49 0x1c1b24219800e 0x88e003859e843b 0x1992116c0070c99))) (q (q (w 0x1c70f4239800e 0x996003866e847f 0x3a62139c00713e1 0x1c75e4279800e) (w 0xace003894684ff 0x1c1a15bc0071d95 0x1c0ae42bb800e 0xb7600388fe82bb)) (q (w 0x4b217cc0071c05 0x1c109412d800e 0xc5600389828427 0x1e6a0dac0070369) (w 0x1c15f431f800e 0xc9e0038b28857f 0x52a196c0071ce1 0x1c0fd414b800e))))) (q (q (q (q (w 0xaa600382a883f7 0x642091c0070245 0x1c0234191800e 0xcde00383cc808f) (w 0x11a219ec0070679 0x1c1b0434b800e 0x11b40b68014800f 0x354000434f8846)) (q (w 0x11b424f80148003 0x12c0a740158846 0x29cc191414f81ea 0x38c13a84bc8647) (w 0x9d64c880fd0e3e 0x872120c0f50481 0x10c081416982d2 0x31c23c81d0843b))) (q (q (w 0x214c2a08824818f 0x5b4235800883a3 0x7140f6416d8936 0x19ec4f041c583ca) (w 0x9d21aac6c3159a 0xd8641682758086 0x258402482b91042 0xd8e2938a2f084a)) (q (w 0x2fe43980bf10e1 0x1bc59c83230205 0x76c44283238772 0xf6c1f382750802) (w 0xd8c293842514a6 0x5ac02980c684eb 0x9d407a8acd1902 0xf6c2128961038e)))) (q (q (q (w 0x31e1b18527004a 0x5ae03783231495 0x12a4046825d0565 0x12415c8360811b) (w 0x25417a842512c2 0x86c09182408093 0x2560008425004a 0xd8429c832307cd)) (q (w 0x421283db0022 0x440008049012a 0x2547898868812b 0x440008049018e) (w 0x20c2368080812b 0x4788863d10a2 0x48e14588208107 0x1504428421b838e))) (q (q (w 0x63c77889788483 0x137434f8d391612 0x74410d824102f2 0x76c35186610e5e) (w 0xe4456487790ee6 0x44200806f0106 0x1240638001004a 0x20e04a80110002)) (q (w 0x21e000846f010d 0x20426283550501 0x190c01d8179010e 0x20c42e886900de) (w 0x440008049018e 0x13c17a4011812a 0x4431b8bf715d6 0x42c0cf40018002)))))))) (q (q (q (q (q (q (w 0x1260528cda8023 0x3f2014c4df0051 0xe646d6404f813e 0xecc04b80108103) (w 0x8c461f8e491076 0x337a008c3c90136 0x16ac0bb8171126e 0x311c2c08ebb0ce6)) (q (w 0x2bdc10f408380de 0x19cc52488bd0232 0x19cc4908ea2810f 0x178c6e840958cea) (w 0x2d74394871d06fe 0x25408182c91372 0x2a8c07280e70912 0x296319813a812b))) (q (q (w 0x20ac43a80951106 0x36b2063c0011096 0x1c7c4dc8bff10ae 0x220404f87a90206) (w 0x21d455180e5018e 0x28c2063c0011096 0xac411e81e11b06 0xbf40d5809d0486)) (q (w 0xa9c1f88e490032 0x11ec3f184e3068e 0x343c6ad8ebe8233 0xedc11580b90176) (w 0x13740ac81c902a6 0x212c197811910ca 0x1f5205cc82b0fc6 0x6440ef85ed05ee)))) (q (q (q (w 0x122441580b904aa 0x398c19340b99096 0x11ec05c88830166 0x27c08140b99102) (w 0xd6c459853b00ca 0x1224286814908a6 0x21d402741198bbe 0x421580b91096)) (q (w 0x4ee42c80c70f6e 0x1f244c2856f15f5 0x2041b784530776 0x442588750902) (w 0x63e06387b708c2 0x63c0ac822b0581 0x20ac32d813b01ca 0x101408c888308c2))) (q (q (w 0x21d406387b70172 0x21bc19788590856 0x1e1a05cc0011096 0x38c38e82790412) (w 0x20ac0d988b314c6 0x12245df82f305e2 0x1354440835910ea 0x13aa09dc0011096)) (q (w 0x144c45580510b62 0x20ac0d98301171a 0xd6409d88830ad2 0x2e642c80b90002) (w 0x1c3a09dc3731671 0x39409d88fb01d2 0x1224198889f12e6 0x3a60378505065e))))) (q (q (q (q (w 0x220c09dc2b711a5 0x31c3db847b01d2 0x220426a886f1056 0x2164000884b10ea) (w 0x12e402140c78172 0x7460378a7f147a 0xcbc0e880e5031d 0x3c4c15e88831056)) (q (w 0x4425885910ea 0xcbc2b580b9018e 0x4425887510de 0x216406380b900de) (w 0x77e22b821c831f 0x67c41d8d951415 0x60441580cd0cb6 0x15a449c8a170396))) (q (q (w 0x146c24084891106 0x3c4c432818f09be 0x31c0ef87b71096 0x442c80b900de) (w 0x39246608018819b 0x2efc22582ef054e 0x196c000884b0a1a 0x72e19285208303)) (q (w 0xc0441d84eb01b6 0x6044418dcd1272 0x79c066882b0cb6 0x63c2158f1310ca) (w 0x1bc06381df0f6e 0x2e600088590172 0x19fc3298107003d 0x220c2f1848d05e2)))) (q (q (q (w 0x248436b887f152e 0x39433a867b1056 0x2a8c6238bc301ce 0x212c26a886f10ea) (w 0x12045af879d1cb2 0x7e05c800108da 0x1edc6ef877f1bdd 0x2e4320846d003e)) (q (w 0x1f0a00fc8810902 0x19d433989211142 0x15ec0dd8e5e818f 0x41412f8b5f1302) (w 0x1e7402b815707a2 0x21fc0638c470206 0x2e4320846d1056 0x220426a886f065e))) (q (q (w 0x33600f80011096 0x442580c70205 0x7c066806f018f 0x220426a886f065e) (w 0x300a00fc0011096 0x123c564829d152e 0x19cc45e88a3091a 0x24846be867b0dae)) (q (w 0x354443240cd8cea 0x18b41e5855f070e 0xc54180886f082e 0x334441834b0c76) (w 0x2e443a8673126e 0x212c3db882b0902 0x472066c01f0002 0x287422c812b0d0e)))))) (q (q (q (q (w 0x105a082c48d091e 0x18ec18a83010112 0x2ec03d81051106 0x55c1e8825f1372) (w 0x40c3ce80e500ae 0x21d40668c4701fa 0x1edc41584810172 0x1ee00f80011096)) (q (w 0x22623784610251 0xc345a2820d0d5d 0x17f41a08b6f0177 0x228c45e86d71592) (w 0x177c33a86730cf6 0x41617e8cae819b 0x17f45b7829d0175 0x228c45e86d71592))) (q (q (w 0x40c33a86730cf6 0x212c43a85df091e 0x105a05dc01f0002 0x47631d83010efe) (w 0x9644c08e4904e5 0x15c72c805f07a2 0x20ac08e88830176 0x2e403d81550902)) (q (w 0x2b2422d85fc80bf 0x1bc05d407b8bbe 0x23e456a40bb80be 0x272c375855110de) (w 0x20ac33c83151732 0x3aec081886502de 0x1204000884b1e22 0x220c31d805f00de)))) (q (q (w 0x27da02fc0b90176 0xcac13c88830412 0x31c1ac81b31732 0x9f444385a710de) (w 0x248445088bd1182 0x20ac07186750ce6 0x442588b30206 0xc4205dc05f0172)) (q (w 0x8dc36b8a971e2e 0x19d433d89211322 0xbcc17880c78206 0x177c43a83311602) (w 0x4425801f00be 0x253 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429388853),(2,8449401510561984184360),(3,1148557008570081332),(4,14631420108),(5,9187446923794593243177),(6,66526963613713),(7,123709689569484),(8,337599656717374817488560943039392435544184),(9,17114521721),(10,16980386007),(12,9798992004),(13,138546787590197),(14,207266331238429),(15,136347764326453),(17,7674764365205163180177),(18,2040039),(20,1062976521021718568),(22,114860939934234693262360653),(23,76473745600619275146928169),(24,136904298946775),(26,59243416400319521383055493),(29,140752589611168),(30,18791063559),(31,38388007003776739223126033),(32,1031443075682246804),(33,154489773105244),(35,574460400068223070638363279400),(36,1031448023484498040),(37,569519521387219274612482367529),(38,2751643665),(39,37782843036624881906524182),(40,896320791733747847),(41,125909048418501),(45,25502392427),(47,136347495686197),(49,29139809894405),(56,79723788034088),(57,79723788017704),(58,75325540171817),(59,9664798761),(60,125358822285364),(61,940872817863825226170119077916),(64,2535563674878206254928484383498258),(65,3911173652874508181521),(67,5699671573178793311365848164302870),(68,140202833854621),(69,93091937167249219934076972),(70,69521315270119998065131665),(71,828762947890700311),(72,140204444344510),(73,1216014784571498502),(74,38387305946432196493877277),(75,71938096854073946101915783),(79,84931650991384318771388469),(81,113260906021007),(82,1148557009844887672),(83,140204712902876),(87,940940827135494306750597283869),(88,14094789722819252576264),(89,17114833101),(91,933513183026348575589851602952),(92,136354475212853),(93,1116958681842647048),(95,628949710769588612835259940905),(96,16979533911),(97,127008962437172),(98,1022608294705032899583736995880),(99,37782842833938706667208710),(100,4705974645296384122292125110960168),(101,6789149506826500636681),(102,84931724863930656199794766),(103,981903479848280197),(104,1000311169082473475808432742440),(105,118208037281844),(106,136354543100024),(107,10000425012),(108,66497856856305024539598900),(110,7748194942241065057763209997778960),(111,10000310324),(112,828762948428464278),(116,314474250590068311048990302236),(117,100615448461398),(118,13909412553856440377431),(121,1122366),(125,15532622435806481874985),(127,8560118002702353498152),(130,8301967178909223223446),(135,75567051060247575357587496),(136,1148541614803321047),(138,549711270910478342657527627911),(140,314474552821523214706485682229),(141,8449590688689067106452),(142,1148541614937268381),(143,657605269384101928),(144,436899746087575560),(145,136901547180128),(146,982999349021063523815769055261),(148,1116962534629744648),(150,1153061709319749852),(152,154489773064237),(153,1130498624762978356),(154,9408879931164336685096),(155,120411020042388),(156,520009945263184050020176301467082112221228),(157,1148557007965839517),(159,9408843866630572310661),(160,6510329873),(161,563003285842878486),(162,17047003262),(164,4686022490508124471375),(165,549702807765541160559204925560),(166,140754602909879),(167,69521425950588290358050857),(172,9150233644883486949446),(174,1148557009911996468),(175,1860043277530226697),(176,8781713154505847472168),(177,1585336894333091927),(178,990910677626429492),(179,13208440770560342483014),(180,972895730904744068),(181,572015433302638633),(182,1031448024693031127),(185,24741763153925),(186,13909308957866978517030),(190,436900843653201937),(191,7674683292164526555269),(193,589329584920765330977520648340),(194,95118829191208),(195,14832746653),(196,125905692565544),(197,90718635196456),(198,125905154768936),(200,12483698728),(201,125905692565556),(202,2891784),(203,76473265994285508910686260),(204,774709854475821097),(205,1026915284114505769),(206,972895730838110358),(207,12483674284),(209,9445872501804441993404),(211,1324083581899038726),(212,89471357796387604540751878),(213,100617059360808),(214,96218475716648),(215,127008761045032),(216,100616522227752),(217,127005875298344),(218,136904097628375),(222,14161658060),(223,1824111783464550406),(224,1035923583015108649),(225,68177841971287),(226,574473698252265859756737200168),(227,101717039816745),(228,31133455853815995061370920),(229,1130529415048102021),(230,139103724937380),(232,4612122919822743117846),(233,463925743039356945),(234,1121520017173307552),(235,127558718431396),(236,140204578291884),(237,876630),(238,208915733127276),(239,68725986533384),(241,6789194543930004275240),(242,8560118009300832780328),(243,136351857418281),(244,8560118003803140194344),(245,8560118009300832550952),(246,8560118009300698333224),(247,10537312308),(248,226515301146746),(249,9298127387683134537768),(251,1031443076353261701),(253,534855083523314640797819764856),(254,4021840609816753848364),(256,103915527053364),(257,114859760166774358537576493),(258,180325276221481),(259,140200551833772),(261,8449410521610939695156),(263,1121514516997251124),(264,812126751030109872368464019474),(265,12819341489),(266,139100905914420),(267,16712007905),(268,1153061707238981804),(271,4095636601008770613294),(272,567044850418962585529831628948),(273,828760199649271860),(275,66527366266927),(278,109411407282228),(279,9335124485567065891024),(280,7674624745370176069774),(281,12102523333613012975620),(284,76473819184913245789143092),(287,12819292332),(288,1026938924822200416),(293,4605550355066003954180154573898101210042712108),(294,846777896962129972),(297,986376289861664908),(298,11879702568),(301,11879686184),(303,11879456808),(304,262473817026211139638289022980),(306,1148513574035103796),(308,32038858743756181790359570),(309,12282388532),(310,12550823988),(311,12013690932),(315,828760198978109492),(317,1139511322648936488),(319,1153060607593136285),(321,4021840617514677665836),(322,3375112),(323,1017933926738911284),(324,127008962699471),(325,16711950520),(326,103916265185332),(327,140204444155944),(328,8449437548705657290792),(329,828757449729155124),(330,846777896961998900),(331,855785096552300596),(332,846774597487591476),(333,846777896022474804),(334,1720550988039823407),(335,136901614297140),(336,122602056810537),(337,2924897),(338,136901613223976),(340,472950223541218124266982146088),(345,8191178622027387027601),(346,101717106917416),(348,136901614297128),(349,1153060607593136180),(351,9408979019155319357629),(352,981871040161447976),(353,968387731620339857),(354,886403153092134329877170602060),(355,125356539813929),(356,222669895254022),(357,8523224525002375233576),(358,122060287959187),(359,103916399468596),(360,2576175536713844387897583717392392),(361,124258908332187),(362,7564011834922329342097),(364,139100906020916),(365,139100905775156),(366,968382234062151812),(367,1860040528415645746),(368,846777897297674292),(369,1121499673590530100),(371,828762946817654836),(372,1031448572635545640),(373,1153045214363582624),(374,15237582630763155349583),(378,16712015912),(380,17114325164),(381,1711436586065436741),(385,1134989028707237940),(387,1697926886896484414),(391,136904835899432),(393,139104932528168),(394,1153061707239055532),(399,12483698833),(406,140754602811564),(408,6308945927),(410,1860047126156468231),(411,77380661425344924375326928),(412,6652892823512764070267711155388432),(413,1040435979809603719),(414,574461306762619314506298589224),(415,126458200178887),(416,1720444885033345071),(417,126457663250566),(418,138555177050236),(419,15638241320),(420,139103053660188),(421,140203236532264),(423,139103590686935),(425,7637807833260030664854),(427,127008962355252),(428,15638257704),(429,1837526928123871308),(430,139104932519976),(431,520010942184180883871267038411617852669996),(436,96725429240950782819926069),(438,140202162569366),(443,1121496923536261172),(447,29058572333),(448,1032535084664253895887445934124),(449,96718751519596099962241065),(451,1153047412648288296),(453,1062975419294580776),(456,138555176222816),(457,1148544913942257870),(459,968374537145409671),(461,1031427681042202664),(462,4686036011203215278142),(464,68725987065947),(465,15238334719805694337064),(467,34087612235793),(468,1153058409375260724),(471,123709487816756),(474,1139547610291863716),(481,1153061707439792191),(483,1878069771338817604),(489,9445746398265492471968),(492,140204444524760),(494,139104932773974),(495,1044961020786090036),(497,127008962355240),(498,4612122919274464075846),(502,1026874047126208553),(507,1261127754646265896),(509,968374534258720808),(510,10367547600468527644725),(513,563003285104361501),(514,563003285842878534),(517,950362886475251764),(518,572013783833829438),(522,387348602160300036),(523,140202833707198),(524,1121522215793655848),(525,113949375732673804147286095),(526,1148554809278128180),(527,314467903397415388075843371061),(535,1139537714687459534),(536,77077470622648143599534120),(537,1945624864925425743),(538,38085775467805539186163720),(539,70126147123818736689381428),(540,1031425481684066356),(541,7010483408622471749767),(542,139102583701625),(544,9408879910273146044456),(546,42207532655818064223487422742362464392),(548,13209409044479287631951),(560,17114554525),(561,63475837256996001871011892),(562,139103053660364),(569,855784546461073543),(574,1153060606586618013),(575,140204645539964),(585,1148541614467678398),(587,828760199582089268),(588,138546787385430),(590,8120541225),(595,1807988108998335414281),(607,15238595941778422685775),(617,140204444524769),(624,15436906723),(628,1603336999258169389),(630,76169374120717993496444980),(631,309517050156031032579789856776),(632,193520556761167),(641,633896634412146261481529671855),(642,53332153065480),(646,572025878663102551),(647,986391683225854100),(651,846777896961876020),(654,9408771827179080302737),(663,628945781760990156851004973196),(664,1121500773102043188),(669,224855966539780),(672,15101255863),(685,828762948495392820),(690,115465919361883271307444302),(694,1139529467074682932),(699,140204712501300),(700,140204511453359),(707,68916889231285581740482612),(714,53332622934064),(722,563003286044172317),(724,2695441),(727,3948067158065498464297),(731,124809335308436),(741,1121500773101920308),(743,1026922426577354792),(748,84672462872628),(753,1819524075560099884),(768,1121496923536334900),(771,9335083947121561804964),(784,707147614802567220),(794,9408969982263881269300),(796,1153060607525888052),(805,140754468184116),(807,218254266122244),(809,222652312633348),(811,990907379896852532),(813,12282208403),(814,69827377963116),(815,1144037465621446861),(816,3547445),(819,3318031),(820,3481873),(821,855785096552194183),(827,137454121574547),(829,3514649),(830,3547417),(832,3350811),(836,1788082989532782610),(837,14020912674531866746925),(838,188022797295635),(840,9408839381174766108724),(841,3252519),(843,3350823),(849,3547433),(850,1769972931565568044),(851,1751958535203831884),(852,1783483730447679532),(854,1819512527466643500),(855,1842030525603495980),(858,1139537163924217958),(862,235851754471441),(863,53332488298513),(866,1139536064412590180),(870,136351858475049),(876,3547457),(877,633901773380099974109601497140),(885,3481929),(886,3514697),(888,1824016129241759820),(889,33249260510085932839911446),(890,21475172369),(896,32040076400018327283007504),(901,1044961019980455988),(902,1544804499565822014),(907,1153058408301518900),(918,140754200363233),(921,103366442246196),(922,1044961022799355956),(923,1139528916379344948),(925,3449191),(926,1121523865061089332),(931,1026939472229589124),(937,990910679371456564),(945,842263300809064500),(948,140754468692184),(951,38387305919408399706300445),(952,991280),(957,8120877109),(961,1031445275040849972),(969,67299307009266404275240643420846669868),(977,1237113),(978,180326685523973),(992,231474645884969),(994,1139538264174731440),(996,1117012568181407864),(1034,1711436584052203597),(1049,855784546460033047),(1050,991294),(1051,175930383654953),(1053,1116972980930379896),(1067,193522435891277),(1083,572025880273592390),(1085,153937466695687),(1087,140204712927415),(1098,999917328870719671),(1099,1720444885033271358),(1100,1144014920800567422),(1101,3416421),(1102,51682885550102),(1103,423386198426435592),(1104,3383639),(1105,3416445),(1106,563017030140936284),(1108,4612235513113774637133),(1110,1117016417478754424),(1111,6308945939),(1113,51682885410838),(1115,138003475005588),(1116,9445872506202152960148),(1118,3383679),(1126,563017030408970281),(1135,470472832268456805746699124823),(1137,1148519072331612310),(1140,3514721),(1141,1724939137335443543),(1142,436900846270488598),(1144,123625283092460846325055492),(1149,1540300898462031959),(1155,140203236532443),(1156,32039854985043497118449708),(1158,828762948495523990),(1164,208923115118717),(1165,68727665008732),(1167,4095636594410358423596),(1168,3416373),(1175,4685936919365754150934),(1178,8120680496),(1179,3383655),(1181,1720444883154198590),(1186,77380550686333686760734917),(1191,1153052362061488304),(1197,69827377725502),(1198,2629929),(1199,2751758353),(1200,136904768676024),(1202,34087612104721),(1204,125358352932996),(1207,9298010288047657279635),(1208,436899746759098376),(1210,140754200305848),(1215,136904298913976),(1216,936844940499099784),(1218,563017030140919888),(1224,229256563753013),(1227,563016480384589841),(1233,3579091739247999860806),(1236,53332622934078),(1244,26642366473),(1246,68727664902206),(1247,4686036005155699957847),(1249,123315045764145496264917068),(1252,194072191664181),(1253,1153061709118447799),(1254,138551150108828),(1257,14093884498193632993367),(1260,5369282568),(1265,238046213783557),(1278,2293911),(1287,8117504253867792375965),(1289,436899746759081992),(1291,1148544913942167758),(1294,1783483732595425356),(1296,1445725305884565583),(1297,1143993478645817425),(1298,141303955308668),(1304,1139538264443338916),(1310,43985162911752),(1325,3481897),(1328,9445746397715736682656),(1330,1148555359906676919),(1334,140203706245310),(1335,7047228249940882546696),(1343,18790817814),(1351,69827377963100),(1353,9445881507351677558934),(1354,123709958054038),(1355,175942530408493),(1372,55617339782627599774916695),(1378,1612345298226176038),(1380,208915733127260),(1386,1130533264211607716),(1389,16711983329),(1390,139104932864184),(1391,1153060608666992797),(1399,13209345994085242626116),(1401,224868919074857),(1402,140204712960188),(1403,14093884498192760496175),(1406,1585336894333083677),(1408,69827176415294),(1409,1333121018059104261),(1410,108313439338637),(1420,25503432811),(1425,1720444884831576111),(1430,126457864577158),(1434,162730472669201),(1437,991273),(1440,140202833797270),(1442,1837528577726980174),(1443,1148536114761842854),(1450,991254),(1451,8120352776),(1453,1603340847884836932),(1454,119696643221691613122904093),(1456,210015244607582),(1457,210015244501051),(1458,140202833838225),(1460,120960709066900),(1461,14094897809210108289103),(1462,1711436586065633325),(1463,21475876923),(1467,180326417072145),(1472,1148555359436914878),(1473,1860043276791988246),(1481,968378385771675814),(1482,991240),(1484,140203236532407),(1485,76170591758970140002320532),(1494,1819512527466668073),(1495,1044962122311065775),(1497,1148548762098712766),(1499,393257),(1500,1072113504749881067125931802632),(1503,69827377741886),(1505,507912),(1510,1026939476390346884),(1512,1153060608197230779),(1514,1153060609606820028),(1518,9408974512256620175567),(1519,193520556679197),(1522,563017030140936221),(1523,6715317473099811397726),(1527,14942434715138039472204),(1528,14610393321811267543116),(1529,22542538801174),(1547,1720444885033402462),(1554,140754603163823),(1558,193520556818511),(1559,66526963794000),(1560,1603350193599430733),(1562,130307430326404),(1567,7674638256168252850309),(1569,21475205137),(1570,11073396744),(1571,2293777),(1575,193520556818449),(1580,3800466180030908203016),(1584,1121522216464916676),(1590,1144032512986611838),(1594,3375225),(1597,140204444524728),(1603,139104932896952),(1605,1477237308465381417),(1615,1153045214162165920),(1618,8121065517),(1619,1153061707239112879),(1622,125908712800453),(1623,8301967182757513920662),(1624,1153061709118496990),(1629,1153061708313141311),(1630,140754602811582),(1631,1139548160517439645),(1633,1013430327178879126),(1635,972895731106570390),(1648,32038674262799146375233540),(1651,136904097587335),(1658,139104932896993),(1660,18790662161),(1666,9408852908469007302810),(1672,139104932896984),(1673,1117020816129425449),(1678,1148518522240155798),(1680,1135030266232430748),(1681,140204712960220),(1691,21475205161),(1692,1333121018059104264),(1696,188023401275411),(1704,1612349146651205719),(1705,108209708004949294739423238),(1720,1148557009912447198),(1724,1720444884026613847),(1725,314468810017979606455237853228),(1728,193520556818509),(1736,1134986279256858705),(1766,140203236565190),(1768,15237582618667923464254),(1779,140204713124047),(1781,855785096552431751),(1791,140754602934447),(1795,633902378433319108630298624204),(1800,1603338098971279396),(1812,1819630179841818665),(1818,1008906931979452512),(1828,1116993323036344440),(1832,828762948696924326),(1836,136349106503689),(1839,1117016417612955768),(1840,1139534415548506272),(1842,1139548160047980764),(1855,108202661326193491427246103),(1856,1135007721545826428),(1857,5152286701149666038394332898271368),(1872,140202699489462),(1874,6493961058811382956168),(1876,136904834859108),(1885,3557064712),(1895,945824577910272770929064509484),(1907,1481744757457436759),(1912,1603336999258103813),(1928,55528894308360),(1929,6778429481),(1930,229254952820777),(1931,11363671786494479417350),(1942,222652312657926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2733144 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a4a095c2f119c1 0x212c459882b01c6 0x2ec0f3805f0002 0x2e409488830c76) (w 0x21942af81608177 0x17f45b68c170a86 0x178c1bf87790f0a 0x21d44578b010ca6)) (q (w 0xf44032805d00be 0x1bc72c825f0172 0x177c000884b0176 0x1474456401f803e) (w 0x38c0ab8b650602 0x442588b31056 0x220c05d8e5900be 0x194a00fc0b9003e))) (q (q (w 0xf0462c405d80c2 0xbf4741405f80da 0x1b6089819e80c3 0x2e622b85a51345) (w 0x6205dc47b0275 0x129408e41098212 0x209c04a88248227 0x18e0bb8062823b)) (q (w 0x62094c3dd1099 0xeec4b8413b81e2 0x3ec369416188a6 0x5de245814881f7) (w 0x107c1fe89fd01a1 0x5dc229844d0de2 0x19841b441818bbe 0x1de436884850776)))) (q (q (q (w 0x2b244c888a5130a 0x21142ef81770302 0x4a440f82b9004a 0x60600f8001108e) (w 0xbd40c082171081 0x207a0c0c001003e 0x604427828f0572 0xc320c0c01f0002)) (q (w 0x1b5c2298381048e 0x19d433d80431242 0x3c4c75d810302e2 0x16dc630404380de) (w 0xc040488009195a 0x6020b8c637029a 0x400f81290086 0x135c64f83d28087))) (q (q (w 0x1bd43c883d102ae 0x149c4218f150da2 0x190c0c084290e5a 0x400f80431082) (w 0x60615c85d48087 0x7b403080c901c1 0x1cc08f406184be 0x129a030c0610193)) (q (w 0x1aec1858103152e 0x12246e886cf0ce6 0x1cc0388108823f 0x47c1778445028e) (w 0x38c3c681530132 0x444e8141115e 0x1eac19784890c2a 0x7c0128825012a))))) (q (q (q (q (w 0x89402188271042 0x1eac23d827f04aa 0x209c0128825012a 0x4260218821003e) (w 0x35c4096856f08c9 0x2cc750811f8166 0x7c4168109105e 0x12241d081188213)) (q (w 0x9441280430233 0x215a096c01f104e 0x39404084531392 0x2094021804f809e) (w 0x20600f8827004a 0x1184413809f07ed 0xcbc04080b90f56 0x2094084812d105e))) (q (q (w 0x7c01280431042 0x27e17a872c8103 0xbd40c08081003e 0x944124081803e) (w 0x4644104109803e 0x18f4321882d104e 0x42400f80430102 0x7c0408637105e)) (q (w 0x54c32d80608213 0x22740a080e30f3e 0xcbc04a87b90912 0x41c8887110f2) (w 0x18f431b82f5004a 0xae402180810c86 0x43a030c01f0212 0xab432985b5002e)))) (q (q (q (w 0x22cc07180e501a2 0x12245df833105de 0xae4012886b10a6 0x82445e8ece802f) (w 0x6ac13e819f0d76 0xab4158826304e2 0xbbc244889d01c6 0x14342028bbf08a6)) (q (w 0xcbc2ef82b90912 0x190c0848061002e 0x256021801f0102 0x227407e848f0199) (w 0x256a087c855065e 0x287406889bd06fa 0x40c03289b90ca6 0x177c246848f019a))) (q (q (w 0x34479680c680cb 0x19420682f305e2 0x43c07180e501ce 0x190c00b809510aa) (w 0x42415c80430102 0x1e8200bc061003e 0x13bc0a0805701fe 0xf94229814510fa)) (q (w 0x21cc43e804f065e 0xae400b8a2510ba 0x20431b86430212 0x10c00f802505ea) (w 0xf4c5308008802f 0x13e2148c9f05d6 0x2094413811901d1 0x71c0128123023a)))))) (q (q (q (q (q (w 0x18600f8043002e 0x1960048cad18c1 0x7c4178c7b058d 0x18600b81c700c2) (w 0x62040c76f02d5 0xe942b9817f012e 0x51c32f810d0012 0x54c12b80990566)) (q (w 0x217c0bc817d0f2e 0x7fc017823f0cb6 0x22cc13f80e303ea 0x184000863d08f6) (w 0x1ecc24484b70c2a 0x10c00b886b0102 0x38a2000c01f004a 0x3941ad86531442))) (q (q (w 0x113403188b30a76 0x443880bf08a6 0x185400b84890662 0x10c00f802510d6) (w 0x2560aa804e8003 0x190c3968f111d51 0x94037800110a6 0xba000c01f002e)) (q (w 0x18f423d8adf05ca 0x3a2017c54d003e 0x23ac5b040818102 0x20204bc5350a6e) (w 0x20624480970232 0x322c71483710de1 0x19e433d86eb0dae 0xcbc0378a3d0202)))) (q (q (q (w 0x2f0a05fc48f091a 0x1bc5db80630256 0x2fc07280e7018f 0x2fe02180170002) (w 0xcc444f80e5018d 0x4037832f017e 0x214205fc043002e 0x14bc2cc40c7809e)) (q (w 0x7d412e8551010a 0x16bc56d886081a3 0xcbc04080bf10aa 0x4021801f002e) (w 0x1a9c1eb88f08003 0x350411986dd0dc6 0xeec1dc88a10dd6 0x40c4ec86730cf2))) (q (q (w 0xcbc0378f1300c6 0x2462281d68103 0x1841808091029a 0x3aa400088730c6e) (w 0x1bc00f802510be 0x5c0378f11002e 0x1bc0e8889e817f 0x443e808081d3)) (q (w 0x3fe02180bf002e 0xed46918de70c0d 0x20443c816f10c2 0x2fc03781df1d76) (w 0x3fc00f8043002e 0x348c6f383488103 0xedc50741098f72 0x75c06d89d90332))))) (q (q (q (q (w 0x32b40c3800902e2 0xbc23f814d0122 0x1bc03085270212 0xbe00f8637002e) (w 0xbc43380bb0f61 0x2c641ad402f80c2 0x8cc37381611146 0x18c282853b0dc6)) (q (w 0x1bc2fb840501d2 0x18c040802e80c7 0x10c00b80bf065e 0xbe00b8f1301fe) (w 0x18e4348adb10b9 0x14040718bb90e81 0x5bc240855f0de6 0x136c0eb862b0c52))) (q (q (w 0x19400485b10b72 0x149c180814d0122 0x20c3ca40818c6e 0x218442880c702ae) (w 0x403186370102 0x18403780bf065e 0x7c0178043002e 0x7e32180948003)) (q (w 0x5c0378f110001 0x5e177870c8003 0x136c2af8ee70699 0x13ec27a8599062e) (w 0xe1c0c48551076e 0x62017c25b065e 0x8fc15640438e8e 0x33e4203800c80c3)))) (q (q (q (w 0x18e35a8870801b 0xaaa040c5410f55 0xa441140838356 0xf0405b4029904a) (w 0x2563bd80008123 0x2de43980131089 0x2ee40f8013105d 0x2fe080841506a1)) (q (w 0x404a80c10035 0x1d2c5f885648037 0x3c5c01e8350818f 0x7f413384e51372) (w 0x1a2c13e82810d52 0x1d9437686610cfa 0x22f43b386d9053a 0x177c2fe837d0eb6))) (q (q (w 0x2a3c2e2875d1146 0x274c42a403d8002 0xbc401e40db8a6a 0x1d74451805b060e) (w 0xf600d80010b8a 0x1d94474806b0121 0x80c114808a8123 0x198436c83090ee2)) (q (w 0x1d74451805b0ece 0xf400d80010b8a 0x3e1e5800e8037 0x216a01ece610011) (w 0x10f4416405b8182 0x57c2d5827c8117 0x1d6c3b38661172a 0x6c04a80010b82))))))) (q (q (q (q (q (q (w 0x2fbc61686f08003 0x10ba00dcbdf15fa 0x11dc23240958512 0xbc41be824a81d3) (w 0xe740ee8a8f053a 0xe45ca40ff917a 0x17243b3867d01fa 0x42611f8b928073)) (q (w 0x172087c1c303b5 0x3f4081803901ca 0x1eec00987ae8073 0x3f622989c280bb) (w 0x46617d854516b5 0x32c2044c4a50111 0xe4c1e284a1066e 0xbe409a411d8c76))) (q (q (w 0x373450b83e30756 0x1d6c45e80b08247 0x67a058c7650dda 0xf24118823f06a6) (w 0xb54004409b8136 0x10ec00c412b8a1e 0x94c042807f047e 0x88203fc65b021a)) (q (w 0x12d465682b30b6e 0x381a03fc18700fe 0xb6c65f40858c76 0x4143410d8002) (w 0x6bc1748cad033e 0x426f83570512 0xb0c046811a825b 0x23600080f50186)))) (q (q (q (w 0x21344168b3b03e5 0x10e4740411b8002 0x4d6000826b11c6 0xc245aa81b1011d) (w 0x1b6415a82910606 0x100404585c90ece 0x46e59d80010236 0x430883f50531)) (q (w 0xad416e855a8283 0x1c400241478002 0x160008255035a 0x26e408389e3017d) (w 0x2bf41ad8a1d0d02 0x19f441a82f117be 0x1d9447486ed0ece 0x2bbc0028019017a))) (q (q (w 0x1d943c689370dda 0x20842e080910eb6 0x51c41280bb0f56 0xc940868141042a) (w 0x16c42dc84db062e 0xd1c0968a310716 0x634060834f0a9a 0x62048c00107b6)) (q (w 0xfec148843901ae 0x2f6000826b056a 0x24608d810f0121 0x7bc16d840b0ad9) (w 0x23c5aa40bf8002 0xe6c10a81ab106a 0x46c048808b056a 0x65c0e6408f8002))))) (q (q (q (q (w 0x246000854d012a 0x8d458280b502b5 0x6403a81c101a6 0x53c0258051165a) (w 0xf6c1928053112a 0x9ac084823f01ea 0x2cec047404b8002 0x11ec45b810c80a7)) (q (w 0x41528418811f 0x83c00581fa812b 0x254416826b053e 0x40298881084a) (w 0x41e2128094816b 0x7da05ec0bd1056 0x14c05e410981be 0x4361a78858817b))) (q (q (w 0x7bc39b820b0095 0x2f405a8091096e 0x4029882b04d6 0x2bf45ef8382821f) (w 0x19f436b87290866 0x506081811b8cf6 0x220c437810f0f6e 0x21d405a80070122)) (q (w 0x402980bd00de 0x1e05a8053021a 0x2d400384251a21 0x954023883a800f) (w 0x10e410a82d901ae 0xad41cd8291068e 0x40c6882b04d6 0x23a048c0531102)))) (q (q (q (w 0x2d72047c00103de 0x21d42448125032a 0x29441540b580de 0x23c3db80b51106) (w 0x212c25b842b0a9a 0x2440298881000e 0x21bc07d830c817b 0x8bc2ce851b048a)) (q (w 0x1b6c65683c50ae6 0x399415d85b30bd6 0x212c271854d0c82 0x21642368091000e) (w 0x40298881017a 0xcf40d8830280a7 0x634135839b0522 0x20b4000830f054a))) (q (q (w 0xfcc1ef409180a6 0xb9c070c0e1017b 0x227c07dc0e30ab6 0x149c39e832f00de) (w 0x20b414f84890122 0x9443880070252 0x24600080530722 0x14c416829f0269)) (q (w 0x244442410d8002 0xa946434091821a 0xec4074410d8002 0x2bd4691811f057e) (w 0x43e318854d0a4e 0x436048810d00a5 0x47e00082d917a1 0x1e341db831f0b41)))))) (q (q (q (q (q (w 0x2094037805f18b2 0xea408f88210912 0x942a6863d0a4e 0x4a4086800119ea) (w 0x1e0488053000e 0x149c08783a9105d 0x24400380010c7a 0x4310400780a6)) (q (w 0xc94039803480a7 0x3440cf80050032 0x7bc069876302a6 0x160008347031a) (w 0xd613780d704ed 0x213a02fc5b90e69 0x402e83af0112 0x246000810880e7))) (q (q (w 0x246a01ac0010069 0x5b2068c5df08ae 0x4262118a951986 0x113434b83a3043d) (w 0x13c457b80db01fa 0x12244e9802d097a 0x22f43ae88a3096e 0x177c3b288e90eb6)) (q (w 0x21dc5b78908821b 0x1d9c36c82ed11f6 0x89c2e2875b1142 0x4b4002410f865e) (w 0x19145b5803f0f1a 0x185441088270bee 0x1d6c45e881f0bbe 0x2ec2e2876511d2)))) (q (q (q (w 0x3443d54005800e 0x208400380bb000a 0x34600e87aa800b 0x1a542838335034d) (w 0x89c20286f10422 0x48c412832f1a82 0x1bb449b8401104e 0x23a442b875b1142)) (q (w 0x1714086882f0eca 0x241c780071042 0x40f78041026e 0x10042e2842b01a2) (w 0x2cec4108007000a 0x116465281fc800b 0x2dbc547865d01a3 0x4b44128341023f))) (q (q (w 0x207c1d787ab09c6 0x1d6c45e87670db2 0x405d80070b8a 0x23ec03d4123800a) (w 0x1d6c450875d1146 0x2464014407b8b8a 0x40c6800709c6 0x1d74451882700f6)) (q (w 0x106c08b80070b8a 0x7bc00385c5096e 0x20ba014c00108de 0x47a014c0290112) (w 0x1d9c36c830d1646 0x1eac2e2875b117a 0x1ee00384e30bbe 0x6f422f806d1a09))))) (q (q (q (q (w 0x12941968431194e 0xc3441a824505de 0x75c2e287670db2 0x474412802f031a) (w 0x1ec417863b068e 0x1409180010052 0x84c33540059676 0x6c415a81e503d2)) (q (w 0x32c5ca40298002 0x1d9c36c82b5061a 0xa2017c0010b8a 0xd400c806d868e) (w 0xe6c13582b50872 0x1459d8001031a 0x3bc07b8018800b 0x1ee21181090122))) (q (q (w 0x413581b708e5 0x4ac03b80548113 0x4140db809d067e 0x7bc097810b033e) (w 0x4078815508de 0x10e4036883a80ab 0x63415a839b006a 0x4002882b04d6)) (q (w 0x1e7423186be80db 0x67c046804b072e 0x21641ed806d0ec6 0x82c061800700f6) (w 0x7bc002882b04d6 0x1af435040778002 0x1e745b48b350896 0x1dc0b7808d0096)))) (q (q (q (w 0x9ac3db81ef0416 0x1ec42c80c300da 0x50400080051056 0x21bc036806f10ea) (w 0x212c03d88590186 0x1de00080051056 0xca402884630241 0x2341b6804b0f3a)) (q (w 0x7bc105820701ea 0x30c036806f04d6 0x20ac03d885907b6 0x2360008007000a) (w 0x34840fa804b16d1 0x1441a1822d0382 0x3d41808b4706da 0x9ac06180070bee))) (q (q (w 0x4002882b00f6 0x1b403b8883011a 0x42025c0051096 0x1fc11f809b04ae) (w 0x54c0f7820b00a6 0x5642af87b701c6 0x12244df80b5113e 0x12dc200826b0c2a)) (q (w 0x30c437832f000e 0x1b4037804b1056 0x20ea008c001000a 0x1f2404485790396) (w 0x10409b865b04ca 0xc0413581ef0416 0x10600080051056 0x4c445182830c05)))))))) (q (q (q (q (q (q (q (w 0x1edc22b8af30cea 0x138c00888830082 0xd6c20084b70856 0x21d41978161080a) (w 0x30c43780070a0a 0x20ac025806d00de 0x20ea008c001000a 0x11bc135805501b2)) (q (w 0x10600081550cb6 0x32bc0a581bd0f05 0x7bc024815508de 0xf545c140518002) (w 0x40419286570ce6 0x80402880e31c92 0x12411f8e5f0082 0x9ac0f7820b08de))) (q (q (w 0x1b403780c310de 0x2164415804b0802 0x10600080050022 0x1c0445184591029) (w 0x28f433a848f091a 0x322a024c101113e 0x23ec22483390636 0x228449b86eb0ca6)) (q (w 0x19cc33c82f1175a 0x40c5e18bb713b2 0x74c02480e501ce 0x1c27180410f6e) (w 0xcbc036806f10ea 0x20ac061886f0096 0x10600080050022 0x12600081ef0415)))) (q (q (q (w 0xc0456a8321082d 0xc540c985511396 0x10444184a50c76 0x1400888591056) (w 0xb3400c40058002 0x46018816d19ce 0x1d4c0698169030d 0x1eaa018c00107b6)) (q (w 0x208403780310282 0x41c0128827104a 0x4400284250122 0x4600284250122) (w 0x75c6368cc70339 0xf6c29383d9028a 0x4400284250122 0xc604a80048023))) (q (q (w 0x14293805f0091 0x16c403240418002 0x104132832d184a 0x4002863708c2) (w 0x16841db8a128083 0x15441ef825d062e 0x4440f40498002 0xb3c12a80468023)) (q (w 0x100a023c0010402 0x714122825f1446 0x217402387bb139a 0x9400385f7051e) (w 0x640188429086e 0xc3c385818d006a 0x12e0008005054a 0x122405c80470f55))))) (q (q (q (q (w 0x2094410804b065e 0x10dc38584290032 0xa941878031006a 0x940088007031a) (w 0x178a018c001000a 0xd6c29d8b0102e6 0x10140b0889f0de2 0xcbc037848902ee)) (q (w 0x74c3c640478bbe 0x2084321804f02ae 0x944128827008e 0x37fc02482188097) (w 0x2e40e984810f1a 0x208402087ab08ae 0x12c41784d30c6e 0x138c293806f065e))) (q (q (w 0x20940188011000e 0xd42008c005004a 0x1a6403381cf0042 0xa400c40218dca) (w 0x10e40c6839b006a 0x4002829f04d6 0x7bc07582e68053 0x5043d740318002)) (q (w 0x213c422806f0062 0x25c023403183b6 0x273407040418912 0xb8c1bb86011132) (w 0xc42fb8041028a 0x149c4b0873d0052 0xa7c135843918f6 0x1c00280250022)))) (q (q (q (w 0xeec04340418002 0x12240a18a7f11da 0xc4020887301f6 0x9ac21c8025000e) (w 0x1cf414f896118f6 0x4400285270052 0x2f411f40078002 0x1cf471a853105ce)) (q (w 0x9ac21c85270516 0x1c0088005053e 0x412640058002 0x460008276800f) (w 0xa5a014c0010525 0x414a40318002 0x126000829a8083 0x35a025c00103dd))) (q (q (w 0x414640518002 0x15600080de80a7 0x9b202fc00104d5 0x416d40658002) (w 0x1b600082e080cf 0xb9a03bc0010a61 0x41bb407b8002 0x21e000849680ff)) (q (w 0x852044c00109d9 0x431a408d8002 0x25600085768123 0x1e204bc0010b0d) (w 0x413440798002 0x27600083ec8137 0x172a05ec0010445 0x42e740c38002)))))) (q (q (q (q (q (w 0x34e00085168197 0x180206bc0010bb1 0x431c40d98002 0x386000864a81bf) (w 0x1a42078c0010471 0x413240f78002 0x41600082ba81f7 0xeba083c00102b9)) (q (w 0x438b41098002 0x47600087328217 0xa7a08fc0010e6d 0x40b241218002) (w 0x49600082a48247 0x1072094c0010315 0x415a412b8002 0x4be0008184825b))) (q (q (w 0xfea098c00104f5 0x410741358002 0x600081328283 0x2422099c13d0925) (w 0x1b640358c430162 0xe44440406b8ece 0x4f617780c28163 0x178a0a1c9cd0381)) (q (w 0x37449a82f30f26 0x2dbc5b68b6b007e 0x1d9c36c85df10ae 0x1d6c45e875d1146) (w 0xfe2e2876511d2 0xc5c0a98b770f19 0x11ec033811f012e 0xb5a04bc00507b6)))) (q (q (q (w 0x67c03285ed05a6 0x137441281af011a 0x8243b884e909b6 0x6c41a82ef0bc6) (w 0xfc41680970f56 0x1d9444d86ed11d2 0x208c41385c50eba 0x20ac00283db013a)) (q (w 0x6200dc821103e 0x6204bc11d01a6 0x1ec069c05100aa 0x3d404e812d026a) (w 0x4a400840f5800a 0x3d400d411f80aa 0x6c4046809681eb 0x4c411f82b10356))) (q (q (w 0x21320a3c12d00be 0x47c0758147007e 0x212c421809d025a 0x6c0ed805f01ea) (w 0x3bc03d403f800a 0x4d408f801900a2 0x210459d805f025a 0x6e00d803f10b2)) (q (w 0x24a01fc0c90581 0x14605680a900b2 0x6402a81290091 0xcc0cd4049823a) (w 0x30c415188568067 0xbd4092896080ab 0x6ac72840598036 0xabc0d880d28127))))) (q (q (q (q (w 0x47c07580a980f6 0x49402c881f00be 0x1404e80598036 0x17c0a081fa815b) (w 0x48400584250b7e 0x6c05680591042 0x2c04e88408017 0x2432005c00500b2)) (q (w 0x2ae200dc12d0356 0x6c46f54059825a 0x31463a40ad825a 0x22c096805900c6) (w 0x51a02cc4890802 0x31602f811f1c92 0x164440882b025a 0x4342e240598016))) (q (q (w 0x140a064c0590016 0x10ac1ff8c3512d2 0x2f412a850d0896 0x2c200811f0096) (w 0x1edc002812d00be 0x1914064882b17ca 0x185402c85f70bbe 0x2f202cc00b0912)) (q (w 0x7aa064c05f05fa 0x22406981b100e2 0x7246c8825f0192 0x21c402f84dd11be) (w 0x942448867105a 0xc4c00282f5024a 0x1c602c800b024a 0x6ac20780170555)))) (q (q (q (w 0x1ec19780bd01c6 0x12c42f882300be 0xe8c0f84017800a 0xedc2af86970b36) (w 0x5240e489bf01fa 0x1224413882509ba 0x24c064c50d0bbe 0x122400b80bd04aa)) (q (w 0x1940c880c88127 0x9400b809300be 0x5e24482f5024a 0x217c3d8832f0171) (w 0x1cec6a94065800a 0x34c34a8781006e 0xbbc04486f1112e 0x237c0a484dd080a))) (q (q (w 0x2f943d987b5065e 0x2f9c02f80651152 0x4940128489002e 0x16400585df0bee) (w 0x1554019401780e2 0x11ec04780bf07fe 0x5d404d4033800a 0x35e416f840909fe)) (q (w 0x228424483d71276 0xde26e875b117a 0x1666c086891439 0x31c48f8b030c9d) (w 0x1642f28d79006e 0x2d8c25f81631b02 0x23a441b887b0d1a 0x19f435188a1117a))))))) (q (q (q (q (q (q (w 0x1d9c3ad87650db2 0x220443388790b8a 0x165201bc0050912 0x16624482490ede) (w 0x196244876f1351 0x1edc025842b0065 0x100401b80c1016a 0x4e2019c0170016)) (q (w 0x1d6c45e8af7093a 0x177c3b288e9005a 0x12242e2875d1146 0x17143ad88bd01b6) (w 0x1bc168402d8016 0xb443a8865119a 0x5c002800b0bbe 0x21c0cd402d8066))) (q (q (w 0x1bc53788de8067 0x21c4416805f0242 0x14012848910ce 0xb242f18064806f) (w 0xcc445780590236 0x122441388250f56 0xaac0d08bf280b3 0x5bc071808d05fa)) (q (w 0x17c03f807b0082 0x177458040658242 0xfac06185bd05de 0x17c032810b01a6) (w 0x122431e80e100b2 0xdc002802509c2 0xde01680170016 0x16641380471049)))) (q (q (q (w 0x2f943d987b5008d 0x1e5a032c5df0912 0x8ec7528799008e 0x13417782ab046a) (w 0x38c580802b004e 0x2f4043807b0336 0x484032804b01b2 0x2c244805900be)) (q (w 0x177c0168025002e 0x20aa00bc005006e 0x16ec5e640278116 0x21943628866805b) (w 0x30c0694037800a 0x1e940d28260808f 0x23ec56281671916 0x228449b86eb1a82))) (q (q (w 0xcbc08186730cf2 0x2144410835d00de 0x2164012885310aa 0x5c42d800b00b6) (w 0xbbc018404d800a 0x4b408f8e350612 0x17143b386d900be 0x39453f4031802e)) (q (w 0x20dc43d86ad037e 0x2db44108b6f0062 0x1d7436c867d1146 0x215442885c50ece) (w 0x2c00b804d0bbe 0x17c0544031800a 0x5c08f8e3500b3 0x225a02dc12100be))))) (q (q (q (q (w 0xabc17781a11cfe 0x48402f80e300ee 0x402032c8bd126e 0x194497840f019a) (w 0x214426e88551142 0x94429800b065e 0x1bc1428005002e 0xc442c882100b6)) (q (w 0x902005c017009a 0x38c0304017896e 0x17c065813116aa 0x2cec00288671046) (w 0x2194090897e8063 0x2c42188230062 0x4844114031800a 0xc4200803715ba))) (q (q (w 0xc6002800b10ce 0x208c00280170015 0x77200bc0051086 0x1d744518a8f01a2) (w 0x17143b386d916de 0x4ec00d40378062 0x17c08f80bd0cb6 0x1b6414e8036809b)) (q (w 0x17143ad88bd0ece 0x32c02640378062 0x3fa02dc0051046 0x1ec402d849d021e) (w 0x1d9c36c8861006e 0x1bb43ad875d1146 0xc400b85c50eca 0xbd42ed4017800a)))) (q (q (q (w 0x4844ba4031824a 0x2c3218823006f 0x5e002801710ca 0x2c25b80150931) (w 0x1164228806a802b 0x2a3c14e8b6f01ba 0x2c0848081061a 0x1d6c45e87670db2)) (q (w 0x170c3ae88a316da 0x76c00a80170bbe 0x55401e405b9676 0x11d403380df08fa) (w 0x3c45ea403d8c82 0x4b40988b5501c6 0x2344fe801a80c3 0x2134320881f00c2))) (q (q (w 0x170c3b3867d0016 0xb2a00dcb3b00b6 0x2d5c49a8057048a 0xaac17782af01c6) (w 0x15e02f812d0366 0x1343d78451151d 0x15c422811906be 0x24dc44d8847025a)) (q (w 0x1b645b7875b117a 0x1d744518b6d0ece 0x6c59d85df0b86 0x6e02d881f002e) (w 0x2c400a83dd1095 0x5600d800b096e 0x6d202dc0d50015 0x1b4445185ff0896)))))) (q (q (q (q (q (w 0x42c0ab878d0dea 0x109c321803103aa 0x6c005849f00b6 0xda00ac0150bbe) (w 0x190c04f40318c86 0x212c018881e806f 0x5600a800b0036 0x37200dc4010115)) (q (w 0xc3417885e30072 0x1d9c33e86d9106a 0x177c5b6875b117a 0x542e2875d1146) (w 0x94202dc827002e 0x1a9435686b30072 0x20d43b882f109d2 0x1d7444d87670cfa))) (q (q (w 0xe600b80150b8a 0x1d6c26e815f1729 0x18c00b80150b8a 0x54200801b00ae) (w 0xd0458c80388037 0x17dc3ad88bd09ba 0x5c2e2875d1146 0xe443580fe8073)) (q (w 0x1b643ad805b00ae 0x2db43b286ed0ece 0x17143ae88a30bbe 0x6e00d8017002a) (w 0xe600d812d1055 0x12dc05880c51055 0x25bc06b405b8016 0x1240698019010e)))) (q (q (q (w 0x3cc0f14049823e 0xbbc11f812f04b6 0x392402481b1015a 0x20ac02f811f009a) (w 0x6c01c805b0bee 0x20ac01ccb3b0037 0x1401980108093 0xe541cf80aa8067)) (q (w 0x11641ad8d7b0c32 0x228c33485ff08a2 0x1b3c36886d5117a 0x177c034824f0dea) (w 0x1f045a2404d8d5e 0x256c184848f0da6 0x177c00a8b01137a 0xe9c419896480b7))) (q (q (w 0x344a030c2fd00be 0x30fc3e280750676 0x95c04c80231302 0xf402f83d102ae) (w 0x257a011c00505fa 0xbc4354864f02f6 0x34e44ae8d3680c7 0x22bc198806280cb)) (q (w 0x142031c017002a 0xc6403e82050b52 0x18c2478d7b077a 0xbc403285e30cce) (w 0x8c3ce824f00c2 0x41401e82250f6e 0x21d400a864108da 0x1bc00b80490016))))) (q (q (q (q (w 0x6a2011c01b0072 0xc7444d8a5b1c22 0x193c33a867902f6 0x1bc45783310d12) (w 0x394344403d8d26 0xc641e386750202 0x1aa401e8d7b0a8a 0x233402d82f305e2)) (q (w 0x1bc01188810bbe 0x21d400d8015002e 0x2c01b801b8072 0x154c25181bc8047) (w 0x14c26788b907f2 0x11b43b481a3001e 0x14214864315ba 0xbcc178804c806f))) (q (q (w 0x55c3d5878d00b6 0x209c466804f003e 0x5c01b83450bbe 0x2c00d8643002a) (w 0xc400540158046 0x25a005c0150036 0x9406182ab0286 0x208a00ac12100be)) (q (w 0x12ac0534017800a 0x25419680e90012 0x2ea004c0b30c66 0x1004013401b8016) (w 0x24440401f8036 0x7e005801f1106 0x8e005811700e5 0x170a00dc01b1055)))) (q (q (q (w 0x6c00b801f01da 0xccc05c40178016 0x23a4057401b890e 0x1ce439f86d91146) (w 0x120c02a82c50e82 0xcbc26e80b90036 0x5c415401b8016 0x640488676802f)) (q (w 0x17c17f8082803f 0x34c00f4031825a 0x34c0d8802e803f 0x4b402f81450022) (w 0x1e8c15740118016 0xc405e801f0362 0x13f4270811f0022 0x1400b812d00be))) (q (q (w 0x4bc154806c8023 0xabc1558045040e 0x47c05e801f0362 0x7e018812d00be) (w 0x138400b80111106 0x46002800b09fa 0x166a00bc00b105d 0x150c1ac856904be)) (q (w 0x30bc301878d076e 0x1e42017c457132e 0x10ac03c8c47007e 0x4c02e802308c2) (w 0x2102011c00b000a 0x241a5884d003a 0x170c3b3867d0046 0x5c0098011016e))))))))) (q (q (q (q (q (w 0x34627401d8016 0x1e409b803f0f1a 0x1d9c33e84b70856 0x12c2e2876511d2) (w 0x25140c1400d800a 0x241c0078bdd08de 0x15a400688210c76 0x12c060801306b2)) (q (w 0x209400e87ab000a 0x212006c0170022 0x18ec483800f129e 0x91400283590ad2) (w 0x34017830d1042 0x1b644518825004e 0x3042e287670eba 0x4400b8013003a))) (q (q (w 0x7c439400d9056 0x15c002800b09c2 0xaa2007c00d0022 0xd40038019008a) (w 0x21ba003c12d00be 0x4b400788830882 0x2c008800d00be 0x4941478016801b)) (q (w 0x1c023400f801a 0x51402c811f00fe 0x34007805f024a 0x34092828f0016) (w 0x329c015813e800f 0x2f4019807b05fe 0x17c31b80d90096 0x1a006c0070242)))) (q (q (q (w 0x4f45e1400f9676 0x3c441807f01a6 0x5c003800b00de 0x382008c00b028a) (w 0xb401940178c66 0x54200cc007000a 0x3ec02080a1024e 0x3e425982f901ee)) (q (w 0xc09180cf0052 0x1e402581370032 0x1c21586cd000a 0x1ce444d8ef08007) (w 0x39c50e82c50c9e 0x141402a840501ca 0x209426e832f086a 0x9441688271046))) (q (q (w 0x1bc04e84010006 0x140058007002e 0x2092001c0111042 0x20b441187ab0036) (w 0x1404e882b004a 0xc0048821000e 0x292001c011001e 0x6840104009820e)) (q (w 0x287468e89370c9e 0x38c07280e7058a 0xcbc21a8055080a 0x21d402f886f09ba) (w 0x1c03788650a0a 0x90a00bc0050016 0x2ebc05081b90b26 0x29945d9800103b2))))) (q (q (q (q (w 0x10c06784b3197a 0xcec2b4804b08c2 0x6002830100be 0x115c2d982a11701) (w 0x29b406987b71736 0x5c2b4833b0002 0x2402f842b1102 0x1c04e84010602)) (q (w 0x3400a4001800a 0xc040048001001b 0x3442c4001800e 0x3c00483010002) (w 0x600380110006 0x44401d846b0265 0x15a465d88348007 0x208c04580ed104a))) (q (q (w 0x18ec00985c7103e 0xa004c0050016 0xe31d8b410846 0x207a006c3c30609) (w 0x346a840038006 0x19cc33d89370dae 0x55c3c6824f188e 0x20ac0128825009e)) (q (w 0x18ec00480031046 0x40088005000e 0x28c08a81c08007 0x44c180814d1a3a) (w 0xc545b281f503f2 0x2f7425280e3115a 0x1bc4378d13086a 0x21fc058805f0c76)))) (w 0x1c0958865096e 0x212c5cc800b000a 0x44095800f0a82 0x30002))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h10 h12 h16 h27 h28 h30 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h100 h106 h120 h122 h123
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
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
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733144 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4031,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1068 85),Z2170,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z285,Z4165,Z285,Z285⟩,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z2382,Z3449⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u79 Z1598 79),(R (R Z2615 u52 52) u59 59),Z3689⟩,⟨Z904,(R u101 Z1933 101),(R u120 Z2889 120),Z3883⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4056 u27 27),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1112 85),(R Z2222 u123 123),Z3240⟩,⟨(R u79 Z346 79),Z1372,Z2416,Z3514⟩,⟨Z701,(R u106 Z1755 106),(R u120 Z2678 120),Z3760⟩,⟨Z936,Z1983,(R u120 Z2911 120),Z3917⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4124,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1171 85),(R u101 Z2313 101),(R u120 Z3304 120)⟩,⟨(R u1 Z421 1),(R (R Z1446 u76 76) u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3568⟩,⟨(R u79 Z759 79),(R Z1813 u100 100),(R u101 (R u85 Z2746 85) 101),Z3792⟩,⟨Z985,(R u36 Z2029 36),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3983⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4142,(R u12 Z152 12),(R u12 Z152 12)⟩,(R Z1229 u96 96),Z2358,Z3339⟩,⟨(R Z506 u76 76),Z1544,Z2537,Z3637⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1891 101),Z2823,Z3861⟩,⟨Z1029,(R u121 Z2102 121),(R u57 Z3111 57),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4037,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,(R (R Z2191 u44 44) u59 59),Z3204⟩,⟨Z289,Z1322,Z2388,Z3458⟩,⟨(R u79 Z645 79),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2623,Z3719⟩,⟨Z922,(R u101 Z1938 101),(R u120 Z2896 120),Z3900⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4060 u27 27),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1131 21),(R u106 Z2261 106),(R Z3259 u123 123)⟩,⟨(R Z377 u16 16),Z1384,(R u79 Z2421 79),Z3521⟩,⟨Z709,Z1765,(R u120 Z2686 120),Z3764⟩,⟨(R Z962 u27 27),(R u101 Z1988 101),(R u57 Z2926 57),Z3944⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4128,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1193 32),Z2325,Z3318⟩,⟨(R u65 Z441 65),(R u85 Z1481 85),Z2469,Z3610⟩,⟨(R u79 Z772 79),(R u36 Z1825 36),(R Z2776 u56 56),Z3820⟩,⟨Z990,(R u120 Z2047 120),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3990⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4147,(R u12 Z158 12),(R u12 Z158 12)⟩,(R Z1256 u27 27),Z2365,Z3395⟩,⟨(R (R Z538 u15 15) u27 27),(R Z1549 u96 96),(R (R Z2563 u52 52) u58 58),Z3654⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1896 101),(R u120 Z2837 120),Z3866⟩,⟨Z1039,(R u106 Z2145 106),(R u121 Z3132 121),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4043,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1103 85),Z2201,(R Z3209 u122 122)⟩,⟨(R (R Z321 u5 5) u15 15),Z1331,(R Z2406 u15 15),Z3500⟩,⟨(R u79 Z657 79),(R u101 (R u65 Z1698 65) 101),(R Z2641 u123 123),Z3742⟩,⟨Z926,(R u37 Z1959 37),(R u120 Z2902 120),Z3908⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1143 21),(R u37 Z2281 37),Z3291⟩,⟨Z400,(R Z1392 u123 123),(R u79 Z2427 79),Z3545⟩,⟨Z722,(R u36 Z1774 36),Z2700,Z3780⟩,⟨Z970,(R u101 Z1998 101),(R u121 Z2939 121),Z3953⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4133,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1205 u56 56),Z2339,Z3323⟩,⟨Z455,(R u85 Z1488 85),Z2483,Z3615⟩,⟨(R u79 Z776 79),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u120 Z2792 120),Z3825⟩,⟨(R (R Z1014 u28 28) u52 52),(R u120 Z2057 120),Z3098,Z3999⟩⟩,⟨⟨⟨Z173,Z4152,Z173,Z173⟩,(R u121 Z1274 121),Z2369,Z3430⟩,⟨(R u79 Z555 79),(R u32 Z1557 32),Z2586,Z3661⟩,⟨Z894,(R u37 Z1906 37),(R u120 Z2841 120),Z3875⟩,⟨(R u21 Z1045 21),(R u106 Z2156 106),(R u121 Z3144 121),(R Z4018 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4048,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1108 85),(R Z2217 u123 123),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u79 Z334 79),(R Z1339 u122 122),(R u79 Z2412 79),Z3508⟩,⟨(R (R (R Z692 u10 10) u16 16) u30 30),(R u36 Z1724 36),(R Z2646 u123 123),Z3756⟩,⟨Z930,(R u37 Z1970 37),(R u120 Z2907 120),Z3912⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4093,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1166 85),(R u101 Z2304 101),Z3296⟩,⟨Z404,Z1429,Z2437,Z3557⟩,⟨(R u79 Z754 79),Z1809,(R u37 (R u21 Z2720 21) 37),Z3786⟩,⟨Z980,(R u36 Z2016 36),(R u121 Z2943 121),Z3959⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4138,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1220,Z2349,Z3331⟩,⟨Z502,Z1532,Z2487,Z3619⟩,⟨Z818,(R u37 Z1875 37),Z2797,Z3854⟩,⟨Z1019,(R u57 Z2080 57),(R (R Z3102 u122 122) u123 123),Z4003⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4158,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1288,(R u106 Z2373 106),Z3436⟩,⟨(R Z562 u76 76),Z1592,(R Z2592 u122 122),Z3668⟩,⟨Z898,(R u37 Z1910 37),Z2852,Z3879⟩,⟨(R u85 Z1062 85),(R (R u106 Z2166 106) u122 122),Z3166,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4032,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1069 85),Z2181,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z286,Z4166,Z286,Z286⟩,Z1315,Z2383,Z3452⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R u79 Z1599 79),(R (R Z2616 u52 52) u59 59),Z3690⟩,⟨Z906,(R u101 Z1934 101),(R u120 Z2891 120),Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4057 u27 27),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1128,(R u106 Z2250 106),Z3241⟩,⟨(R Z349 u69 69),Z1373,(R u79 Z2417 79),Z3515⟩,⟨Z705,(R u106 Z1756 106),(R u120 Z2680 120),Z3761⟩,⟨Z943,(R u101 Z1985 101),(R u57 Z2923 57),Z3941⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4125,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1180,(R u101 Z2316 101),(R u120 Z3307 120)⟩,⟨(R u65 Z434 65),(R u21 Z1458 21),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3569⟩,⟨(R u79 Z763 79),(R Z1814 u100 100),Z2753,Z3810⟩,⟨Z986,(R Z2035 u56 56),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3984⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4143,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1235,Z2359,Z3341⟩,⟨Z512,Z1545,Z2541,Z3641⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1892 101),Z2824,Z3862⟩,⟨Z1036,(R u121 Z2106 121),(R u57 Z3112 57),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4040,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1077 21),(R (R Z2193 u44 44) u59 59),(R Z3205 u122 122)⟩,⟨Z291,Z1325,Z2390,Z3491⟩,⟨(R u79 Z647 79),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2630,Z3721⟩,⟨Z923,(R u101 Z1939 101),(R u120 Z2897 120),Z3901⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4062 u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1133 21),(R (R Z2274 u76 76) u100 100),(R Z3260 u123 123)⟩,⟨(R Z378 u16 16),(R Z1389 u123 123),(R u79 Z2424 79),Z3522⟩,⟨Z713,(R u36 Z1770 36),Z2688,Z3775⟩,⟨Z967,(R u101 Z1995 101),(R u57 Z2927 57),(R Z3945 u27 27)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1194,Z2329,Z3319⟩,⟨(R u65 Z446 65),(R u85 Z1482 85),Z2470,Z3612⟩,⟨(R u79 Z773 79),(R u36 Z1831 36),(R Z2777 u56 56),Z3821⟩,⟨Z1001,(R u120 Z2051 120),Z3095,Z3992⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4148,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u121 Z1265 121),(R u106 Z2366 106),Z3399⟩,⟨(R u79 Z550 79),(R Z1550 u96 96),(R (R Z2565 u52 52) u58 58),Z3656⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1898 101),(R u120 Z2838 120),Z3868⟩,⟨Z1040,(R u106 Z2147 106),(R u121 Z3137 121),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1104 85),Z2203,(R Z3210 u122 122)⟩,⟨(R (R Z326 u5 5) u15 15),(R Z1336 u122 122),(R Z2408 u15 15),Z3501⟩,⟨(R u79 Z660 79),(R u101 (R u65 Z1703 65) 101),(R Z2642 u123 123),Z3746⟩,⟨Z927,(R u37 Z1960 37),(R u120 Z2903 120),Z3909⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4086,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1144 21),(R u37 Z2284 37),(R u120 Z3292 120)⟩,⟨Z401,(R Z1393 u123 123),(R u79 Z2428 79),Z3546⟩,⟨Z723,Z1782,(R u37 (R u21 Z2710 21) 37),Z3782⟩,⟨Z971,(R u101 Z1999 101),(R u121 Z2940 121),Z3954⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4134,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1214,Z2343,Z3325⟩,⟨Z491,(R u85 Z1490 85),Z2484,Z3616⟩,⟨(R u79 Z805 79),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u120 Z2793 120),Z3830⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z2059 u100 100),(R (R Z3099 u122 122) u123 123),Z4000⟩⟩,⟨⟨⟨Z179,Z4153,Z179,Z179⟩,(R u121 Z1277 121),Z2370,Z3432⟩,⟨(R u79 Z556 79),(R u32 Z1562 32),(R Z2588 u122 122),Z3663⟩,⟨Z895,(R u37 Z1907 37),(R u120 Z2842 120),Z3876⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u106 Z2158 106),(R u121 Z3150 121),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4049,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1109 85),(R Z2219 u123 123),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u79 Z335 79),(R Z1340 u122 122),Z2413,Z3509⟩,⟨(R (R (R Z694 u10 10) u16 16) u30 30),(R u36 Z1725 36),(R u120 Z2674 120),Z3757⟩,⟨Z932,(R u37 Z1971 37),(R u120 Z2908 120),Z3913⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4098,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1167 85),(R u101 Z2307 101),(R u120 Z3298 120)⟩,⟨Z405,Z1435,(R (R Z2456 u44 44) u64 64),Z3563⟩,⟨(R u79 Z755 79),Z1810,(R u101 (R u85 Z2736 85) 101),Z3787⟩,⟨Z982,(R u36 Z2022 36),(R u121 Z2944 121),Z3960⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4139,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u120 Z1221 120),(R Z2351 u42 42),Z3333⟩,⟨(R u106 Z503 106),Z1533,Z2488,Z3620⟩,⟨(R (R Z829 u76 76) u96 96),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2798,Z3858⟩,⟨Z1020,(R u121 (R u106 Z2093 106) 121),(R Z3104 u122 122),Z4004⟩⟩,⟨⟨⟨Z247,Z4159,Z247,Z247⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u106 Z2374 106),Z3437⟩,⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R u79 Z1595 79),(R Z2593 u122 122),Z3670⟩,⟨Z899,(R u37 Z1911 37),Z2858,Z3880⟩,⟨(R u85 Z1064 85),(R (R u106 Z2167 106) u122 122),(R (R Z3179 u58 58) u64 64),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4033,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1073 85),Z2183,Z3187⟩,⟨⟨Z287,Z4167,Z287,Z287⟩,Z1316,Z2385,Z3454⟩,⟨Z618,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R (R Z2618 u52 52) u59 59),Z3694⟩,⟨Z920,(R u101 Z1936 101),(R u120 Z2893 120),Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4058 u27 27),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,(R u106 Z2252 106),Z3253⟩,⟨Z353,Z1375,(R u79 Z2418 79),Z3517⟩,⟨Z706,(R u106 Z1758 106),Z2682,Z3762⟩,⟨Z946,(R u101 Z1986 101),(R u57 Z2924 57),Z3942⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4126,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1182,(R u101 Z2317 101),(R Z3313 u96 96)⟩,⟨(R u65 Z437 65),(R u85 Z1475 85),Z2465,Z3570⟩,⟨(R u79 Z768 79),(R u36 Z1819 36),Z2770,Z3816⟩,⟨Z988,(R u120 Z2045 120),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3985 u27 27)⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4145,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u57 Z1242 57),(R u106 Z2361 106),Z3385⟩,⟨(R u12 Z516 12),Z1546,Z2560,Z3652⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1894 101),(R Z2829 u56 56),Z3863⟩,⟨Z1037,(R u121 Z2109 121),(R u57 Z3117 57),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4041,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1080 21),(R (R Z2194 u44 44) u59 59),(R Z3206 u122 122)⟩,⟨Z293,Z1326,Z2394,Z3495⟩,⟨(R u79 Z648 79),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2636,Z3722⟩,⟨Z924,Z1957,(R u120 Z2898 120),(R Z3902 u27 27)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4063 u27 27),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1140 21),Z2276,(R Z3262 u123 123)⟩,⟨(R Z379 u16 16),(R Z1390 u123 123),Z2425,Z3524⟩,⟨Z719,(R u36 Z1771 36),(R u120 Z2691 120),Z3776⟩,⟨Z968,(R u101 Z1996 101),(R u57 Z2928 57),Z3948⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4131,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1196 32),Z2332,Z3321⟩,⟨(R u65 Z447 65),(R u85 Z1484 85),Z2478,Z3613⟩,⟨(R u79 Z774 79),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u120 Z2790 120),Z3823⟩,⟨(R (R Z1011 u28 28) u52 52),Z2052,Z3096,Z3997⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4149,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u121 Z1268 121),(R u106 Z2367 106),Z3425⟩,⟨(R u79 Z551 79),(R Z1552 u96 96),(R Z2566 u58 58),Z3658⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2839 120),Z3873⟩,⟨Z1041,(R u106 Z2148 106),(R u121 Z3138 121),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4045,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1106 85),Z2205,Z3211⟩,⟨(R u79 Z331 79),(R Z1337 u122 122),Z2409,Z3505⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1704 65) 101),(R Z2644 u123 123),Z3747⟩,⟨Z928,(R u37 Z1961 37),(R u120 Z2904 120),Z3910⟩⟩,⟨⟨⟨Z87,Z4088,Z87,Z87⟩,(R u85 Z1156 85),(R u37 Z2287 37),Z3293⟩,⟨Z402,Z1422,Z2429,Z3547⟩,⟨(R u79 Z752 79),Z1785,(R u37 (R u21 Z2716 21) 37),Z3783⟩,⟨Z972,Z2009,(R u121 Z2941 121),Z3955⟩⟩,⟨⟨⟨Z139,Z4135,Z139,Z139⟩,(R u120 Z1215 120),Z2344,Z3327⟩,⟨(R u106 Z492 106),(R u85 Z1493 85),Z2485,Z3617⟩,⟨(R u79 Z807 79),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u120 Z2794 120),Z3833⟩,⟨Z1016,Z2064,(R (R Z3100 u122 122) u123 123),Z4001⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4156,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u121 Z1280 121),Z2371,Z3433⟩,⟨(R u79 Z557 79),(R (R Z1579 u15 15) u27 27),(R Z2589 u122 122),Z3665⟩,⟨Z896,(R u37 Z1908 37),Z2849,Z3877⟩,⟨(R u85 Z1060 85),(R u106 Z2161 106),Z3155,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4052 u27 27),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1110 85),(R Z2220 u123 123),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u79 Z343 79),Z1368,Z2414,Z3510⟩,⟨(R (R (R Z697 u10 10) u16 16) u30 30),(R u36 Z1728 36),Z2675,Z3758⟩,⟨Z933,(R u37 Z1972 37),(R u120 Z2909 120),Z3915⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4100,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1168 85),(R u101 Z2310 101),(R u120 Z3301 120)⟩,⟨Z406,(R (R Z1441 u76 76) u96 96),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3564⟩,⟨(R u79 Z756 79),Z1811,(R u101 (R u85 Z2742 85) 101),Z3789⟩,⟨Z983,(R u36 Z2024 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3981⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4140,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u120 Z1224 120),(R Z2354 u42 42),Z3335⟩,⟨(R u106 Z504 106),Z1536,(R u57 Z2490 57),Z3632⟩,⟨Z830,(R u101 Z1889 101),Z2804,Z3859⟩,⟨Z1022,(R u121 (R u106 Z2096 106) 121),Z3105,Z4006⟩⟩,⟨⟨⟨Z262,Z4160,Z262,Z262⟩,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z2375,Z3439⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R u79 Z1596 79),Z2594,Z3680⟩,⟨Z901,(R u37 Z1913 37),(R u120 Z2886 120),Z3881⟩,⟨(R u85 Z1065 85),(R (R u106 Z2168 106) u122 122),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4034 u27 27),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2188,Z3194⟩,⟨Z288,Z1319,Z2387,Z3456⟩,⟨(R (R Z644 u5 5) u15 15),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R Z2619 u52 52) u59 59),Z3716⟩,⟨Z921,(R u101 Z1937 101),(R u120 Z2894 120),Z3899⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4059 u27 27),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1130 21),Z2255,(R Z3258 u123 123)⟩,⟨Z372,Z1378,Z2420,Z3519⟩,⟨Z707,(R Z1761 u100 100),(R u120 Z2684 120),Z3763⟩,⟨(R Z957 u27 27),(R u101 Z1987 101),(R u57 Z2925 57),Z3943⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4127,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1187 32),(R u101 Z2322 101),Z3317⟩,⟨(R u65 Z440 65),(R u85 Z1478 85),Z2467,Z3608⟩,⟨(R u79 Z771 79),(R u36 Z1822 36),Z2771,Z3817⟩,⟨Z989,Z2046,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3986 u27 27)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4146,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u57 Z1245 57),(R u106 Z2362 106),Z3388⟩,⟨(R u12 Z521 12),(R Z1547 u96 96),(R (R Z2562 u52 52) u58 58),Z3653⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1895 101),(R Z2830 u56 56),Z3864⟩,⟨Z1038,(R u106 Z2144 106),(R u57 Z3118 57),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1083 21),(R (R Z2195 u44 44) u59 59),(R Z3207 u122 122)⟩,⟨(R Z298 u69 69),Z1328,Z2399,Z3496⟩,⟨(R u79 Z656 79),(R u101 (R u65 Z1692 65) 101),Z2639,Z3724⟩,⟨Z925,Z1958,(R u120 Z2900 120),Z3905⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4064 u27 27),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1142 21),(R u37 Z2278 37),(R Z3263 u123 123)⟩,⟨Z388,(R Z1391 u123 123),(R u79 Z2426 79),Z3525⟩,⟨Z720,(R u36 Z1773 36),(R Z2697 u100 100),Z3778⟩,⟨Z969,(R u101 Z1997 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3951⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4132,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1199 32),Z2333,Z3322⟩,⟨(R u65 Z449 65),(R u85 Z1487 85),Z2482,Z3614⟩,⟨(R u79 Z775 79),(R (R u36 Z1840 36) u44 44),(R u120 Z2791 120),Z3824⟩,⟨(R (R Z1013 u28 28) u52 52),(R u120 Z2053 120),Z3097,Z3998⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4151,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u121 Z1271 121),(R u106 Z2368 106),Z3427⟩,⟨Z554,Z1553,(R (R Z2567 u52 52) u58 58),Z3660⟩,⟨Z883,Z1905,(R u120 Z2840 120),Z3874⟩,⟨(R u21 Z1044 21),(R u106 Z2154 106),(R u121 Z3143 121),Z4017⟩⟩⟩,⟨⟨⟨⟨Z35,Z4047,Z35,Z35⟩,(R u85 Z1107 85),Z2214,Z3231⟩,⟨Z332,(R Z1338 u122 122),Z2411,Z3506⟩,⟨Z671,Z1712,(R Z2645 u123 123),Z3752⟩,⟨Z929,(R u37 Z1969 37),(R u120 Z2906 120),Z3911⟩⟩,⟨⟨⟨Z88,Z4090,Z88,Z88⟩,(R u85 Z1157 85),(R u37 Z2290 37),(R u120 Z3295 120)⟩,⟨Z403,Z1424,Z2435,Z3551⟩,⟨(R u79 Z753 79),Z1808,(R u37 (R u21 Z2719 21) 37),Z3784⟩,⟨Z979,Z2011,(R u121 Z2942 121),Z3958⟩⟩,⟨⟨⟨Z141,Z4136,Z141,Z141⟩,(R u120 Z1218 120),Z2345,Z3328⟩,⟨(R u106 Z495 106),Z1496,Z2486,Z3618⟩,⟨(R u79 Z812 79),(R u37 Z1873 37),(R u120 Z2795 120),Z3835⟩,⟨Z1017,(R u57 Z2076 57),(R (R Z3101 u122 122) u123 123),Z4002⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4157,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1282,(R u106 Z2372 106),Z3434⟩,⟨Z558,(R u79 Z1591 79),(R Z2591 u122 122),Z3666⟩,⟨Z897,(R u37 Z1909 37),Z2850,Z3878⟩,⟨(R u85 Z1061 85),(R (R u106 Z2164 106) u122 122),Z3158,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4055 u27 27),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1111 85),(R Z2221 u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u79 Z344 79),Z1369,(R u79 Z2415 79),Z3512⟩,⟨Z698,(R (R Z1737 u33 33) u42 42),Z2677,Z3759⟩,⟨Z934,(R u37 Z1974 37),(R u120 Z2910 120),Z3916⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4102,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1170 85),(R u101 Z2311 101),Z3302⟩,⟨(R u1 Z417 1),(R (R Z1445 u76 76) u96 96),(R (R Z2459 u16 16) u64 64),Z3566⟩,⟨(R u79 Z757 79),(R Z1812 u100 100),(R u101 (R u85 Z2745 85) 101),Z3791⟩,⟨Z984,Z2026,Z3052,Z3982⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4141,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u120 Z1227 120),(R u106 Z2356 106),Z3337⟩,⟨(R u106 Z505 106),Z1543,(R u121 Z2516 121),Z3635⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1890 101),Z2806,Z3860⟩,⟨Z1024,(R u121 (R u106 Z2100 106) 121),(R u57 Z3106 57),Z4007⟩⟩,⟨⟨⟨Z284,Z4161,Z284,Z284⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2379,Z3447⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z1597,Z2613,Z3684⟩,⟨Z903,(R u101 Z1932 101),(R u120 Z2887 120),Z3882⟩,⟨(R u85 Z1066 85),(R (R u106 Z2169 106) u122 122),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
