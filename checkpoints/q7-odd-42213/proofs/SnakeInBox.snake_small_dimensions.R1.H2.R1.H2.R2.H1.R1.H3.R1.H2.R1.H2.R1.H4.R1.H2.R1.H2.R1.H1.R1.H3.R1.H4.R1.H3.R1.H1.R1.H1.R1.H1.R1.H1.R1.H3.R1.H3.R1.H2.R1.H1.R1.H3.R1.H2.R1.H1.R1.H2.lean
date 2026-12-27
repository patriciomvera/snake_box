import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138550545711156) (lf 57349) (lf 57349)) (lf 368677) (lf 1540282755446358038) (lf 140754468946140)) (node (lf 95117487743109) (lf 12819308695) (lf 123709890928845) (lf 3326251)) (node (lf 1269787) (lf 5839118407) (lf 1603340847750348836) (lf 3539297)) (node (lf 125905692598437) (lf 5302181903) (lf 8523735119) (lf 136349106503696))) (node (node (node (lf 2483101701) (lf 14227955796) (lf 2483101701) (lf 2483101701)) (lf 7449600047) (lf 136904298930391) (lf 3195139)) (node (lf 10035389090457605750792) (lf 4228341811) (lf 69825498701911) (lf 3547567)) (node (lf 8117288054694580748428) (lf 4765294601) (lf 1612349146650951718) (lf 3178861)) (node (lf 10847144904496058220550) (lf 663631) (lf 202317387923504) (lf 10470015004))) (node (node (node (lf 4764803079) (lf 15772418144) (lf 4764803079) (lf 4764803079)) (lf 3288703017) (lf 14832853147) (lf 3490067)) (node (lf 12013707411) (lf 3557138461) (lf 53332690051153) (lf 3260747)) (node (lf 855771900466610318) (lf 1679555) (lf 136904835899561) (lf 3424633)) (node (lf 1333091880732508168) (lf 6107603027) (lf 3080313) (lf 15436374118))) (node (node (node (lf 2751537159) (lf 16644923512) (lf 2751537159) (lf 2751537159)) (lf 1532083) (lf 53332555702301) (lf 3211559)) (node (lf 954862087519248516) (lf 5704884293) (lf 9445746397716005191840) (lf 3359067)) (node (lf 1368227) (lf 14027432133) (lf 7315693613) (lf 3408255)) (node (lf 8560118009301034123400) (lf 186923151433796) (lf 8523833435) (lf 125355600674856)))) (node (node (node (node (lf 1161947396767268868) (lf 15033983072) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 15906250925) (lf 119311441748119) (lf 69827243663423)) (node (lf 112711552966797) (lf 104465954128022) (lf 123709890863261) (lf 3391797)) (node (lf 12550643867) (lf 6912794631) (lf 130307497435301) (lf 3342691)) (node (lf 99517413499013) (lf 14027448519) (lf 131407143362735) (lf 92369446043676))) (node (node (node (lf 11074084997) (lf 14228111444) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 136354476007638) (lf 3293443)) (node (lf 6493974569610265067656) (lf 16845856923) (lf 12913153249393756520526) (lf 3342661)) (node (lf 990879889489035404) (lf 1477224662940811272) (lf 131407277777063) (lf 3375473)) (node (lf 11342766215) (lf 6510223437) (lf 811091) (lf 12080930868))) (node (node (node (lf 9597689991) (lf 126459138850916) (lf 9597689991) (lf 9597689991)) (lf 3288670225) (lf 16846119067) (lf 3326231)) (node (lf 14161240211) (lf 8523341883) (lf 193520556802128) (lf 3375445)) (node (lf 999903581619536014) (lf 1794255) (lf 1925227) (lf 3539321)) (node (lf 128104447402149) (lf 14430150867) (lf 3080313) (lf 1925283))) (node (node (node (lf 73733) (lf 1925246) (lf 73733) (lf 73733)) (lf 3557187621) (lf 68725718491165) (lf 3326247)) (node (lf 1252047976952643590) (lf 6778560517) (lf 1859683) (lf 3277149)) (node (lf 29140078370853) (lf 14832738501) (lf 68726792429645) (lf 3539327)) (node (lf 1532077) (lf 119311307415701) (lf 16980598971) (lf 136350717116456)))) (node (node (node (node (lf 1597573) (lf 1925315) (lf 1597573) (lf 1597573)) (lf 1062946280693858444) (lf 122609976631495) (lf 1720444884831944766)) (node (lf 9731956871) (lf 12416622761) (lf 139103053717661) (lf 3277119)) (node (lf 14698111123) (lf 127008023109831) (lf 1062975421309026468) (lf 3457381)) (node (lf 6641602578041397330052) (lf 14966972615) (lf 7449976913) (lf 117658213859356))) (node (node (node (lf 13221601413) (lf 14362173526) (lf 13221601413) (lf 13221601413)) (lf 16040583343) (lf 6241869907) (lf 3449251)) (node (lf 7674638256168252850312) (lf 1024059) (lf 15101321435) (lf 3408201)) (node (lf 12819112087) (lf 647245) (lf 1071984270166999238) (lf 3482023)) (node (lf 15503581351) (lf 6510223377) (lf 2056419) (lf 14228414548))) (node (node (node (lf 10134610055) (lf 138553766936676) (lf 10134610055) (lf 10134610055)) (lf 97318457409704) (lf 68725987057755) (lf 3473689)) (node (lf 117110136283283) (lf 1564847) (lf 123709890961617) (lf 3490133)) (node (lf 15100813457) (lf 1053962173398220994) (lf 1007723) (lf 3391869)) (node (lf 128105521160357) (lf 14430134419) (lf 136904835801273) (lf 16912769148))) (node (node (lf 2751602697) (lf 101167217918100) (lf 105181121517887267174711324) (lf 3457321)) (node (lf 1237127) (lf 125908377247941) (lf 8634112179769926238370) (lf 3277151)) (node (lf 55528088969221) (lf 15906480269) (lf 130307497500845) (lf 98965710602256)) (node (lf 1925295) (lf 972894631594852500) (lf 8389501021) (lf 116560312827956)))) (node (node (node (node (lf 1335443) (lf 117661971955796) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 999917878962077846) (lf 17249042656)) (node (lf 13892706439) (lf 136351858458792) (lf 1826911) (lf 3440961)) (node (lf 88521223397525) (lf 1035945575865442498) (lf 61029808136231) (lf 3424615)) (node (lf 1368103) (lf 16040714383) (lf 202317522370608) (lf 10469859356))) (node (node (node (lf 7231862348606289805445) (lf 14362329174) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719401) (lf 6376087579) (lf 3211535)) (node (lf 5570224147) (lf 1024053) (lf 14967070935) (lf 3539273)) (node (lf 14966546583) (lf 876623) (lf 1071983720075411622) (lf 3391859)) (node (lf 1384489) (lf 114912791199888) (lf 1859763) (lf 15033720928))) (node (node (node (lf 13355901063) (lf 136354877866086) (lf 13355901063) (lf 13355901063)) (lf 11289668610479358230546) (lf 53332555767885) (lf 3178789)) (node (lf 117110136283269) (lf 1630403) (lf 141302345441489) (lf 3424599)) (node (lf 319523) (lf 7315529805) (lf 2056427) (lf 3506557)) (node (lf 6789194545579406164104) (lf 1531274456545771588) (lf 136904768684216) (lf 13087604776))) (node (node (lf 92368171745412) (lf 12819308723) (lf 123709890977949) (lf 3195179)) (node (lf 2293782) (lf 954875284410613892) (lf 59930162274341) (lf 3440993)) (node (lf 88255274378863047984037892) (lf 6376005711) (lf 1957999) (lf 123154966773776)) (node (lf 1417261) (lf 52232641470535) (lf 139105067180253) (lf 126455917625396))))) (node (node (node (node (node (lf 155653) (lf 12080627764) (lf 155653) (lf 155653)) (lf 7315234853) (lf 1540278906820018198) (lf 139105000063196)) (node (lf 95118293082253) (lf 12416508055) (lf 139103322218709) (lf 3440943)) (node (lf 50029725442067) (lf 6912860231) (lf 125909316706469) (lf 3162467)) (node (lf 99517145063557) (lf 7449862223) (lf 8523735087) (lf 138548129792016))) (node (node (node (lf 4630585349) (lf 15772319828) (lf 4630585349) (lf 4630585349)) (lf 91277957943850287122137102) (lf 136904298930389) (lf 3227907)) (node (lf 114910844559503) (lf 12819325083) (lf 69825498701903) (lf 3178821)) (node (lf 990879889489084564) (lf 5436399625) (lf 13208364209366475784230) (lf 3309933)) (node (lf 10847144907794593103878) (lf 6510223439) (lf 1007715) (lf 11274616867))) (node (node (node (lf 2617434119) (lf 136354475212896) (lf 2617434119) (lf 2617434119)) (lf 401453) (lf 16846151899) (lf 3522835)) (node (lf 14161191059) (lf 8389042205) (lf 1585320401457348688) (lf 3293515)) (node (lf 999887088542466190) (lf 1794253) (lf 128108541542568) (lf 3449251)) (node (lf 1333091880732491784) (lf 5704933395) (lf 3080313) (lf 876579))) (node (node (node (lf 73735) (lf 16912449643) (lf 73735) (lf 73735)) (lf 1466515) (lf 68725987057693) (lf 3227943)) (node (lf 1237015) (lf 6778626117) (lf 9445746397716005126304) (lf 3178845)) (node (lf 1466531) (lf 14832771277) (lf 8389501005) (lf 3441023)) (node (lf 385069) (lf 119311307530389) (lf 8523833403) (lf 126455112319016)))) (node (node (node (node (lf 1106053) (lf 15302418532) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 122610110881991) (lf 69826438225983)) (node (lf 1171471) (lf 101167016493206) (lf 139103322218653) (lf 3473717)) (node (lf 14698127515) (lf 56630687948871) (lf 1062977070778040516) (lf 3375461)) (node (lf 125906229502117) (lf 14966989007) (lf 131407344877774) (lf 98966515908636))) (node (node (node (lf 13221568645) (lf 123159664394326) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 136354476007636) (lf 3326211)) (node (lf 7674566190327676371080) (lf 1126004372998078618) (lf 12913288357932669026382) (lf 3211591)) (node (lf 10805797015) (lf 180324605132808) (lf 128108608413863) (lf 3408241)) (node (lf 15503532199) (lf 794705) (lf 811059) (lf 1597475))) (node (node (node (lf 10134560903) (lf 15301697636) (lf 10134560903) (lf 10134560903)) (lf 401425) (lf 9224371956933029675162) (lf 3375385)) (node (lf 7748434236364146507923) (lf 8523341871) (lf 141302345490653) (lf 3391829)) (node (lf 999903581216882830) (lf 1925327) (lf 893035) (lf 3187075)) (node (lf 128105521160359) (lf 14698586323) (lf 141303956185305) (lf 16643981347))) (node (node (node (lf 2751537157) (lf 138555109113976) (lf 2751537157) (lf 2751537157)) (lf 169328347856932) (lf 105180088500219139439820828) (lf 3375401)) (node (lf 1237139) (lf 55531042086981) (lf 6913040483) (lf 3293533)) (node (lf 55528357437477) (lf 15906480325) (lf 110016824868412175078228012) (lf 85771570872336)) (node (lf 1925293) (lf 121510330671253) (lf 16846119099) (lf 138549740404776)))) (node (node (node (node (lf 1204359) (lf 16644595832) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 999917878962176198) (lf 1720444884026638398)) (node (lf 11745239183) (lf 16711622837) (lf 139103053652125) (lf 3350935)) (node (lf 14698373275) (lf 118211393151111) (lf 1062977070777794724) (lf 3506533)) (node (lf 8412490009117514285188) (lf 16040714439) (lf 7449976881) (lf 123155772080156))) (node (node (node (lf 11074183301) (lf 15772336214) (lf 11074183301) (lf 11074183301)) (lf 16040452239) (lf 8255152219) (lf 3514795)) (node (lf 7674638256168252833928) (lf 8389091357) (lf 123710025162959) (lf 3424585)) (node (lf 14966595727) (lf 745549) (lf 1071984270166999206) (lf 3506545)) (node (lf 127005338427527) (lf 123709085573265) (lf 2056403) (lf 14362001443))) (node (node (node (lf 11208351879) (lf 15301853284) (lf 11208351879) (lf 11208351879)) (lf 1466419) (lf 53332555816989) (lf 3490073)) (node (lf 99516339626117) (lf 516145) (lf 141302345474265) (lf 3539285)) (node (lf 123705863938193) (lf 1679437) (lf 1941739) (lf 3416479)) (node (lf 128104447385737) (lf 14698569875) (lf 140754200363224) (lf 1032227))) (node (node (lf 335881) (lf 828761849185206420) (lf 105181121531399715324264476) (lf 3506473)) (node (lf 14429642887) (lf 117111747289221) (lf 1876069) (lf 3318163)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 139104127393965) (lf 13087408144)) (node (lf 1532067) (lf 990909030104334484) (lf 1711436586065690716) (lf 117659824472116)))) (node (node (node (node (lf 1597587) (lf 123159530176596) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 999917328870719638) (lf 17249009888)) (node (lf 13892968591) (lf 1531963) (lf 53332690034775) (lf 3473729)) (node (lf 86322065875085) (lf 963883583311200390) (lf 1612349146651181126) (lf 3457383)) (node (lf 56628003282983) (lf 8781650092566125265038) (lf 1657385143260282928) (lf 15771861020))) (node (node (node (lf 1105927) (lf 125359358771296) (lf 1105927) (lf 1105927)) (lf 3288719401) (lf 104576584825608357357961242) (lf 3293455)) (node (lf 10109185075051814371347) (lf 368669) (lf 14967038159) (lf 3162443)) (node (lf 12819062927) (lf 876635) (lf 136904835916005) (lf 3252619)) (node (lf 26940786663461) (lf 123159329751184) (lf 1728691) (lf 15301640227))) (node (node (node (lf 13356032135) (lf 138553901154406) (lf 13356032135) (lf 13356032135)) (lf 1482931) (lf 68725987057749) (lf 3227941)) (node (lf 810733704834072708) (lf 1728707) (lf 141302345441441) (lf 3473751)) (node (lf 417827) (lf 6241755205) (lf 1941613) (lf 3539325)) (node (lf 8560118009301034123428) (lf 186923151433810) (lf 2056315) (lf 116559507521576))) (node (node (lf 92368641532038) (lf 12416606375) (lf 139103053766869) (lf 3244331)) (node (lf 18790662152) (lf 1026932878448541828) (lf 1603340847750594628) (lf 3473761)) (node (lf 88255274414894044026257412) (lf 7449747535) (lf 8523735143) (lf 125353990062096)) (node (lf 3288703013) (lf 52232641470487) (lf 141304224653533) (lf 12080472116))))) (node (node (node (node (node (lf 286727) (lf 14228676692) (lf 286727) (lf 286727)) (lf 892973) (lf 1540282755446259734) (lf 140754468831452)) (node (lf 112710479126669) (lf 12013854871) (lf 123709890928797) (lf 3227955)) (node (lf 1270064576834273307) (lf 6912925767) (lf 130307766132933) (lf 3228003)) (node (lf 125906229469349) (lf 7449731087) (lf 69826438291535) (lf 9664708624))) (node (node (node (lf 4630814725) (lf 136353669906516) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 123159866687700) (lf 3252619)) (node (lf 97316510998665) (lf 16845889723) (lf 69825364451415) (lf 3227973)) (node (lf 990879889489084556) (lf 5436383241) (lf 128108608643271) (lf 3342701)) (node (lf 11745435815) (lf 6510223437) (lf 1007699) (lf 11275624488))) (node (node (node (lf 4764917767) (lf 138553498501216) (lf 4764917767) (lf 4764917767)) (lf 3288670225) (lf 14967070875) (lf 3227927)) (node (lf 12013723795) (lf 8388976669) (lf 193520556818524) (lf 3342667)) (node (lf 999903581619568790) (lf 1925325) (lf 136355080093864) (lf 3473785)) (node (lf 101716168335525) (lf 6107619411) (lf 3080313) (lf 1925155))) (node (node (node (lf 2751537159) (lf 16913358972) (lf 2751537159) (lf 2751537159)) (lf 12550824083) (lf 68725718556749) (lf 3260711)) (node (lf 5838659603) (lf 6778691653) (lf 9445746397715736690848) (lf 3195229)) (node (lf 1859747) (lf 15906513101) (lf 8389500973) (lf 3473791)) (node (lf 10994736881380318609442) (lf 121510599237829) (lf 8255135803) (lf 11275165736)))) (node (node (node (node (lf 1204357) (lf 15436636262) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 122610110881943) (lf 1720444884832075870)) (node (lf 1216014781417381894) (lf 104465954029718) (lf 139103053717709) (lf 3506485)) (node (lf 102814874558611) (lf 56630687883271) (lf 1062977070778040484) (lf 3391845)) (node (lf 125905692565637) (lf 16040730831) (lf 131407344877742) (lf 13087506460))) (node (node (node (lf 10000375941) (lf 125358687682646) (lf 10000375941) (lf 10000375941)) (lf 11745419407) (lf 1794139) (lf 3350935)) (node (lf 7674638247921714299016) (lf 483381) (lf 12913288357382577635406) (lf 3293511)) (node (lf 10805797007) (lf 180325276237832) (lf 127008828350631) (lf 3441009)) (node (lf 127004935774343) (lf 6510223377) (lf 679987) (lf 1597603))) (node (node (node (lf 11208302727) (lf 15772450916) (lf 11208302727) (lf 11208302727)) (lf 97318524493969) (lf 1810525) (lf 3408153)) (node (lf 99516339626131) (lf 1432213954964701230) (lf 141302345490649) (lf 3424597)) (node (lf 10805813393) (lf 1794243) (lf 909419) (lf 3219847)) (node (lf 128104984289445) (lf 14295916691) (lf 141303956185273) (lf 16644333688))) (node (node (node (lf 2751602697) (lf 16644030584) (lf 2751602697) (lf 2751602697)) (lf 101716973625493) (lf 105181121531399715726983196) (lf 3408169)) (node (lf 14429642899) (lf 55531042021381) (lf 13060772241828668530722) (lf 3342685)) (node (lf 29139809902597) (lf 13758931085) (lf 139104127590605) (lf 10939924496)) (node (lf 1433763) (lf 990910679573217476) (lf 1135045110511911098) (lf 11275321384)))) (node (node (node (node (lf 1335431) (lf 16913031292) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 999917878962176150) (lf 141304224751841)) (node (lf 13892722831) (lf 16711622825) (lf 9298167940976811344076) (lf 3375425)) (node (lf 981886983818403986) (lf 127007486173319) (lf 1892455) (lf 3359079)) (node (lf 8412526037914533249156) (lf 13893165199) (lf 7449747505) (lf 125354795368476))) (node (node (node (lf 13221666949) (lf 136353804124246) (lf 13221666949) (lf 13221666949)) (lf 8781505959783715618958) (lf 6376087635) (lf 3547567)) (node (lf 1204243) (lf 434221) (lf 15101321431) (lf 3457353)) (node (lf 10403111055) (lf 876621) (lf 1044962122311188646) (lf 3539313)) (node (lf 15503515783) (lf 123709085556881) (lf 2056371) (lf 14362632278))) (node (node (node (lf 13355835527) (lf 15435915366) (lf 13355835527) (lf 13355835527)) (lf 3959857203) (lf 68725718605909) (lf 3522841)) (node (lf 117108525670533) (lf 21475344432) (lf 141302345474257) (lf 3359063)) (node (lf 1335331) (lf 5436448837) (lf 1958123) (lf 3441021)) (node (lf 128105521225897) (lf 8043744303020015894674) (lf 140754200363192) (lf 1335422))) (node (node (lf 92918464454791) (lf 99517749035156) (lf 123709890978005) (lf 3522857)) (node (lf 1761431) (lf 125907840311429) (lf 59930162520101) (lf 3375457)) (node (lf 55528894275589) (lf 1695823) (lf 1067481769849749676) (lf 116557896908816)) (node (lf 1925307) (lf 990910679573102740) (lf 141304224768237) (lf 123157382692916)))) (node (node (node (node (lf 873787397950718084) (lf 125358553464916) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 123709622509781) (lf 3162371)) (node (lf 927837190414786694) (lf 516155) (lf 69825498701915) (lf 3506497)) (node (lf 121506572230797) (lf 1035941177349128326) (lf 1612349146651181094) (lf 3506535)) (node (lf 56627600613383) (lf 1712209) (lf 1657385143260282928) (lf 136349911810076))) (node (node (node (lf 1543577607) (lf 126458870415456) (lf 1543577607) (lf 1543577607)) (lf 401455) (lf 14967087323) (lf 3457297)) (node (lf 10134659219) (lf 1024045) (lf 1008928926708973774) (lf 3195211)) (node (lf 14966546575) (lf 1486246157188972620) (lf 128108608659625) (lf 3375481)) (node (lf 1333091880732508196) (lf 1728595) (lf 137454121795762) (lf 15302156388))) (node (node (node (lf 7305658333200028598407) (lf 15436071014) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12550840499) (lf 53332555767837) (lf 3309861)) (node (lf 954848892909928580) (lf 1859779) (lf 9445746397716005191888) (lf 3490135)) (node (lf 811043) (lf 7315497029) (lf 8389501029) (lf 3359103)) (node (lf 8560081976655523119240) (lf 186922681647172) (lf 8523849851) (lf 117659019165736))) (node (node (lf 92368641532036) (lf 12416606359) (lf 121510733455517) (lf 3260715)) (node (lf 18790662152) (lf 1026937276495052932) (lf 1603340847750594596) (lf 3490145)) (node (lf 99517413531813) (lf 6375989319) (lf 7449927759) (lf 126453501706256)) (node (lf 401453) (lf 52232641372183) (lf 1153060609606910172) (lf 15772057652))))) (node (node (node (node (node (lf 286739) (lf 14362894422) (lf 286739) (lf 286739)) (lf 11879686309) (lf 119311441748167) (lf 69827243663455)) (node (lf 95118293049477) (lf 104465954128038) (lf 139103322218701) (lf 3375413)) (node (lf 10537361555) (lf 5839052807) (lf 130307766132901) (lf 3309923)) (node (lf 125905424130181) (lf 100949364644900102929432590) (lf 69826438291503) (lf 10940022812))) (node (node (node (lf 10000343173) (lf 138552693194836) (lf 10000343173) (lf 10000343173)) (lf 12819243183) (lf 136354006221012) (lf 3260675)) (node (lf 114908697043081) (lf 12550824091) (lf 69825364418639) (lf 3293509)) (node (lf 990878240020267148) (lf 180325276237892) (lf 131407277777095) (lf 3285391)) (node (lf 127005338443943) (lf 663629) (lf 1007667) (lf 12080021539))) (node (node (node (lf 4765048839) (lf 15033417824) (lf 4765048839) (lf 4765048839)) (lf 401449) (lf 14698569883) (lf 3277079)) (node (lf 14161207443) (lf 1564735) (lf 193520556818512) (lf 3359055)) (node (lf 999903581619568782) (lf 1695939) (lf 136355080077480) (lf 3506553)) (node (lf 92919941079177) (lf 5839151123) (lf 3080313) (lf 1335403))) (node (node (node (lf 2751537157) (lf 1032299) (lf 2751537157) (lf 2751537157)) (lf 1482805) (lf 68725718556701) (lf 3309863)) (node (lf 5838659591) (lf 5704818693) (lf 9445746396616225063072) (lf 3244381)) (node (lf 1351717) (lf 14027432077) (lf 7315497005) (lf 3506559)) (node (lf 1433773) (lf 121510599237781) (lf 16980599003) (lf 15771959336)))) (node (node (node (node (lf 1335429) (lf 1597547) (lf 1335429) (lf 1335429)) (lf 15906218125) (lf 119311441649815) (lf 1720444884832075838)) (node (lf 1216014783430647814) (lf 104465551376534) (lf 121510330736797) (lf 3522869)) (node (lf 120407060603027) (lf 12027736550504854511622) (lf 1044961022799544484) (lf 3424613)) (node (lf 125906229436549) (lf 14027448463) (lf 131407344681134) (lf 116558702215196))) (node (node (node (lf 11074117765) (lf 126458199326806) (lf 11074117765) (lf 11074117765)) (lf 16040452263) (lf 6376104027) (lf 3416479)) (node (lf 7674638256168252850316) (lf 483357) (lf 123710025195735) (lf 3375433)) (node (lf 12819112091) (lf 180325276221448) (lf 131407143297191) (lf 3457393)) (node (lf 11745419399) (lf 663569) (lf 1666398938913718322) (lf 14227767331))) (node (node (node (lf 13355786375) (lf 136354743648356) (lf 13355786375) (lf 13355786375)) (lf 97318390276241) (lf 53332555817045) (lf 3424537)) (node (lf 117108525670547) (lf 1564859) (lf 141302345490593) (lf 3473749)) (node (lf 15100813469) (lf 1925339) (lf 876643) (lf 3375485)) (node (lf 101716168319113) (lf 14698602707) (lf 141303956054201) (lf 16912449571))) (node (node (node (lf 139273) (lf 16912466044) (lf 139273) (lf 139273)) (lf 101167217918116) (lf 105181121531399715726917660) (lf 3424553)) (node (lf 14429642899) (lf 11953940565911115702276) (lf 15504023779) (lf 3211615)) (node (lf 55528894308389) (lf 15906611405) (lf 139104127590573) (lf 92368640737296)) (node (lf 1532079) (lf 990910679573217428) (lf 2072701) (lf 13087703092)))) (node (node (node (node (lf 1597575) (lf 1597566) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 972895731106496662) (lf 17249042680)) (node (lf 11745222791) (lf 136901614280873) (lf 8265136760400524181660) (lf 3408193)) (node (lf 1286173) (lf 127008023044231) (lf 61029808365607) (lf 3408231)) (node (lf 8412526040113556504708) (lf 16040845519) (lf 202317522370640) (lf 126454307012636))) (node (node (node (lf 13221798021) (lf 138552827412566) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 8255168603) (lf 3383707)) (node (lf 3422740499) (lf 434205) (lf 15101321423) (lf 3490121)) (node (lf 12819062935) (lf 745551) (lf 1071984270166769830) (lf 3359091)) (node (lf 8486285992611741450374) (lf 123159329751244) (lf 1859795) (lf 15033172003))) (node (node (node (lf 11208417415) (lf 15772467302) (lf 11208417415) (lf 11208417415)) (lf 3557187603) (lf 68725718605853) (lf 3293467)) (node (lf 117110136348821) (lf 1614019) (lf 123709890896033) (lf 3408215)) (node (lf 303139) (lf 6241787981) (lf 1925347) (lf 3473789)) (node (lf 128105521160329) (lf 1744981) (lf 140754200232120) (lf 98967321215016))) (node (node (lf 92918464454789) (lf 101167217803412) (lf 139103322218715) (lf 3162411)) (node (lf 14429642887) (lf 125908377182341) (lf 55531981545509) (lf 3408225)) (node (lf 88253503491431971867082756) (lf 5436465223) (lf 1135037413930401964) (lf 117657408552976)) (node (lf 1053944579064430754) (lf 1761367) (lf 141304224768221) (lf 125356405981236)))) (node (node (node (node (lf 1089541) (lf 126458065109076) (lf 1089541) (lf 1089541)) (lf 4228243471) (lf 136903762043093) (lf 3187075)) (node (lf 1187857) (lf 483379) (lf 53332690001999) (lf 3522881)) (node (lf 720662262378037388) (lf 5436399685) (lf 1612345298024710182) (lf 3539303)) (node (lf 10846892702916925472774) (lf 6510223439) (lf 202317522141232) (lf 138548935098396))) (node (node (node (lf 2617319431) (lf 15033262176) (lf 2617319431) (lf 2617319431)) (lf 3288703017) (lf 16846135515) (lf 3522833)) (node (lf 10403094675) (lf 1024029) (lf 1843297) (lf 3244363)) (node (lf 14966841499) (lf 1695949) (lf 136904835915945) (lf 3408249)) (node (lf 1333088032240467976) (lf 5839167571) (lf 2039929) (lf 15435874339))) (node (node (node (lf 1122313) (lf 16643981419) (lf 1122313) (lf 1122313)) (lf 12148170899) (lf 68725987057741) (lf 3326245)) (node (lf 954862087049461892) (lf 1613893) (lf 8302034753247350751392) (lf 3539287)) (node (lf 1351843) (lf 7315628109) (lf 7315693645) (lf 3383707)) (node (lf 8560118005452542083208) (lf 1531274456545771588) (lf 8389615707) (lf 123156577386536))) (node (node (lf 86321394720901) (lf 12819308711) (lf 139103053766813) (lf 3309867)) (node (lf 2293768) (lf 1630279) (lf 1603336999258325028) (lf 3514795)) (node (lf 95119098552453) (lf 7449731143) (lf 7449927727) (lf 9664552976)) (node (lf 7315267629) (lf 1540282755446358086) (lf 140754468946156) (lf 136351522422836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e72438c30507fd 0x21ce15b86030922 0x21d632787430df1 0x21de069818904ed) (w 0x184243cc25b0511 0xefc200487b8bba 0x17cc2d283d890fb 0x22062d2861090ff)) (q (w 0x1cac441c7530e19 0x221e2d08501110b 0x192c31b86d50809 0x1d7c36a488981fa) (w 0x22363a987509117 0x13142f9888f8dee 0x224e2b4845f1123 0x183a44ac5b90a65))) (q (q (w 0x222c32548978af6 0xd4244dc4011133 0x7244ec4b70962 0xfb41f78035019e) (w 0x22861df83da913f 0x1caa451c75f0eb9 0x165c2f988a5911a 0x98c1308114914f)) (q (w 0x199639386649153 0x1cf2455c4eb0a35 0x1714456c75d0ebe 0x1b543af86c8915f) (w 0x22ce3a986969163 0x1bd245ac74d0d79 0x22e63ae88b78ebe 0x22c41ee48bb898e)))) (q (q (q (w 0x18dc39b85ae917b 0x1c6c39886da8e6f 0x23062d484fe917f 0x1bdc461c7530d95) (w 0x22de45b86d4918b 0x1a74463c6ff0df9 0x9aa465c4c71193 0x1b32466c62f0d12)) (q (w 0x12d420a46cd8e86 0x23462d2860c919f 0x21340fb48d387fe 0x23560af817d030a) (w 0x1a5246bc1ad00b9 0x1d7c39448d98ebe 0x1d1a46ec71511b7 0x1bf637e85c50c66))) (q (q (w 0xcf433f86f30d85 0x6a414548df83ca 0x238e12f827091c3 0x34400e48e581a2) (w 0xe041c288d291cf 0x79431686808703 0x1a243a9873e870b 0xfba469c5c50d03)) (q (w 0x16ac27f48e98792 0x23b62f481f691d7 0x1912477c2c705a9 0x12441f746458e76) (w 0x131c46482d491e3 0x1926316864891e7 0x7247ac7530d11 0x1a32409c7cd1026))))) (q (q (q (q (w 0xf7413586d10dfe 0x1c4439886ce91ef 0x13fc47dc3dd11f3 0x23fe46284c891fb) (w 0xa32480c1ab0a6d 0x23643ae4903834a 0x23fe47f83e091b3 0x105a368c6ff0da1)) (q (w 0x156c30249058b76 0x24263a18740920f 0xb54485c5c30d32 0x243e461873e921b) (w 0x24461df85c507ba 0x1c2c489c75f0e29 0x245e2f08610922b 0x112a48cc5bb0515))) (q (q (w 0x11fc1a8491b8bce 0x247e2d683dc923b 0x1d7233fc67f03c9 0x24862cf88db91b6) (w 0x236c30749238c26 0x249e06b8270924b 0x43e1e9810f0895 0xa2a1e9c8d9112d)) (q (w 0x9c2494c16102c6 0x1d0c3aa492b84b6 0x239e06c88e6925b 0x1a62497c7530cd9) (w 0x12f2498c66f0e86 0x5041c88445888a 0x17ac2de44bd8292 0x1b663a186d89267)))) (q (q (q (w 0x24de1ff89358ec6 0x1be449cc7430d65 0x24f6263832d1277 0x19ec49fc73b0c45) (w 0x8342bb49418012 0x19ba4a1c50b0a1e 0x2516396866f8e86 0xcf4004893f0d7d)) (q (w 0x52c0a688a8927f 0x131a4a3c2890292 0xa942f64949918e 0x252e13185bd0512) (w 0x9ca4a6c2f71285 0x12841ff494f84b6 0x1b2c3a986b092a3 0x42c23f844a92a7))) (q (q (w 0x255e2b6850c92ab 0xdca48ec4931239 0x744acc573006a 0x42405f835103ee) (w 0x247409481250216 0x742f3810e92b7 0x256c042807f06a2 0xcc108410f923a)) (q (w 0x2fc0fb801d12bb 0x180c09481250bd2 0xedc1b283670146 0x584116809d021e) (w 0x5bc27f409d923a 0x43e316862a8147 0x13ea315c25f0195 0x1c341ec862d8b52)))))) (q (q (q (q (q (w 0x16f24afc62f0d96 0xf3c2f5896184c2 0x1d9c46384c292c7 0x259e16f850a92cb) (w 0x238a36ec6ff0db9 0x5bc0de48e3819a 0x25ae13081f692d3 0x17ca4b6c0d31255)) (q (w 0x179c2de496f8bba 0x25ce22e83da92e3 0x17a41a8857303ed 0x247430286010bce) (w 0x25de21285d292eb 0x13224bcc3ab098d 0x1322447c5f3111e 0x18bc37b897b8756))) (q (q (w 0x107c2e947518ea2 0x25fe12381c092fb 0xcb435b86330ce6 0x260603986338756) (w 0x1bfc35b49838fba 0x1fb2339c673130b 0x18d432a49879302 0x18ca4c4c0ff0cab)) (q (w 0x262e039819905fe 0x263e0d5898d8fb6 0xcb24c8c4b90829 0x38c07e499380e6) (w 0x265e1d884c6932b 0xf624ccc2e507c1 0x1b343aa499b85ca 0x189431180088d9b)))) (q (q (q (w 0xf844a98328933b 0x268632680fe933f 0xf6a497c92f0d95 0x17ca4d1c26b0b5a) (w 0x26043f049a58aba 0x26a603980fe934f 0x223a4d0c0731341 0x223e2ee83ab0aba)) (q (w 0x16a44d5c55d09f5 0x18bc365870d07b2 0x26b608481448e1b 0xae44c582930fad) (w 0x26be29585d50356 0xcaa499c3cf1265 0xb943fb49b180e6 0x26d607180f89367))) (q (q (w 0xa224dbc35d0be5 0x26e60b081b112d6 0x26ee0d582e50fc1 0xbe41a183451295) (w 0x142c2868037003a 0xbf601b82fc9297 0x1be431886b3064d 0x9ba4dfc4c9137b)) (q (w 0xa942de49c184b6 0x7dc4dc82611387 0x1ff24e2c1b102c2 0x18d433a49c784b6) (w 0x272612f801c8ceb 0x18624e5c1a703ed 0x101c4a549cd897e 0x252e16c85d9081e))))) (q (q (q (q (w 0x1cc4e7c3ab0659 0x18d631a868e93a3 0x792347c3ab133d 0x156c2f949419282) (w 0x274e0c589c0933f 0x16c0b082931295 0x2756149894e9297 0x17ca4ebc93b0991)) (q (w 0x97c2de85db0ea2 0xb640c7801d07a2 0x1d462ad805b02c2 0xdac17c803513a9) (w 0xb644a587510a1e 0xb7c28747518bde 0xae43eb494b82ce 0x1d440d5898113b3))) (q (q (w 0x14b4295819905fe 0xc9a3a8c45b07ae 0x19ec0f249db8756 0x17cc36683da93bb) (w 0x27862d184fa93bf 0x272235fc6bf0679 0x272613b82710306 0x1bec397c7310e5d)) (q (w 0x279626485a113c7 0xeac4ebc9d7139d 0x26fa4f4c07313cf 0x1f844dfc3ab05ca) (w 0x6ac22d89e913d7 0xc9a3a8c75105fe 0x42c22549ed85ca 0x27c61d588fe93df)))) (q (q (q (w 0xbfc4c049f388ba 0xbe41b4860493eb 0x1ac24fbc50b006e 0x27ee28089f99106) (w 0x221a4fbc56d13ed 0x26043b7824b0762 0x89401482e5015a 0x7dc0c989a7045a)) (q (w 0x156c2b9837106ca 0x15640b3819902c2 0x26fc4d348878bd2 0x18144fec2ff089a) (w 0x15641a889f7110e 0xb6413d85bd0bce 0x7141eb819905fe 0x14ac2e984070baa))) (q (q (w 0x25a2443c3110a5a 0x27b44d349f7848e 0x131c37c86310d66 0xbf41b9839d13ff) (w 0xbf61eb82ff05b2 0x1b2c48fc91f04d5 0x280631786898d12 0x1f5c1d584c70dee)) (q (w 0xbf428582df1302 0x7dc20a820b0932 0x5840d882930506 0x59c0e2852d0a56) (w 0xc441a882ff0332 0x17dc2f385e905b2 0x173c29685bd0ab2 0x180a17ec88704f6))))))) (q (q (q (q (q (q (w 0x7401b850b13fa 0xb6417e85b307a2 0x14b4295805b02c2 0x27b217ec199038a) (w 0x269c1d582e513f6 0x16f41e783510ada 0xbf42a9855b0bea 0xbfc16c81c504f6)) (q (w 0x59c188852d0332 0xcc13842fd910e 0x27f6014807893f7 0x113422e81290f11) (w 0x82c019818d13d6 0xb7c22e868e9407 0xd444ad83730f12 0x98c2de85f70bce))) (q (q (w 0x1dbc0378a03003a 0xbfc16c80a90776 0x82c10387e7097e 0x11744f5468f841a) (w 0xf5c07087890316 0xb54459868881c3 0x1f5c1b9824b05be 0x53447183bb0ede)) (q (w 0x4bc1a880cb01c2 0xa242fb85e7058e 0xb6400e82630b7a 0x1f9c0b384bf05fe) (w 0x1ac2097c20d0416 0x26ec3eb89ed1402 0xeac0c68189134e 0x6260cc81671302)))) (q (q (q (w 0x27409d80e10195 0x4bc131868f0512 0x6c44e28189003a 0x12fc17f89810fce) (w 0x27f4205819902c2 0xbf42ec840f080e 0x14ac2968311110e 0x2760d582d900b6)) (q (w 0x1944070c7310d69 0xf720c4c0ff025f 0x1b2c1f042fd92a6 0x143c37b82df0c5e) (w 0x1e2422e89eb0992 0x27021ddc3ab1302 0x27bc1a846898526 0x1f9c48e86030ae6))) (q (q (w 0x1a6416a468f85b2 0x1acc11b86310d6b 0x269c04489ed0422 0xa242868351058e) (w 0x1a3c2da85f50bce 0x102c2078407138a 0xc444ba83ab0bb2 0x14b41dd81b105b2)) (q (w 0x26040b087e70a56 0xaaa203c2ff0332 0x15cc0fb868f8212 0x16cc1e7860306a2) (w 0x221e3f382d9123a 0x12642fa850d13fd 0x173c44384150b7a 0x25d413f828304f6))))) (q (q (q (q (w 0x58416c81b1080e 0x14b41dd83ab0622 0x6644c087e70a56 0x2760d5809d05fe) (w 0xeee039806f0edd 0x101e0398189139d 0x221e07f88750991 0x1432459c29310f1)) (q (w 0xb7c1ee491d8ade 0x169c308495b8a1e 0x269e461864c92eb 0x11641ec49bb87ba) (w 0x187c30e8008938b 0x187e4c087ea8c3b 0xbfc3a8809d0356 0x1cc4338409d8332))) (q (q (w 0x26824f5c6510ea3 0x1312317c6cb0c5e 0x18d413549a188ba 0x38c16388b293df) (w 0x28064d380f893ff 0x56c1354a0387b6 0x6ac4c14a0582ae 0x6ac4c34a0785fe)) (q (w 0x282e17f81991413 0x3fc1ee8325098d 0x18dc32586c90dea 0x282c25089510daa) (w 0xd42505c2ff077e 0x1d0c3274a0d8216 0x3e4508c699141f 0x282c5034a1385aa)))) (q (q (q (w 0x254204ec09d0332 0xb6418d4a07877e 0x285637a89789417 0x193c50bc06901fd) (w 0x1be431186310012 0xeac33d84c70c4a 0x7e44c087a303ca 0x15642f4854d03ee)) (q (w 0x16f430682c90596 0x16941e3888101ce 0x1d741ff8405077a 0x128450a86370daa) (w 0x9ec296819905fe 0x261c29585d502c2 0x6ac0d8819905fe 0x189620f89828c47))) (q (q (w 0xbfc31181ab131a 0x14ac2e9809d0332 0x27604e898e8c47 0x254420289ff1101) (w 0x193e25086d50eba 0x19ee0cc82ff1305 0x19ec4c6c3c90829 0x6ac29585d90506)) (q (w 0x12840d586250cf7 0x18960cc82ff0932 0x1bc1f982df0651 0x52c248876f0232) (w 0xb1c25e8789128e 0x22041de82b701c6 0x1d743598951080a 0x1be431b86310daa)))))) (q (q (q (q (q (w 0xeac3eb84c70dea 0x66425f82ff1302 0xe441ca83490356 0x260c02d82d90636) (w 0x66417f85cf083e 0x6ac311809d0c4a 0x1e24248889e8233 0x1b544a882b7077a)) (q (w 0xeac26386f50c6e 0xb6417f89f50fae 0xeac4de84c68653 0x17dc1f682df0c63) (w 0x19ec4c184110b7a 0x6640b082ff0652 0x274312852d00b6 0x176413d81ab0c46))) (q (q (w 0xbfc504852b0232 0xa5c4e441198332 0x66417f898702c2 0xb640b0805b11ce) (w 0xda423d83508653 0x107c1e483f107de 0x193a18dc2d90636 0x128426386f50ebe)) (q (w 0xc6c1d583111306 0x239c0cc82ff0fce 0x6ac16c816100b6 0x27408c83291316) (w 0x46617b850e813b 0x48a18dc07301f9 0x20c0574329820e 0x14b645b84c68823)))) (q (q (q (w 0x4bc07e4623880a 0x189617b83f4825f 0x276a31bc4c1064d 0x2744e6464f85be) (w 0x1f7425087ec8cf7 0xf3413185bc913f 0x251e08380ca91cf 0xf341318981819e)) (q (w 0x175414a861e9307 0xbfc0cc867b135e 0x1c0204ec09d0a56 0x19ee262861f9312) (w 0x188a464c8c90991 0xd9c1db46238756 0x19aa1b3c0b10152 0x42c09149878ebe))) (q (q (w 0xaa415385bc9317 0xcf445a86ee854f 0xf52256c4ad0553 0x236c2cc40c7818e) (w 0x160c11d88b58c1a 0x26be14985d4931f 0x1cc44dec65101fd 0x27d60e089c98ce2)) (q (w 0x6ac3f68073048e 0xe5450649ff8332 0xb6444e8149028a 0x283625a84de9413) (w 0x2856287836b0a19 0x19ce0e086730655 0x176250cc55b0b31 0x25140e04a1b8526))))) (q (q (q (q (w 0x1cc432880fa928b 0xfc2338c1c10ce2 0x1d7c3854a1d8792 0x9ac2d584fc943f) (w 0x288e20f85d89443 0x7024fac07313e9 0x24942cc4a2580e6 0x204406385bc924b)) (q (w 0x31e2ac834f0aae 0x100c513c5a90a35 0x28ae21185d69453 0x2c2516c4210bad) (w 0x15ec3064a2f8126 0x1d7650f875c9463 0x1d8a490c9210c19 0x13bc29a4a1f8e86))) (q (q (w 0xcba51ac53b1467 0x12cc2094a3792a6 0x96c4fd86889473 0xf3c257841293f7) (w 0x3bc1e884169477 0xb9446083dc947b 0x1b564c386d49183 0x28fe43e88b107b5)) (q (w 0x100a520c6ff0e39 0x1ada521c521117e 0x64c13746b79482 0xcb2520c1e904ba) (w 0x1d4c38b412f825e 0x16402d828a948b 0x2f40198812948f 0x292612d82711382)))) (q (q (q (w 0xcaa525c3930b1d 0x82c0944a4d93f2 0x166446e851a949f 0x294e22684dc94a3) (w 0x1cb252ac4ef0a65 0x8ac0db4a578e86 0x29662dd89190512 0x100a52dc7290b3d)) (q (w 0xefc18288a11162 0x297644285989163 0x1c3a52fc5a30a35 0xc8c2cf470f8e86) (w 0x298e37f871294c3 0x17fa532c8f909f5 0x287c38c4a678ab6 0x24862ee8920943f))) (q (q (w 0x22763f787fd1139 0x1b2a38dc7310e35 0x291628f86cb948a 0x29a61df89b307b9) (w 0x29ae257847909c1 0x14e238ac9870e29 0x29b62bc898785fe 0x29be20b852b0515)) (q (w 0x664538c0e30515 0x1c46398871094e7 0x1aca53ac53b0bb1 0xcbc2d086b394ae) (w 0x29e6049823494ef 0x59c2da8a670a01 0x1d02533c27704e2 0x222c39e492d925a)))))))) (q (q (q (q (q (q (q (w 0x29ee18285c1080a 0x21ea53ec93510f9 0x10744c64a7f915e 0x170448783da9503) (w 0x2a0e2bd881e921f 0x2a1640f83bf105d 0x1682543c04f0a69 0xcba452c5f3114a)) (q (w 0xd942734a89875e 0x43e08780089517 0xcba546c5dd1149 0x6d41454a8f80e2) (w 0x2a4e18285209523 0x9ca54ac0930291 0x8ac1454a97831e 0x184a54cc25b10f2))) (q (q (w 0x2a640fb48d991b2 0x1acc1964a9b8bd2 0x2a761d7857b0b3e 0x1d0254fc4eb0a39) (w 0xbf4195474194ae 0x664163828c85fb 0x2a862bd859894af 0xa1a34fc6a10d3d)) (q (w 0x8b40a44aa3858e 0x1682552c2d1051a 0xbc0944aa7875e 0x2aae275851e9553) (w 0x176c3014aad860a 0x942558c55b155f 0xc145214ab3840e 0x298c3294ab58af6)))) (q (q (q (w 0x14c0544a638a02 0x30c2de4053809a 0x2ae600580dc956f 0x184a55dc057050d) (w 0x15ec2908abd943e 0x1d0c38c4abf860a 0x1d0e24183ee8e33 0x17f251fc3bf147d)) (q (w 0x17743074ac18a0a 0x2b1617f84169587 0x2b1e42d82bf0f2d 0x17f4564c5b10a21) (w 0x2b3617288509597 0x57c017820b0325 0x17b62ac85ec959f 0x16322c5c5550b15))) (q (q (w 0xb6418c458d8aaa 0xc7616c831c8633 0xf52278c2dd09e1 0xb5c17c43d585b6) (w 0xbee16b82fa85f3 0x163a0dbc161036d 0x154c2ba458f8aaa 0x15de2a985768aeb)) (q (w 0x6420c9c15f0325 0x57c0ca419182be 0x65e0af8196832b 0x15aa525c5551495) (w 0x5640d0456b8a96 0x67e0ac819e8343 0x9620d1c1590345 0x55c0bb425982b6))))) (q (q (q (q (w 0x13b62a784ec82ef 0x5ea0bcc15702f1 0xa4c4fd417b82ae 0x2b4630a8a2a93f7) (w 0x2902504c14f1411 0x129c1c041f383e6 0x18a631480088703 0x22310c6210011)) (q (w 0x190405d40098c4e 0x2ee32180ba8c4f 0x792320c67703c9 0x19f40f246438cf2) (w 0x88e341822283cb 0xcf212cc68504b1 0x1af419e46778d76 0x19f6360833c8cf3))) (q (q (w 0xcf2341c6c30679 0x1b1c1c3433d8d8a 0x10ee370843a870f 0x13b2342c70509d9) (w 0x1c1c27646bb8e12 0x13b638184ec8d7b 0xe1a2d7c7390b5d 0x1d7c21d43878ebe)) (q (w 0x16be3a985ae8877 0x194a31ec7310c79 0x1bfc31346538dfe 0x18fe350863e8c4f) (w 0x190205dc6a10175 0x1d2c33b46418e96 0x13b63a584ec8cef 0x1882350c74d0dc9)))) (q (q (q (w 0x1d3432146218e9a 0x19e63a686788c87 0x198a32dc73b0cb5 0x1cec35246638e76) (w 0x96639d82588d4b 0x22342c73b0d09 0x1c9c0f240098e4e 0x19f6393867c83cb)) (q (w 0x195a31dc6f30c75 0x1bcc35346578de6 0x1ab637986ac8d4f 0x18a2360c6f30dd5) (w 0x1bcc34146298de6 0x197e349865e8d07 0x72334c6930cd1 0xd1c00e46939022))) (q (q (w 0xb6e16d801c868f 0x7216bc2d70039 0x203c00e46c38f56 0xb6616c801c8d8b) (w 0x7216ec2dd0039 0xd3400e43418682 0x1b1e3ec801c869b 0x72370c80b0039)) (q (w 0x205400e46e5900a 0x1bce40b801c8dd7 0x7237fc8070039 0x202400e4703901a) (w 0x1c1e3f7801c8e0b 0x72384c7730039 0x6c1a8401d8f1a 0x1c9e3d683508037)))))) (q (q (q (q (q (w 0xd42008c01106a1 0x1f243934017802e 0x1a4e3e4869286a3 0x1b0a278c16509e1) (w 0x1f1c36246c382aa 0xb760b282dc8d8b 0x1af235dc15d0d75 0x57427646bd82ba)) (q (w 0x1a160ae868489db 0x1b82363c7a50d8d 0x1ec437246e18f7a 0x1bae3e886ea8dcb) (w 0x1bfa379c7d50de5 0x1f0438146ff8f6a 0x1c163dc87048e07 0x1c22383c7a90e0d))) (q (q (w 0x1e1c00e47098eda 0x1c9e4dc828c803b 0x2882398c5ab04d5 0xae43cf473982de) (w 0x6c409473b856e 0x1d2e4308011002e 0x18023a6c1ab0a69 0x1d7e1f787538b66)) (q (w 0x1574553476d8906 0xd7446f47738496 0x13f427f854b03fe 0x1eae18287f88f1b) (w 0x10141e383071339 0x15ec3fc47ad8802 0x1f6617288528f93 0x9ca3f7c24b1219)))) (q (q (q (w 0xafc3c548058306 0x183a404c2b9100f 0x16c42ed85390af2 0x203610780b29017) (w 0x2ca407c0e3082d 0xcc1374811873a 0x7ce0f9825d102b 0x17ca40bcacf0251)) (q (w 0x220c44684fd0b46 0xf0c1e0893e9373 0x28861d5832e927f 0xf82520c45d11fd) (w 0x2b4e07f8aa7934e 0x106a56ac20d0ae9 0x8244764ad78932 0x175a476c6050c02))) (q (q (w 0x6744a04ad9883e 0x15e42cc49418336 0x8340c94adb8ab6 0x16d413782710066) (w 0x9c256ec6050c02 0x4920f9c25d03e6 0x163c29c4adf8926 0x245e24e891695c3)) (q (w 0x2b8e1d183a90679 0x180a572c55f0679 0x157c2cb4ae78b6a 0x2bae2d9841695d3) (w 0x26004864701d1 0x191e2cf860b098d 0x2bb62a5854d0b31 0x2bbe0ac81570379))))) (q (q (q (q (w 0x179c25c83cf12a9 0x2bc632a873492ab 0xf44579c0ed0195 0x2bd6066810704be) (w 0x191e38087350c8d 0x1c8e34187230ad5 0x127448b88b90989 0x1d443a24917889e)) (q (w 0x2be646183dc95ef 0x131257dc44f07b1 0x2bfe2278afd893a 0x13242d0844d120d) (w 0x2c0e2f486009603 0x2bf2582c0910291 0xdc17d4afd88a6 0x35c1f74b0786d6))) (q (q (w 0xcba585c4911613 0x12e43a54b0d8d66 0x1cd45804b0f8976 0x186c03989890e02) (w 0x146a580c4bf0756 0x1322588c4eb0af6 0x13e42d04b138746 0xeac19784f98386)) (q (w 0xb941974b1580e6 0x5c3794b1780e6 0x165a58cc8690022 0x20c0544b1b8ab6) (w 0xea42644b1d8122 0x152c2a68596963f 0x57427e87ba9643 0xe0c2cb4b2382ae)))) (q (q (q (w 0x2c9e0b389c0964b 0x2c02594c0f70de5 0x116c2644b01848e 0xdb401882fa9657) (w 0x2cb606b812907e6 0x1d24597c6551351 0xeac4f24b318b92 0x2cd615f879c9667)) (q (w 0x2cde07680f31025 0x21ac427855d1665 0x2ce61238b011662 0xb7c03983ab14ed) (w 0x1e741e480d707e6 0x113422d8463104a 0x21ac2ae82471672 0x2c04598884f106a))) (q (q (w 0x85c10c860e94ef 0x2c0612d8274842f 0x6fa59cc0f5082d 0xb4453c4b3b82ce) (w 0x2cf62a784fc94f3 0xa86150825913b9 0x2cfe0ac8157037d 0x257e2b482eb12bd)) (q (w 0x17ca5a0c073167d 0x15a41aa89e193c2 0x2d160b38b009687 0x2a7a5a3c0450a3d) (w 0x3fa5a4c219042a 0x1c443a24b4b80ce 0x13ac2e384fd169b 0xf84175893e969f))))))) (q (q (q (q (q (q (w 0xe0c28d4b5187b6 0x10c5a34b5386fa 0x2d5632a8748968f 0x13ea5abc5c701fa) (w 0xe7c35f4b5989d6 0xd6c1af850096b7 0x9d42da860096bb 0x15442a6860c96bf)) (q (w 0xb242f1861096c3 0x2d961af84fa96c7 0x11c25b3cb550b91 0x195418d46e78dce) (w 0x2dae2758b4696d3 0x1d225b6c3c907e5 0x18325b4c5c916d2 0x2dbe25184c706f6))) (q (q (w 0xb5a59ec54b1679 0xeb41974b71806e 0x2dd606886e096e7 0x1b825bbc0b907b5) (w 0x2de6008801b002e 0x2dee0b880670385 0x1baa5bec65301f1 0x27ac0e14b7f81b2)) (q (w 0x1d1a5c0c0ff13d7 0x168c5b74b83930a 0x2e1e0da828e970b 0x2e261e480d707e5) (w 0x184240bc8171601 0x57c5b84b8b858e 0x2e3607a828e96e3 0x2e3e17f84990831)))) (q (q (q (w 0x13ea322c64501d1 0x183a5c8c54b0a9e 0x6641474b938bc6 0x2e5e43a80fc972b) (w 0x2e6611c823f0cfd 0x1bfa5cdc0d71601 0x20cc00d8011002e 0x131c49d832e973b)) (q (w 0xb3634882cc9277 0x1a4616a89310381 0x131a498c199037d 0x2d8c46f4b9f8c3e) (w 0x2e8e1e083d89743 0x3fa5d2c2cf03ed 0x236416a4a119422 0x124c23f874a91b3))) (q (q (w 0x2ea632a8b4a974f 0x7025d5c5e90c05 0xba41954bad8e2a 0x2ec6171833c975f) (w 0x38c5d9c2ff0831 0x2ede0f985ec976b 0xfbc1f8836905f5 0x2eee00680d11773)) (q (w 0x3dc07789fb0dc9 0x27044fd8192977b 0x284416a4bbf8526 0x2f060b386889423) (w 0x19ea5e1c2df0655 0xbea33dc3ed089a 0x12743414bc58022 0x127435f4bc78946))))) (q (q (q (q (w 0xf0457d4bc98946 0x21a400d8b1895f7 0xf2420f867a9633 0xf2420f83ee8cf7) (w 0x203e17f880e9797 0x3f432880e113a1 0x104c20a82ff01c6 0x19c25e6c3c9083e)) (q (w 0x21e4338c19901c6 0xa2a5e7c25b050e 0x2ef45e8c6910332 0x96c1498bcf058e) (w 0x2f365e68bbd848e 0x66450789950515 0x2f3e16a86910d32 0xeac4298189162d))) (q (q (w 0x3d43238bd08313 0xeac4c4825b0526 0x62653b8189048e 0x2f3653b8073179a) (w 0xeac33d82df1275 0x1cc0c48073177a 0x62653b8bcd0932 0x19bc49c872f1629)) (q (w 0xeda33dc6990d36 0x116c2624a778712 0x24c6498828a962b 0x2ef60b1815f04dd) (w 0x38c5e6c2ff0835 0x106c2db853497a3 0x1c3622d870c97a7 0x7606b80d90039)))) (q (q (q (w 0x17ca5eac0d105b1 0x12ec2094bd78bbe 0x76068801c97b3 0xb640b1897106a1) (w 0x283c35a4bdb85ba 0x13c62ab84f08d6b 0x13145eec8c507b5 0x205640a827097bf)) (q (w 0xb525f0c8a30c1d 0x16621e9c5dd07a6 0x1cbc27e8a9f0376 0x2f961e882da97c7) (w 0x22e626288b90c19 0x4a25f3c5dd0c19 0x24c0574be9810a 0x2fb64c4873497d7))) (q (q (w 0x191a5f7c6551329 0x91c33d82d51312 0x20b403988390756 0x24405441898312) (w 0x2b3c2dd82748cf7 0xfae1f58274959f 0x2dca5f8c38d0b1d 0xdf42634b7380de)) (q (w 0xa443f04bf3864e 0x2fde32f817697eb 0x3f25f9c39f17e5 0x1bf42644bf980c6) (w 0x2fee06b82748dfb 0x13ea5a4cb4905a9 0x104a5fec2e30ad2 0xdac17d4bff85fe)))))) (q (q (q (q (q (w 0xc9c031830e9803 0x30165a984c69807 0x146a601cc03065d 0x3014603c37b06ee) (w 0x302619280fe980b 0x5da605c0ed0dc1 0xbb41f04c0d8406 0x27fe4ff8532981f)) (q (w 0x149e29383930639 0x11d405e801105b1 0x1641f683f10902 0x304e15285ec9823) (w 0xa3260ac8c70e8d 0x17744534c1781c6 0x177445a48a78af6 0x18542eb48b58af6))) (q (q (w 0x15742ee89249833 0x243e1df890e924b 0x184a60dc72f0b2d 0x1cbc2cf4c1d8ece) (w 0xebc5868772983f 0x30861828a9c961b 0x2a1a611c2e50655 0x22dc2004a87809a)) (q (w 0x305426348b7898a 0x14bc0db4c158b82 0x3052297c05b045e 0xe4418e4c158756) (w 0x309e20b8c25882a 0xc0c28d4c2987a2 0x15ec3094c2b8afa 0x167c4f184c8985b)))) (q (q (q (w 0x30c62b78602985f 0x276298809d0a65 0x21c42bd86dd1839 0x14ec277850a983b) (w 0x3ac07886c69867 0x30de1e48416986b 0x1b1a61cc0cd0d8d 0x28d261dc0d901a2)) (q (w 0x2aec4594c3d836a 0x15c0db4abb84b6 0x2f402b86c6987f 0x272620c289050e) (w 0x1752621c53b09de 0x16043064c458a76 0x394073810e988f 0x312635f833d0f5a))) (q (q (w 0xc041c0c381070d 0xe1e451888b0b02 0x1014625c8bf0a35 0x313e2ad8c1a989b) (w 0xfb24d5c4eb1355 0xb9447e4c5185be 0x1bc6104c5389d6 0x23a620e88e898ab)) (q (w 0x28a2544c06f1511 0xcb2514c88b1226 0x120c3024c578d5e 0x316e53283dc98b3) (w 0x2a5a62ec3bf1569 0x3dc61b4c5f81a6 0x318e078828a98c3 0x13f2632c62d07b9))))) (q (q (q (q (w 0x34c61c4c6789d6 0x1774457860e9873 0x10bc21a83da915f 0x15e41638ac2886b) (w 0x31ae27785bc98d3 0xfba5becb7d0d19 0x3e2636c3ed006a 0x2dc2553c45d154e)) (q (w 0xfcc13b827104be 0x31c622e83e098df 0x2682639c5791885 0x8cc0a449a18942) (w 0x31de0a884de98eb 0xcaa63cc09b0291 0x13fa5c1c5c51706 0xfca5a6c5c7169a))) (q (q (w 0x12dc63c4c7b8a12 0x31f6248860298f3 0x139263fc6c907b9 0x226407c4c818766) (w 0x10541c884169907 0x321e20f8414990b 0x233a644c75d09f5 0xda41f84c8b8842)) (q (w 0x1c4427f4c8d87de 0x26144d84c8f8d16 0x14ec2e94c918e3a 0x325634f82d49927) (w 0x10525d6c0731759 0x106264bc41300b2 0x325a64cc0f30626 0x143a64dc3c9083e)))) (q (q (q (w 0x15c20b4c9d85f2 0x13ec4428596993f 0x32860a784e0910b 0x3f2651c49909b9) (w 0x22c0a44ca580de 0x325a654c2c7194f 0x2a2c3024cab8b66 0x32b61e683ee9517)) (q (w 0xb62657c4ef0a1d 0x16cc2fe4cb1992e 0xd841b283ed1967 0x32de0428124996b) (w 0x32e6244814f09bd 0x32ee12583af0b3d 0x1a6265ec53f0bb1 0x91c2cf4cbf9272))) (q (q (w 0x330e397859c9983 0x3ea662c8bb0c25 0x126426349a7934e 0x332618e8412998f) (w 0x7024c8c3cf1321 0xf3c20a4ccb8332 0x333e0d581de999b 0x138a477c8ef051d)) (q (w 0x16c18e4cd1873a 0x33562dd828899a7 0xa2a66bc48307d9 0x198c0d14cd98356) (w 0x3376105819099b7 0x253e1488185129d 0x5c008801b0dc9 0xc5c5f24cdf9046))))))))) (q (q (q (q (q (q (q (q (w 0x235a5f2c419082a 0x163a46bc3170122 0x10bc19e4ce18452 0x108c2e94ce386be) (w 0x116c2ee889099cb 0x33a601b819099cf 0x146c28f821d033d 0x33b6277874c99d7)) (q (w 0x18aa5d5cbab03ed 0x7da677c3cd01a2 0x33c616882cf1862 0x1dc0bf824f03b9) (w 0x33d62b8851099e7 0x2bba676c53d19d9 0xc14123851f0e2a 0x5740ac853b0f7e))) (q (q (w 0x33de17284fe95df 0x2d025b3cb6701f1 0x1d4459f4cf98cea 0x2cfe03980ff0ca2) (w 0x27ec13880bd0d85 0xa4c12d88b31576 0x2f407886c299f7 0x27ec149825b04e2)) (q (w 0x2ade1528ab699fb 0x6ac0fb86c309e2 0x1f140aa817d0352 0x2cfc3d14cff84b6) (w 0x9c467e828b19fe 0x96c168826f13f6 0x62c5d24cfd8526 0x554168826f19fa)))) (q (q (q (w 0x33ec149825b0f8a 0x33ee149892a974b 0x33f603682451421 0x5740ac83050a3d) (w 0x17044568a3099ff 0x201606c88049a03 0x2c8a470c0f711c1 0x1d22591c7bb0aba)) (q (w 0x33da67cc5c319f2 0x2d9a681c15d02ae 0x340c3dd4a7194e2 0x2e9467c87ca9a0b) (w 0x7dc27889c299f3 0x1f140aa817d030a 0x17145aa80fe82ab 0x30c0aa826e8f8b))) (q (q (w 0xa2c0d588791532 0x1b0a0aac29104b6 0xa2c0d48155102a 0x1cfa0aac29104b6) (w 0x38c5b346c39372 0x2e943e581551373 0x694168828c82ab 0x2d56148892a9387)) (q (w 0x6c452a415582aa 0x2346468840094ab 0x5560aa8cf90f45 0x1684226855b0c05) (w 0x2e9612583b10992 0xc9a46bc07511ad 0x2af428e4cf986ba 0x267e4cf850c957b))))) (q (q (q (q (w 0xbe2683c3ab0b3d 0x12645184d0986d6 0x34361238a249a17 0x18325a0c7511681) (w 0x2282687c5dd0942 0x1b0c2e14d1188b6 0xe4c50546c38aba 0x1e9a68ac5331a27)) (q (w 0x2c8a68bc1550572 0x34543a64b238a82 0x346e2f786189a33 0x1762681c9151a05) (w 0x234c5024d1d852a 0x1e9a68fc7cb11a7 0x9aa469c15511a6 0x15d2340c5c50d02))) (q (q (w 0x2c7a1b8c371041e 0x234c3e54b1f88b2 0x1eec6818cfe8f97 0x234e29f85410f7e) (w 0x1a2a67fc2950baa 0x1e8c5028b419682 0x5543d387cb19fe 0x55450287a699ff)) (q (w 0x340e2128d1c940b 0x1e8c46983d707ee 0x345c3e78615167e 0x1802469c7cb19fe) (w 0x18546724cff8916 0x1f3c46987af1a43 0x231c4bc48d39a2e 0x348e2d983f29a2f)))) (q (q (q (w 0x131c38086351409 0x1edc3e984a10756 0x233433648d391a6 0x2bbe57788d2919b) (w 0x27da692c4a112f1 0x55c0ad8159119a 0x2bbc0aa87a70f76 0x2ab44f7871e919b)) (q (w 0x150429f87bb0f7e 0x1e9c0ab815b02b2 0x1e8a0adc8d302aa 0x28ba0adc15b119a) (w 0xe2c27348cd849a 0x27de25084c491a7 0x25420adc15b0f95 0x1f2e5b783770b4a))) (q (q (w 0x28be1af83570b41 0x2342577c2610d1d 0xb52693c40514da 0x107c68e4d298c8e) (w 0x2cfc3d1815b0f66 0x11344bd87b69a57 0x1f3c16f83ed19ae 0x220c4638b2309fe)) (q (w 0x15ec28e87170e3a 0x14fc3dd87bf0fa6 0x2cfc3d18d2b0a82 0xf240ae815702b2) (w 0x55e0ad87b3083e 0x5665a08d1d0f45 0x55c3d785411a09 0x1eee14a85d482bb)))))) (q (q (q (q (q (w 0x11643e986451791 0xeac4bd80f9098e 0x140ac84210f6e 0x56c3d987c3000e) (w 0x231c32981570f5e 0x2d043d1815d0d1a 0x16502868b0e22 0x347a003c03705f1)) (q (w 0x160aa87a7000a 0x1d0a0aac4871515 0x28c20abc3c9083a 0xa4c55d4159943e) (w 0x5761e48c8682b7 0x235a322c3631969 0x152c67147a381e6 0x1ebe0098c288f4f))) (q (q (w 0xe1a391c54b0e45 0x2c03e4387894e 0xf345dd407b80f6 0x1ece1ab8b4280fb) (w 0xe1a3dbc4a11839 0x116419e43878742 0x13ac05147bf889e 0x2d7c2d98c7a8147)) (q (w 0x12443e1c6010c0a 0x2c1c1f947cf81ae 0x18045af86050b66 0x4a23e9c49101ae) (w 0x5d413548d786e2 0x2a2e51b83d8940b 0x180255dc14f0251 0x16f2583c5e708fe)))) (q (q (q (w 0x1b2c5564b2389e2 0x2d061b58604967f 0x9c25a1c2930bad 0x100a5afcadd07ce) (w 0xc145ddc3c701ca 0x30a6647826a983b 0x31ee07c889910f9 0x13ac643c3050a35)) (q (w 0x2de64268b78991f 0x100265ac03f033d 0x1bbc2554ce381ca 0x347e4338d058cf2) (w 0x13ea695c3050805 0x34b62d482e30abe 0xf625eac0d917a9 0x22344618465136e))) (q (q (w 0x234e46984e0936f 0xf6c1f082e7127d 0x34be00285f10ac6 0x167a698c48b0c05) (w 0x311a699c215043a 0x107466b4c478b4a 0x34de44187389a6b 0x165c2cf81ff0e45)) (q (w 0x34ee45d8a309a73 0x34f602b805b0831 0x34fe2f084a50c19 0x237a6a0c1510285) (w 0x350e00284a5094e 0x35161da83b30021 0x13126a3c5b707e5 0x25026a4c4c706ae))))) (q (q (q (q (w 0x143c64941800a 0x1876002861c8f1b 0x24fa310c0050c41 0x14087493f800a) (w 0x2676002899c821f 0x19fa314c0050c51 0x141c2467f800a 0x277600289dc870b)) (q (w 0x190a320c0050c81 0x140f24643800a 0x1eb600287ac83cb 0x225a8c00516a1) (w 0x145d04009800a 0x237e00288de9743 0x2e62150c0050541 0x146244b99800a))) (q (q (w 0x31261cf88de800b 0x1ba26a5c5411a39 0x14fc68e4d4d8cfa 0x354644a828a9a9f) (w 0x13bc0d5853d0a65 0x20b40b787dc9aa7 0x5e4314865c9aab 0x2774331819e9aaf)) (q (w 0x356e25386129ab3 0x248a6aec4211831 0x113c5ef49238756 0x5c3824d5f8936) (w 0x3586420801b0022 0x10526b1c10f0679 0x2d026b2c3d101de 0x5bc1354b4186d2)))) (q (q (q (w 0x78401481da9acf 0x35ae10781289ad3 0x13ea4e5c1611395 0x1b8c2354a4d949a) (w 0xc7420c446b8cee 0xde42cb4d6d97ca 0x1cf445185810c1a 0xb326b7c7450e5e)) (q (w 0xa444e041e583ca 0x6b418b8534859b 0x127c24d86be9ae3 0xa240d2896a9ae7) (w 0x358a4b5c295051a 0xa444024d7585c2 0x35e60cc89869aef 0x268a6bdc1ab0a71))) (q (q (w 0x1d2439f86351186 0x154c2ac85fe9347 0x142c003850c9afb 0x1e2ab8553068a) (w 0x28921a2c1990a71 0x155c2aa89931af2 0x116c30288649af3 0x282a6bfc553089a)) (q (w 0x5bc0e14d81809e 0x14cc02d85309b07 0x1a4a6c2c5570aaa 0x205413885bd0186) (w 0x702349c5570ab2 0x219257bc5c715ee 0x177444b4d879afa 0x362e2bd89249b13))))))) (q (q (q (q (q (q (w 0x1a6c6c65501f5 0xf246644d8f9446 0x2ecc2904d919936 0x14542a280069767) (w 0x159446f4d93909a 0x2eb65d685209b2b 0x6dc1434d978af6 0xa1c61f82889b33)) (q (w 0x56c12d8d98987f 0x366e18283269b33 0x155c2ac83c90b79 0x271c1434d9d84b6) (w 0x7040e1819902de 0x2bde0398af6938f 0x14cc0cc81ab0fce 0x1e6a6cfc5570aaa))) (q (q (w 0xbe26d0c86518fa 0x15742cc4da3806a 0x1434674850a9b4b 0x155c2a981eb19d3) (w 0x36a61de85bc9b4f 0x21326d5c6751449 0x66457b4dad9b4e 0x361e15c8d8695ef)) (q (w 0x21826d7c48509c5 0x10845054db1921a 0x34d61e48d349b67 0x27b4193882305be) (w 0x120c1e48c6c9b6b 0x36e648c84149b6f 0x35ee2ab85551af5 0x36ee44b85a3190d)))) (q (q (q (w 0x156415b82b91b41 0xb2c44b4da18aa6 0x36fe048831c9b7b 0x31e12d80c70515) (w 0xe126e0c0f50519 0x25026e1c2ad056a 0x10626e2c25504ae 0xaf446f4dc781ea)) (q (w 0x372e071828e9b93 0x17ca6e6c65b13b9 0x1cd26e7c5df08aa 0x370264acd07192a) (w 0xefc4cd4dc1858e 0x106a6e8c4831046 0x70a6e9c0f51232 0x96c14c4dd580e6))) (q (q (w 0x1cf44458d2a9baf 0x12644384dd98b92 0x305e1638c169bb7 0x37760db805b18c1) (w 0xf6264fc05b193d 0x15fc46f4a5394a6 0x377620f8ddc9bbf 0x37862ab85530a19)) (q (w 0x25a64b48715153d 0x2c0c88de1109a 0x7ac42b81b70af6 0x6643f387fd03e2) (w 0x21046d985d29bc3 0x378404e81b50a62 0x26bc2ab834b10d2 0x155414a87e7048e))))) (q (q (q (q (w 0x2c4418f859e9bc3 0x220c48987350146 0x91c336866b0cea 0x5bc1238dd50af6) (w 0x1f9c4d787fd10d2 0x37842998857052a 0xa546d685550aae 0x321a051c5d5135e)) (q (w 0x34ec37a85a31226 0x12842bd83ab098e 0x155404e88571b5b 0x185442088690aae) (w 0x11344f84de18146 0xb942a985590c06 0x23fc22686029bc7 0x363c1d5884d05ca))) (q (q (w 0x37844198a231046 0x185442085530ab2 0x169c4f74d8f8146 0x22e626288b90e02) (w 0x2f1c571855f13c9 0xe1422688b9093a 0xad40cd86030cfe 0x21344b4816f055a)) (q (w 0x1ff43f38da7048e 0x15ec6c78293052a 0x2104434809d10ae 0x15242aa85590c2a) (w 0x22e605185570aa6 0xb944bd870d0ded 0x199a6c7c45b0e1b 0x18626d3cceb0c52)))) (q (q (q (w 0x378645c80a30846 0x28e45c89cd0145 0x15546c28db30a61 0x13ea4e6c5570696) (w 0x15ec2758c8f122a 0x157417289cd10ae 0x28c42084211066 0x22e44328de11046)) (q (w 0x1a051c5d910d2 0x1764051884d1bc2 0xae43fe40078526 0x22e443280070147) (w 0x244c3878be2800f 0x13ac3a787550eae 0x6dc00983d49173 0x156412d80c70b7a))) (q (q (w 0x15042ab834f03e2 0x2102063c0070a76 0x230c46389f71ba2 0x113464787170e3a) (w 0xb944f8434f8af6 0x2b6451688231082 0x1134434834f1066 0x215c2a985590bfa)) (q (w 0x1c2a0884d0a7e 0x16641698896869f 0x244c38d87290eca 0x24562ee857b0aba) (w 0x208c6c482e51911 0x20cc0cc8ad91b82 0x15ec48a8c8f153e 0xd3c432855d10d2)))))) (q (q (q (q (q (w 0x215c2a0884d09d6 0x321a1a7c0070a7e 0x27e419348dd91ba 0x6646e049cd89f6) (w 0x244c4518a9f0c26 0x208a4f8c4c70dea 0x27c424c8d911bc6 0x15ec2a0884d0696)) (q (w 0x172c6d688330756 0xd3c43486151082 0x1c3f3853f10ae 0x13ec18f85968697) (w 0x1d843b288830e5e 0x20cc0cc8dc11b12 0x24545888c8f153e 0x15ec1a588650aba))) (q (q (w 0x215c42684eb10d2 0x1c3f3853f0a82 0x191c33a89c68697 0x91c25088f3058e) (w 0x34a21a7c0730756 0x1a6e3a886750d36 0x5bc3fe834f0311 0xeac34d81c309e6)) (q (w 0x341a1a7c24700e6 0xb7c2bd832f0d66 0x213429d851110ae 0x1a6c0e18167069e) (w 0x155c2a9807310d2 0xeac1a58247000e 0x15842af88de869f 0xae45df87fc8d37)))) (q (q (q (w 0x7ac60c88f390ca 0xd2c0dc834f1082 0x1c2e58d7c938f 0x6e40f589c711e6) (w 0xae443241eb8696 0xb1c6cc8c190ffa 0x7c4434857b11b2 0x6e41a78841048e)) (q (w 0x2362479c8570696 0x38c2bd8d9714ae 0x20cc182888910d2 0x210412388f30842) (w 0x1cc29d8857069e 0x22261a5800703d6 0x38c07e8a290c95 0x21941e982c7051a))) (q (q (w 0xc146cb81991832 0x1cc1a78841048e 0x215c434857b0696 0x23ce00381eb0a76) (w 0xf4c6e08d3d036d 0x23cc4198d5d10ca 0xd3c420824703e2 0x21a442b834b0372)) (q (w 0x126400381eb0a76 0x361c3fe434b9112 0x172c2118421018e 0x210400381eb0696) (w 0x1b344cd40c7869e 0x24dc51841eb8be6 0xd3e48a8b108697 0x1d8c2d48719190d))))) (q (q (q (q (w 0xc142bd8a310696 0x222630f897a8697 0x1c06385cd1af9 0xae414987fc800f) (w 0x1e0038865018e 0xf72063c0550639 0x59c28848f385ca 0x13fc60684fa926f)) (q (w 0x128c2c2860c938f 0x43c35482ee93e3 0x12d420e84de93f3 0x2e8a5f1c485145b) (w 0x8fc0e14c0d88aa 0xff4675416b82d6 0x260211fc4eb16d6 0x26061e6826301d6))) (q (q (w 0x2aaa644c0e501f5 0x1322694c19d061a 0x2d961d282e316ca 0xffa69ec2c91725) (w 0x34c26bec377188e 0x226c2c5530ab2 0x3fc487803d16ee 0x120c4118b4b16ce)) (q (w 0x154c2ac8603089a 0x1cfc46187490caa 0x361e00388610b92 0x21026cbc2b70f35) (w 0x364a6c3c7e71b0e 0x167c24c839d1b5e 0x367a6c9c57b1462 0x157455088570a8e)))) (q (q (q (w 0x17243a2872f09e6 0x2d9a6ccc00710c2 0x21842a482a1016e 0x36a42d742a1800e) (w 0x364c2ab85590d76 0x53c12d8d990542 0xb2c3fe879b070a 0xb5415882b9057e)) (q (w 0x219430b85dd057a 0x21042a482471b0e 0x228c39f87490d3e 0x17243a2872f0e7a) (w 0xa8600388610fce 0x3fc35dc0670c51 0x364e039832e9b0f 0x11ae46f82b308d5))) (q (q (w 0x7026c2cd850f35 0x35e442b4d998436 0x1d2433a859f0af6 0x1d143978747130a) (w 0xeac00388610b92 0xa863f382a1048e 0x21a23f3c2470b41 0x10bc2f942a18542)) (q (w 0x1c6d84d798bbe 0x131c2288ae29b3f 0x39c0874da9898a 0xbfc6bd4db181ca) (w 0x28c46d9c3ff10ae 0x222c15085e1078a 0x354c4264dd19146 0x160446f88570abe)))))))) (q (q (q (q (q (q (q (w 0x16842cf82050af6 0x378615085490aaa 0x237a6c2c2bb1b09 0x37846be8d85074e) (w 0x222c451872f1ba2 0x15242e4873d0e8a 0xb2c00388611082 0x36ca6f1c8690592)) (q (w 0x228c30988810af6 0xa842e2873d1116 0x378c434800710c2 0xbfc6da4db390ca) (w 0xccc42b856b1af6 0x16842cf8de10af6 0xe1439288650542 0x34c46cb4db58a92))) (q (q (w 0x37041488d978ffa 0x15aa6f0c5530ab2 0x15ec5508a9f06b2 0x37840cc81ab10ae) (w 0x36141c287251b6a 0xb2c43282a10a92 0x261439e89130592 0x17143a2872f0e8e)) (q (w 0x3616003886110d2 0x367a6dac58313b9 0x21046d988331b0a 0x39c6ac851c9b0b) (w 0x15ec51888d10b46 0xe1c69688de9b3f 0x354c17f884d07fe 0x37446cf88571af6)))) (q (q (q (w 0x6e42a485550592 0x244c445873f1106 0xa842e2873d1146 0x21e26cfc00710c2) (w 0xb8c4e64db38522 0x35ec6a982ff109a 0x164c2ca885711be 0x168c2f0857b0b02)) (q (w 0x1554308861316c6 0x8f412182a10a92 0x21842e4873d1146 0x155643482d3000e) (w 0x36126bdc1fd11bd 0xaf46cf45558aaa 0x36162aa88690596 0x228c6c2887b10d1))) (q (q (w 0x21842aa85c50e7a 0x1645054d85800e 0x37462ee8a309b3f 0x370415c82910ff9) (w 0x228c51888570356 0x218415085c10e7a 0x20cc43485dd000e 0x21a242bc5551b0a)) (q (w 0x1c430855514fe 0x4ec054455590ae 0x213446a851090af 0x235657184c6909b) (w 0x1c4308c150aa9 0x39c011810e8aab 0xcf407c80ff01ca 0x15542a484a7094a))))) (q (q (q (q (w 0x2444487886906b6 0x21842e487490caa 0xd7c2cb4a7f800e 0x370617183269b0b) (w 0x29fc41184830c05 0x210443285530ab2 0x378611e867e94ff 0xa4412d88e10d25)) (q (w 0x154c2ac8d970d27 0x29fc41988650542 0x128443445599082 0x1a4e34982a09083) (w 0x21962aa88411066 0x12fc003861b1afd 0xea4012893e94ff 0x13241ed83e11346))) (q (q (w 0x231c2a484a314fe 0x3fc01e87470aaa 0x230c43287fd01f2 0x17243a486550e7e) (w 0x2196434800710c2 0x15624d1c3830959 0x21042aa486590ca 0x367441945598ab2)) (q (w 0x156643288230ab2 0x208c2ac8da10ff9 0xb7c426455990ca 0x10bc6bc8ba30aba) (w 0x155c2a981f503e2 0x7c62ac85550542 0x267435f84a710d1 0x119407280e70046)))) (q (q (q (w 0x244448780f901fe 0x19542aa854903e2 0x1cfc44688c30e92 0x21842ac88330b92) (w 0xa82003c7fd000e 0xafc3cd41f196aa 0x208c2ac81f101ae 0x165a003c0070ffa)) (q (w 0x22342b185f306ae 0x7c63a2872f0e7e 0x1a4c00382b90ab1 0x2a02003c5590146) (w 0xb2433f40a381ea 0xa865e381f58596 0x26da2a4ca5f112d 0x3543124553877e))) (q (q (w 0x155e0cc85208aab 0x168c28e4559851a 0x1a4e2bd8a310c4b 0x14723cdc4511891) (w 0x16823fec21b0442 0x11342644823840a 0x21060cb81dc9067 0x213603080e701f5)) (q (w 0x167a430cb950379 0x100a432c38306f2 0x21a66d8810f061a 0x2d8a53fc42f1745) (w 0x1cda5cac33d094a 0xdfc5f344338866 0x19f4374846e9893 0x10d4376846e8cfb)))))) (q (q (q (q (q (w 0x222c20183ff1b62 0xf6c1ee835b0e7a 0x1ba639f88c3077e 0x23ca6bfc33708dd) (w 0x36764618d97877e 0x205e0a7848b102d 0x68a6d0c8c311e5 0x378e0df81c3042a)) (q (w 0x1ba4371837d0ced 0xf741ad843508de 0x1cfc46183bf07b6 0x2d9c6d887be8dd3) (w 0x230c1df83db093e 0x18326f2c5c70e7e 0x1cda6f3c6030bb6 0xc8407f429f853e))) (q (q (w 0x222c3a4865507fe 0xefc1ee8de98e7a 0x37ae2e3873f1186 0x36c419e84a70fd9) (w 0x100c19080fa9bdb 0x37c601180fe9bdf 0xf743a486551bca 0x171c39f88c3077e)) (q (w 0x3fc0118dec9bcb 0x1f946f584351bde 0x1cf444587490caa 0xefc1ed83dd06b6) (w 0x37b66f783dc9bd7 0x129c2ee85530679 0x2cc46f54def894a 0x37ae2e3873f1186)))) (q (q (q (w 0x358a0ddc1bb153d 0x2bb26f9c2e70602 0x66c46f4df5848e 0x336e66d89dc9bef) (w 0x37e63498a571859 0x14d254dc0071535 0x2e2c1444dfb836a 0xdfc2cb4b8b8bb6)) (q (w 0x178419e437786ee 0xdfe309861106fe 0x1726fec5830c25 0x1af439b4dff8122) (w 0x90411d89dc8d7b 0x38061af856a8483 0x380e23284550d7d 0x68a6bfc3311afd))) (q (q (w 0x87c0474e058cd2 0x20fc2458798811f 0xb841838df2843f 0x28be517867c9be7) (w 0x28ba66ec02f19b9 0x1cda517c865085e 0x5841434e0784d2 0xb841ec4e0982c6)) (q (w 0xc1c032832a9c17 0x181c2bd86bc9c1b 0x1a9e353865c8c0f 0x24da35ec56f0321) (w 0xde419349378ab6 0x7de00381f69c1f 0x1c9a4a6c0071299 0x1c4a14727800e))))) (q (q (q (q (w 0x28260038a089287 0x23b2008c0070021 0x1c00b48ed800e 0x6e003801a802f) (w 0x30425e2c0071789 0x1c6784c11800e 0x2eae0038baa99e3 0x25aa6a2c0071a89)) (q (w 0x1c4e5496b800e 0x272e101817a800f 0xa32708c0110e0d 0xb945c84e1381e2) (w 0x6c00b87029723 0xdf47074e158022 0x385e1d586fc9c1f 0x384600d80171c21))) (q (q (w 0x1b1a70cc72f0b31 0x165a70dc0110036 0xd942fe4e1d86ba 0x38865a38cea9c3f) (w 0x100a01cc07f0071 0xa446f54e238082 0x32be29e8cae9bd7 0x389615682b50cfd)) (q (w 0x1b82713c2bf0f11 0x13ac27f4e2981d6 0x38b60a784e29c57 0x180c04180850ae9) (w 0xad446f4e2f8252 0x306e60d87449c63 0x1702719c5c70ab6 0x15742804c1b9836)))) (q (q (q (w 0x38de0c28cae9c6b 0x2a271cc07f0251 0x33b43d54e3b8126 0x37c43744e3d85fe) (w 0x20c08481f68dd3 0xb326f8c1290246 0xb3c0fb4e3f830a 0x390e4e98e4185a2)) (q (w 0x22ac0cc8853051a 0x38c66c885d0a42 0x1f541be83830806 0x13ac675438384b6) (w 0x244c1c18d1e9c8b 0x37ac2e0873d1116 0x1fb421783bf1006 0x243c22d84651662))) (q (q (w 0x243e676885c8707 0x214a1c1c2b90705 0x2174330823f1c7e 0x3940118cd90c42) (w 0x2d9c07f80e301ce 0xefc12d8deb07ba 0x1d2432a8b310fda 0x1cf4489873f1186)) (q (w 0xe0c374423f8b8e 0xf746f287490caa 0x171c39f88c3077e 0x8fe11f8803056e) (w 0x180a1c1cdf307b9 0x5c70d46e99ad6 0x9415a8d569bcb 0x37ae22e87a09aaf))))))) (q (q (q (q (q (q (w 0x167a6b1c2ed1ac5 0x243c3ec4e1b8afe 0xf74487c2ff060a 0x1cf4461888b07fe) (w 0x8fc1df85c70e7e 0x336211fcb310fda 0x8f44864e4784b6 0x392e2dc82869c93)) (q (w 0x384a726c0bd0e0d 0xaac0fb4e138352 0x394602f81d89c9f 0x1c126bac2e71ae9) (w 0x37b2729c0eb01e2 0x222c46187490caa 0x170439f83bf0e7a 0x39566ba83dc9bdb))) (q (q (w 0xefc6f680e501ce 0x12942e0873f1186 0xc9a11fc23f094e 0x39c6ba4ded86ae) (w 0x160c3074e5781ca 0xb340be8e409cb3 0x33b45258d529cb7 0x15e46a987c89cbb)) (q (w 0x39044d681f69cbf 0x15661638558935b 0x3902730c5830b31 0x16c42dc828f0dd2) (w 0x292c1688c748dd3 0x170263ac74d0a66 0x244411f83bf1bd2 0x24461008178847f)))) (q (q (q (w 0x129c6ba4de984d6 0x6ac28e88549cc7 0x39962a7854d0332 0x33b442582e509f5) (w 0x15342a58c8710aa 0x2cc411f87e50a9e 0xbfc6e584029ccf 0x94c44588831cce)) (q (w 0x154439f85af1cca 0x1cf4489854f077e 0xb1c11f8b310fca 0x228c2a688670c1e) (w 0x8fc2a885c10e7a 0x1ea44ea87cc847f 0x3ac4094dcb82be 0x21c08f4e6781e2))) (q (q (w 0xa1c72081371cd3 0x39ae07880eb0e0e 0x39b669588bf1559 0x1fe471e87c91485) (w 0x39b673687f69487 0x6ac521c7f91486 0xefc0718e6b0332 0x372e11f814f1b96)) (q (w 0x14fc68acd150a69 0x39be52585329cd7 0x145c3074e718a6a 0x1b5c36e85af0ece) (w 0x145e3fc8a431a56 0x1eac45588bf1a55 0x278c2cf48bf8ff2 0x39d61ad867c9ce7))))) (q (q (q (q (w 0x6a47338e5b0519 0x24ac06680d31026 0x2f7273bc23f0f9a 0x26861df89a108ba) (w 0x8fc12d88151ccd 0x2a6c4818e4e97bb 0x3740be80bf1c82 0xf5c5ee8815059a)) (q (w 0xafc43587cd04b6 0x39dc495823f0f3a 0xb940378b0c97bb 0x6ac6298702961b) (w 0x3c472086e1050e 0x5f412d8167077e 0x34c3448e3f177a 0x314e5ee892b019a))) (q (q (w 0x22cc14581611cb5 0x314e5ee825b18a6 0x372727c0f10de5 0xf5c49580bd13f6) (w 0x148273bcc5317ba 0xc142bd8d89143e 0x395273cc2bf0f2e 0x148438b88c301ca)) (q (w 0x39ee07384a5094e 0xc1455a8abf0af6 0x2ad673c83bf10b6 0x13c40618a9b0b79) (w 0x1a2471f80dd02fa 0x5844958ab513f6 0x22cc14582c70332 0x96c1eb8e771c8e)))) (q (q (q (w 0x1bca55acc5317ba 0x2ad449580bd13f6 0x2f455c4abf97ba 0x314c1eb892b157e) (w 0x7dc55b86f29573 0x1a2471f817d09e2 0x5840d4827113f6 0x391c4598a990516)) (q (w 0x96c5ee8ab51572 0x128422d8a3e89e3 0x61c4ad4a3f8fea 0x28a43fb86c90a82) (w 0x1ffc1df87ab117e 0x22fe3e487f9047e 0x1eea51fcdcb147d 0x15047364ab58c32))) (q (q (w 0x4c47348706956f 0x3c40758e41026e 0x22fa55cc4f10f52 0x22fe07887071cd6) (w 0x38c11f87ff07ee 0x22fa55fc2630b72 0x2ae414385b904c6 0x8fc27887ff07ee)) (q (w 0x22fe278880301c6 0x1a4a51fc0e3147d 0x1b6c36e871b0ece 0x18543fa84a110fa) (w 0x2adc51f88010f76 0xefc11f87ff01c6 0x6ac14287f91006 0x22fe27888bf0332)))))) (q (q (q (q (q (w 0x113429f88b10ff1 0x5fc013812503be 0x4dc09880df010e 0x1ea455f82871c82) (w 0x8fc3ff80bd01c6 0x1854212413187ae 0x22fc2788130826f 0x290a098c4f11006)) (q (w 0x6ac40188b1877e 0x13c407181310332 0xefc2ee85168263 0x22fe30a8cfe8a2f) (w 0x1fd42508a7d1859 0x1fe428b8801117e 0x1ffc14585b504a6 0xa34163823f09e2))) (q (q (w 0x8c452545178262 0xa3429f88950e9a 0x395251fc28b0b72 0x1d8425284a71186) (w 0xec0728d890696 0x1fe414682c7077e 0x1ffc0988a3f0a2e 0x290e2ee823f09e2)) (q (w 0x36241a58def0ec1 0x290c383801f1b62 0xa34163828b04c6 0x4c451f85170ff2) (w 0x177411f84f10ffe 0x1ede1df87b68a2f 0xb1c3db88bf0fe9 0x1edc28b88008f6f)))) (q (q (q (w 0xa2c2da8a3f0ff2 0xa3411f84f10ffe 0x4c627888030262 0x145e3fb8b3f14d1) (w 0x1ede0d581991161 0x1eac3e48e7b0695 0x6ac3fc8199077e 0x1ede27887b70bba)) (q (w 0x1b7430a8a070fe9 0x14842a0871d0f76 0x1fe40cc87ab0a2e 0x6ac11f87ff0f92) (w 0x13c409887b71002 0x2c42098c4f11006 0x1eac3fb8a690d96 0x1eec29f85410ff2))) (q (q (w 0xafc3fa88010c2a 0x4c43c588031342 0x4c611f84f10ffe 0x1fe2278c53f0ba9) (w 0x145e518860d18e6 0x1ffa306c1811239 0x8fc09882950522 0x1b2e03787808263)) (q (w 0x1ede137816711f9 0x1d2a458c9a707b9 0x1d2a4d0c3b3076a 0xbac33e49a7896e) (w 0x290e03a8b1c940f 0xc061c3830118ad 0x7da52fc57b14bd 0x1d644f04a7d8ade))))) (q (q (q (q (w 0x157436786d10e22 0x164419349e19336 0x2ae634f8734956f 0x27da47dc8fb14cd) (w 0x255c17c48c5918a 0x299e10b8e6092af 0x24d66958935112d 0x166255fcd8d0dbd)) (q (w 0xd46844b1d83f6 0x3ea59fc50f0a1a 0x7da5eec1df00be 0xb2c43d4c538426) (w 0x9740be81f698e7 0x290a12ec27104ee 0x116c5014a43849e 0x36362b18d949a13))) (q (q (w 0x365623c84890035 0x1d2a532ca6507b1 0xb944f0474b8216 0x92c35a80fc93c3) (w 0x8f416a46b580de 0x37be17c89429b97 0x3282734c0e10659 0x14f459f4ca18916)) (q (w 0x29961728a649cdb 0x39de23b84871c21 0x4c273cc23d1cc1 0x6ac51f4e7b8572) (w 0x39fe1828b109cfb 0xefc5668a0107b9 0x23f470386c89403 0x39e44ee4e0787ba)))) (q (q (q (w 0x9ac50284f5133a 0x1b3c2d586350e5e 0x381c07280e70da6 0xefc5668a0107ba) (w 0xab415a8e7b10de 0x160c53044f58262 0x237c07d8403047a 0x195444583870e5e)) (q (w 0x1b4c36486cf0abe 0xefc56683dd18b6 0x129c1858c4c9403 0x17842d18a0094c3) (w 0x36c419e4a0190de 0x5d42af83871d03 0xf746148c5b0d92 0x178450083bf159a))) (q (q (w 0xab427a85a70b46 0x4c473d886f056a 0x13d473d885089eb 0x28060d58e6a89eb) (w 0x39044b54e8389de 0x6643258bdc9d0b 0x15ec1828c5d1452 0x1bac741818710b6)) (q (w 0xfdc14a80eb01e2 0x2f76071886f0a82 0x321c16385a31269 0x1b6c0cc871b051a) (w 0x15ec1df8d2b18ba 0x24d61658d588db7 0x244c4518521112e 0x12946ba83dd0d92)))))))))) (q (q (q (q (q (w 0x6e41df834b094e 0xffa62ec3050af6 0x230c36e83dd1cc6 0x178464387170e3a) (w 0xad41568c5d0b46 0xc1436d80e501ce 0xa5473e885b0af6 0x4c44378bdd077e)) (q (w 0x13d627a86171cf6 0x8fc36dc2b910d5 0x6645224bdd8262 0x31761728c5a948b) (w 0x21c2523ca4705b1 0x398e1df82e5117a 0xb7c1458a4507b9 0x143428985b909d2))) (q (q (w 0x3ac07886ea948b 0xc145148c569d07 0x160446f4c578af6 0x119422a88de9d0f) (w 0x21c42d18c4a9d13 0x1284625c34b060a 0xb441474e8b8af6 0x3a3e0d58e5d1d1b)) (q (w 0x1eea500c0f11401 0x42c0904e918a82 0x13c614a84f09d27 0xc146478ab718b5) (w 0x384278885b09d6 0xf7436486cf1226 0xefc7488851159a 0x13d65ee84f51cf6)))) (q (q (q (w 0x175a55bc9151cfd 0x5fc7204bdd884a 0x3a563318d729cf7 0xd2a74bca1f1859) (w 0x183274cc4a50bc2 0x941ee4e9b8b62 0x3a7e12582d49d3b 0xf741ed82e10cf9)) (q (w 0xf7450383da9d43 0x358a503c8c3056e 0x1cbc2d042eb85d6 0x93c12681f69ac7) (w 0xec44658e9e9d47 0xe146af88d49197 0x3e246ac3bf056a 0x137c1ce89ed07fa))) (q (q (w 0x1954070848b029e 0xadc36986cf0f3a 0xf5c21382e507ba 0x4c424c83bf07ee) (w 0x381a752c23f09ea 0xbac703c5ab0b4e 0x157c73c4ea784ae 0x43c4ce833d13ba)) (q (w 0xad41568635140a 0xbae17583dd0da6 0x193436b8e2301f5 0x3a944214e2381ce) (w 0x33b442c4ea5847e 0x3aa62018d2b05fe 0x1b5c755c8c31d41 0x129c2f783bf1d52))))) (q (q (q (q (w 0x213c27a886d094a 0x4c415b823f1d4a 0x3aa631481f49d4b 0x3a026abcd5704d5) (w 0xc9c19583a700d2 0x35d41ee86cf01c2 0xff4740c0e5077e 0x12942538ea51d5b)) (q (w 0x39d2752c23f10da 0x3abe1ee83db056e 0x12947528e231186 0x17bc1df886d094e) (w 0x3a96098823f09ea 0x3a94758c4a110d9 0x39c7564ea5847e 0x21f46d086d69d67))) (q (q (w 0x1cac1754eb5877e 0x11ba175cea7140e 0xbb46d886ed056e 0x281e1df83dd07b6) (w 0x356c753c2d30b3d 0x222c451872f1afa 0xcc450386c90d9e 0x39407382eb0b02)) (q (w 0x4c427a85ef1d6a 0x3aa43084a07877e 0x18d445182b5140a 0x3946cb86d30d92) (w 0x381a6bec5e101ce 0x3ad45038d7d05ca 0x1a4a503c131077e 0x33b442c8c2d126a)))) (q (q (q (w 0x244c45183ff05fe 0xad415686c91116 0x6e41df8d5707ba 0x21b4503884f0262) (w 0x8fc07380e51d4a 0x1b441c183fe926b 0xefc343868d1116 0x35f61a588588707)) (q (w 0x24d412985a71d1e 0x31ec07180e50706 0x3a944368a07109e 0x354c42c4383847e) (w 0x178469f8a310af2 0xbfc6768d7c926b 0x24d43b186d907fe 0x281c42783830bc2))) (q (q (w 0x3a9411f83bf10da 0x230c37b89788707 0xffc571852c926b 0x14b601183211b62) (w 0x192c4458df307fd 0x3941df852d01fe 0xefc6af893507ba 0xe0e752838318f6)) (w 0x3a02296ca0b0a71 0x39d457c493581ce 0x35f607c8a030c9a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,846783026873813153361980653572),(3,1040433780048076967),(4,387322213545590788),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,959366236432547868),(28,59243416400319521383055493),(41,6494006103054195196039),(61,11275468937),(62,1026939476591943827),(71,1216014784571498502),(78,9187550532977523703905),(81,123709958054101),(93,15975249690491451785235),(99,126457663250575),(112,3481929),(135,224851335888900),(140,8560320698775009263749),(151,43985162911752),(152,761166616981053492),(155,9482766001496196301012),(170,9445872500154570481824),(171,1139534415213011092),(172,1616862093402497118),(173,136901949825159),(174,1121518367436087446),(181,1333121018059104264),(187,10773132750418941878276),(188,10773348923201055662084),(189,10773348927599370608644),(196,1026920227353051177),(200,810742502202318980),(201,1026915284316102788),(202,1026919682362613892),(203,1026919682631049348),(207,1324083581899038726),(208,1324114368224616454),(209,1324114368627269638),(219,1035923583082487942),(221,108202919603131817482592293),(242,4649056922773817245740),(245,37783433354955438108090450),(248,1697925787183595597),(249,1026923531727184040),(250,1819524075560099884),(251,102266259734690),(267,1720444884831576111),(271,1139532208941039644),(273,126941269622481847775969294),(287,8120885333),(288,1783483730447704105),(300,1787960941393371154),(302,6789217066326523396244),(335,1860053722890649659),(336,38387305919409498479910956),(339,124258908332187),(340,1580821749363753036),(358,12148088996),(363,887298196832829572),(364,896305396087570564),(365,950348591616016516),(366,124804368744580),(373,1416266117775007060197191588856891855398387718),(380,116561924366468),(381,125358017388676),(382,382851053001408520),(384,572004986801217544),(396,126458200178887),(397,18790817814),(398,126457663250566),(404,990879889489035411),(414,1837526928123871308),(416,923326993851793540),(418,1071983720075411495),(419,932334193106534532),(421,572024229798330455),(422,986377388634980484),(423,572025879065829446),(424,119860593524899),(435,67707446749699107198189704),(440,15906668685),(443,202317387915335),(447,1010274529158593929368744550462),(448,68629144009654251201440942259461283910),(449,1116985623434682453),(450,1842030525603495980),(451,227057674674255),(477,11275468809),(489,572025879065509936),(490,981902380739747986),(501,8154420255614295228580),(515,6510133289),(520,62870636653085369849487502),(537,15237452008780970213426),(538,186923352809557),(541,124826092304153396034289690),(546,1008928926440472731),(565,20771337607269895980078255156933017644),(598,38085074455495893823635532),(606,67707742001203571661652110),(630,213861857525859),(632,140754200354985),(634,1135000021944164437),(636,911213333151293993680575471624),(651,7748497031952146794153034841309236),(659,131407277514886),(662,71939609680763667063554182),(663,131404995559591),(676,115465624213971494951764030),(681,15385147574503235821645),(682,8449599696438547423365),(683,1612380483202375750),(684,108205649932928860409086015),(693,13429788191944442740780),(698,130307430383788),(699,138554371571884),(709,16040902862),(710,16040902830),(711,16040706222),(727,1878068121400131634),(758,138555311210682),(771,1022660578643478133876143570994),(774,9335097462319832473769),(782,213856219611140),(783,2891784),(784,216055242866692),(785,436900846740488214),(786,1612356293946564646),(787,15827675737901775372307),(788,222652312633348),(789,7748447747163028619411),(790,1603340847750471748),(791,2793513),(792,53332622753860),(793,436887649513685000),(794,3547445),(795,12101501013750364815428),(797,3318031),(798,3481873),(799,3547409),(800,1751958533056086060),(801,1769972931565568044),(802,9445872495206566863053),(803,15938558890169411821616),(804,3350807),(807,180333128196166),(809,3514649),(810,3547417),(811,3318043),(813,3252517),(815,3350821),(817,3252519),(818,3285287),(820,3350823),(823,3449129),(824,752184154120331272),(825,2582850441485029261320),(826,3547433),(827,1751958535203831884),(828,1769972933713313868),(829,6493974569610130817159),(830,307041169819187842248950251548),(831,1819512527466643500),(832,66524010659876),(833,1824016129241759820),(834,218259904036963),(836,16711590052),(839,1126004372998078621),(840,279249567927812104),(841,14094924830806597419046),(845,32947139749155317058322478),(847,3547457),(848,3219805),(850,3252549),(851,2662693),(854,3318087),(857,3023177),(858,4160929809),(859,2941257),(861,1823980390281453574),(862,76473302878739515617616004),(863,1783483732595425356),(864,3318109),(865,563016480653541412),(866,80273342496875),(867,756685010740740136),(869,136349106503689),(870,3121493),(872,3514709),(874,2810153),(876,3449175),(877,138555109081141),(878,3514711),(880,1026900988382969956),(882,954843394345042004),(883,119688231353262817271185436),(884,5132011720998753307411646059298964),(885,1134987379439861884),(889,80273342496894),(894,66526963794000),(895,963850593599782998),(897,1035908187637710950),(898,1008886589873487968),(899,810728206269186100),(900,657604719426961424),(902,563005485268828245),(903,3449189),(904,3481957),(906,2941225),(908,3449191),(909,3481959),(913,37480722248671019093557292),(915,1040435979876663446),(919,3481969),(920,169331434889252),(923,1860053722890649650),(924,13135468948546837192745),(925,16912711733),(928,3088753),(929,9335065929974743187604),(933,9150512914243899318392),(934,1044962122311188649),(936,3481897),(937,140754468700371),(942,3137893),(943,9445872497405791477908),(950,9445872500154570547348),(953,202318528946193),(966,7220787912409933663545093641322532),(973,2535563673064669888497507639869484),(977,1040449722765156487),(979,1837528577726980174),(981,1035926876180766772),(982,14648255077280829849604),(983,1035946675980648595),(985,14021128846212858519629),(987,455616644917853310817772650564),(989,140754200363177),(991,15053020599040051159118),(993,77380587539282839456882836),(994,991240),(996,1035926878865449012),(997,945892588104301574292467490895),(999,9445872502353392214173),(1001,9445872501803636400285),(1004,125352781979717),(1011,202317387923497),(1015,8120680465),(1022,1612345298024652847),(1026,7859141737249454235781),(1027,98966516506676),(1028,12080873597),(1029,115461677079162465094197310),(1030,71636529450430094686429320),(1031,972895731105456151),(1032,6493974569610130817105),(1033,1116972980930379896),(1034,101167217918085),(1035,76472970819332340091953300),(1041,202315508613165),(1049,193528878342224),(1056,4706083583113257583045430704406660),(1062,153937466695687),(1067,57732701861173651116753032),(1072,89467521215953768823463972),(1074,202316515500080),(1076,123625283092460846325055492),(1080,1540287703718486098),(1081,76473782579684614331105333),(1082,2892057),(1083,828761848849604741),(1084,104465954152598),(1085,1720444885033271358),(1086,1540282755446382614),(1087,114860497212369227316109380),(1088,1720444882952806462),(1089,3416421),(1090,4058770140507771895876),(1091,53332488617992),(1092,6510313480),(1093,3383639),(1094,3416445),(1095,572025878931578972),(1096,4612235516962065334364),(1097,4612235513113774637133),(1098,1071984270166614182),(1099,1720444884832018494),(1100,2810137),(1101,1265563178176757782),(1102,1013432525396541492),(1103,963862685744357416),(1104,186923151450197),(1105,3383679),(1106,4612235516961729675312),(1107,4686036004056188289104),(1108,119858781192347),(1109,1612349146651205702),(1110,3137913),(1111,572025880273862718),(1112,382851052866813960),(1113,136901949825174),(1114,4686036004056188305456),(1115,3579091739247999860758),(1116,14056914439506230026281),(1117,210562987049040),(1118,188571949088836),(1119,1139548161390157981),(1120,1603468391099310116),(1121,3416405),(1122,1535797298432016471),(1123,3514721),(1124,176478126571600),(1125,53332622688273),(1126,7674633757517434462344),(1127,1013428677844287638),(1128,115465033918161135642271766),(1129,9445746396616225054880),(1130,7139670653093635995248226667503662),(1131,8744783632610385698964),(1132,572017632124321840),(1133,3137905),(1134,1661888742552256599),(1135,32039854985043497118449708),(1136,968375086901174407),(1137,101167217746067),(1138,117110337872019),(1139,137454121820307),(1140,1013430876867567764),(1141,1603336997244919844),(1142,9445872497403173912738),(1143,1441249748434731056),(1144,9335025395928627650708),(1145,186923755413586),(1146,3416373),(1147,3136315825087020679204),(1148,2924885),(1149,5192923311811972121165496073207876),(1150,3726683702387559399460),(1151,436899747094724676),(1152,1071984270166769833),(1153,855785096015585430),(1154,972895730301034646),(1155,140754468700269),(1156,3449209),(1157,2629753),(1158,8120680496),(1159,6235566998301337772101),(1160,1315106069458231300),(1161,3383655),(1162,1616862093603823717),(1163,572010485097603134),(1164,116010826121366),(1165,9335052421375286984858),(1166,9335097462319832473764),(1167,12545173125541533229092),(1168,4686036005155095838768),(1169,4685968444013859553328),(1170,4686036005155565453360),(1171,959367887847833757),(1172,12349366422),(1173,12349513876),(1174,3121529),(1175,2793769),(1176,89467299855024883839041544),(1177,1017933926738911410),(1178,32039855025580842909483031),(1179,1031448572636012581),(1180,3449161),(1181,436900846270709768),(1182,436900846270726152),(1183,32039670540121858879045636),(1184,262474420308376188456381071364),(1185,9298203974172413624516),(1186,1661854653530554376),(1187,7748434238013413949587),(1188,235851754487888),(1189,1044961022798503973),(1190,76170886956420413016080517),(1191,125906229469332),(1192,12618144956902162448454),(1193,2793801),(1194,139102919516317),(1195,626467786025566783427304521860),(1196,626464158473250091408106291333),(1197,102767254987942251570307154),(1198,8707655931443081740421),(1199,15385147562958699274317),(1200,137454121795771),(1201,124259512541371),(1202,1724931989905834064),(1203,1062977070778040389),(1204,33249260523574189116170278),(1205,9187334327205899813014),(1206,101167217746053),(1207,1711437685778645084),(1208,1139534965237235890),(1209,1531277205324840989),(1210,1720444882952634419),(1211,9445854489604888641748),(1212,23623114846),(1213,23623114844),(1214,1153058409375523029),(1215,162730472685576),(1216,14295474323),(1217,117108525678739),(1218,3514697),(1219,1071983720075149383),(1220,3547144),(1221,990912325283455124),(1222,999917878962200726),(1223,4686022493256701829161),(1224,120411020517526),(1225,180325276237865),(1226,18791718920),(1227,193520556818449),(1228,186923755470933),(1229,1531279404817883218),(1230,218254266122244),(1231,940904556004053346858570825820),(1232,9150598490336890331256),(1233,38085258972478975867797580),(1234,1711436586065633372),(1235,9150598493086273863800),(1236,2293801),(1237,1603350193733673028),(1238,67101803230257777208434838),(1239,140754200363189),(1240,180324605132841),(1241,1026919676791791668),(1242,2293911),(1243,15385147574503101579341),(1244,1237113),(1245,154487088627780),(1246,3473416),(1247,454916894853079110),(1248,12349513892),(1249,101166815191190),(1250,12544222866021097775172),(1251,881501563282706316697627066372),(1252,2433032),(1253,10773389486384832880644),(1254,3984951637365066612804),(1255,180326417088520),(1256,180326417088553),(1257,125906430894253),(1258,136901345706132),(1259,436899746759098376),(1260,98967321813032),(1261,180326417088580),(1262,1783483730447679532),(1263,4612235516961729716306),(1264,563005484933226578),(1265,3023201),(1266,486442092244631600),(1267,53332488536072),(1268,53332488536105),(1269,1265537886321934344),(1270,1477236208819634246),(1271,238047824592932),(1272,14093884496543895789647),(1273,53332018757661),(1274,3221561382),(1275,1585336894333091927),(1276,30226244885681618611650564),(1277,16711590021),(1278,92370050818182),(1279,1071984270166999166),(1280,9187519004480455909527),(1281,50583239802902),(1282,1387164214124494853),(1283,418462120584395957363857350741),(1284,8301953676907440742550),(1285,117661570228358),(1286,8302025743849005645984),(1287,3449113),(1288,4161142792),(1289,4161142806),(1290,1044961022799618212),(1291,2293765),(1292,202326045212720),(1293,136904768684213),(1294,972895731307806868),(1295,3137895),(1296,180326417072136),(1297,1121523864994226360),(1298,162730942472230),(1299,1612349146651058246),(1300,15237506057473788264470),(1301,1153058408905744568),(1302,8302025743299115614368),(1303,911161349525590077253867667484),(1304,1720444884832018526),(1305,1044962122512515238),(1306,1121523316177813670),(1307,187472101801992),(1308,8302007728900404797638),(1309,1013430327178879174),(1310,118761685827731),(1311,9187518981387691802774),(1312,436895898468384797),(1313,6383334645811997974663),(1314,39216931961715220069814755637796159558),(1315,7342632901535245418628),(1316,9150413822407310622840),(1317,16040648878),(1318,3984951637364395507720),(1319,8117346605888185802900),(1320,4058770141607283441712),(1321,6896653158551950739426306333229124),(1322,1071984270167023791),(1323,101165136601127),(1324,69521019982594984262156422),(1325,226506777952304),(1326,196270208417840),(1327,1612358493842235462),(1328,38387453520385335926317078),(1329,1265570875697561636),(1330,3984951637365872042066),(1331,14094969866804146307119),(1332,12544812889799421239348),(1333,77379554476576516559077533),(1334,1040455769877504071),(1335,576949881743031782161312530582),(1336,101167016493177),(1337,101167015452695),(1338,1121523316177961144),(1339,123159329734855),(1340,1071953480082833553),(1341,544992186069606422),(1342,9335119980315284979874),(1343,1531276106215891012),(1344,1013431976379195542),(1345,1035944471051493460),(1346,1035945576267300947),(1347,1044962122310688903),(1348,22012264465),(1349,3394583760616229994504),(1350,4686036004055449993264),(1351,1477224662806372369),(1352,1040432680938946695),(1353,1612349146651090982),(1354,8191210148874247389329),(1355,8449437547608159715461),(1356,101167217893526),(1357,76473819184912146277613718),(1358,4685936903969973608456),(1359,1612349146651205670),(1360,1657394489109307440),(1361,101167016493119),(1362,999900284091367574),(1363,436895897662758934),(1364,8117310574342186369157),(1365,1612345298226036774),(1366,1612345298226176038),(1367,139104060407931),(1368,139102985871469),(1369,97318457376933),(1370,1135044010866114729),(1371,572025879065829463),(1372,3023169),(1373,1013430872974721164),(1374,38387453520385336395939878),(1375,23018520584),(1376,77380587633865579531305157),(1377,1720444885033402430),(1378,972895731106103367),(1379,138553901416550),(1380,1130533264211607716),(1381,77380587570812985120686244),(1382,1135032458745126981),(1383,8412665656650008526989),(1384,1139547610023633080),(1385,50583239688200),(1386,130307430383781),(1387,968389381894357087),(1388,1153058408234655928),(1389,202326180470832),(1390,77380587534779237883355304),(1391,9334975827192111644812),(1392,8523413688832585220262),(1393,1837526928593731665),(1394,15053034114787272507470),(1395,139104060407987),(1396,1657385142790520909),(1397,1130522268155822230),(1398,24696938544),(1399,137451705688221),(1400,3023129),(1401,7933045805483725848723),(1402,118209647976595),(1403,91817341485097),(1404,229253879316548),(1405,1531277205727518788),(1406,1585336894333083677),(1407,1585336894333083733),(1408,12148048020),(1409,140754468700347),(1410,8191210140627239051399),(1411,140754468692125),(1412,8117540287063797440669),(1413,9335025395928627847325),(1414,68726255427601),(1415,1117015317564457080),(1416,1612358492500041798),(1417,193520556802127),(1418,1585335794821480533),(1419,1477236208819634217),(1420,119860593524862),(1421,202326045212752),(1422,1657385143259996197),(1423,193520556744781),(1424,24696938576),(1425,1126026365982359730),(1426,1657384042876239951),(1427,12349513765),(1428,968356942811529342),(1429,1585335794821406800),(1430,68916889244808476659810461),(1431,3547177),(1432,991273),(1433,59380138213424),(1434,136349911851128),(1435,1117010915222388856),(1436,118761685926086),(1437,1333156202162733064),(1438,195720251220004),(1439,8560320698774942154901),(1440,140754468577477),(1441,140754200232117),(1442,12147916837),(1443,1612345298024325127),(1444,13209309965288424849455),(1445,18790817797),(1446,544991086826258468),(1447,544994935452770340),(1448,841831266974935055394060419076),(1449,1612345298024915023),(1450,12148088980),(1451,8120352776),(1452,1603340847884836932),(1453,14610298741270820560972),(1454,1603336998922854436),(1455,5192923325111484595279336037564584),(1456,210015244607582),(1457,210015244501051),(1458,13135667103081949831245),(1459,991254),(1460,8120508438),(1461,1612345298225651719),(1462,990910129817288852),(1463,14094897809210108289103),(1464,108312969494662),(1465,180326417072145),(1466,68916630846242718391238756),(1467,1531274456545288211),(1468,1026940575633997924),(1469,1333121018260430853),(1470,2531350),(1471,76170185763930494244798588),(1472,26391030824968),(1473,66525151657992),(1474,14094897809208564785231),(1475,1040435979473830023),(1476,8117535783463230546077),(1477,115461676867482286417764446),(1478,118210252128422),(1479,972895727079120967),(1480,195720251220053),(1481,1720444884026376251),(1482,1010274529158593925520588111931),(1483,23689609224),(1484,1819512527466668073),(1485,117110136406173),(1486,981902380337037398),(1487,53332622835720),(1488,7748194937404919201578057411706924),(1489,1531274456948449348),(1490,13578389044424063328273),(1491,9335169515514481582200),(1492,29058473989),(1493,9335115471767049961634),(1494,4058747605463849050150),(1495,1477236207812411397),(1496,15053020601238873030725),(1497,886432171481282684980134993958),(1498,999917878961037335),(1499,76171587928187214358814888),(1500,8412688192243149996164),(1501,188022327394323),(1502,12349513891),(1503,1121521663688933544),(1504,16711589925),(1505,180333127974920),(1506,1026940575633998021),(1507,14942434715138039472204),(1508,14610393321811267543116),(1509,1121517267924459668),(1510,999917328870326343),(1511,6789203493946868965384),(1512,999917328869679127),(1513,70126220933327874010955926),(1514,7859209291242790887558),(1515,1711436585126035547),(1516,972895731106570438),(1517,626461136084909589234153734276),(1518,9445854485206171025592),(1519,436900847076155474),(1520,1860056473280561214),(1521,8302003224201131196573),(1522,69823657410009289765077124),(1523,1720444885033402462),(1524,8117490718327281189009),(1525,7674638264415596716172),(1526,3022856),(1527,29059375112),(1528,16040730798),(1529,1585447395251576900),(1530,1026922432013565992),(1531,15089670863666976956420),(1532,18790662151),(1533,959366238378950813),(1534,1603350193599430733),(1535,999917878962176071),(1536,130307430326404),(1537,99143944944950097314693188),(1538,13209454080476299665487),(1539,1612345298024800335),(1540,18791145541),(1541,8412683654553561759844),(1542,1531292598890307652),(1543,1531279404817883141),(1544,4564077015301645584507787325751447),(1545,138555311210687),(1546,8120967262),(1547,101166210342935),(1548,1139547610023657656),(1549,66527836340304),(1550,188023401275411),(1551,233653603532848),(1552,4685936913315822444552),(1553,1477236208819552264),(1554,69521204589670402033369222),(1555,8486475169637499846790),(1556,3726683693039764258852),(1557,196819494387791),(1558,1720444883556876350),(1559,495449291499372592),(1560,1139548160047939757),(1561,1121526065091354820),(1562,92369111253032),(1563,972895731307823254),(1564,6678478045741919027240),(1565,7859128219301800099880),(1566,1121523316177813639),(1567,8486358059002610696360),(1568,57430765635247113562521640),(1569,1121527164602982497),(1570,1153058409308528824),(1571,1720444882952806479),(1572,14093884498192559104071),(1573,4685968447312394641490),(1574,33249260510085932839911446),(1575,233662126604368),(1576,990910679573217349),(1577,102266125434927),(1578,572013783363747857),(1579,4685936913317969969160),(1580,1153060608667295957),(1581,3984951637365402255428),(1582,486444291670581330),(1583,8449437547608159789189),(1584,972895731307823239),(1585,101167016493191),(1586,13135613063734913310788),(1587,1603340847884836900),(1588,1720506462113882237),(1589,1126026915805282482),(1590,990910679573217413),(1591,66498779337637093843304582),(1592,1531277205324726301),(1593,1720444885033271343),(1594,574474002033427405741900431510),(1595,8302034753247350751377),(1596,8301967182757513920662),(1597,51682885672982),(1598,1139548160517644445),(1599,226505100247108),(1600,77379554490087314904318097),(1601,2809878),(1602,972895731106570390),(1603,1612349146651181143),(1604,153937466515464),(1605,1121520016703504534),(1606,972894631594926228),(1607,1612349146651205719),(1608,197367035363369),(1609,1153058409308528856),(1610,60479649595440),(1611,999917878962176135),(1612,999917878962151559),(1613,1121518367436087431),(1614,70126147164364328817426564),(1615,972895731106242695),(1616,9445872500154973225117),(1617,9445746396616225063007),(1618,18790662161),(1619,999903581619535887),(1620,999887088273317903),(1621,1130525566757953671),(1622,990910679572709523),(1623,1040457421158686884),(1624,549710667370013849059780083844),(1625,1153060608667254995),(1626,1324083581899038729),(1627,8117490718327281238161),(1628,8302034751047790600349),(1629,24696963089),(1630,1121523315305283753),(1631,2695489),(1632,202317522141225),(1633,1914090322020401200),(1634,4685968444013859700798),(1635,193529012559952),(1636,69521425955105635693084806),(1637,1333157302144147464),(1638,999919528296767638),(1639,8560329682881567031432),(1640,9445746397716004733009),(1641,126457663250599),(1642,116011228922006),(1643,9335065929974743187652),(1644,1040432680939102358),(1645,32040297616812779986280454),(1646,98967322140813),(1647,981901280825409620),(1648,16040706225),(1649,1540282755446358035),(1650,1153058409375604949),(1651,4686036004055785652309),(1652,71335183677961894102401192),(1653,108209708004949294739423238),(1654,127008962560169),(1655,959366236768223379),(1656,9335178527112722636962),(1657,8560068465856640852101),(1658,8449626711987856973988),(1659,1603336999258464292),(1660,1477240606530576454),(1661,16711590036),(1662,4161085457),(1663,1153060609606819997),(1664,572024231006363742),(1665,9187523506980572004521),(1666,38085074460002242498510924),(1667,202317522280496),(1668,563003285440184342),(1669,1720497661725851751),(1670,19864559654),(1671,14093884498193632993367),(1672,1531292599292977237),(1673,131406002446470),(1674,8560329705974331129990),(1675,28790497374),(1676,70126220951341720818466950),(1677,17248813181),(1678,136904768684201),(1679,4649011904371877331020),(1680,1139547610493493461),(1681,1130524467044843668),(1682,193522570109015),(1683,7748727289405614060789395989651478),(1684,13208332683068834127879),(1685,1540287703248683030),(1686,195719848419405),(1687,102763306844212546442477574),(1688,1139548160517742749),(1689,202315508604967),(1690,1139534415213011140),(1691,15385971725539402489897),(1692,911161349673182041492402323532),(1693,4686022490508124471376),(1694,210015244632123),(1695,1720444884026613847),(1696,8302034716959037333646),(1697,314468810017979606455237853228),(1698,1013429776952729733),(1699,1022438075987951764),(1700,193520556818509),(1701,136904567357609),(1702,1571814550109012044),(1703,136904701575337),(1704,8781695141205238923414),(1705,130857387729065),(1706,8412679160296561352741),(1707,762601289891174015509872132102),(1708,32038674249289998237229062),(1709,14093884489945752133694),(1710,1139547610023649464),(1711,436899197473169490),(1712,1008926177124515936),(1713,233653469315120),(1714,122060287959187),(1715,1387164214124494889),(1716,8560118009301034123397),(1717,8744747577974843482260),(1718,549710667369995814319500083332),(1719,1697926886695206991),(1720,8560329705974398263431),(1721,14610298741271156154444),(1722,32039855016569794759639046),(1723,959366238378991749),(1724,1711436585126060123),(1725,32039854985043497118474286),(1726,2515281263158676100723159223992342),(1727,12839492374438441771036),(1728,117661570228361),(1729,10920927384338698674184),(1730,1657385142253649997),(1731,1824111783464550406),(1732,1720444885033345086),(1733,4686036001307274756144),(1734,37782953730596274151309358),(1735,68726255525973),(1736,75264118773202451481403598),(1737,180325276221481),(1738,1013431426018943123),(1739,186923755429973),(1740,10920756244804012417032),(1741,1477237308465479748),(1742,229254953099349),(1743,117661570228375),(1744,229254953082962),(1745,116561924366485),(1746,1657393389731881008),(1747,886396201584064465941450244100),(1748,15054128499942419603550),(1749,238047488974886),(1750,69825901371479),(1751,77379554490085665703985309),(1752,224855966539780),(1753,104465752727702),(1754,14610393324560650289196),(1755,9335065929974877429893),(1756,8191327264456402321558),(1757,115465624213971494951903294),(1758,1720444884832018479),(1759,1035941177348726927),(1760,1477236208484065350),(1761,224857241853998),(1762,262474420123940274566078980100),(1763,122060287959238),(1764,37782842978067640652087342),(1765,21475344431),(1766,1319612968828518444),(1767,1711436585126027349),(1768,1720444885033345118),(1769,999917328065298598),(1770,162730942472228),(1771,136351858450600),(1772,544992185599803414),(1773,1540353675020132434),(1774,75264118741675602070536359),(1775,274854729056008854737420501036),(1776,1819512527466668076),(1777,89471357796387604540751878),(1778,981897982156013608),(1779,115461750888668850079776862),(1780,93098061459254595981475844),(1781,702630817612669013),(1782,1477231810236170308),(1783,76170886956420412948971652),(1784,66497340275413366634348689),(1786,24696938537),(1787,2150190460838878828985153447338023),(1788,115465624470698665555320926),(1789,1044962122311188615),(1790,1720444882952634415),(1791,7305658333200229924999),(1792,13429788191944442880044),(1793,14610384314611744284750),(1794,1842028325774876678),(1795,3726625153942196494387),(1796,12752191651),(1797,1531274456545771597),(1798,1477228511097069575),(1799,180326282944580),(1800,981897982156111924),(1801,104465954054279),(1802,1035947774888738918),(1803,8120967260),(1804,233653603762224),(1805,1657381293090275375),(1806,1657385141381210181),(1807,9445872513898734297293),(1808,108209708004949294739423255),(1809,228704257720327),(1810,222108462784558),(1811,92369446740008),(1812,1026903737162039396),(1813,1603338098971279396),(1814,9445746397716005126301),(1815,626473226154834510923420565649),(1816,32039854985043497118507054),(1817,130300248965200),(1818,1603350193599184932),(1819,1040457421158785193),(1820,8117288054694178070661),(1821,6494042131851214160008),(1822,8449419526606472929332),(1823,15369412777),(1824,12819202210),(1825,1031429330377810082),(1826,108209708004950944006864902),(1827,1040432681140428950),(1828,8120680495),(1829,124807321944230),(1830,6641507992001781465140),(1831,83022926872702),(1832,6789194545579406163977),(1833,123155436830816),(1834,841831266569075158925791346694),(1835,32039855025580842909474839),(1836,1720444884831682607),(1837,105015508541602),(1838,127008962363561),(1839,8449419526609157611572),(1840,1657394489108856879),(1841,463926293265309781),(1842,196823924138091),(1843,136349576364152),(1844,233651590184968),(1845,75264155684703894810968198),(1846,69823915709460669174939797),(1847,8560329705973324562598),(1848,1044962122310992038),(1849,194071184932912),(1851,9335065932723052249140),(1852,202318663221295),(1853,860280448634601605),(1854,1121523313157677206),(1855,1612358492500041815),(1857,138548599619708),(1858,1121490876557967510),(1859,314470321581096005162198482988),(1860,309517049787042102961060036652),(1861,572013784035156050),(1862,97868280283286),(1863,1040457419950727318),(1864,140754200338601),(1865,8117553768722064375948),(1866,10884056438381826728012),(1867,1616862092127354942),(1868,69825901322327),(1869,9335183032362221281449),(1870,1531270608053379077),(1871,21475344401),(1872,6896326306411387118470766994767900),(1873,837766848812695697),(1875,202317522141247),(1876,38387305766259069710024708),(1877,8458071845892565741114705343791132),(1878,262472003637522258891292991494),(1879,6896326306411387118470766994767925),(1880,1116958684795887703),(1881,32040039506533478868566039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15040c0856f1489 0x3a14175883d1076 0x39407383fd1cfa 0x129c3dc83bf01c6) (w 0x18544238295094a 0x4c427a85ef0706 0x129c1df8d7c948b 0xe0c30a8847094a)) (q (w 0xadc52284f50bde 0x66455e4a458262 0x13a4144828b058e 0x6042bd891d0b72) (w 0x38c73e8e85107a 0x281c41d854118f6 0x185442387b9052a 0x2916522838309ea))) (q (q (w 0x192c445890f0805 0x3e432688c307ba 0x3acc52284a1077e 0x243e522849b093e) (w 0x39f26bec3ad0659 0xe1c72a4df3852a 0x131c37b86f51186 0x39c1df8d5f0756)) (q (w 0x243c72acc7b01ca 0x398c4294a45948a 0x347465e854110ba 0xa541fb83d7084a) (w 0xe0c27a8615148a 0xe9c33e490f921e 0x312e2bd8c4a948b 0x320e1df8c831a55)))) (q (q (q (w 0x33ac2d584eb1bd1 0x1a4314865d0cce 0x18d448980e10656 0xf7436986c90d9e) (w 0x320c07280e71aea 0x39407c4667860a 0x230c32a8e2305d6 0x212417283dd0da6)) (q (w 0x17bc1df8e9109e2 0x4c4487838309ea 0x129433384a5094e 0x4c40dc83bf094e) (w 0x13c4503884885d7 0x312c48783831d22 0x3952175c3bf05d6 0xbae17584f58942))) (q (q (w 0x22aa333c2950bad 0x1ac438b89ed0b22 0xb942758c5b15f2 0x316e278885c940f) (w 0xc145038e9110a5 0x243c17583bf18b6 0x278c26342eb8706 0xb9447b4a078b2e)) (q (w 0x38c6fc4c5b82de 0x222c48988a30802 0xefc46283da9cab 0x23ee17288fa918b) (w 0x163c505822f1469 0x39d63978d069cc7 0x39f60db80bd0515 0x316c740c5ab11f9))))) (q (q (q (q (w 0x3a9655f887c98b7 0x3ace17f81991469 0x222c3a883ff037e 0x9020dfc6870d16) (w 0x378e6f181c30cc6 0x156c12085790b35 0xc7c302899d0a62 0xffc22682e705fe)) (q (w 0x222c39a88a107ba 0x19b433586751186 0x6fc13582551bc6 0x39c2778515077e) (w 0x6fe0398ea501ca 0x166e0b782e518b5 0x3ea55fcabf1a55 0x241c39c49eb93d6))) (q (q (w 0x317662e884a8e73 0x49a6f1c68f03ed 0x237a093c1290256 0x1af4287412b8b06) (w 0x228c34946bd8a16 0x8a452a46939226 0x50425888a89d6b 0x6c46f148a98292)) (q (w 0x15d43014de3851e 0x378e7208de29d6f 0x7da75cc97504d5 0x22fc3cb4aef95de) (w 0x81c2864ebb907a 0x11fc3014ebd99d2 0x1cac2cc4ebf8bce 0x3b0e0a784e69d83)))) (q (q (q (w 0x1c9a52eca5d18cd 0x1d7459e4ec59c82 0x1b45c0475d96c2 0x2dec49783dc80db) (w 0x160c743492f85da 0x29f62f48a7c9d0f 0x180c2b78e4115dd 0x15b424985fc95df)) (q (w 0x17f42d88ce89d8f 0x3b262bd8e188bfb 0x2b8c37d8e011985 0x23546af8bdf0e42) (w 0xefc1658641070a 0xab415a84a10bde 0x16043df8bde8e43 0xefc15a8721070a))) (q (q (w 0x1c8616582c90942 0x166446ac3590e45 0x1cc5cf4cc39982 0x324a765c3ab1abf) (w 0x166c25f8853084a 0x3b361df83f707ae 0x2174767c305080d 0x367437b4ecd9d9a)) (q (w 0x3b3676687ec9da3 0x2c640fb858914a9 0x179c2f4856d0ade 0x122c3ea86010c0a) (w 0x214c29d82b70f42 0x3b3442383bf0b36 0xfdc1eb89769da7 0x166c42949778a76)))))) (q (q (q (q (q (w 0x29f43024ed5877e 0xab44a04a7d8c02 0x91c0398a251912 0x1b7c15a86750caa) (w 0x1b5c46183dd05ce 0x219c1df830507fe 0xee42b685fc8dbf 0x138c049809b0ba2)) (q (w 0x53c7208149154a 0x1cc55f80e31942 0x1b7c24c81e7077e 0x1f5476a848b14fa) (w 0x3b4c42e8ecd108e 0x1b7e15b87a08ba3 0x3b2a2e8c7ed0ba2 0x312c4244ca18942))) (q (q (w 0x25de4bb883a9d9b 0x1b3c39782b51985 0x12947578cc3848e 0x20f42bd8c4b094e) (w 0x17bc650883f12ee 0x25de1df859b0ba2 0x1dec0a482c719f9 0x12dc27183b3071e)) (q (w 0x7dc2b986049d5f 0x3a360d88e8c9da7 0x17a47578b791da6 0x122c67f85b50bce) (w 0x3aaa757c14f0f7a 0x3a9432684a7094a 0x1cc75780e301f6 0xefc2cd85ef1096)))) (q (q (q (w 0x398a757c117097e 0x2954147858901e2 0x398e29d81b105a2 0x3c0af89570d79) (w 0x3b5617c86bc92af 0x16242b68a0b0016 0x6c452a85fd146a 0x13bc4ab8a7d03ce)) (q (w 0xfdc1eb8eaf0a76 0x17f64bb848b0ba2 0x28924abc2b70f29 0x19d451a8eaf8332) (w 0xf7417e86d305fe 0x3aac3364ed780e6 0x6fc0e184a7094a 0x3b5c16f850f02ce))) (q (q (w 0xefc03982b70f32 0x91c277853b0bde 0x3aae2b78604837f 0x17442fe81bf12ad) (w 0x25dc25f83bf0b36 0x12946618ea0837f 0x15ec76685fd894e 0x166c2f788491096)) (q (w 0x129449a4957877e 0xc146258abf094e 0x330e1df87c70f82 0xa3c766c19913e9) (w 0x38c7208ebb0b6a 0x12fc1df8c4b1d4a 0x1cc6618247022e 0x237442a4ebb83ce))))) (q (q (q (q (w 0x23762a6854f15da 0x19547118ead01f5 0xefc75086d31186 0x29f475d84a7094a) (w 0x12fc2f780731986 0x91c46e848b022e 0x255e25f811712ae 0xbf2661c2b70f2d)) (q (w 0xefc0398c831cae 0x129c25283051caf 0x23746618ead9896 0x6fc4ab83bf048e) (w 0x1f820dfc5d112ee 0xeac64984c71da2 0xf5c3ef84250942 0x10e408248dd87ee))) (q (q (w 0x18a407280bb10fa 0x281473c8e250cae 0x388c3028e070ab6 0xab431a888b0e5e) (w 0x1b4c36486cf1186 0x2ee1df82e507ba 0x29f473185b519fd 0x45c24580bb0fc2)) (q (w 0x23743d287e507ee 0x7da05dc5d1037e 0x3aac2da85e91cc6 0xadc3c441058c02) (w 0x2ee0df80bb0873 0x129c25289351905 0x2ec3f183051896 0x17440df87e5077e)))) (q (q (q (w 0x66451a885c8177 0x101c4fa82ff060a 0xefc2cd8853048e 0x2e020dfc615108e) (w 0xb7c28785d182ce 0x14ec12380731dae 0x166c30a883b09de 0x195e1df81bf1942)) (q (w 0x20fc32b8ead1079 0x6fc30a83bf1942 0xe1c2c08a5a837f 0x6fc05d46578742) (w 0x237611e8e24837f 0x1f7c3f687e509e9 0x2ee0df80bb0c2a 0x200a0dfc4f314d1))) (q (q (w 0x7d41bf44f58176 0x18a41fe8db1074e 0x2c5c4d8816b1912 0xefc039892f1162) (w 0xdfe1728e0d048e 0x195433a88a301c2 0x6fc36986c90d9e 0x122c53e41bf8ff6)) (q (w 0x2e044a58ad2925f 0x91c3d48105089a 0x1cc277853b0fae 0x18541fb81bf0fee) (w 0x2ec3eb8ca10fea 0x1fe43fd8e56820b 0x1fe462584a50f56 0x91c27a8657020a))))))) (q (q (q (q (q (q (w 0x2ee1df80bb0fae 0x17f2082c57d1bbd 0x21b20dfc5ef077e 0x4ac49144f58176) (w 0x23143908459089e 0xab415a86570942 0x1da40cc8daa8257 0x2bbc2da8b8b0516)) (q (w 0x3a940718ec503ce 0x213c3e6829900e6 0x13d409588430916 0x1fa412383bf0b36) (w 0x1ffc15b879d10be 0x111c1ea45fd8176 0xe9c6c940c98192 0x1b3c6a180e105c2))) (q (q (w 0x12940df8ea10b06 0xad415b86570bde 0xefc2cd812b055a 0x13d42fe812b848e) (w 0x2ec42f87ff0fd2 0x6fc6258858837f 0x1ffc42f83bf0256 0x4ae05d84f50fd2)) (q (w 0x9844b080c90555 0x25c119852c837f 0x96c6bb42ab8136 0x13d620e8db6888f) (w 0x2f8a2cdc2911c8d 0x107c6c845fd829e 0x9765de825c8e43 0x1a6a462c54b1b19)))) (q (q (q (w 0x1534082469b8a96 0x8b611682aa820b 0xc02155c5b51715 0x2bb451743018742) (w 0x31bc0058c009247 0x180c2dd83f30a12 0x9dc24882710b6a 0x1f3c3e9450981ae)) (q (w 0x1f4e0a68a428f9f 0x38e2374c1650dd1 0x152c6974935829a 0x255e0da8c629297) (w 0x91c4bbc0731701 0x2704521c167145f 0x2ec3f68a698526 0x2e2e0cc8d0c95db))) (q (q (w 0x37472080bd0511 0x27044fd82710316 0x6f25f1c25b0526 0xa4c5ee4c638cde) (w 0x31be0c58e4097bb 0x39f2641c48b15b9 0x2efc06e81e70026 0x96c14989fb04e2)) (q (w 0x27042838604977f 0x156c70c4c898916 0x3845b0837e99ff 0xff432a86751146) (w 0xbf436986c90d9e 0xefc17288f31162 0x2b6c29942fd80e6 0x19440cc850d0e5e))))) (q (q (q (q (w 0x25dc07f89f502ce 0x91c039853b09de 0x22c646a859e86ff 0x131c3f08da10ded) (w 0xfdc1eb842514ea 0x12841d587df077e 0x164c16a48d58fbe 0x168c28082c70c1e)) (q (w 0x228c38881671882 0x27ec47d87b70d3e 0x1b4c36486cf1382 0x14ec3f082e511e6) (w 0xefc46a86150baa 0x1406534825b0526 0x2efa367c3bf1d15 0x185414983d71906))) (q (q (w 0x1edc6448be28f6f 0x1b3c3ef86150baa 0xf5c14985010fc6 0x2ec5768a690f4a) (w 0x14060f38aee8177 0x16c42f4860d03ed 0x153c62e460d95de 0x3fa367c2eb0a96)) (q (w 0x4dc68e47b780de 0x4de1fb83d70f76 0x4dc1df85410d9d 0x22fc3c440bb8176) (w 0x6ac63a4137856e 0x23562da828e8d9f 0x1d2a47dc4b1134d 0x23ec0a481450136)))) (q (q (q (w 0xb4446a8d310ada 0x122c0a7860d034a 0x26e3e682b70f3a 0x2ec42f83830255) (w 0x1d2e1c98d9e8257 0xb5247dc9a90fd1 0xbf43f4497783ea 0x4ac133885f0262)) (q (w 0x166217ec0bb10da 0x2a544d649a7840a 0x6644774a699c82 0x27d4071869d11df) (w 0x23ec1238c7b0ca6 0x39b44a74a958fd2 0x21642778a95030a 0x96c1df83d71896))) (q (q (w 0xe9c6a1494f90da 0xb2c30582011982 0x1cbc34e82d50592 0x1cc32886531702) (w 0x217c3f488fb048e 0x217c4a78383152b 0xbf4427812b10da 0x23d475c40bb8176)) (q (w 0x4ae34a86971146 0x237a17ec2b70f39 0x1c044bd43838bc2 0xec44648e9e929f) (w 0x23261d984e28763 0x225a56dc58311b1 0xb944e64aed8c4a 0x90c11e838497c7)))))) (q (q (q (q (q (w 0x3176071859a9883 0x138263ac36105f1 0x2ea644c4770962 0x16e414440bb847e) (w 0x35de089844a9a5f 0x15e414782c70c25 0x38c29a85370b72 0x228c4a8840105fe)) (q (w 0x7da4a8c4a11116 0x16c43004b039606 0x36461188e5c9b1b 0x1ce647a88830e71) (w 0xb5244dc89b01f1 0x2df4135412b8256 0x36ae12b80e516fb 0xad45cc81f50255))) (q (q (w 0x1aea095c16f055a 0x1d745c0812b00c2 0x12840b78dab048e 0x7d456d867e80c3) (w 0xf1c072889a8257 0xab415a812a8d77 0x33c1e689468ebb 0x30d414781b50d8e)) (q (w 0x1d7646e875c9137 0x2e024a3c8f51a6d 0x2b6e123807302de 0x1d725cccca110a6) (w 0x3fc07380690c52 0x131c380865501f2 0x1fb444f8d378d76 0x2e641d587e507ee)))) (q (q (q (w 0x19442bc8c1e9733 0xbfc07f81990a6e 0x101c03983ab13ea 0x307e5cc87d7048e) (w 0x20ea4a3c9471d81 0x2b6c427881d1a42 0x34843ef4dab8176 0x1fd26dbc7e90fb6)) (q (w 0x36ac3ff87f11a42 0x307e05d8c1f1b6e 0xeac6af84a11005 0x37525cccb990fae) (w 0x5545bc4dab8cda 0x1e540a78c8911a6 0x108c30a8483056e 0x2ec56d881d1076))) (q (q (w 0xbea644cb990a8e 0x54c06a83ed02aa 0xadc09b87890b66 0x1dbc24186150846) (w 0x2ec3ed806f02ab 0x16d406a889a9bbf 0xb1c15b81370f12 0x3fc329869d05aa)) (q (w 0x4de05d87db1bbe 0x1f6c09b824b02a9 0x108c30a876d0176 0x32243f487db0fbe) (w 0x1c1a09bcb990176 0x235463680f101d6 0xb5416386010b66 0x3fc0cc86530d3a))))) (q (q (q (q (w 0x120c039824713ea 0x1f5c3fa84230c2a 0x2e6409b87ff0fe2 0x180209bc0bb183e) (w 0x3acc4fa41558bce 0x2f0a44dc247080e 0xdfc09b4b9985fe 0x307e6cf853486ff)) (q (w 0x277454a80e30f59 0xb1c10d886d051a 0x222c34e82d5055a 0x194c0cc816902da) (w 0x23ec4fa8b810c96 0x5a6123807310be 0x5a20b6c3b309bd 0x38920b4c37f0532))) (q (q (w 0x39c03482cb0c52 0x228c07c80ff0c26 0x1aec38086f50caa 0xfdc3f6889f098e) (w 0x12346f2437f8fca 0xeac1bf4a9588f6 0x14ec6db809d0af2 0x13bc05d81690fd2)) (q (w 0x226c3fa4169826e 0x1fc43eb853b1a42 0x4dc05d81690ffe 0x5a673984c6826f) (w 0xdfe06783cd11e1 0x131c43ac87501f1 0x367e01983f49913 0xaaa6efc2f70232)))) (q (q (q (w 0x16fc30d42ab8942 0x38360d881f69c0f 0x23760fa88dd05a9 0x386646e80690c51) (w 0x1f9476281f90fda 0x1a7c32a80ff1662 0x39c07285c50e92 0x16fc14c80e31252)) (q (w 0x2cc43eb4e23826e 0x3e409b8e231c73 0x4dc2e287490caa 0x388e1658e58826f) (w 0x4a2723c9291d89 0x2aa72bc07f01aa 0x4d608581351a8a 0x2540a44e638242))) (q (q (w 0xe2c0584e6d896e 0xfba739c0950292 0xf2c4738c6d01b6 0x14fc6814e7d8bce) (w 0x340e05d83f7104a 0x21ca74fc4f105f9 0x3a7c2fb85fb1be6 0x3ac22fbc49101c6)) (q (w 0x19544a74e9f89e2 0x17de22685f701f2 0x21b43088d170ecd 0x235466c82c7052a) (w 0x176c2da81ab01c6 0x222c4518d26929f 0x13c443680f90c96 0x36343008e9f129e)))))))) (q (q (q (q (q (q (q (w 0x8340cb494f8356 0x39020edc1db1ad2 0x180c14381db0412 0x16c42dc816509de) (w 0x14fc14a8df31402 0x253a0edc1ab07ee 0x340c2fb81db0c36 0x33840ee41db826e)) (q (w 0x253e11381f68bef 0x1ee47298cf31c81 0xa1c16386b50ef2 0x28fc50080e30b72) (w 0x76c421853f052a 0x76e09b81ab07ee 0x38c1d584a11911 0x1fd414a8a3f1006))) (q (q (w 0x4dc0d581db0ffe 0x19543808d2483b7 0x322630a84f0947f 0x14cc3a68e8d1495) (w 0x6ac3008d8d0b6a 0x1a44c44cf38906 0x1d7430886290ed2 0x217c2ed88d5058e)) (q (w 0x340e0d58d189313 0x340a68bc3a70b2d 0x6ac00580d50dd2 0x3fc1748a628dd3) (w 0x18a42ad806902ea 0x217c4c4875d10e6 0xebc6b186508ebb 0x1f4c3c087b70496)))) (q (q (q (w 0x16e44398de30ab6 0xadc3ce87cd0b62 0x33840f388409313 0x1d3454383151496) (w 0x1ba440989890a66 0x26c3ce814f1306 0x120c3ff81ab056e 0x235c439409b9912)) (q (w 0x340c06a85b109de 0x1e740788e67029e 0x32243ff82b70136 0x322441283f70906) (w 0x2fc4299409b8176 0x4240438c528dd3 0x18a409181291c4a 0x1942420c01f01aa))) (q (q (w 0x1bc1d789899cd2 0x1f4c5344a638f6e 0x12641fe8a630f02 0x2104409875d0f9a) (w 0x217c0d580e501ce 0x213c43684830f9a 0x1e744c1814f0a7a 0x2ec6448825056e)) (q (w 0x21c72088d48ebb 0x35446b81290c06 0x18a46a186ba9083 0x15d45028e7906a6) (w 0xa3c43982530ab6 0x1f3442f8e4111aa 0xad442780bb104a 0x23c0504575855a))))) (q (q (q (q (w 0x92c03786b5075e 0x18ec2ba87d30f02 0x18f4397869d11ba 0x194432988f5070e) (w 0x217c07c864d0c96 0xec15b879d056a 0x260c3ae88411026 0x6ac15b879d029e)) (q (w 0x21b441284830f9a 0x23e05d8c890a7a 0x4a430180311a45 0x120c0a780d511ae) (w 0x23c73382fd0aeb 0x2ec644853d104a 0x18ee06a8934811f 0x32243ff808f0135))) (q (q (w 0x38c2047c13703b6 0xf144408b6f0596 0x25445b18d490b4a 0x231c39e88a30942) (w 0x206c41485c50e8e 0x26e05d88210fe2 0x12443c989f70f41 0x26d446a41db889a)) (q (w 0x14cc3a68a4b0462 0x6ac0ed86011b1a 0x1d1c46387490caa 0x17140d5809b056e) (w 0x1d762508c148137 0x26e04d87f51006 0x210627781870231 0x4dc0478e070135)))) (q (q (q (w 0x120c245878e8137 0x208470c882890e7 0x4fc2d886ce926b 0x82c10681250c06) (w 0xb5411b81dd032e 0xa3c74782c70aea 0x17da4a8c14f0356 0x9ac3a681670726)) (q (w 0x6ac12985b9112a 0x8c39884fe8bef 0x1e8446e86290042 0x3a3c4a887950f32) (w 0x17c2fb8873126a 0x38c07280e7056a 0x220c05d80f901fe 0x1a7c32a82b70e7e))) (q (q (w 0x17de2e287490c6a 0x13fc27e835d1a85 0x16ac13489751cb2 0x34fc57247318b4e) (w 0x27742c18e791ab6 0x1cc45028db1133a 0x39c07282b5055a 0x18d43bd877f126b)) (q (w 0x228c39f88830e92 0x17143a2872f0e7a 0x2cc2d886e892a3 0x774106820b0c06) (w 0x1d32374c24f0356 0x333a4bac2dd05b2 0x25d41408e4102fe 0x24d2543c0f101d6)))))) (q (q (q (q (q (w 0x1cfc44187490c6a 0x1d14397873d1146 0x36446a94ae58b8a 0x1c1c3e9877098a7) (w 0xb1c72085750fde 0x1ea40d5828f1d1e 0xdac66b4c899306 0x180c36784cd113a)) (q (w 0x32242da85b90b76 0x1ba2367c14f0906 0x39043f7877102a2 0x6ac1478e8d058e) (w 0x39f408a46e98f52 0x22a426784db0296 0x1d3452582d10466 0x16e41308263112a))) (q (q (w 0x17c37484830356 0x26e467986cf01fe 0x120c2e287490caa 0x45605d85f70fe2) (w 0x133e13582550e61 0x26c09b8115011d 0xc9c1718d728137 0x39c1fe8069133a)) (q (w 0x305407c80ff01ca 0x206c40e81158756 0x2d0417d44db9042 0x18042d983ed18da) (w 0x17de2df81db0c36 0x1fec3fa81150fed 0x45415b85f6822b 0x2ec1fb842909b6)))) (q (q (q (w 0x26143a486550b7e 0x4562e08747118e 0x75c04188570249 0xa3c1458e4103aa) (w 0x4f405544db8356 0x4940858d4509be 0x38bc06f807700fe 0x4f60a785b504c6)) (q (w 0x49403f814f0269 0x3ec372805f00fe 0x136c07180f101d6 0x1edc0a78775027a) (w 0x14f43d884270f1e 0x25443c2413590e6 0x202c18a8016827b 0x17de3008ed30bce))) (q (q (w 0x16f409d852500b9 0x235c10783e3024a 0x5a1f1c14f1a62 0x202c10883150112) (w 0x189a044c5e70bea 0x4041348629077a 0xbec0928e2519ae 0x156c2b9820f1cf2)) (q (w 0x17dc0448d3107c6 0xec26780fb0042 0x1c243c2877f027a 0x260c26d85750ef6) (w 0x220c3a3853d029e 0x1cbc39e88a30e7e 0x18d415b88730e8a 0x7441678e8d0176))))) (q (q (q (q (w 0x7e414581d703aa 0xa3c16387b71c82 0x17043a486550356 0x8f42c182228113) (w 0x74657280f88203 0x2243cc87a10f2a 0xadc29e828f058e 0x6ac2e087490caa)) (q (w 0x93c72880fa8113 0xb1c13c8e4115ca 0x2442c7852c8447 0x88c73688a90126) (w 0x1e543db876b02a2 0x6ac1fb87990f42 0x2bc09e42238b72 0x335c09d80fb09b2))) (q (q (w 0x76417d812500be 0x39041048573041e 0x53c2dd82c704f2 0x13644068a68827b) (w 0x2b820ecc14f099a 0x1c2404c8055045a 0x7540eb81d90292 0x6ac1fb813d051a)) (q (w 0x13340a782630b72 0x16ec29e8c0119ae 0x180411185750f6e 0x16d413581670c06) (w 0x21cc29e808904a6 0x1d2432a8635056e 0x742044c0bb0b82 0x1f543de828f058e)))) (q (q (q (w 0x6ac04481630f8e 0x17043a486550a7a 0x16fc1fb8135136a 0x17043a48655056e) (w 0x22605d808f026e 0x1f4c66b84cd14d1 0x34c430087071802 0x54424187a90aea)) (q (w 0x136c2da85bb1306 0x54424187a90a7a 0x3ac31d8706826b 0x4d6241813501e2) (w 0xabc15d8de105a9 0x38c34f828f058e 0x19fa09ec65501f2 0x4020e8c2af0576))) (q (q (w 0x68415d81d103ea 0x18a431c8661011a 0x39407380690c42 0x4d43c580f901fe) (w 0x200c3db83870ee2 0x2ec04487f10ff6 0x242439e81b90a2a 0x4dc2e087490caa)) (q (w 0x4dc29e8115011e 0x345a044c08f0136 0x23e69f833d0abe 0x5d450282e911d5) (w 0xf1469686be8137 0xbea08ac4010f5a 0x8c27f413586c2 0x23740f18e24826f))))))) (q (q (q (q (q (q (w 0x1a0c1d38dc083ab 0x37fa0ecc3fd094a 0x392c29c422380ea 0x220417f8579058e) (w 0x228c200840511a2 0x33c383422d9116 0xca6067832887c7 0x1f9a200c3b319bd)) (q (w 0x6c16b44cf8756 0xbdc1788351002e 0x6c16d83f289b7 0xd4400b8011178a) (w 0x14b607589748a4b 0x4a403f81070dc9 0x38c52b45f78246 0x19d407e82d5144a))) (q (q (w 0x1db2310c69f0caa 0x4aa313c6150846 0x4ae12382bb055e 0x385a31dc57303ed) (w 0x1a6c2cc46cf889a 0x159c6da46e98c16 0x9041d385a10b3e 0x5346f842418d7e)) (q (w 0x131c57e8b5a8e13 0x10c31947319a92 0x18ce1838065080a 0xffa3b5c46111bd) (w 0x92c3b7480b94da 0x2354300480d848e 0x14e41cc805c90af 0x202c30948a9862a)))) (q (q (q (w 0x244055480b9102 0x235e17d8cd691a3 0xfb246ec3cb07dd 0x254623d88eb8796) (w 0x39cc0a084450291 0xfac28844458126 0xb6c06d83f287d7 0xd4400d8011002e)) (q (w 0x3fa502c56d09b6 0xf9428949899312 0x16d456a85fe94db 0x16cc1f64ae184ee) (w 0x11ec2468d6095cb 0x120c63688d696b7 0x6cc18a853891af 0x2f406d41b38b12))) (q (q (w 0x235e2d988d6978b 0x3004644c5b319ad 0x364679cc590c02 0x345e1238dd49a07) (w 0x235a681c4831a05 0x191624186010c8a 0x25462f38ac112a1 0x316430085051911)) (q (w 0x32cc66b4ac18906 0x281624184db140a 0x3b1c00b835105b5 0x335c1bf85550b66) (w 0x281624184db140a 0x31662118ac11a41 0x32261d284610991 0x319a11cc23905a9))))) (q (q (q (q (w 0x1aec6c34cb38376 0x19540e88d19909a 0x8e2691c5c50e92 0xc144d842398596) (w 0x2a842bd8cb29a4b 0x1cf4489873f1106 0x133a659c7450e5e 0x227c60a44cf8ab6)) (q (w 0x1f3c3d04d2787ee 0x1ce4341880303a2 0x166442983a90442 0x37d4302855b0fce) (w 0x36c407c4d31848e 0x237c10d81bd02e2 0x1d2433a865515c6 0x127c24d83a9048e))) (q (q (w 0x17243a2872f1bea 0x237c11085989ac7 0xaec6b18d878e46 0x1d143978df50bde) (w 0x127c14e82470b92 0x13243d083a90936 0x126c698844d0922 0x91c16a8c15093e)) (q (w 0x231c3a4869f0e7e 0x17243a2872f0e8e 0x2bf43414d279a4e 0x349a095cd490256) (w 0x169472a4d278eba 0x16946254d319462 0x6d4143434b8696 0x2b9657286009897)))) (q (q (q (w 0x361a5decbbd0f51 0x132424f849b0752 0x7926b1c44d098a 0x18142ad85990442) (w 0x13cc2f782bb1ac6 0x1a7c16a829d1bea 0x1d1439782470e92 0x358e2e48747118e)) (q (w 0x200c10982b503c9 0x76c3d087cf14fa 0xb5414e87d51ac6 0x1d1c46387490d3e) (w 0x1d143978df5048e 0x1d7469387ed0b92 0xd64160872283b7 0x15ec5508d3f0b3e))) (q (q (w 0x1d14397873d1146 0x22441e42c18b86 0x211a160c2c11a4f 0x3b243a24d6383b6) (w 0x1c140d985c9107a 0x34406c8b031ac2 0x156c2b7856d0bce 0x18143008d8d0f86)) (q (w 0x124439c41b38f72 0x1cfc3ef82b70f26 0x348a3e1c1db0b86 0x39e42cc82d50c16) (w 0x358c41f86050ab6 0x1d2434f87df048e 0x1e4c2e187450e5e 0x20ec3e187f50f9e)))))) (q (q (q (q (q (w 0x12943744b0383b6 0x8e416a8d23055e 0x1e4c5818b5b06ea 0x1cbc3e187f50f9e) (w 0x170c3a487450d3e 0x91c6b1883f1076 0x349a374c1db0fbe 0x91c6b1855b1542)) (q (w 0x1d1439782670fbe 0xb023e1c1db0b86 0x1f0c3028b5b06ea 0x91c6b185ef04ce) (w 0x1ba427981db0fbe 0x7443058d188583 0x1cbc16a82390b32 0x1d243a2869f0caa))) (q (q (w 0x91c41f855b0b92 0x394c33a88609607 0x63c2e487491c82 0x16d41f581670316) (w 0x6cc58185ff0b62 0x358c3dc82c10fea 0x1ba40ed87df048e 0x18143e187f48367)) (q (w 0x6cc3c984910f9e 0x12fc0d9ce0703b6 0x2cb4567812883b7 0xfae6a684708583) (w 0x1ae03582e91441 0x22aa374c0671b61 0x131a3e1c57d0616 0x1f2e451888b0f96)))) (q (q (q (w 0x200a430cb6110cd 0x2b3e0b3816f1736 0x144428984ef0a89 0x70c16f855b02ce) (w 0x9240388a8f0b42 0x2a3e30e86a280e3 0xc142d48e210809 0x15ec69f4b0390e2)) (q (w 0x15346478854965b 0xc9c01182ee96b7 0x3a5465a4b9b865a 0x13ac2bf832d16ca) (w 0xeac1828c8f155a 0x2e6c3528d729a33 0x261437e832706b6 0xfaa691c5c10e8e))) (q (q (w 0x2c82693c59706be 0x349c2644b218756 0x1d143978747118e 0xc1468c8d229a4f) (w 0xfe428d4d198756 0x2c6c28543f98b52 0x26144638d189a47 0x1cf43a388831226)) (q (w 0x34c268cc5c90e7e 0x5d409b4d319146 0x346460a413781fe 0x5d605d81db0372) (w 0x5d42a6854f190d 0x5d62e4873d1226 0x22460a84a110ba 0x35360758e4e9a33))))) (q (q (q (q (w 0x18026b1ce411c25 0x38c2cd885d0556 0x1314226861b16ce 0x1cf43a388a3118e) (w 0x5d425f85bf0b92 0xaae0ed8d190522 0x128442e8d4d0b35 0x34640ed84470556)) (q (w 0x34c439e417582ea 0xd941b0850a83b7 0x384c71442ab876e 0x6a45ba825c9a33) (w 0x2dd62238291034a 0x742698c2b71005 0x43c5ca4d878c52 0x5ac1748c071282))) (q (q (w 0x13ac6948aad16b6 0x39c5474b5b86aa 0x2d6c5a580fd05de 0x3074692899306aa) (w 0x19d432a830500e6 0x228c489888b0e92 0x17243a389850e7a 0xba4157894096b7)) (q (w 0x1e844298aad02d6 0x2d6c0398c1d1a4a 0x222c3a486750176 0x1d1c4c2873d1226) (w 0x2c443f64b5b8b92 0x2b3c0e14b958fc2 0x19d4429807316b6 0x1d143978df50e92)))) (q (q (q (w 0x1cf44898b95048e 0x3752567c3050b92 0x34fc1ac87230406 0x39fc1c38aa11982) (w 0x2e541238acf0af6 0x19d448988a30e5e 0x17243a4873d0e8a 0x19e2567c5ef060a)) (q (w 0x1984550859f06b2 0xb2c6ac819f0486 0x168c02188970592 0x321c51485211a7e) (w 0x1f943f683870af6 0x2d6e4518913060a 0xe9c0ce802513f1 0x27e64c98a250386))) (q (q (w 0xc1460e80731a4a 0x26143978b5b048e 0x1d1c3a286751116 0x2ec2e487490e7a) (w 0x742567cacf09e6 0x15b428941d983b2 0x12dc25884db1c2a 0x2b3c59887e296b7)) (q (w 0x2e56078828e959f 0x1c1448180d104b9 0xa442238e131ca6 0x323a382c7b91cb6) (w 0x1a45d749038c16 0x198415a8642975f 0x1cf444589131606 0xc342024b038b92))))))))) (q (q (q (q (q (q (q (q (w 0xf1c6714c0781ce 0xc1460e8da699c7 0x347a6c6c4eb1a53 0x301c20183c51a5a) (w 0x347e0ba80e7061a 0x1f0c68f81371b19 0x220c3a486550372 0x244c275888b0e7e)) (q (w 0x4de56785c90e7a 0x3440be8d630de5 0xa442238b55059a 0x2b3c09b87d51006) (w 0x244c73f413790a6 0x2a8268fc5c90e7a 0x235463e855b05a6 0xca437081a901e2))) (q (q (w 0x17243a2872f0aea 0xadc3ca814f0906 0x2b3c09b8d1f1076 0x28a26c6c2c702ea) (w 0x36ea186c0e7061a 0x15ec45189131b1a 0x36362e4873d026e 0x2dd472d8d190519)) (q (w 0x36343fb8bf5088e 0x6e409b8d1f0f7a 0x76c2e04137959e 0x19e42b38aa083b7) (w 0x67c6ac86610486 0xe1c51485210086 0x15ec69f8913060a 0x1d0416582c91146)))) (q (q (q (w 0x244c643854f0b82 0x228c6dd45678af6 0x159c3a0c57b1226 0x5d442381b90acf) (w 0x29a25bac5c90e7a 0x1e1407185a91bb6 0x222c65d8a29190e 0x34663ea83051226)) (q (w 0x15bc12780830421 0x32ec68c87850302 0xcb43328cb49a33 0x341425583a70de2) (w 0x34ac2d483c50a3e 0x282332c30514f6 0x22c125806f075e 0x390453481490f0a))) (q (q (w 0x1a45e1408b8faa 0x27742d8899d0a22 0x7e40c0856f15de 0x2c0c24c808b03ce) (w 0x199407180e7055a 0x53c68c857f0afa 0x30743d088670faa 0x2dd42418175060a)) (q (w 0x244c44587490c7e 0x1cbc3a389850e7a 0x6e415b85c90e8a 0x1cf2045c137159e) (w 0x39e22bfc5c90ace 0x78e0f1823d1162 0x2b3c0dc857f0115 0x159c71f88028117))))) (q (q (q (q (w 0x6e42e4873d0116 0x2174045cacf026e 0x1f4c24c8a68826f 0x1edc04d877d022a) (w 0x15d4194870301e2 0x220c31a84830f82 0x1e5c1c3814f0e7e 0x19544458855056e)) (q (w 0x2b3c0ba883d0e92 0x21242e0873d026e 0x26c75441158116 0x39c0728935056a) (w 0x1cfc4418635022a 0x4dc42a87450e5e 0x17043a4873d1146 0x1c0a04dc08b1092))) (q (q (w 0xb34068817d1ac6 0x111c14889c304ba 0x1fe407c87c101c6 0x1d2432a809b022b) (w 0x26e0458acf0b82 0x233411a83b30b15 0x6941688093049a 0x7dc3e98702826f)) (q (w 0x17a419482359cae 0x1df402f813715de 0x120c3e087b701f6 0x73c5ad4567829e) (w 0x4dc4e18a6903ae 0x4de0a787c103ce 0x4dc57785e90469 0x38c4c187b70efa)))) (q (q (q (w 0x53c24187c10ace 0x20f456782b70f2e 0x1d2432a809b02ea 0x195408a808b0b92) (w 0x22c56785c90e92 0x6ca04dc0890117 0x45604d81750e0a 0x4de3018ad504e9)) (q (w 0x27f20bacc351d19 0x12605980af0092 0x91c0398b450385 0x1d2433a809b0fda) (w 0x285c31441b38b92 0x7441658dca839f 0x3e407380e5039e 0x2cc43f288170f12))) (q (q (w 0x195434f809b0366 0x45608a85c90e92 0x73c12d81b50279 0x1e2401d80f901ca) (w 0x35c32a87e51876 0x22c08a8b31027b 0x4562e487490136 0x3e20d9c1b51729)) (q (w 0x17243a4865518ba 0x45608a809b0116 0x73e0c782f70a21 0xb6a0bac25b02e9) (w 0x258461a88e7170e 0x96c0fb85e9059e 0x22c08a84ef02ea 0x17243a486751a2e)))))) (q (q (q (q (q (w 0x2c040b3818b031e 0x1d220bac1150136 0x5d459885c9027a 0x1e92045c08b0136) (w 0x26a045c08b1662 0x22e08a808b1c7e 0x227c04dc34b0fd9 0x4561fb87df0fc6)) (q (w 0x4f644589131a51 0x131c03180690dea 0x21720bac305127a 0x454767884900c2) (w 0x39fc38a81c280c3 0x75e0b78073048e 0x20f441d87df108e 0x36b4401406180c2))) (q (q (w 0x18603087f90fea 0x21b211ac4bf1b6d 0x70c33589131622 0x22c427816f048e) (w 0x8d46728073060a 0x21b211ac08b0176 0x185442787e903ae 0x1840458543046a)) (q (w 0x159e2a18d20846b 0x184045823510b2 0x8d42b387fe846b 0x24f2030c08b00c2) (w 0x1fa41d580731d62 0x26bc182808b1086 0x8d630d80610a86 0x261411c81d901f9)))) (q (q (q (w 0x1c743c9869f0caa 0xd2c18085090e3e 0x20ec42382931cfe 0x4540398ecf107e) (w 0x217208ac061046a 0x45441e87e31942 0x244c48182d4822b 0x76635c86af0d3e)) (q (w 0x1e044c9815119a1 0xd2c62a849903b2 0x2164182824710da 0x120c045884f0fd2) (w 0x340c3b641d9822a 0x45403081d90846 0x7d4557860e80c3 0xe842ad85610d06))) (q (q (w 0x33042cc8d3f074e 0x244c38d87290eca 0x21b4123857b1cfe 0x217c42787e910b2) (w 0x45424180610c2a 0x45604480618116 0x10ea0ecca3f01f9 0x1a6c1e3810308a6)) (q (w 0x1ac3f3899d0c12 0x1cbc4ee82d50c66 0xabc34f888b1272 0x1be437d85830576) (w 0x131c0b487010dea 0x91c32b84a10756 0x1e743e780888207 0x213c42f886d0206))))) (q (q (q (q (w 0x1fa442180610116 0x222081c61b0116 0x1cc0ec423584ce 0x91c27c8a2083b3) (w 0x1cbc07087510756 0x114e2268adc8877 0x2d7c24683e715c1 0x45414985d715ba)) (q (w 0x27ec72941158206 0x96c5e782c70512 0x91c04480730526 0x13e608180610fbe) (w 0x34461d81d90de5 0x56c071892b13f6 0x224149825b0512 0x31f41b5813683b3))) (q (q (w 0x2c2c1fa85b30b76 0x124406b85090b9e 0x18416381d8826f 0x1cc1238bce83b3) (w 0x338c11e8d868a13 0x1bd434f888b05aa 0x131c03180690e02 0x1e2444f83ab173e)) (q (w 0xa4c1fb85090fca 0x22409b81d904b6 0x40c08a84f900c2 0x189c68180888207) (w 0x40c03086150846 0x21e46258a488207 0x45612d8bcf058e 0x59c73380d91601)))) (q (q (q (w 0x3f432887510386 0x289209bc7e901c6 0x194c3a8869d11de 0x23ec0ecc2470ca2) (w 0x91c039825b026e 0x40c044808b0fd2 0x1cbc6fa406180c2 0x4de3f285c90e8a)) (q (w 0xb9461485ad11f9 0x334c14644f982de 0x159e49685c28a13 0x2c822bac0d9152d) (w 0x6c362457f8e5e 0x1fea2c5c0170022 0x15fc3a246278572 0x18ce42f857f8b8a))) (q (q (w 0x19961e4841d0825 0x36e416384990c25 0x265420d46f1851a 0xc9428d88550622) (w 0xf6c2cb83bd063e 0x230c489872f07c2 0x1cfc39e87450caa 0x15342a585c70e92)) (q (w 0xadc3fd47058a9e 0x1c1442f84211686 0x113410f84831042 0x306c42f421f897e) (w 0x13842718421073a 0x1c162a6854b043e 0xb1c3bf80f51cd9 0x228c397860f1976))))))) (q (q (q (q (q (q (w 0x217c2e0873d0e8a 0x15342a887050c2a 0x10645f787348e0b 0x1cc12383890b32) (w 0x199c10f87e509ba 0x15342a584210c2a 0x32ec0a8877e843f 0x15342e087450e5e)) (q (w 0x219c382821f10be 0x3abc147421f9062 0x38fc12d80f50fca 0x212c15c82d30ff6) (w 0x2152382c2c71722 0x199417f83110a36 0x228c30787051042 0x1cf433a88831226))) (q (q (w 0x15442e087490e7e 0x1c16431854f0a9a 0xae40b386890ff5 0x166439a86750386) (w 0x152c3f28073048e 0x205436247158a9a 0xa5412d88e10edb 0x359443187150c4e)) (q (w 0xc446e346278842 0x1c14313885e8e2b 0x87e4188867043e 0x1f9428780731675) (w 0x148c42a81ab0a56 0xbfc2dd828f0332 0x153c2a68419082a 0x1cc16981c08a47)))) (q (q (q (w 0x36cc14787e50332 0x1fec07a82c704b6 0x22bc3a486750572 0x219c418854d0b8a) (w 0x20c4313885f10c6 0x166c18e841a8c4f 0x96c47080ef07a2 0xa44470876d0522)) (q (w 0x121c2c5470584b6 0x1c1409b476d88ee 0xb9c01e8008826f 0x11bc1f080f901fe) (w 0x94c2d782b70786 0x230c2f7854f066a 0x12a437786a10e7e 0xcec3a486550aa2))) (q (q (w 0x1cf445188610672 0x3d454088210b8a 0x87c31381370ff6 0xa3a09bc4bf1062) (w 0x37d43f281371cca 0x228c397860f058e 0x171439e87451226 0x219c2a6855101ea)) (q (w 0x387c2c541379062 0x105466685b30b17 0x16cc1e7858a8d43 0xbfc039812e8b17) (w 0x1a84071858b0826 0xa5426e87e5073a 0x217c6ae84210c2a 0x87c313876d026e))))) (q (q (q (q (w 0x4de41884b51062 0x87e07780f70d89 0x183c16380f50511 0x37722c5c54d0aa2) (w 0x2a641458a750a82 0x96c149841f1446 0x2f0c29146278c66 0x1f942db82ff00e6)) (q (w 0xb1c14884150832 0x2184307858b0932 0x19d448988a3130a 0x17143a4873d0e8e) (w 0x15342a8885f0856 0x148e41f862704b6 0x148c4598c6f0d11 0x2a9a291c0f50f8e))) (q (q (w 0x25b4410879905ca 0x96c071821f100a 0x287c2c5421f8522 0xa2c42a8199153e) (w 0x1f94148821f19b2 0x1534291884b0312 0x87e418883f04b6 0x20fa291c3bd0835)) (q (w 0x1f922bfc1370afe 0x76407f458b9d96 0x3d420d85bb0c4f 0x1f94039858b0932) (w 0x1d8c38c8e648b17 0xa2414582c70c1e 0x18ce14a854d0aa2 0x34ec42a853f0e99)))) (q (q (q (w 0x16ec20d84990756 0x3d42a886330b72 0x1a861d58d3a8c67 0x162e42f86330b15) (w 0x26fc37d872f1a71 0xcec19a833912f6 0x183219ac3ab0a9a 0x152c5f143398a82)) (q (w 0x270c19c433b8a9e 0x101c3f24339852a 0x1e6419d884b0672 0xeac19a844d08ba) (w 0x57441082b910c6 0x1fec3e3849901ea 0x278c590433585fe 0x162c19a83ab098e))) (q (q (w 0x91c528433590be 0x153624c8dc68677 0x20fc10f857f0669 0x4de4188867026e) (w 0x5b210fc55d19cd 0xd241dc416d896e 0x13840a884dd0686 0x1bc3e2433588ee)) (q (w 0x3f45e8832c8a9f 0x1d243a38655130a 0x162e23b81548aff 0x1fda306c2b70f1d) (w 0x1fca319c9b318ca 0x1b92382c7f10176 0x32c23b6c08b0176 0x281425986651aca)))))) (q (q (q (q (q (w 0x1dfe1e4841d09ea 0x2d62402c88316b1 0x82c674481785ca 0x156c31648618a1a) (w 0x230c441860507ba 0x220c39c86328c5b 0x58470648e19186 0x1ec2477c4ef0a72)) (q (w 0x23f63da88fb8176 0x240e5ce80bb19bd 0x24b61c480170639 0x6c1a882d71a69) (w 0xed46a28cdf002e 0x26562598c80926b 0x2e5a4dfc4af0669 0x3bc16b49e380e6))) (q (q (w 0x399c14749fd81ee 0xac46a14a1784b6 0xf45a84a1f857a 0x28fe60780f901fe) (w 0x772524c61b0c09 0x7760c3850f0056 0x2946277853b0a61 0x220c38c81bb09f9)) (q (w 0x15ec45a87610ec6 0x6ee2ae84eb1ba2 0x136c53dc48107d9 0x2abe228833c954f) (w 0xf6c01e8023127d 0x2b3e07c80ff07c2 0x3f401f80410a3d 0x35c474403f96d6)))) (q (q (q (w 0xf441318af291d3 0x2b862dd841295ab 0x2bce16c82db0825 0x15aa038c3af00e1) (w 0x2ba22b5c3850e4a 0x14ec28743a98752 0x2c0e15c882695d3 0x354259dc033167d)) (q (w 0x79c0d887270462 0x188e18286228e4f 0x26f25a2c0891605 0xa1a4dec0730876) (w 0x2f3c16388b30ce2 0x1fc412d8293048e 0x1b92338c073056e 0xa4c0ad881511c6))) (q (q (w 0x2d143f84b5184b6 0x238c4ab86e4968b 0xa4c5a88e4110ee 0x19c43c78b4504b6) (w 0x21dc37246718f62 0xa2c72080f101d6 0x2d1612d87b1050e 0x1c7c33a82931716)) (q (w 0xa4c5a28199155a 0x207c0eb87f1177e 0x20a440e81b90ce2 0xa5429f8cce83af) (w 0xcf45fc810e8ce3 0x1b7460e8d2b1a5a 0x1c74252864b0e16 0x39fc6268a611452))))) (q (q (q (q (w 0x38c410801f1506 0x2d1640f830509d6 0x20745a280f10dc9 0x1dc3724b459052) (w 0x1ad43ba80f1150e 0x28042dc8287058e 0x38c5a2853f0356 0x1f6c14a83f70f62)) (q (w 0x18c08746b583ae 0x34b419e80fd00d2 0x1c2c36e8c1d1a56 0x28a438e84a50c96) (w 0x2a0c73f8c4d14c2 0x207c18284eb1042 0x2986253808e81fb 0x1d945d7834b021e))) (q (q (w 0x244c38d89850e52 0x39c5418e7f0e3a 0x207c18280fd01ca 0x207441086b51be6) (w 0x43e0eb87db1052 0x20845418d5b011d 0x244c38d87290eca 0xa2c1638199155a)) (q (w 0x98c14a80eb0512 0x1f6c414881d0a2a 0x37ca35ac10f03ae 0x26145d74a8781d6) (w 0x39fc6d88aad8e3a 0x3f640f830501fa 0x36c45a2caad1c41 0x2d46334830509d6)))) (q (q (q (w 0x2a1c40f80fd0d69 0x20a40eb87db021e 0x22c40d40fd903a 0x364c3eb410f8176) (w 0x23ca0ebc7f11366 0x14d235ac4f90b52 0x1c12543c16102ca 0x23f25adc7f30116)) (q (w 0x1c0a47ecad11aba 0x58429c4b5f8af6 0x91c3634b6b82ca 0x2e1e1da8cb896eb) (w 0x5940b080151a29 0x2e561ad8dec9723 0x24fa154c2a90951 0xed426f4b9780ca))) (q (q (w 0x2f0e2b68510977f 0xf6a1a8c3cf06a1 0x12645ff4bcf8786 0x2f8e1c4831c97a3) (w 0x15ec6c48c171451 0xae45de4bef9146 0x5940af8a1497f3 0x2ffe65f82d4942b)) (q (w 0x1f52607c24713a2 0x1f1c1504c178c16 0x165c121835f0faa 0x30541d58c171a0e) (w 0x17243a2872f1c2e 0x5400c800f1026 0x17c459288de982f 0x10bc3e382b108be)))))))) (q (q (q (q (q (q (w 0x8f412187450e5e 0x17243a4869f05aa 0x389416687a8964b 0xb363e3815f0d06) (w 0x1f5260dc4a30fa9 0xbfc2bc8b6b16be 0x118422c8b951a4e 0x1e945928c1b059a)) (q (w 0x261416a8247047a 0x1d243a3842f0d3e 0x642e48c151c2e 0xeac3e38015001e) (w 0xc441a88bda859b 0x5400780190a72 0x32521a8c16502c2 0x24a414a846196ea))) (q (q (w 0x54007801901ea 0x2d7e25087d4964b 0x1c0c3ea857b1649 0xb343e68b5f0dfe) (w 0x2c9600a8019001e 0x14fc17f8c0f0d8d 0x3c00c85330a72 0x2d7e0b28161002a)) (q (w 0x3c00c853f08c1 0x292c5434461802a 0x2c945af857908c2 0x118616687cd03da) (w 0x2d7c2bc86130fa9 0x1c0c61687d4964b 0x131c37a88a3164a 0x54007801908c2)))) (q (q (q (w 0xb3616687cd0756 0xb1c0b081631719 0x1b82592c2cd08c3 0x39ac29d86c7137a) (w 0x643e08b251722 0x5940b08015001e 0x3822592c2cd182e 0xc1420387a5052a)) (q (w 0x2c941668c17058e 0x2c9423086fe964b 0xb3400a8019001e 0x40e08188fa859b) (w 0x21fa47dc0db07e1 0x2f5a43fc2e10ac6 0x91c5c04b2588a2 0x14ec7378a3496bf))) (q (q (w 0x2dd6525853496d7 0x7b40b281611ce1 0x2f6e15c870697af 0x293435885a91b41) (w 0x743d882e51362 0x57c0b182bf04ea 0xae43d48073002a 0x2ffc4d84a4d8aba)) (q (w 0x305e12382e517ff 0x305c3728b411a69 0x1f4430a835108c2 0x1b1c17f8527149a) (w 0x2dac3708bd70a7e 0x5940f682cd0f72 0x54007801902c2 0xef42268a0286a3))))) (q (q (q (q (w 0x104c26e87b101c6 0x2fc425986650832 0x108430a81ed0b1e 0x149e0b081650a72) (w 0xb343dc84211685 0x2fe2332c2b90f52 0x1f443328a038b9a 0x1ee45eb83510a4e)) (q (w 0x280c5434351859a 0x7b430a8a4b0fa2 0x1ea2293c2cd0f72 0x149c15c85d70526) (w 0x1f4473581028a4f 0x58400a8b6b0a4e 0xd443da81ed02ca 0x166457c872a83db))) (q (q (w 0x1b843e882e50aba 0x14ec05d83bf048e 0x39ac5c887b10d8e 0x5842bc81ed0846) (w 0x6416687b902ca 0xd443da8015001e 0x1b1c52687d083db 0x14fc17f86e10206)) (q (w 0x7b429985390a76 0x5940b083510f6a 0x40e00a800f0032 0x5963aa870f102d) (w 0x2f6c3e8829317f1 0x5400780190fa2 0xdb41b080b283db 0x185462c435185f2)))) (q (q (q (w 0xb343dc81ed0a4f 0x19962418cf28baf 0x7b430a800f0bae 0x175e16687b90846) (w 0xadc302848b0f0d 0x1f542bd89470ab6 0x18540818703048e 0x1c1c0f682cd0f72)) (q (w 0x5400780190dc2 0x251c14a87a4928f 0x7b416687b911fa 0x3c15b870691fb) (w 0x225a4a3c019002a 0x15ec230859911b6 0x18142ed87d50ab6 0x91c0818703117e))) (q (q (w 0x174c47e85410d8e 0x1ec405d86ff0842 0x3c00c86150bae 0x251c3c3848b002a) (w 0x2d0c0f682cd0f72 0x1ec405d86ff0842 0x640f686150bae 0xb343dc8015001e)) (q (w 0x2cc414887a48207 0x6400781031026 0x7b61338bbd002a 0x1f422ebc48511d1) (w 0x7b4383876d0572 0x6400781031026 0x10743324787802a 0x3c0f68bda917f)))))) (q (q (q (w 0x3a82474c0150032 0x168c2d2843716a6 0x314c3818897185a 0x2a0414782990f62) (w 0xadc07a84611252 0x230c3e3816102c6 0x1cf445189130e7e 0x7b438387d50b86)) (q (w 0x12d4081881311d2 0x1e1c37f82cd0f72 0x58e00a8019001e 0x34b44408e0f0cf9) (w 0xb9447983e10782 0x3d42308a810f62 0x12d40b186e1056e 0x230c16687b90f8e))) (q (w 0x1cf4451873f1106 0x1bfc2e18747130a 0x7b438387d50f0e 0x3c081881311d2) (w 0xac0150032 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,846783026873813153361980653572),(3,1040433780048076967),(4,387322213545590788),(8,119860593524869),(10,163),(11,119860593524871),(13,119860593524883),(14,959366236432547868),(28,59243416400319521383055493),(31,13209129821303330324487),(36,62870636630570120693031052),(41,6494006103054195196039),(48,1139536064345866327),(53,1477236209624621061),(54,26391030824977),(56,911223011752837792167079780369),(61,11275468937),(62,1026939476591943827),(68,139103724535895),(69,139102516093015),(71,8276169015705756936495347660415054),(77,756661368556019752),(78,9187550532977523703905),(81,123709958054101),(93,16979255381),(99,126457663250575),(100,117661972979867),(112,3481929),(126,1121521665768611924),(128,15495837013156714299406),(130,4095641104608263618604),(135,1139533859148005463),(138,614088081740848397816393179144),(140,8560320698775009263749),(147,990878239818940556),(149,871548174962827122477841588253),(151,43985162911752),(152,761166616981053492),(154,125358352932996),(155,876630),(158,124825391345890241378566148),(170,140754468700379),(171,1139534415213011092),(172,1616862093402497118),(173,136901949825159),(174,1121518367436087446),(178,1715930838569099349),(180,495449291633590320),(181,1333121018059104264),(182,8302025743848468381841),(186,31133455853815995061370920),(187,10773132750418941878276),(188,10773348923201055662084),(189,10773348927599370608644),(196,1026920227353051177),(200,810742502202318980),(201,1026915284316102788),(202,1026919682362613892),(203,1026919682631049348),(207,1324083581899038726),(208,1324114368224616454),(209,1324114368627269638),(217,127006345150599),(219,1035923583082487942),(221,4686036001307275018281),(223,9224389968032534347963),(231,8707894651364685815941),(232,222108462727197),(234,1819630179841818677),(235,99140329878559292205432884),(236,154493330309161),(237,6788973842805157511255),(238,70126147164344535259332741),(241,911162256884100628022653730863),(242,4649056922773817245740),(245,37783433354955438108090450),(248,1697925787183595597),(249,1026923531727184040),(250,1819524075560099884),(251,102266259734690),(267,1720444884831576111),(271,4686036000207494955093),(273,7305671852795540676743),(278,1022608294704956338390071697430),(282,139103723774005),(284,175930383654953),(287,8120885333),(288,980559736975376149370164953129),(300,1787960941393371154),(302,828761848916811924),(335,1860053722890649659),(336,38387305919409498479910956),(339,124258908332187),(340,32040076422541273759072332),(341,8560320698775747829966),(352,564567156693340429261147971732),(363,887298196832829572),(364,896305396087570564),(365,950348591616016516),(366,124804368744580),(373,92915846799445),(380,116561924366468),(381,125358017388676),(382,136349911810101),(384,69824827482120),(390,1860047126156468231),(396,126458200178887),(397,18790817814),(398,126457663250566),(404,990909026748571795),(410,9445872500154973249752),(412,626472923960273100361683935382),(413,4058770141607283441705),(414,1837526928123871308),(416,923326993851793540),(418,1071983720075411495),(419,932334193106534532),(421,69825901346903),(422,986377388634980484),(423,572025879065829446),(424,64080337249461892902092932),(435,67707446749699107198189704),(440,15906668685),(443,202317387915335),(447,1139529467276009619),(448,68629144009654251201440942259461283910),(449,314473948358500805854194155564),(450,1842030525603495980),(451,227057674674255),(468,1657385142790660173),(472,53332488470545),(477,11275468809),(489,572025879065509936),(490,981902380739747986),(497,64381941429492603098791988),(501,307041169708493863709275947036),(508,13208364209366274596947),(512,68010121088617062100770900),(515,6510133289),(520,62870636653085369849487502),(537,15237452008780970213426),(538,186923352809557),(540,92369446150184),(541,1914085373479559176),(546,4543789646985258791548578461524104),(547,117110136447109),(553,77380587534759446472622173),(565,20771337607269895980078255156933017644),(598,38085074455495893823635532),(606,67707742001203571661652110),(615,202326045106217),(621,1031444175731146949),(630,213861857525859),(632,140754200354985),(634,1139534415213011077),(636,454917444138868777),(640,76473782494107422634033309),(644,8486430124843791220886),(651,7748497031952146794153034841309236),(657,999917328065019987),(658,68916889267328125742186644),(659,1139547610292166869),(662,70126220694607953547804804),(663,131404995559591),(676,115465624213971494951764030),(678,118761685827679),(679,991249),(681,15385147574503235821645),(682,8449599696438547423365),(683,1612380483202375750),(684,108205649932928860409086015),(691,3121273),(693,307042076882518952194490089516),(698,8449568153646822473861),(699,138554371571884),(703,13909844948905871671304),(709,140754468741339),(710,16040902830),(711,16040706222),(717,127005741097110),(727,1878068121400131634),(744,90712930852872),(747,1013428127954018461),(758,138555311210682),(763,544757696257672146404020109396),(766,1013428127954239645),(771,1022660578643478133876143570994),(774,116558702215221),(782,213856219611140),(783,2891784),(784,1950159796942741512),(785,463924094242054166),(786,1612356293946564646),(787,97866601537544),(788,222652312633348),(789,7748447747163028619411),(790,126039962567322489536028740),(791,2793513),(792,53332622753860),(793,107606942758591797379375156),(794,3547445),(795,12101501013750364815428),(797,9335119967121145446562),(798,3481873),(799,3547409),(800,1751958533056086060),(801,1769972931565568044),(802,77380587534781988810170577),(803,15938558890169411821616),(804,3350807),(807,180333128196166),(809,3514649),(810,3547417),(811,69824827482160),(813,3252517),(815,3350821),(817,3252519),(818,77380587534781988810170500),(819,140754200232105),(820,3350823),(823,3449129),(824,1121523312151003272),(825,2582850441485029261320),(826,3547433),(827,1751958535203831884),(828,1769972933713313868),(829,6493974569610130817159),(830,307041169819187842248950251548),(831,1819512527466643500),(832,66524010659876),(833,1824016129241759820),(834,218259904036963),(836,16711590052),(839,1126004372998078621),(840,279249567927812104),(841,1860056472005361702),(845,4021845121114304888878),(847,3547457),(848,572024229798355038),(850,3252549),(851,2662693),(854,3318087),(857,3023177),(858,1531279404347858985),(859,2941257),(861,6308945939),(862,626467786025566774630070681732),(863,1783483732595425356),(864,3318109),(865,563016480653541412),(866,80273342496875),(867,756685010740740136),(869,136349106503689),(870,3121493),(871,14832050273),(872,3514709),(874,2810153),(876,3449175),(877,138555109081141),(878,3514711),(879,10470015029),(880,1026900988382969956),(882,954843394345042004),(883,119688231353262817271185436),(884,1842020079101992969),(885,1134987379439861884),(888,945851479941218425294440882286),(889,80273342496894),(894,66526963794000),(895,963850593599782998),(897,1035908187637710950),(898,1139528367697461300),(899,810728206269186100),(900,8117351107838344331409),(902,563005485268828245),(903,3449189),(904,3481957),(906,1040453574210543823),(908,3449191),(909,3481959),(912,9187514498681872752846),(913,37480722248671019093557292),(915,1044962119492427926),(919,3481969),(920,119696643221691613122904093),(923,1860053722890649650),(924,126039962567322489535766569),(925,16912711733),(928,1860056472005304382),(929,9335065929974743187604),(933,131406002446487),(934,1044962122311188649),(936,3481897),(937,140754468700371),(942,69827109331031),(943,9445872497405791477908),(949,2150175606465544499997794957099037),(950,9334710100518767632471),(953,202318528946193),(959,5192923325414011220623215398650018),(966,7220787912409933663545093641322532),(973,2535563673064669888497507639869484),(977,1040449722765156487),(979,1837528577726980174),(981,1035926876180766772),(982,14648255077280829849604),(983,1035946675980648595),(985,14021128846212858519629),(987,2293777),(989,140754200363177),(991,15053020599040051159118),(993,1612345298226176079),(994,991240),(996,1035926878865449012),(997,124834577955048839111696463),(999,1153060607123431581),(1001,779215654804922503),(1004,125352781979717),(1011,202317387923497),(1015,8120680465),(1022,1612345298024652847),(1026,1878060425154437188),(1027,98966516506676),(1028,12080873597),(1029,7748727289405614060789395989651518),(1030,11275468849),(1031,972895731105456151),(1032,6493974569610130817105),(1033,1116972980930379896),(1034,101167217918085),(1035,1603340847884836949),(1041,202315508613165),(1049,193528878342224),(1056,8560329707623531487365),(1062,153937466695687),(1067,9445872497404046262422),(1072,71335183677961894102368397),(1074,202316515500080),(1076,123625283092460846325055492),(1080,1540287703718486098),(1081,1139534415614607388),(1082,2891798),(1083,828761848849604741),(1084,104465954152598),(1085,1720444885033271358),(1086,1540282755446382614),(1087,14021056788618216644685),(1088,1720444882952806462),(1089,3416421),(1090,4058770140507771895876),(1091,53332488617992),(1092,6510313480),(1093,3383639),(1094,3416445),(1095,572025878931578972),(1096,4612235516962065334364),(1097,4612235513113774637133),(1098,1071984270166614182),(1099,1720444884832018494),(1100,2810137),(1101,1121523316176986153),(1102,1013432525396541492),(1103,963862685744357416),(1104,186923151450197),(1105,3383679),(1106,4612235516961729675312),(1107,4686036004056188289104),(1108,69823804943402543954854023),(1109,1612349146651205702),(1110,3137913),(1111,572025880273862718),(1112,7464233776523039370340580437917740),(1113,136901949825174),(1114,4686036004056188305456),(1115,3579091739247999860758),(1116,14056914439506230026281),(1117,210562987049040),(1118,188571949088836),(1119,77380587534781988743061636),(1120,1603468391099310116),(1121,3416405),(1122,4612176960270029504558),(1123,3514721),(1124,77379554490089513927573649),(1125,53332622688273),(1126,7674633757517434462344),(1127,1013428677844287638),(1128,7674566190327542120583),(1129,9445746396616225054880),(1130,138001461330070),(1131,76473819383094722090934476),(1132,572017632124321840),(1133,3137905),(1134,990912329042010260),(1135,32039854985043497118449708),(1136,69291202203613851470238026220893282345),(1137,101167217746067),(1138,117110337872019),(1139,137454121820307),(1141,990912329042010308),(1142,9445872497403173912738),(1143,8781690636507039613100),(1144,9335025395928627650708),(1145,186923755413586),(1146,3416373),(1147,3136315825087020679204),(1148,2924885),(1149,534854480019694073211467743364),(1151,436899747094724676),(1152,1071984270166769833),(1153,9335034403677772824780),(1154,972895730301034646),(1155,140754468700269),(1156,3449209),(1157,2629753),(1158,8120680496),(1159,1157518020081016917),(1160,1315106069458231300),(1161,3383655),(1162,1616862093603823717),(1163,572010485097603134),(1164,116010826121366),(1165,9335052421375286984858),(1166,9335097462319832473764),(1167,12545173125541533229092),(1168,4686036005155095838768),(1169,111225750629473961313173532),(1170,4686036005155565453360),(1171,959367887847833757),(1173,12349513876),(1174,1035947775090065607),(1175,77380587539285585618550941),(1176,89467299855024883839041544),(1177,1017933926738911410),(1178,626465669999504546960073957460),(1179,1031448572636012581),(1180,3449161),(1181,436900846270709768),(1182,436900846270726152),(1183,32039670540121858879045636),(1184,262474420308376188456381071364),(1185,9298203974172413624516),(1186,1661854653530554376),(1188,235851754487888),(1189,12544348980005005017094),(1190,76170886956420413016080517),(1191,860289795288826018),(1192,633901773269419509667948331221),(1193,2793801),(1194,139102919516317),(1195,127005942497415),(1196,626464158473250091408106291333),(1197,102767254987942251570307154),(1198,8707655931443081740421),(1199,15385147562958699274317),(1200,137454121795771),(1201,124259512541371),(1202,1724931989905834064),(1203,1062977070778040389),(1204,33249260523574189116170278),(1205,9187334327205899813014),(1206,101167217746053),(1207,1711437685778645084),(1208,1139534965237235890),(1209,1531277205324840989),(1210,70126220694607953212260484),(1211,14906410433264178561068),(1212,23623114846),(1213,23623114844),(1214,1153058409375523029),(1215,162730472685576),(1216,14295474323),(1217,117108525678739),(1218,3514697),(1219,1071983720075149383),(1220,5369282568),(1221,990912325283455124),(1222,999917878962200726),(1223,4686022493256701829161),(1224,120411020517526),(1225,180325276237865),(1226,77379554463065167384281233),(1227,193520556818449),(1228,186923755470933),(1229,1531279404817883218),(1230,218254266122244),(1231,940904556004053346858570825820),(1232,9150598490336890331256),(1233,38085258972478975867797580),(1234,1711436586065633372),(1235,202317521879085),(1236,2293801),(1237,1603350193733673028),(1238,67101803230257777208434838),(1239,140754200363189),(1240,180324605132841),(1241,1026919676791791668),(1242,2293911),(1243,15385147574503101579341),(1244,1237113),(1245,154487088627780),(1246,6778789929),(1247,9445872500154771898583),(1248,12349513892),(1249,101166815191190),(1250,12544222866021097775172),(1251,881501563282706316697627066372),(1252,2433032),(1253,10773389486384832880644),(1254,3984951637365066612804),(1255,180326417088520),(1256,180326417088553),(1257,125906430894253),(1258,136901345706132),(1259,436899746759098376),(1260,98967321813032),(1261,180326417088580),(1262,1783483730447679532),(1263,4612235516961729716306),(1264,563005484933226578),(1265,23689764886),(1266,486442092244631600),(1267,53332488536072),(1268,53332488536105),(1269,216195324518252552),(1270,1477236208819634246),(1271,238047824592932),(1272,14093884496543895789647),(1273,53332018757661),(1274,3221561382),(1275,1585336894333091927),(1276,446499648925451108525249122385554298781704),(1277,16711590021),(1278,968382232652865668),(1279,1071984270166999166),(1280,9187519004480455909527),(1282,5192923325414011220623765154676916),(1283,495455339148984400),(1284,8301953676907440742550),(1285,117661570228358),(1286,8302025743849005645984),(1287,3449113),(1288,4161142792),(1289,4161142806),(1290,127558718431395),(1291,9150440844006081462392),(1292,202326045212720),(1293,136904768684213),(1294,972895731307806868),(1295,38388006936216696827510830),(1296,180326417072136),(1297,1121523864994226360),(1298,162730942472230),(1299,1612349146651058246),(1300,15237506057473788264470),(1301,1153058408905744568),(1302,8302025743299115614368),(1303,335908),(1304,1720444884832018526),(1305,1044962122512515238),(1306,1121523316177813670),(1307,187472101801992),(1308,8302007728900404797638),(1309,1013430327178879174),(1310,118761685827731),(1311,102769025321361849212117070),(1312,436895898468384797),(1313,1351721),(1314,307041169819187842249151594524),(1315,7342632901535245418628),(1316,1139547061006106844),(1317,16040648878),(1319,8117346605888185802900),(1320,1121527164602982598),(1321,6896653158551950739426306333229124),(1322,1071984270167023791),(1323,101165136601127),(1324,69521019982594984262156422),(1325,226506777952304),(1326,4058770141607484588068),(1327,1612358493842235462),(1328,8276169015705756936495347660480599),(1329,573457),(1330,3984951637365872042066),(1331,14094969866804146307119),(1332,67101729398244386383511697),(1333,77379554476576516559077533),(1334,71335183677959147806695588),(1335,576949881743031782161312530582),(1336,101167016493177),(1337,101167015452695),(1338,1121523316177961144),(1339,123159329734855),(1340,1071953480082833553),(1341,8302007727800893153476),(1342,9445872502353861918882),(1343,1531276106215891012),(1344,1013431976379195542),(1345,1035944471051493460),(1346,1035945576267300947),(1347,127558852591779),(1348,22012264465),(1349,3394583760616229994504),(1350,4686036004055449993264),(1351,178671847522308),(1352,1040432680938946695),(1353,1612349146651090982),(1354,9335047913926496157736),(1355,8449437547608159715461),(1356,101167217893526),(1357,76473819184912146277613718),(1358,4685936903969973608456),(1359,1612349146651205670),(1360,1657394489109307440),(1361,101167016493119),(1362,999900284091367574),(1363,567044548113810799563835556045),(1364,8117310574342186369157),(1365,1612345298226036774),(1366,197369115754501),(1367,123315045764145496264917068),(1368,139102985871469),(1369,97318457376933),(1370,1135044010866114729),(1371,572025879065829463),(1372,3023169),(1373,1013430872974721164),(1374,38387453520385336395939878),(1375,463918595878076424),(1376,77380587557302186574282965),(1377,1720444885033402430),(1378,972895731106103367),(1379,138553901416550),(1380,1130533264211607716),(1381,77380587570812985120686244),(1382,1135032458745126981),(1383,102769025321356900939972684),(1384,1139547610023633080),(1385,50583239688200),(1386,118207835963539),(1387,968389381894357087),(1388,1153058408234655928),(1389,6778429481),(1390,77380587534779237883355304),(1391,9334975827192111644812),(1392,999917878962077875),(1393,1837526928593731665),(1394,9445872497405791477956),(1395,139104060407987),(1396,9187519006130528878756),(1397,1130522268155822230),(1398,115465624213971494951698470),(1399,76473782494107422701142173),(1400,3023129),(1401,67103352950414751847989380),(1402,118209647976595),(1403,91817341485097),(1405,1531277205727518788),(1406,1585336894333083677),(1407,1585336894333083733),(1408,12148048020),(1409,138552692867125),(1410,8191210140627239051399),(1411,140754468692125),(1412,8117540287063797440669),(1413,9335025395928627847325),(1414,68726255427601),(1415,1117015317564457080),(1416,1612358492500041798),(1417,193520556802127),(1418,1585335794821480533),(1419,1477236208819634217),(1420,119860593524862),(1421,202326045212752),(1422,1657385143259996197),(1423,193520556744781),(1424,24696938593),(1425,1126026365982359730),(1426,1711436585126076507),(1427,12349513765),(1428,968356942811529342),(1429,1585335794821406800),(1430,1720444883556851799),(1431,3547177),(1432,991273),(1433,59380138213424),(1434,136349911851128),(1435,1117010915222388856),(1436,118761685926086),(1437,8560320698774942032005),(1438,195720251220004),(1439,8560320698774942154901),(1440,140754468577477),(1441,140754200232117),(1442,727939876666342372480336977925),(1443,1612345298024325127),(1444,13209309965288424849455),(1445,18790817797),(1446,544991086826258468),(1447,544994935452770340),(1448,15089900578587208384535),(1449,1612345298024915023),(1450,12148088980),(1451,8120352776),(1452,1603340847884836932),(1453,1139528365549494324),(1454,1603336998922854436),(1455,2751758344),(1456,210015244607582),(1457,210015244501051),(1458,13135667103081949831245),(1459,991254),(1460,8120508438),(1461,9187519006130528698534),(1462,990910129817288852),(1463,14094897809210108289103),(1464,108312969494662),(1465,180326417072145),(1466,8818588629355476664486),(1467,1531274456545288211),(1468,1026940575633997924),(1469,1333121018260430853),(1470,29140413874198),(1471,76170185763930494244798588),(1472,26391030824968),(1473,66525151657992),(1474,14094897809208564785231),(1475,8302034751047588880529),(1476,8117535783463230546077),(1477,19865591849),(1478,118210252128422),(1479,972895727079120967),(1480,127558852722851),(1481,1720444884026376251),(1482,180326148710470),(1483,262468981064678267939490701316),(1484,180333263233032),(1485,99143871148965503710101574),(1486,981902380337037398),(1487,53332622835720),(1488,7748194937404919201578057411706924),(1489,1531274456948449348),(1490,13578389044424063328273),(1491,9335169515514481582200),(1492,29058473989),(1493,9335115471767049961634),(1494,4058747605463849050150),(1495,180326685523973),(1496,15053020601238873030725),(1497,886432171481282684980134993958),(1498,999917878961037335),(1499,76171587928187214358814888),(1500,8412688192243149996164),(1501,188022327394323),(1503,68010268698602297154076817),(1504,16711589925),(1505,9335083949870273822884),(1506,810733704968315012),(1507,14942434715138039472204),(1508,14610393321811267543116),(1509,1121517267924459668),(1510,999917328870326343),(1511,186923151433747),(1512,972895731105652807),(1513,70126220933327874010955926),(1514,7859209291242790887558),(1516,972895731106570438),(1517,810728206269186173),(1518,9445854485206171025589),(1519,436900847076155474),(1520,1860056473280561214),(1521,126457864577158),(1522,69823657410009289765077124),(1523,1720444885033402462),(1524,8117490718327281189009),(1525,7674638264415596716172),(1526,3022856),(1527,1022594089162317438359349944390),(1528,16040730798),(1529,1585447395251576900),(1530,1026922432013565992),(1531,15089670863666976956420),(1533,959366238378950813),(1534,1603350193599430733),(1535,315289361472421929),(1536,130307430326404),(1537,99143944944950097314693188),(1538,13209454080476299665487),(1539,1540287703718486023),(1540,18791145541),(1541,8412683654553561759844),(1542,1531292598890307652),(1543,53331012075561),(1544,4564077015301645584507787325751447),(1545,138555311210687),(1546,8120967262),(1548,1139547610023657656),(1550,188023401275411),(1551,70126220951341723301494935),(1552,4685936913315822444552),(1553,1477236208819552264),(1554,69521204589670402033369222),(1555,8486475169637499846790),(1556,3726683693039764258852),(1557,196819494387791),(1558,1720444883556876350),(1559,495449291499372592),(1560,1139548160047939757),(1561,1121526065091354820),(1562,92369111253032),(1563,972895731307823254),(1564,6678478045741919027240),(1566,1121523316177813639),(1567,8486358059002610696360),(1568,224857241894961),(1569,1121527164602982497),(1570,1153058409308528824),(1571,1720444882952806479),(1572,14093884498192559104071),(1575,233662126604368),(1576,990910679573217349),(1578,572013783363747857),(1579,4685936913317969969160),(1581,30528513261094473681936420),(1583,8449437547608159789189),(1584,972895731307823239),(1585,1896041834153820196),(1586,13135613063734913310788),(1587,1603340847884836900),(1588,1720506462113882237),(1589,1126026915805282482),(1590,990910679573217413),(1591,1031429330176352418),(1592,1531277205324726301),(1593,1720444885033271343),(1594,116562259910788),(1595,8302034753247350751377),(1596,8301967182757513920662),(1597,51682885672982),(1599,226505100247108),(1601,633901773084934034738583503005),(1602,972895731106570390),(1603,1612349146651181143),(1604,193520556679197),(1605,1121520016703504534),(1606,972894631594926228),(1607,1612349146651205719),(1608,197367035363369),(1609,1153058409308528856),(1610,60479649595440),(1611,999917878962176135),(1612,999917878962151559),(1613,1121518367436087431),(1614,70126147164364328817426564),(1615,972895731106242695),(1616,69825498636329),(1617,9445746396616225063007),(1618,18790662161),(1619,999903581619535887),(1620,999887088273317903),(1621,1130525566757953671),(1622,990910679572709523),(1623,1040457421158686884),(1625,13909417048110218911785),(1626,1324083581899038729),(1627,8117490718327281238161),(1628,8302034751047790600349),(1629,24696963089),(1630,1121523315305283753),(1632,202317522141225),(1633,126454307012661),(1634,4685968444013859700798),(1635,193529012559952),(1636,69521425955105635693084806),(1637,1333157302144147464),(1638,999919528296767638),(1640,9445746397716004733009),(1641,126457663250599),(1642,116011228922006),(1643,9335065929974743187652),(1644,1040432680939102358),(1645,32040297616812779986280454),(1646,98967322140813),(1647,981901280825409620),(1648,16040706225),(1649,188022797295635),(1650,1153058409375604949),(1651,4686036004055785652309),(1652,71335183677961894102401192),(1653,108209708004949294739423238),(1654,127008962560169),(1655,959366236768223379),(1656,9335178527112722636962),(1658,8449626711987856973988),(1659,1603336999258464292),(1660,1477240606530576454),(1661,16711590036),(1662,4161085457),(1663,233662126604336),(1664,572024231006363742),(1667,202317522280496),(1668,563003285440184342),(1669,1720497661725851751),(1670,19864559654),(1671,14093884498193632993367),(1672,1531292599292977237),(1673,131406002446470),(1677,17248813181),(1678,136904768684201),(1681,111229735725244657940938832),(1682,1477237308465381417),(1685,1540287703248683030),(1687,124807321944214),(1688,12080627741),(1689,202315508604967),(1690,1139534415213011140),(1691,38387305919408949462433845),(1692,911161349673182041492402323532),(1693,4686022490508124471376),(1694,210015244632123),(1695,1720444884026613847),(1696,8302034716959037333646),(1697,314468810017979606455237853228),(1699,1022438075987951764),(1700,193520556818509),(1701,136904567357609),(1702,10134519934),(1703,136904701575337),(1704,8781695141205238923414),(1705,130857387729065),(1706,8412679160296561352741),(1707,762601289891174015509872132102),(1708,32038674249289998237229062),(1710,1139547610023649464),(1711,53332622835753),(1712,1008926177124515936),(1714,122060287959187),(1715,1387164214124494889),(1716,8560118009301034123397),(1717,8744747577974843482260),(1718,549710667369995814319500083332),(1719,1697926886695206991),(1720,8560329705974398263431),(1721,14610298741271156154444),(1722,32039855016569794759639046),(1723,9224371956933029675195),(1724,1711436585126060123),(1725,32039854985043497118474286),(1726,1477234008789229576),(1727,12839492374438441771036),(1728,117661570228361),(1729,10920927384338698674184),(1730,1657385142253649997),(1732,1720444885033345086),(1733,4686036001307274756144),(1735,68726255525973),(1737,180325276221481),(1738,1013431426018943123),(1739,186923755429973),(1740,10920756244804012417032),(1741,1477237308465479748),(1742,229254953099349),(1743,8117540287062857785477),(1745,116561924366485),(1746,1657393389731881008),(1748,15054128499942419603550),(1749,228701640138788),(1750,69825901371479),(1751,77379554490085665703985309),(1752,224855966539780),(1756,8191327264456402321558),(1758,1720444884832018479),(1759,1035941177348726927),(1761,224857241853998),(1762,262474420123940274566078980100),(1764,37782842978067640652087342),(1765,21475344431),(1766,1319612968828518444),(1767,1711436585126027349),(1768,1720444885033345118),(1769,999917328065298598),(1770,162730942472228),(1771,136351858450600),(1772,544992185599803414),(1775,70126147164368727669645445),(1777,75566386923411679776841878),(1778,981897982156013608),(1779,115461750888668850079776862),(1780,93098061459254595981475844),(1781,702630817612669013),(1782,1477231810236170308),(1783,76170886956420412948971652),(1785,136904701190294),(1786,24696938537),(1787,2150190460838878828985153447338023),(1788,115465624470698665555320926),(1789,1044962122311188615),(1790,1720444882952634415),(1791,7305658333200229924999),(1792,13429788191944442880044),(1793,14610384314611744284750),(1794,1842028325774876678),(1797,1531274456545771597),(1799,180326282944580),(1800,981897982156111924),(1801,104465954054279),(1802,1035947774888738918),(1803,8120967260),(1805,1657381293090275375),(1806,1657385141381210181),(1808,108209708004949294739423255),(1809,210015244730415),(1810,222108462784558),(1811,92369446740008),(1813,1603338098971279396),(1814,9445746397716005126301),(1816,32039854985043497118507054),(1817,130300248965200),(1818,1603350193599184932),(1819,1040457421158785193),(1820,98967321780276),(1821,6494042131851214160008),(1822,8449419526606472929332),(1823,15369412777),(1824,12819202210),(1825,1031429330377810082),(1826,108209708004950944006864902),(1827,127005942448278),(1828,8120680495),(1830,6641507992001781465140),(1833,123155436830816),(1835,8117526747124300128389),(1836,1720444884831682607),(1838,127008962363561),(1839,8449419526609157611572),(1840,1657394489108856879),(1841,37388999907751830774237726857619374213),(1843,136349576364152),(1846,8301967182756507205777),(1850,233653603672112),(1851,9335065932723052249140),(1852,202318663221295),(1853,860280448634601605),(1855,1612358492500041815),(1856,3726625153942196477988),(1857,138548599619708),(1858,1121490876557967510),(1859,38387490427379883442651180),(1860,309517049787042102961060036652),(1861,572013784035156050),(1863,1040457419950727318),(1864,140754200338601),(1865,8117553768722064375948),(1867,1616862092127354942),(1868,69825901322327),(1869,9335183032362221281449),(1870,1531270608053379077),(1873,837766848812695697),(1875,202317522141247),(1879,162738928484393),(1881,1121523316176773159),(1882,1044962122512343215),(1883,9335178526562966929580),(1886,71335183677961894102442152),(1887,139104060399773),(1889,9445746396616225063069),(1893,6510329897),(1894,11207573545),(1895,56631359103017),(1898,5132024103121443089840328007811204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104a081c0f514d1 0x38c56b41638842 0x30520f6cb67182a 0xb6420d82cd8932) (w 0x10de6b0801505b6 0x17ca230c243134d 0x14fc4ba47878ac6 0x23a618f84fa8f8f)) (q (w 0x1c0c6168a570d25 0x228c00a82950f8e 0x23f476586c691fb 0x35841d584c70dea) (w 0x3d420d8c8b0932 0xd041a382d9069a 0x23f6379801505b6 0x10da43fc46510fd))) (q (q (w 0xd3407a841b096a 0xb6c1a0834705b2 0x10de47e8813002a 0x23f61d383a10551) (w 0x14d4298822f0b1d 0x24a620f83f0845f 0xfca4a3c48507d9 0x25d62268463003a)) (q (w 0x250a4d3c0150f8d 0x36b43794a038a82 0x2e744d38a4d8e06 0xd341a08347086e) (w 0xafc00e4a57802a 0x2b4421186eb07e2 0x4c43728a571ac2 0xb6c16b86c5052e)))) (q (q (q (w 0xd041a38437173a 0xa5e1338015069a 0x304c2f681ef187d 0xa4c12d85bd03df) (w 0x16f256bc2dd0a2a 0xa4c12d8a75176e 0x108c66b8ad70e06 0xb5c16d829705ba)) (q (w 0x222256bc015069a 0x14ec117497592ea 0x25d43754af980c2 0x1cc16c82dd15f2) (w 0xb5c16d82970d8e 0x2b5c6b08437173a 0x541a68341068e 0x2e7456b8d61149a))) (q (q (w 0xd341a08347086e 0x3a2c3794975802a 0x240c14b81ee949b 0xd041a6843712ea) (w 0x96c2de8293068e 0x7be16e801505b6 0x8bc2f6853b03e5 0xa4c12d85bd03de)) (q (w 0xa5c16d82d905ba 0xd3421b89751206 0x7be00a83470682 0x7ce6b58a4f0a21) (w 0x2e7405d8bdb0dd5 0xd1c1a68341086e 0x1baa14bc1ef002a 0x9a463349758572))))) (q (q (q (q (w 0x39fc38b88830b5e 0x9a6275855d0bba 0x1bcc13489a70e05 0xb742f78a030dc2) (w 0xd1c21b8b9d05ae 0x1c1c00a834d0682 0x29346b0426983de 0x1b94044870315a2)) (q (w 0x10dc5ce81ef052e 0x541a68341068e 0x9a613486eb052a 0x269e6b0842319ad) (w 0x2936211894711f5 0x35cc4ce8063025d 0x273417482e3078e 0xc142ae86230b52))) (q (q (w 0xfec0ba43c78756 0x6e436283c70b52 0x35841d58437173a 0xb7450186e1149a) (w 0xa5c37282690dd6 0xd1c16b82db03de 0x9a600a834d0682 0x5413487c70e05)) (q (w 0x9a452b89a684d3 0xd041a382d7069a 0xa5c372801505b6 0x251c0f788fa84d3) (w 0xb6c14b86e50846 0x2f6a1e3c01505ae 0x3b3c38143fb83de 0x1bac03086bd0a76)))) (q (q (q (w 0x1b1c1e38d6107f6 0x7bc14b86e504d2 0x10dc5ce82d705ba 0x541a68341068e) (w 0x9a62bd8c8683df 0x10dc5ce876d12e9 0x541a68341068e 0xa3214bc1ef1026)) (q (w 0x38c0cc82c70522 0xfe469585211b12 0x222c182857b1462 0x170439e88a31226) (w 0x204c3b686eb0bba 0xd1c21b8b9d03de 0xb7600a834d0682 0xacc1628a6711bd))) (q (q (w 0x74159c46908ae 0x26942ae844d07e6 0xb743818e370dc2 0xb5c36285dd070e) (w 0x223411f86e505b6 0x1cbc39e88a30e7e 0x1db437585c10e8a 0xd041a38437173a)) (q (w 0x7bc4098015069a 0x1b1c14b87070de6 0xb160718b56852f 0x12141f9801d17b5) (w 0x1b9416d82d7022e 0x2e743b686eb047e 0xd341a08347086e 0x760f78813002a)))))) (q (q (q (q (q (w 0x7bc4098b31052d 0xf146bc83fe83df 0xb6e2598c96852f 0x100a16ec4af192d) (w 0x112400d434d8b4a 0xf1e27783110b7a 0xa9a1fcc18f1601 0x285a1fdccef079a)) (q (w 0x6d422bc7cd1c82 0x37f433f44699026 0x168c532462383ea 0x35bc15946bd8b4a) (w 0x22342ae85dd12de 0x1cbc39e88a30e7e 0x1af42f942b38e8a 0x13ac3fe8b488d7b))) (q (q (w 0xecc1da8b188d8b 0x1f1e6a6828a8edb 0x4f603480630279 0x1f363ea8d4d1d09) (w 0x21b4401818302fa 0x25d622f84c891f7 0x200a4d3c2471a0d 0x126476549cd8526)) (q (w 0x1a640cc8c629407 0x1fb412382d50f8e 0xb1c43689fb04b6 0x59c4fd86f302b6) (w 0x200c47d89cd11ca 0x21ba47dc82910da 0x1e8424889cd8572 0x290c3f64a17856e)))) (q (q (q (w 0x293601b8d9e9487 0x293e059838f0151 0x2ec252bc2471929 0x13ac5be8c2916a2) (w 0x1f1c73d828694cb 0x219c53247c78faa 0x127c3e382530372 0x13ac1d581750936)) (q (w 0x214c0e488471072 0x1eec5158ad910ba 0x59c14a84f11d22 0x18544e641c98372) (w 0x323a3e3c1c9108e 0x22442e8c670b26 0x1c44343891304ce 0x1edc3c245938d16))) (q (q (w 0xdfc0cb86f30fa6 0x65e248841f149a 0xb5427587fd03c9 0x20e4044859310ba) (w 0xab415a87a1032e 0x59c4338619056e 0x1f1c25f81c904ce 0x214c414886d1486)) (q (w 0x194c343891311f6 0x65e47a86970d1a 0x24a20e4c0ed1651 0x7961e480370066) (w 0x1e840d489830de5 0x9ac12982b70516 0x164e6a68167052a 0x21bc3d08491024d))))) (q (q (q (q (w 0x39044b582b9056e 0x164c017817f0066 0x23ec52187d5032e 0x1f32093c82910da) (w 0x21b409381870302 0x252438941279486 0x136c53d8b18832f 0x164e1e484b3095e)) (q (w 0x49a345c5c5024d 0x1a360c287ed1662 0x36c51e83911ac9 0x123423d84911632) (w 0xc4c630471187ce 0x123c23e86f31632 0x21bc16187a1019e 0x1c4640183e70e22))) (q (q (w 0xc4c2de84431631 0x325c630850305e2 0x200a281c3c907da 0x186c53e47c78572) (w 0x1a44ce89dd0426 0x140c20e82b501fe 0x219c3ea86f30076 0x21bc12a82570b7e)) (q (w 0x94c01987110f8e 0x9560b3880304d6 0x18d412a80cf0dbd 0x200c34587490caa) (w 0x95609388290d1a 0x105c21e839109b5 0x104a281c3c917ca 0x722346c531072e)))) (q (q (q (w 0x9541e483f1006e 0xe5c20c46f39052 0x2e3c26147118726 0x261446383ab064e) (w 0x113416f868b0e8e 0xf241f883ef0de6 0x2a023e3c82904aa 0x1bcc3e388470b26)) (q (w 0xbfc4ed45939052 0xb7c20d88470de7 0x20a41e48593083a 0x1f1c16688468f8f) (w 0x164c414841d024e 0x1f362da80ca8f8f 0x1a2c3a389850f8d 0x1a2c3678b6c8d17))) (q (q (w 0x1074423812704aa 0x95607a88290b26 0x164e247847d0021 0x622345c3111471) (w 0x38c5b447c787ee 0x6523fec7ed0fa7 0x13ac5a641958312 0xfdc0ca48fb90ba)) (q (w 0x2db20cac2550fda 0xcc3e38803142e 0x9543f68195006e 0xf2446741959052) (w 0x654423841d0f8f 0x65641481270ffa 0x1ff601b83c91771 0x4ce05681330165))))))) (q (q (q (q (q (q (w 0x14d20e6c1cd045d 0x73409981d3038e 0x1e1442e86f30836 0x13fc5b984e909d6) (w 0x1cfc3a38883130a 0xb7c1e481670b8e 0xd840e481c7908e 0x107417d833f06da)) (q (w 0x73601b88530ffa 0x71a0e9c8fb10a5 0x12d425d836d06c2 0x1f540e98be505f6) (w 0xdc16f885302ce 0x9540ca81cd07d2 0x30a20e3c829024e 0x7240e341cd89d6))) (q (q (w 0x1b0c43741c7806e 0x34d470b88468d87 0xfb422686c3089a 0x20a40e383c902ce) (w 0x71e093825510a6 0x131c67586690f4d 0x301419283210dfa 0x13ac5a7803f0f8a)) (q (w 0x1d2432a885d03a6 0x1d1c463873d1226 0x15fa0e9c8530b8e 0x231c190831f198e) (w 0x267437346c38e8e 0x34c434082570572 0x74c071859b1006 0xba417181670372)))) (q (q (q (w 0x131c37e842f00c6 0x171c3a388c7064a 0x49c12a819510a6 0x20a40e3841d108e) (w 0x1b9e09387c516ce 0x7260c181c90b35 0x1a042d586e709fd 0x59c0e981c91006)) (q (w 0x220c20e88470372 0x214c0e385c70e7e 0x20a40938255032a 0x1d2433a8dd4832b) (w 0x7264d487ec838f 0x17143a4865516aa 0x21bc15c880301ae 0x49c0ca88390116))) (q (q (w 0xafc3d041d39052 0x22c43781d304ab 0x49c41481951072 0x6561aa82ee824f) (w 0x29120e6c16f0399 0x12bc66641d38742 0x13fe2778ae886ab 0x37fa2cdc4b909b5)) (q (w 0x24425e8445044a 0x111627789fe844b 0xd5225ec4b51ad9 0x10741f78c6d178a) (w 0x1e22340c3cf08ea 0x1b9e3ca88091c7e 0x1be448485c50ffd 0x8e45e3867e8f4f))))) (q (q (q (q (w 0xe2c1b18e108fab 0x278c26347fd887a 0x23ee23a8e10919f 0x3842494cdcd02f5) (w 0x23124a4c3b50766 0x7aa4b5c2cb0592 0x1d5438784fb0b52 0x26cc4c1c5dd134a)) (q (w 0x1fc24ffc7f70aba 0x160474441318262 0x28ae1a787f8942f 0x30ba51cc0890ff1) (w 0x65c40b4a43848e 0x241414741978756 0x147428d819905fe 0x200c6d68a38920b))) (q (q (w 0x3d40ae4a399002 0x1fcc4018cc50932 0x200c3e483ab1472 0x384c6134a458a2a) (w 0x2914163829501ea 0x28e43f9841f0792 0xb4c6174a458a2a 0xeac3c5845d149b)) (q (w 0x1cbc58d821094cb 0x25ec61786fb046e 0x156c0cb4a7b8756 0x2bbc3018bc70fee) (w 0x21c53d844d08b2 0x7d421b817f14ca 0xa240fc85b504c6 0x384c3e48e851386)))) (q (q (q (w 0x1ea4163829501ea 0x28e43f988010ff6 0x200c52287f10a2a 0xcbc6998cb4810f) (w 0x244c4c2872b153e 0x5fe38587131106 0x3a42d98bcd025d 0xc00080690c06)) (q (w 0x33dc5ac81770ab6 0x26cc0fc84eb02fe 0x1ea419c8e850fee 0x15ec0dc87f31002) (w 0x28e43f980f51006 0x19a432f844d0932 0x128c3fd87bf0c92 0xeac2bd8087198a))) (q (q (w 0x652287f11006 0x2e4c2d28e0b11bd 0x1bd446188a3112e 0x1324121823d0dee) (w 0x33142518917185e 0x1e2a001c3ab0af6 0x1fec001845d0002 0x21c52287f11006)) (q (w 0x427887f88003 0x3a61888bd8810f 0x103c3938a4b1aa1 0x16e407a8cd882ef) (w 0x173c0d581770e9a 0x1fcc00087f90a7e 0x2bca043c0871472 0x5fe5f280f301da)))))) (q (q (q (q (q (w 0x43fc80871a9d 0x38c17f812e8003 0xf2420f815d0826 0x233c407893c810f) (w 0x1cc1d580870932 0x1f5c19cc41f0792 0x192651c87f30002 0x1fc2393c00b01b5)) (q (w 0x1f244d346498c92 0x245e1d58a42901f 0x26cc4cd8b971441 0x19243fb806b0ff6) (w 0x24e462187f70abe 0x1be42bc85811186 0x132461789e50dee 0xeac00087d71006))) (q (q (w 0x1ae00087d7048e 0x19544d3c9a90fad 0xeac66089c38e6a 0xc3a4f2c0010fae) (w 0xeac4f68a2100ca 0x131c30582d49487 0x1ae4070869f0df6 0x19e43558a428d73)) (q (w 0x1fec22784591366 0x310c35c86490fee 0x1ac4f285790b02 0xeac28a8a391006) (w 0x1ae00087d7048e 0x19263eb89c3101d 0x6000806b1006 0x1ae2758c910a3d)))) (q (q (q (w 0x174a35cc44d15a5 0xf5c38284210a86 0x13cc28a88010c2a 0x203e00087f50372) (w 0x279607b80ef0e0d 0x108c3f987c709ea 0x6e440787f100c2 0x13cc40080010fea)) (q (w 0x185427a88be8f8f 0x18542108666901f 0x1f5c00087f51002 0x328c1a547c78f8e) (w 0x1c1421184830c8a 0x200c27987c70fe6 0x43fa88010c2a 0x22fe1258c548f8f))) (q (q (w 0x137451cc9490ee2 0x120c1a58499066a 0x200c3f987050846 0x43fa88010c2a) (w 0x1dfe4df877e866b 0x16a418f839d14a5 0x147429084991982 0x230c48986930e6a)) (q (w 0x2894336866b0cea 0xb9c4944a43848e 0x2e0435c82af0576 0x1cc3fd848b0f16) (w 0x194467f8aca855f 0x91c5c080ff02ce 0x291625a84e09253 0xabc49485050c09))))) (q (q (q (q (w 0x1f241238a430336 0x1f5c03985151006 0x174c2a0877f0fe2 0x1f1c3fb83350842) (w 0x200400087f50c2a 0x241c47042af8f52 0x139a19ac0ff0c9a 0x1ae419a450582a6)) (q (w 0x1cc3f889b30fee 0x174c407853f0fae 0x2243f984211926 0x1fd430a82af0ff2) (w 0x2522000c8010002 0xabe27084e7095e 0x11e44ca84891c21 0x201c157c153055e))) (q (q (w 0x7219acb0d0ee2 0x27f40678417062e 0x12144a38bcb18da 0xcd43f883c91012) (w 0x1fdc3d481b90a86 0x199c3eb401d8002 0xcd43f8401d803a 0x43fb801d12fa)) (q (w 0x3d40a78ca6803b 0xb1c24c863f0142 0x32ec1e989210e6a 0x201c1578771075e) (w 0x1cc12388030f92 0x174c3fc85410fae 0x76000801d1926 0x143219ac6b30fcd)))) (q (q (q (w 0x2bcc52c818d0b9a 0x38442db83131c82 0x18fe20a84191412 0x3d465c84e506aa) (w 0x359415f878b029e 0x24843fb855b073a 0x43d481bb116a 0x91c3fc87c90842)) (q (w 0x10b431f46b38fae 0x359407a8cb909ca 0x158c1ce87f70552 0x167c6d288650ab6) (w 0x1ea43b2872f0b32 0xfdc00084bf0ff6 0x1f5c12387c90842 0xa3a31fc14f0d66))) (q (q (w 0x5242dd839519a6 0xb1c07a84150832 0x18fc6c446b3829e 0x1fe421080010d66) (w 0x334231fc0011012 0x7ec63346b3889a 0x1fca0fdc5611542 0x1fec21084230262)) (q (w 0x1c3c47488aa8263 0x13ac3a787551226 0x269428b87f68d73 0x1bdc37a888d1146) (w 0x1c3e00085dd13ee 0xba4197c069065d 0x24e428b80050fee 0x1be444588a3070e)))))))) (q (q (q (q (q (q (q (w 0xeac2ee87fb0dea 0x4387845108be 0x21c59587f0800b 0x233c32a84990e02) (w 0x21e00080730636 0xba617f89b31361 0x21a28bc3ab0b2d 0x42c70840878756)) (q (w 0x1d565538e108e1f 0x30420a84430b79 0x3142de40c1817a 0xfbc1f8843f0a06) (w 0x30627783c90182 0x112a062c8750991 0x136c25c81110f9a 0x4461e483e907ca))) (q (q (w 0xb741f78c6d1c99 0x1a2c3aa847506aa 0x3406043e58792 0xfa618b8c608183) (w 0xfc40198caf1c71 0x3041f4870705ee 0x38e2060c3c90f52 0xfb41b7850b0a7a)) (q (w 0xf240608e1109b6 0x3061e480e909de 0x274403986c31441 0xf243eb8747130a) (w 0x30420e87f50b82 0x69c1cb858e81d3 0x13bc20585350a62 0x24cc70841a78a7a)))) (q (q (q (w 0x1c5cd826506a6 0x15e430e85330d46 0xcb42cb806900c6 0x1d1c3a289850e5e) (w 0x2d41d584f307ae 0x156c657818105fe 0x106c18881110a16 0x1fd40d380ed0792)) (q (w 0x35c44208707083a 0x3a429e84ef0182 0x10741f240078b92 0x3a62b3896e8183) (w 0x2672088c0f50835 0x1fd20d3c06900c6 0x10521f2c44d1c2e 0x1bc16243e981ea))) (q (q (w 0x25241c487710832 0x13441f483cf1c22 0xb161b187fd07ca 0x38c0a482c70fdd) (w 0x25241c78771194a 0x1ff426b84751c22 0x195411f87f106c6 0xb143f985c10e92)) (q (w 0xb144bd87f4858b 0x11342e08747118e 0xc241818d74858b 0xf961e48412871f) (w 0x324c3fb855d1149 0x1dc41258c550ff2 0x1354226839d1292 0x1ffc00085dd09a2))))) (q (q (q (q (w 0x11e44044443858a 0xb143ff80010886 0x110c00e87f28887 0x134426a82c50ffe) (w 0xeda221c7f51006 0xd2422184bf06c6 0x134617587d68897 0x12fc26ac349076d)) (q (w 0xf9620f83e489af 0x1eac275813d0659 0x3a4427887f70ff2 0x195449c89a70372) (w 0x132438086f50df2 0x12541c483e50fe6 0x11341ce844b1c22 0x12fc2f783630ffa))) (q (q (w 0xb143ff80010886 0x13c62ae87e68897 0x110c22584bf1a35 0xb1616287ff0002) (w 0x2e6a221c34309ad 0x167c11e89dd0d4a 0x261439782b1020a 0x1fec2e187470e8a)) (q (w 0x158c2b2842d073a 0x12bc390444b8aba 0x7d43a044d78692 0xc9c25386af0d06) (w 0x1fcc16f88030696 0x1fec21184d711d6 0x145421682c5073a 0x140c22587fe8a07)))) (q (q (q (w 0x110c3fa85630aca 0x7d4457444b8fe2 0xf943ff88030af6 0xc0c3f98683095e) (w 0x1fd422582ff0f56 0x1fec2b285630886 0x110e28a87f1085a 0x200a225cd590a3d)) (q (w 0x110e221839d114e 0x140e2cb857b1005 0x25aa26ac34309a9 0x140c4018741070e) (w 0xc9c35789850e66 0xe7426b87f30f56 0x23ac16f8515085a 0x135626a82c50846))) (q (q (w 0x9419e824317ed 0x2ff461584f10b42 0x244c3978c6716b2 0x1cfc39e87451106) (w 0x1fdc2e184eb0aba 0x135e216839d0ff6 0x10743408617055d 0xe7416f8d9b0fe6)) (q (w 0xd0c1a483b90bde 0x1ffc2e18747130a 0x2a3a157c7f109aa 0xcb45cd802300c6) (w 0x1eac60e8d9b172a 0xabc1f6841d0fe6 0x1cf43a3888b130a 0xe7426b84f30b86)))))) (q (q (q (q (q (w 0x1ffc28a83cb058a 0xedc3f8844309aa 0x1522157c3430692 0xee62bd89131146) (w 0x200c2bd8e330c05 0x1ffc2f382c5073a 0xabe15788010002 0x3842162ce571011)) (q (w 0x4421e5c4b90976 0xa1420d4443877a 0xbfc28d42858b76 0x13561de85a90826) (w 0xe1226bc2e11389 0x53408144f18596 0x128c1cf84c28207 0x13bc29e8d708a07))) (q (q (w 0x152607981488a3f 0xa2a2b1c317082d 0x24f22b3c26301de 0x105c20a82ff0932) (w 0x1b0e402872a8d03 0x150429f8a2b0fed 0x25f400080870fae 0x57407183e505fe)) (q (w 0x1a82043c01d0fea 0x1bea390c0010bba 0xeac03984c70876 0x14fc64987d70fee) (w 0x21c24c87210ff2 0x764be801d0fea 0x17bc00e84b50c31 0x2f41a040878002)))) (q (q (q (w 0xf246368bcb05f6 0xd041b488fa8683 0x58c64d815d1822 0x1ea4060868b010e) (w 0x17bc00e86190792 0x245445540878002 0x3046a587f68183 0xf240b1863f05fe)) (q (w 0x42f7801d0c32 0x30604387f90f92 0x1fdc16f88831355 0x37443aa83ed0ec2) (w 0x126425784b30996 0x186404387f90182 0x7400085ef0792 0x21e06a83e2803b))) (q (q (w 0x326c0ae80bd05b1 0x1b3c3ff40c187ca 0x26920b1c7f5003a 0x58c1f743418bba) (w 0x202440041638792 0x58c24283c90e86 0xfa20b1c3c907de 0x1d1c46384c50932)) (q (w 0x113424087f50b82 0xda600e87ff0792 0x2f9c1108b631b91 0x23421f1c5dd0c22) (w 0x21c630814d009e 0xb346b644cb82c6 0x1dc426580db0026 0x17043a3898516e6))))) (q (q (q (q (w 0x31b416f836106da 0xf243d487f507da 0xcfc0b1801d0ffe 0x4c25e42cd86d2) (w 0xcfc3d4803501b6 0xda40b183ed022e 0x17f20b1c3c9059a 0x19543db87711292)) (q (w 0xd0c16685c10e92 0x743ff81630f16 0x745b387fe82c7 0x1c9a0b1c16301c6) (w 0x38c4c642cd8026 0xf2c00e87ff16ce 0xf24088401d82c6 0xc9c17f811082c7))) (q (q (w 0x17243a389850792 0xda600e841f0ffe 0x29dc46688ed0165 0x2b21e5c7a90c36) (w 0x44c0968ea314ee 0x1fe41888e111236 0x36c01683cb1c8a 0xbbc05a811116da)) (q (w 0x1a944ce87711002 0xc8422684630cc6 0x2f2402f806f00d2 0x1bf426387d7007a) (w 0x2cc45b38c8901fe 0xf5c3d487fb022e 0x244c3a486550792 0x17243a388c70e7a)))) (q (q (q (w 0x10743fa841f0ffe 0x44e1b482df003a 0x58a096c47d1d25 0x384404a80ab0712) (w 0x1dc40a6805f025a 0xbbe089878b00de 0x41c383831302c5 0x27940a680950286)) (q (w 0xf2e037877100fe 0xf2c708847d16d9 0x1e2c1b482df05de 0x1c3c0a142ef8226) (w 0x58c07980910626 0x1dc40a682ef010e 0x3fc089878b00de 0x1ffc2e487490caa))) (q (q (w 0x1fd41d5801d083e 0x1cc2089c01d083a 0x1f143ff41639792 0x1e9a177c01d083e) (w 0x58c1b4c01d083e 0x1fd408983530ff6 0x2db20b1c01d083a 0x1c178831d059a)) (q (w 0x123419f841f0ffe 0xf2c15f88008797 0x743fc8e450fee 0x4021e5c2ff022e) (w 0x18e40e882c7011a 0x2f1c226867910ae 0x30544bd88010946 0x6843fb861b0566))))))) (q (q (q (q (q (q (w 0xf2c28a80070356 0x244c4638afd0222 0x1cf43a3890901c6 0x58c33185c916ce) (w 0x2cc43eb82ef00c6 0x10743fa83c90ff6 0xd4c00e841f0ffe 0x2db2003c09f0226)) (q (w 0x484083870705e6 0x21c042848f029a 0x1c3c58317011b 0x3a8c324409f8226) (w 0x53405481430212 0x27c18e8055009e 0x10743fa87a9081e 0x1e2c042833f003a))) (q (q (w 0x23204fc113000e 0x1e2c04f841b01e6 0x1e08983c9000e 0x1c3b8806f05dd) (w 0x10741d587f4800f 0x12641b484c7003a 0x7420e87f5000e 0x7617b8b6c800f)) (q (w 0x2f2a046c0071005 0xf2420f8c6d0182 0x4060a984de813f 0x163a089c2a3129d) (w 0x1b0c2cc41218462 0xdb417c41638af6 0x157431941a18062 0xa8e44188c30fee)))) (q (q (q (w 0x230c172855d18c9 0x12843e542ef9106 0x14e4277854686d3 0xbfc0e081990a6e) (w 0x6e46c9832b0b2a 0x15e41a243cb80e6 0xd161238cc10382 0x11aa25ec3bb01f5)) (q (w 0x1cfc446896f052e 0x2e32235c73d1116 0x10642dd82ff0aae 0x3882265c0f5082a) (w 0x222c20283ff0b52 0xccc23644059226 0xa0c315433388e6 0xa3a236c25b04e2))) (q (q (w 0x6c452a84738462 0x13bc68985348b2b 0x9c2319c3d10026 0x6fa31cc25b04fe) (w 0xf441e685b309de 0x18e43198532837f 0x30e27780c3037e 0xa3c1c980ef1415)) (q (w 0xa9400985350a66 0x13bc12d80c30b7a 0x21e41368b3e837f 0x6fc23680d1017a) (w 0x30c2de82a7054a 0x1e3a061c25b09de 0x34459f41bf857e 0x6c40fb818b04ea))))) (q (q (q (q (w 0x30c00c825b09de 0x11b6090828e879b 0x14d41c9825b017a 0xe4e27783cd0a66) (w 0x16521e6c18b04e9 0xe4c1e681f701d6 0x6612d80190186 0x16418a85950b1d)) (q (w 0x6d429a85330187 0x1bfa1c9c4ef04b6 0x641c986e50176 0x17144568d0e8727) (w 0x20a411f886c8c67 0x63c59f82748c73 0x96c27783930c93 0x192632482d88727))) (q (q (w 0x14cc2988161036a 0x58600c825b09de 0x13bc0c58b3f0799 0x6d45ba468b84b6) (w 0x8ba361c16109de 0x13bc36182d9068e 0xbd42bb43478032 0xd1c0c7850f0a1a)) (q (w 0xd1e345839309de 0x6c42c48c1f0b29 0x58412d84ef068e 0x46416b4161802a) (w 0xb640c783478a1e 0x13bc2998531036a 0xe4e0b08b910032 0xd1c2c4c18f03dd)))) (q (q (q (w 0x6d40618534868f 0x6412d84ef068e 0x30e1c981611722 0x5862778019068d) (w 0x5821a3c0731705 0xc5c6fd4161802a 0xd45b882748727 0x63c21b42d785ae)) (q (w 0x96c54382d70a1e 0x13bc06183930032 0x6412d864885af 0xb5c277839302c2) (w 0x285464e40198186 0x58400c800f02be 0x3e27780c30726 0xd0c152856d0bd9))) (q (q (w 0x30e63785108033 0x25c20afc26d15a9 0xbd45e14161879e 0x1afa16bc18f0022) (w 0x1fb40d3861114fe 0xcac19383a1068e 0x1cf4451873f1186 0x19262e48747130a)) (q (w 0x19243f4824717fd 0x176c06180b505be 0x16f41a9856d058e 0x3bc1e8801b051e) (w 0x13bc0b082d7086e 0x5429e853b04b6 0xc5c007852b05fe 0x30e1fb81370622)))))) (q (q (q (q (q (w 0x18ac2de810d0bd9 0x13bc07783d1019a 0x34c13a410d84b6 0x96c08682d9031e) (w 0x4361a18317002a 0x2d9c315cb3510d5 0x14ec12d828f01c6 0x30c086800f0a56)) (q (w 0x542b88e40821b 0xbd42884571821a 0x304c2de468b831e 0x15c4345843707a2) (w 0xd0c18b825b09de 0x291a086c10d0186 0x5412d8567102a 0x9d22b8c00f0a56))) (q (q (w 0x13bc0c78511006a 0x57c288468b84b6 0x10dc17c83d1078e 0xc5c12d84ef0d16) (w 0xf820afc10d0ae2 0x1cfc46186491bda 0x15c62e48747130a 0x1fac3c484670be5)) (q (w 0x15c460489928c93 0x1d1c4c287490caa 0x1cfc44686490b92 0x18ac16385db0b92) (w 0xf44066828f0b7a 0x4dc12d80b501de 0x2cc4324457187ee 0x17242ed873f111a)))) (q (q (q (w 0x34c1e7862b0b7a 0x9d42b882d90022 0x4340af855b0a0e 0x14f429d825b09de) (w 0x3c29582ff002a 0x30e0618311062e 0x8040bd86a70329 0x26146ea8993004a)) (q (w 0x17243a487470cea 0x99c1238347021b 0x13cc06187db104a 0x3c17f853d0a76) (w 0x36c41e284028187 0xe8435186a90cee 0x264c0128195074e 0x19d444589851baa))) (q (q (w 0x17243a4873d0e8e 0xbfc0afc247068e 0x1f6c41288191042 0x3c29e853b09e6) (w 0x2cc43ee44038186 0x2ec3154507847e 0x34c283c507106a 0xb640c782750ae3)) (q (w 0x1f72315c059002a 0x71e11f85c9038e 0x14ec12d80eb0c55 0x100c061800f0a7a) (w 0x141c06682748c57 0x9d42b880dc8a0f 0x1e040a780a88ae3 0x298c104820f1086))))) (q (q (q (q (w 0x14ec3f48457181e 0x3c29582ff0a7a 0x42c2588d4088af 0x82410780ac8c93) (w 0x26144c98e41073a 0x170453187470eee 0xbfc22b823f0fba 0x13c315828f058e)) (q (w 0x15c406982d900aa 0x14ac06184030a0e 0x5412d853b0a7a 0xd1c41a4055801e) (w 0x2ec2f642098fba 0xf542de82a50412 0x144416f82f90686 0xa3c17f80d300aa))) (q (q (w 0x100c28385710c56 0x14ec29e852b0186 0x9d4277825b001e 0x18ac1478c6f04b6) (w 0x3c00a852b04b6 0x30e07582d880ab 0x62c720828f00b2 0x2fec107c25b031e)) (q (w 0x96c27982bf0dce 0xa3a152c08b0fd6 0x1fa21a1c2c7136a 0x14f429d8247054a) (w 0x15400780150a56 0x96c1a182d4854b 0x17243a4869f0caa 0xa96152800f0a56)))) (q (q (q (w 0x3c00a852b041d 0x36473386268687 0x1fa4039834304ea 0x14f429d825b054a) (w 0x432152c00f00aa 0x1f7441a8209048e 0x14ec13384f3054a 0x1541eb82ff0a7a)) (q (w 0xdbc008410d801e 0x73e00e81cf087e 0xbc400c820f0a21 0x3bc677828f078e) (w 0x2f542de81cf05b2 0x43418b83110792 0x96c277852b00aa 0x17b200cc00f002a))) (q (q (w 0xf2417883f3091a 0x12ec00d40558892 0xfec20d844900aa 0x16f400c80ef19de) (w 0x156277825b0792 0x482086c18f04e9 0x106c29c828f072e 0x4320e7c0f7036a)) (q (w 0x34402a410d81b2 0xf240e7810d086e 0x15600c825b09de 0x7dc47781b108e5) (w 0x43600c801504b6 0x34412d83fb079a 0x163a0e7c0eb09de 0x9d2104c5ed0692))))))))) (q (q (q (q (q (q (q (q (w 0x283c4d4420f8b12 0x26a43f542a58d32 0xd0e4bf87dc85b3 0x7221a3c18b19e9) (w 0x7262e487490caa 0x22bc3a4865505b1 0xd0a16cc5c90392 0x1cc0f186630346)) (q (w 0xb6404587dd0482 0x34f430785510bc2 0x228c39781c9115e 0x1d2439e87450cea) (w 0xa0431341c98b92 0x91c039825b022a 0x3c29d853d0fd2 0xb1c09083750392))) (q (q (w 0xec29e851509e6 0x13bc0da85390af2 0x6cc00780550032 0x3641fc405584b6) (w 0x1560e7805503de 0x17b208ac0f71521 0x2b542de82a70892 0x59c13a41c987a2)) (q (w 0x96c0e481c7039f 0x3c29e84ef048e 0x7bc07b81c68483 0x96c1398a9702ce) (w 0xa040d9820e838f 0x14f4123825b038e 0x14e20e3c241001e 0x664454820f88da)))) (q (q (q (w 0x70c0de81ef00be 0x96c2778167031e 0x9040e38b010032 0x91c2e087490cea) (w 0x96c27781c8838f 0x14e4634828e8393 0x63c0f781b50fda 0x6412d84ef04ea)) (q (w 0x14f43ee81c90fd6 0x228c07a800f047e 0x71c3ee85c10e7a 0x71e007853d047e) (w 0x1d2433a81cf1ba9 0x71c3ed82470b82 0x3c29e805504b6 0xb1c4578828838f))) (q (q (w 0x66429c828f0af2 0x17043a48675144a 0x184a0e4c247104e 0x252c4378723086a) (w 0x15e416385990406 0xe841d38539051e 0x37541a280430332 0x96c03980fb144a)) (q (w 0x1d2433a8655048e 0x1cf4451873f1186 0x7242e487450e5e 0x22bc3f641c984b6) (w 0x14e41478579058e 0xafc3c48c39036a 0x13bc27981c90fd6 0x14f402a801904b6))))) (q (q (q (q (w 0x1f720e3c1c7001e 0x1f6c11f81c981ea 0x14f40e380e316d2 0x24c20e3c055001e) (w 0x73e12d816704da 0x80e06680d303dd 0x32c0c585b31bc5 0x5412d810704ea)) (q (w 0x14ec0e3886b166a 0x62c23440cb801e 0x9d4007853b031e 0x32e0e3825b0196) (w 0x32c580818f1ccd 0x32e007853b038e 0x2ac2ad81a10a21 0x54c02580510b32))) (q (q (w 0x14e442182030af2 0xe741d581670f3a 0x375415f87810332 0x1cbc0388a25068a) (w 0x3ec328875101c2 0x1cc12384ef01c6 0x96c0ec40518fd2 0x1cc065805101fe)) (q (w 0x14ec0e387e910d6 0x15400c800f0a7a 0x1c6039862680a3 0x14ec29e87e904b6) (w 0x2ec41a80f5001e 0x154007853b104a 0x2ec3ee40cb80a2 0x3d43e981c78fb6)))) (q (q (q (w 0x14402a800f0a7a 0x2cc40e341d98196 0x6c5a083468483 0x17a426684b3021a) (w 0x28f42de841b0856 0x764120816107a2 0x14f400c80550196 0x96c028800f0a76)) (q (w 0x6d4107410d89de 0x9040b082d703de 0x6402a80cb03b2 0x96c028800f0a7a) (w 0x180a107c10d09de 0x3902136c5ff09a6 0x14a4147826d0ade 0x106c2d9801504b6))) (q (q (w 0x90410784b30832 0x6402a805103b2 0xa06065800f0a7a 0xa9e04a83b30159) (w 0xa9c68687b70edd 0x9d4128802d004e 0x7bc136818f0ade 0x14e40cc81b1036a)) (q (w 0x1d2432a86750502 0x106c20c85b30b92 0x32c0ec82410966 0x3c29e801900aa) (w 0x434277825b00a2 0x80c13a402d841e 0x18040f78497031e 0x2bac3888539036a)))))) (q (q (q (q (q (w 0xcfc016861b0856 0x7641208161041e 0x14f400c80550196 0x96c028800f0a76) (w 0x1f7a007c10d09de 0x8fc3f940199982 0x20d2016c7f10ffe 0xa32028c8250176)) (q (w 0x379202ac28f1bae 0x2672065c4750902 0x1112086cb4b109a 0x1e6c26341d98a76) (w 0x23ca107cd49098a 0x1a432c861d0786 0x16a41ee424180c6 0x26cc3fb8241138e))) (q (q (w 0x1cc03487d71aa6 0x1fe427783448503 0x33040eb82ff0a32 0x289403981b9065a) (w 0x14643fc41d7848e 0x1fda153c5790796 0x179414f42d7926e 0x13b433b86410782)) (q (w 0x8043fd817b0cb2 0x13bc16b8599043a 0x1d14397873d0ff2 0x1d2433a8dd5144a) (w 0xb7c61187f7048e 0xe8419582e705c2 0x17243a38985065a 0x2a84401417b80e6)))) (q (q (q (w 0x14542a285130ab6 0xcac3fb82df02f6 0x1cc0dc85bf1846 0x1d143978747130a) (w 0x1d2433a8dd502ce 0xa9a0bdc2470b92 0x8062cc85a1063e 0x374a0ebc59103ad)) (q (w 0x75c68387f5096a 0x6640bd82ff0402 0x19d44c2872f144a 0x17243a487470e8a) (w 0xf5c01682470532 0x261a0bdc5bf0372 0x5ec3eb41d789d2 0x39b473b86028403))) (q (q (w 0x1fd42ad815101ea 0x32ec68385990ee2 0x176c48682c70c12 0x20042e387450e5e) (w 0x15ac2cb429f8bba 0xf62153c3310742 0x237c17083a71b0a 0x8f43eb8e5f054e)) (q (w 0x178414f82470486 0x1fec2d285e30bba 0x1d14397873f1186 0x1fdc00387f10b8e) (w 0x25bc1ac8cf8853f 0x261439f888d172a 0x28a153c5c10e8e 0x35c04340a3896a))))) (q (q (q (q (w 0xb5e0a88e6c810f 0x254216cc3cf05b9 0xecc49a42dd88f6 0xd1e2a5856a8687) (w 0x29a21e3c3110d19 0x13bc5b543cb829a 0x1b6122806c879b 0xb02122c14d0bed)) (q (w 0x1cc09e42c181ae 0xf8e5b083e2827b 0x38b21fcccdd0251 0x7ba1fdc4790962) (w 0x42c08384038022 0x11162458128887f 0x3852224c0cf1959 0x26542738457876a))) (q (q (w 0x11a60a9842114d6 0x339433282dd1409 0x207c21180d511a6 0x1854234882f0176) (w 0x207a234c1530916 0xd0a236c0bb0116 0x54c24584e714d6 0x54c1a18a2c88e7)) (q (w 0x11b4417881f0916 0x11d6236882f12aa 0x125e05d8955105d 0xdca22bc3b308ad) (w 0xf6442482df0ada 0x17842c0867d1336 0x215430886131102 0x2832269c3530bde)))) (q (q (q (w 0x54c245849708ae 0x20ba24bc0bb105e 0x1c0a283c0bb096a 0xdcc05f8091006a) (w 0x15cc0a281490e12 0xb1c08180f503ce 0x20bc08b87c109a6 0x165a01ac0850176)) (q (w 0x8f41218d3d068e 0xe84432858105ca 0x10d415443739c1e 0x1cbc283803506e6) (w 0x1d1446188a3130a 0x217439f873d0e8e 0x17bc25f88550b92 0x21640a983530916))) (q (q (w 0x2ec41784970842 0xe6c118858c806b 0xdce07983130292 0x7bc101807f0889) (w 0x4a224bc15315ea 0x134e03f80ab004e 0x3b4283c1071a81 0x2541b984d30e06)) (q (w 0x115c01a8e150966 0x2ec41781530916 0xd605d882f12aa 0x115e1d984b309bd) (w 0x11cc30a847510b1 0x11d601a881f083a 0x108c3e784690ebd 0x20bc04588590c2a))))))) (q (q (q (q (q (q (w 0x122c01a881f08ea 0x18542938644806b 0x207c23688590846 0x1854761882f0176) (w 0x11b442c84230916 0x11a641780bb103e 0x11d6245814f1489 0x11a4269c4210c2a)) (q (w 0xcfc6558cc888d3 0x153c3be45118b66 0xd62348859006a 0x1e1a234c37d1891) (w 0xde45f3452986b6 0x278c4bd437b86f6 0x1fac04587da8aa3 0x86c11085208ad7))) (q (q (w 0xcb40ca832a8443 0x15c611f886a832b 0xd8e270836309c9 0x16261df88bd1a55) (w 0x1fac2c6c86305d5 0xbac41345e5904e 0x1fac4318d1d0846 0x36c453042eb906e)) (q (w 0x1ca43b28baf0696 0x1c74489871b130a 0x218c4378e7f0af6 0x150442d830510a2) (w 0x20dc3f582eb0a7e 0x17962f2883685d7 0x23c69e84f10c1d 0x1c6c36e8765069a)))) (q (q (q (w 0x15044288c8f0e3a 0x129c7428d1d03f2 0xc1451487290696 0x15ec41b87d110c6) (w 0x108c65e885b10de 0xbae17587eb0bca 0x1fac2f284230ccd 0x1fc06a8e6289e3)) (q (w 0x200415b879f090a 0x1bac0a8844700ee 0x32ec07880eb0f06 0x15ec1828a290e52) (w 0x1fac2118cbd10b6 0x20dc43782eb01c6 0xbac487882685d7 0x20dc27887eb10c6))) (q (q (w 0x2ce2223c0a305d7 0x23ca278c42105fe 0xe8403185e5927e 0x2ebc4f6832b0abe) (w 0x230c4418985102e 0x17a645587170e3a 0x2a7c0cc80f51231 0xef447986c91226)) (q (w 0x209c56685e909e2 0x2144437857b088e 0x216c43185d90a82 0x1fac1758421197a) (w 0x2c5a175c7eb052a 0x1b540e04335866a 0x38c5c5828a888f 0x1b4c32a867501f6))))) (q (q (q (q (w 0xbac03988511b2e 0x108c4138421106e 0x13c6000825b0526 0x1f440718e4310f1) (w 0x13c4007885b157e 0xbac03980010526 0x209c2108837077e 0x226418d44f18846)) (q (w 0x35d22f4c3bf1a56 0x21c44c9843506f2 0x230c44580e107ba 0xefc326864b0ca2) (w 0x39407380ff060a 0x1cc431885b0bd2 0x209c210883705d6 0x230c4ad45e98846))) (q (q (w 0x3fc5c0864d02ce 0xcc0a783f88bef 0x83415b81910f3e 0xb7c22684ff1866) (w 0x193446183dd1142 0x1cc0dc85e901fe 0x108441b83bf05d6 0x108c41384f104ce)) (q (w 0x2b340b78c5a87f3 0xefc27883f910a2 0x10842118837104e 0x16ac4f743f985d6) (w 0x5bc35a84f90da6 0x230c44188c089e3 0xa4c5938dd50cda 0xbac12384f10002)))) (q (q (q (w 0x2b6c17544f990a2 0x150c4ab86ea8bd3 0x1f467d85d901b2 0x17a4000829304b6) (w 0x209c42882eb0372 0x289227cc3f909f2 0xb1c0cc87410cd6 0x3a0c43c85e98516)) (q (w 0x15d442d80a3106e 0xa4c12d800f10de 0x182617584f9048e 0x17a612385e90511) (w 0x78c156835d068d 0x1abc3948d250b32 0x7e40a482c70e82 0x98437581f70122))) (q (q (w 0x54455285e904c6 0xd2c3c18499094a 0x216c61083010af6 0x1cc3e88a7510de) (w 0xfe427c824709e6 0x3a0c304880105d6 0x1e0c0a88b0483c7 0xc141a58a9d0932)) (q (w 0x15dc178850e86bb 0xf340f38ce90322 0x1bac1ae885b0a76 0x16e4131827904f6) (w 0xbac12380730372 0x13e40f18e830c12 0x16540da83cc83c7 0xe7452d42798a76)))))) (q (q (q (q (q (w 0x126416384df0e82 0x216c2bd834b06ba 0x26040a786eb04f2 0x1cc0f1873b090a) (w 0xbac1fc84f9048e 0x21bc74186091002 0x1cec242855483c7 0x20041fc84f903c6)) (q (w 0x28c41b41e38c12 0x2e020f1c1e304f3 0x1cc39d80011782 0x322c2dd8b8c86bb) (w 0x1a7416a82c701ea 0x27d407f81990ca6 0xfe6175824700e6 0x248c29d887110b5))) (q (q (w 0x1c42dc88a10bee 0x193446183bf048e 0x1944397864b1116 0x20dc175807301fe) (w 0x12fc0f1882707f2 0x8ba27cc11709f2 0x91c1ae450f9416 0x13e617584f906bb)) (q (w 0x1cbc450892310f9 0x194408b88c31116 0xc6c1ae864d0c96 0xfe441b84f901c6) (w 0xbac12381e3104e 0x3a0447b41e3897e 0x50c21e849485d7 0x1c041b4435d824a)))) (q (q (q (w 0x15c21fcc64b0caa 0x2ea4369449583c6 0xfdc5ee44f99b62 0xb94175455587ae) (w 0x1fac428816f077e 0x18642aa80008bd3 0x216a2aac571092a 0x15542f4853b1b5a)) (q (w 0x15c424a884510de 0x216c51988508aab 0xbfc18281990876 0x3fc20389f50ca2) (w 0x12544228555048e 0x12562c687eb00e6 0xf6c1e083c31ae9 0x96c145455587c2))) (q (q (w 0x16362338ad28ae3 0x20dc30a845315a5 0x109c03982e509e6 0xf5c21284f10fe6) (w 0x1cc172858d0372 0x19e43ac8dce88a7 0xc3c47986ab0da2 0xe840218519127e)) (q (w 0x3ec5bd89b1074e 0x1cac2d08a250b32 0x91c326866d0d62 0x1cc17282ef0aba) (w 0x185456e40439062 0x13cc02188370916 0x109427887f3084e 0x1e42187c1b907ae))))) (q (q (q (q (w 0x19f2187c30f08a6 0xc3a1abc3570782 0x109c27887f30526 0x18545a1430f87ae) (w 0x2cbc3a485c7106a 0x20dc18781891056 0x10c27887f309e6 0xf6c27c8d088087)) (q (w 0x126c24f83bf067a 0x230c37b8b1e861f 0x1fc43f983bf09ae 0x1fc445087f288a7) (w 0x1bdc1878b1489af 0x125422984d71186 0x1fcc3fd87f10e0a 0x3e437480fe861f))) (q (q (w 0xcf4571897488a7 0x127e6d4849f0936 0x2f9a26bc4a118e5 0x26dc45182bd1a86) (w 0x1cac39482cb0592 0xefc2ee8da5124a 0x40bd87fe89f3 0x17a604687f08b1b)) (q (w 0x43ff8b5b0b1a 0x332c29b458d9002 0xa5c2a382ff0646 0x3a243f880070fe6) (w 0x39842bc87b311be 0x1cbc1a08da50fce 0x19d4441888d1116 0x1cfc39e87451ade)))) (q (q (q (w 0xaf415885c30e92 0x1fec2df88030bba 0x1fe42ae81b909e6 0x225214bc2470b1a) (w 0x6cc0da828d0b9a 0x494383813f0272 0x137c44e8085058a 0x1dcc1ce877109ce)) (q (w 0x108c22487f90fce 0xa5c3ff814f089a 0x16342ae85790fe2 0x1eb407381a28273) (w 0xc1c0d142c58cc6 0x28941628a1f172a 0x19d4445893916f6 0x4e439a87290e5a))) (q (q (w 0x1fec2c189dd0cc6 0x163412382b1057a 0x4e63f8808d0fe6 0x2894331884d0345) (w 0xb2c32a867513ba 0x4e46d289250e6a 0x91c15882bd0ff6 0x1fc404687f30b1a)) (q (w 0x263c32b88de8273 0x1fd4228845f0942 0x1fcc40185dd0ff6 0x4e4404408d811a) (w 0xac415e87f1011a 0x16342ae82471006 0x338c4268628811b 0x53c33f84df0932)))))))) (q (q (q (q (q (w 0x222c3978b7b1cc2 0x1d3c3ab86550cea 0xd043f9839d0eb6 0xaf41588007151a) (w 0xafc3c584851006 0x16342ae87fb0846 0x4e63f887ff048e 0x23409c8b330fe9)) (q (w 0xa5c123858d0aba 0x1cb449c8b16811b 0x4e62c6855d0b42 0x1b441588e8907b1) (w 0x24fc27484fb0e26 0x11c2bc821d0a72 0x26c46d2819905fe 0x1cac5bd8a2502d6))) (q (q (w 0x91c2ae866d0d62 0xe9c1d082ef00e6 0x13cc3fd89b30272 0xc3a09cc2470b1a) (w 0x2320b5c3d708b6 0xffa046c7f90272 0x14a43414139863e 0x22e40fa8d7906fa)) (q (w 0x2c443e48d8b0376 0x15743fd85dd057a 0x91c2c6808d0a2a 0x16342ae8163122a) (w 0x17a20d1c247011a 0x68c40141bb88b6 0x15a423281ea8347 0x1fe451a82fa83d7)))) (q (q (q (w 0xabc475805900ae 0x137c1da89490c92 0x2c1eb8423090a 0x23744a440578122) (w 0x108c02b84df010e 0xd3c3fb4057890a 0x353c2a087f90f56 0xb52043c0011a3a)) (q (w 0x1f5c1238297854a 0x21e4018423010e 0x12940e0887f1bed 0xaf43a7866b0d92) (w 0x1eac1dc834b0562 0x91c32b87fb0ff2 0x3acc1ff42a58002 0x1d8c33a86d90382))) (q (q (w 0x13fa162c87b0ed2 0x6640b38a351732 0x24e433781c11baa 0xb8454542fb80e6) (w 0x396450f8e89074e 0xac415e82fb0ec6 0x177432b82a5058a 0x1fc41df80010ff6)) (q (w 0x1cc0d187f7048e 0x1fc426880871006 0x200a043c7fb010e 0x1fdc00087ab069e) (w 0x353c3fc81311a96 0x54c02441318262 0xe742868ebd10c2 0x32ec2cf855b0ee2))))) (q (q (q (w 0x68c3fb82470b32 0x111c1ff40498fae 0x14cc30582ff0332 0x1242bc81d914a2) (w 0xbec39682bf0f16 0x91c04384ef0a76 0x403981a30fee 0x1fc41df81310fae)) (q (w 0x202400041d98846 0x1cac2a98a1e854b 0xd2c25288c50b32 0x177416582c90cae) (w 0x21c3fd8803058b 0x108c3f881d90ff2 0x409887d7048e 0xc1c3e48802860f))) (q (q (w 0x15c40441d983b2 0x1dc43f8849902a2 0x1fec62a82c50696 0x409887d7048e) (w 0x200c3fc87c9010e 0x282c19f8a0880af 0x294429981b50506 0xafc3c580490af2)) (q (w 0x91c00082fb0e5a 0x68c3fb853b09de 0x29d416383f70fae 0x1f5c0d187f700ae) (w 0x15e04381d90262 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136901278269492),(1,38387305946432196829683774),(2,874060930009149361765644689460),(3,968391029953650740),(4,387322213545590788),(7,15504023733),(8,119860593524869),(10,163),(11,119860593524871),(12,13577812536933120475216),(13,119860593524883),(14,8449599695888791535749),(22,1117010369560608820),(26,1139537164662710374),(28,59243416400319521383055493),(31,13209129821303330324487),(33,963825851366547497),(36,7464501206634653786260161776435252),(40,1139547059529613432),(41,6494006103054195196039),(42,1116997172468170902),(43,1121520014353686580),(48,1139536064345866327),(53,3800484181234002763814),(54,2751758353),(56,11946606633),(61,11275468937),(62,1026939476591943827),(68,139103724535895),(69,139102516093015),(70,810704014798127145),(71,8276169015705756936495347660415054),(77,756661368556019752),(78,9187550532977523703905),(79,9187478468785342161058),(81,15101255893),(93,16979255381),(96,75263823593770421912248452),(97,896305396423114884),(98,53332488618006),(99,126457663250575),(100,117661972979867),(101,8302030245798761267240),(112,3481929),(116,572025880273846364),(126,1121521665768611924),(128,68010268698602297355378833),(129,8191322737215798485137),(130,4095641104608263618604),(134,1788082989532782610),(135,1139533859148005463),(136,122060220809414),(137,860284847150874779),(138,1040449723772059783),(140,8560320698775009263749),(144,16040706239),(147,11073994836),(149,871548174962827122477841588253),(150,8080633258976881049740),(151,43985162911752),(153,8228184702363708260488),(154,125358352932996),(155,876630),(156,12617996332616565530693),(158,1860043277530226697),(170,140754468700379),(171,1139534415213011092),(172,1616862093402497118),(173,136901949825159),(174,1121518367436087446),(175,36573917203493956090380329),(176,1139534965237276850),(177,4685959440113609506864),(178,1715930838569099349),(180,495449291633590320),(181,64684172740252481725300777),(182,8302025743848468381841),(186,31133455853815995061370920),(187,70126220910809875941359782),(188,10773348923201055662084),(189,810714459084849193),(191,8523395679932774629508),(196,1026920227353051177),(200,810742502202318980),(201,1026915284316102788),(202,99143871148965503038455812),(203,3984960646214729842773),(207,1324083581899038726),(208,14228693133),(211,26642366473),(217,127006345150599),(219,1035923583082487942),(221,7932910668354020941876),(223,116558702551124),(227,1139528367697362984),(228,92369110876200),(230,3800484180133484576809),(231,89467189116013653673713672),(232,222108462727197),(233,37480611550193828399554588),(234,1819630179841818677),(235,1071983716048068679),(237,6788973842805157511255),(238,70126147164344535259332741),(241,138555177050236),(242,1121514519010779269),(245,4612235513112969232461),(246,968389381894119521),(247,9798992004),(248,1697925787183595597),(249,567044850418962585529831628948),(250,1819524075560099884),(251,102266259734690),(253,13578406989543475290157),(256,810740300024291380),(257,99516339626118),(260,1135045110847193262),(263,871547570499917315161912098860),(267,1720444884831576111),(271,4686036000207494955093),(272,1612345296145604655),(273,7305671852795540676743),(274,4543789646985221830500938738106503),(278,1022608294704956338390071697430),(279,1044962122311254214),(282,139103723774005),(284,175930383654953),(287,8120885333),(288,1531384958538129417),(290,66498742205438372548231252),(298,10470015101),(300,1787960941393371154),(302,828761848916811924),(308,1612358492500017239),(310,1139548160517742809),(316,1135030815450693718),(320,881516075447548608769446805513),(322,999917328065257639),(331,4161142825),(335,64986404204177634341191732),(336,38387305919409498479910956),(337,15385611477153242325044),(338,136901278531636),(339,572025880273592390),(340,32040076422541273759072332),(341,8560320698775747829966),(343,8080615255569863442484),(345,13909417057456269074461),(352,68916889244792532868792477),(358,98966516703367),(363,1013423728363749521),(364,1013430327178879111),(365,8302007728900404797575),(366,77380587557302186171629781),(372,99140329820012491479351337),(373,3726625153942196494372),(375,229256563826773),(380,116561924366468),(381,15533280033379619045417),(382,136349911810101),(384,69824827482120),(390,1860047126156468231),(396,126458200178887),(397,18790817814),(398,126457663250566),(404,990909026748571795),(407,180325276221445),(409,12839492374438441811996),(410,486444290798125097),(412,1121514519010222121),(413,4058770141607283441705),(414,1837526928123871308),(416,1711437685778587740),(417,76472860107361394892087380),(418,911213337948105049311302459400),(419,37480722248663321169739820),(421,69825901346903),(422,1540298698364862486),(423,572025879065829446),(424,64080337249461892902092932),(426,1013430327178879126),(427,2515281263158786781188151438852124),(430,41875225651924305748111722629274124428),(433,9445746397715736666272),(435,67707446749699107198189704),(436,15238595941778422685775),(440,15906668685),(441,569519521387300352600585650311),(443,202317387915335),(445,1720444885033164879),(447,1139529467276009619),(448,68629144009654251201440942259461283910),(449,314473948358500805854194155564),(450,1842030525603495980),(451,227057674674255),(455,32040334654437557770166290),(457,1044962122311327879),(468,1657385142790660173),(472,53332488470545),(476,1860056472005165118),(477,11275468809),(483,70126220951342823417462991),(485,8191129076933927813265),(486,1121523316177617062),(489,572025879065509936),(490,981902380739747986),(497,115457101809193444918804556),(498,1121518367436087494),(500,122060287959250),(501,307041169708493863709275947036),(508,1265581320789745743),(509,1153045214363517085),(512,68010121088617062100770900),(513,981897982155833478),(514,124832438024648248009474088),(515,6510133289),(520,62870636653085369849487502),(537,15237452008780970213426),(538,186923352809557),(539,118207298977924),(540,92369446150184),(541,1914085373479559176),(543,927853683961716870),(545,122060220710995),(546,9335065899184659005580),(549,59485103001838241747684603789626900486),(553,224868919074857),(555,68010194893611054184792209),(560,24696963117),(564,1720444885033148487),(565,34438048597088636893329268256815075829110528131116),(566,1139537157682937943),(569,633901772974213054940499288148),(570,9445872500154570563741),(586,138546787311701),(587,76472860093831900822642822),(591,15054128499942419603543),(598,38085074455495893823635532),(606,153942903357462),(613,108207052182773767940718695),(615,202326045106217),(617,1139547610023649437),(618,108207052182773762571952211),(619,14093884498192760496175),(621,1031444175731146949),(630,213861857525859),(632,55531041890345),(634,1139534415213011077),(636,314474552969110680293866119216),(639,1121523316177797284),(640,76473782494107422634033309),(641,1585336894333091919),(642,77379554481080115716661393),(643,68010268414839232853581966),(644,8486430124843791220886),(647,8560329705974331457670),(648,9261301474976778084557),(651,202317522370657),(655,1040457422433755271),(657,999917328065019987),(658,68916889267328125742186644),(659,1139547610292166869),(660,1711436586065436741),(662,70126220694607953547804804),(663,131404995559591),(676,8191322747111268794503),(678,118761685827679),(679,991249),(680,53332488298518),(681,15385147574503235821645),(682,12544263402266236141574),(683,1612380483202375750),(684,108205649932928860409086015),(689,8523368657784918950023),(691,118209849376915),(693,6198664521646495924264),(696,101167217819798),(698,8449568153646822473861),(699,138554371571884),(703,13909844948905871671304),(708,463918596079779862),(709,140754468741339),(711,16040706222),(713,995412629462950021),(714,8560329707621182726294),(717,8449613206687674122437),(727,1878068121400131634),(744,90712930852872),(747,1013428127954018461),(754,841831266974903526348243910660),(758,138555311210682),(766,1013428127954239645),(771,1022660578643478133876143570994),(774,116558702215221),(783,2891784),(784,1950159796942741512),(785,122115601665565293843791916),(786,1612356293946564646),(788,222652312633348),(790,126039962567322489536028740),(791,2793513),(792,53332622753860),(793,4686036011203483672663),(794,3547445),(795,12101501013750364815428),(796,136353669955671),(797,9335119967121145446562),(798,3481873),(799,5050889511737605886553824491986996),(800,1751958533056086060),(801,1769972931565568044),(803,15938558890169411821616),(804,8302021207809422663822),(807,180333128196166),(809,3514649),(810,3547417),(811,69824827482160),(813,3252517),(815,3350821),(817,3252519),(819,140754200232105),(820,3350823),(823,3449129),(824,1121523312151003272),(825,2582850441485029261320),(826,3547433),(828,1769972933713313868),(829,6493974569610130817159),(831,1819512527466643500),(832,65289927304980062171430920),(833,1824016129241759820),(834,218259904036963),(836,16711590052),(839,1126004372998078621),(840,279249567927812104),(841,1860056472005361702),(845,4021845121114304888878),(847,3547457),(848,572024229798355038),(850,3252549),(854,3318087),(857,9445746397711977652305),(859,2941257),(860,14056914439506230026321),(861,6308945939),(862,14020088505353087189077),(863,1783483732595425356),(864,3318109),(866,1612464595372122159),(867,756685010740740136),(869,136349106503689),(870,3121493),(871,14832050273),(876,3449175),(877,138555109081141),(878,3514711),(879,10470015029),(880,1026900988382969956),(888,945851479941218425294440882286),(889,180333262413892),(894,66526963794000),(895,963850593599782998),(899,810728206269186100),(900,8117351107838344331409),(902,563005485268828245),(904,1076479072627450006),(906,1040453574210543823),(908,3449191),(909,3481959),(913,37480722248671019093557292),(919,3481969),(920,119696643221691613122904093),(923,1860053722890649650),(924,126039962567322489535766569),(928,1860056472005304382),(933,131406002446487),(934,1044962122311188649),(936,3481897),(937,140754468700371),(942,69827109331031),(949,2150175606465544499997794957099037),(950,1013429776952729726),(953,202318528946193),(966,7220787912409933663545093641322532),(977,1040449722765156487),(981,1035926876180766772),(983,1035946675980648595),(987,2293777),(989,140754200363177),(991,15053020599040051159118),(993,1612345298226176079),(994,991240),(996,1035926878865449012),(999,1153060607123431581),(1002,6490685541978626338274667506532393),(1004,125352781979717),(1011,202317387923497),(1028,12080873597),(1029,7748727289405614060789395989651518),(1030,11275468849),(1031,9335174022963675193557),(1032,6493974569610130817105),(1033,1116972980930379896),(1034,101167217918085),(1035,1603340847884836949),(1041,202315508613165),(1049,193528878342224),(1062,153937466695687),(1067,9445872497404046262422),(1074,202316515500080),(1076,123625283092460846325055492),(1081,1139534415614607388),(1083,828761848849604741),(1084,104465954152598),(1085,1720444885033271358),(1089,3416421),(1090,4058770140507771895876),(1091,53332488617992),(1092,6510313480),(1093,3383639),(1094,3416445),(1095,572025878931578972),(1096,4612235516962065334364),(1097,4612235513113774637133),(1099,1720444884832018494),(1101,1121523316176986153),(1103,963862685744357416),(1104,186923151450197),(1105,3383679),(1107,4686036004056188289104),(1109,1612349146651205702),(1111,572025880273862718),(1112,7464233776523039370340580437917740),(1113,136901949825174),(1115,3579091739247999860758),(1117,210562987049040),(1119,69825901289489),(1121,3416405),(1122,4612176960270029504558),(1123,3514721),(1124,77379554490089513927573649),(1125,53332622688273),(1127,436900846270488598),(1128,7674566190327542120583),(1130,138001461330070),(1131,76473819383094722090934476),(1132,572017632124321840),(1133,3137905),(1135,32039854985043497118449708),(1137,101167217746067),(1138,117110337872019),(1139,137454121820307),(1142,9445872497403173912738),(1144,9335025395928627650708),(1145,186923755413586),(1146,3416373),(1148,2924885),(1150,3911142141423495331921),(1151,436899747094724676),(1152,1071984270166769833),(1153,9335034403677772824780),(1154,886430358055547184898269569122),(1156,3449209),(1157,2629753),(1158,8120680496),(1160,1315106069458231300),(1161,3383655),(1162,1616862093603823717),(1163,60479649841193),(1164,116010826121366),(1165,9335052421375286984858),(1166,9335097462319832473764),(1167,12545173125541533229092),(1168,4686036005155095838768),(1169,111225750629473961313173532),(1171,959367887847833757),(1173,12349513876),(1174,1035947775090065607),(1175,77380587539285585618550941),(1180,3449161),(1181,436900846270709768),(1183,32039670540121858879045636),(1184,262474420308376188456381071364),(1185,9298203974172413624516),(1186,1661854653530554376),(1188,8302016732799110881332),(1190,76170886956420413016080517),(1193,2793801),(1194,139102919516317),(1195,127005942497415),(1196,626464158473250091408106291333),(1198,8707655931443081740421),(1199,15385147562958699274317),(1200,137454121795771),(1201,124259512541371),(1202,1724931989905834064),(1203,1062977070778040389),(1204,33249260523574189116170278),(1206,101167217746053),(1209,1531277205324840989),(1211,14906410433264178561068),(1212,23623114846),(1213,23623114844),(1214,1153058409375523029),(1216,14295474323),(1217,38388006945227194952753220),(1218,3514697),(1220,5369282568),(1221,990912325283455124),(1223,4686022493256701829161),(1224,120411020517526),(1225,180325276237865),(1226,77379554463065167384281233),(1227,193520556818449),(1228,186923755470933),(1230,218254266122244),(1231,940904556004053346858570825820),(1232,9150598490336890331256),(1233,38085258972478975867797580),(1236,2293801),(1237,1603350193733673028),(1238,67101803230257777208434838),(1239,140754200363189),(1241,1026919676791791668),(1242,2293911),(1244,1237113),(1245,154487088627780),(1246,6778789929),(1247,9445872500154771898583),(1248,12349513892),(1249,202871976296500),(1251,881501563282706316697627066372),(1252,2433032),(1253,10773389486384832880644),(1254,16912465973),(1255,180326417088520),(1257,125906430894253),(1258,136901345706132),(1259,436899746759098376),(1260,98967321813032),(1261,180326417088580),(1262,1783483730447679532),(1263,4612235516961729716306),(1264,563005484933226578),(1267,53332488536072),(1268,53332488536105),(1269,216195324518252552),(1270,1477236208819634246),(1272,14093884496543895789647),(1273,53332018757661),(1274,3221561382),(1276,446499648925451108525249122385554298781704),(1277,16711590021),(1279,68915413117926276724334644),(1280,9187519004480455909527),(1281,14966071337),(1283,495455339148984400),(1285,117661570228358),(1287,3449113),(1288,4161142792),(1289,4161142806),(1291,2576175538225186111841110199746604),(1292,202326045212720),(1293,136904768684213),(1294,972895731307806868),(1295,38388006936216696827510830),(1297,1121523864994226360),(1298,162730942472230),(1299,1612349146651058246),(1300,15237506057473788264470),(1303,335908),(1304,1720444884832018526),(1306,1121523316177813670),(1307,187472101801992),(1308,557138911847139861564047941684),(1309,1013430327178879174),(1311,102769025321361849212117070),(1312,436895898468384797),(1315,7342632901535245418628),(1316,1139547061006106844),(1317,16040648878),(1318,495449291499372607),(1319,7637744768020833730696),(1320,1121527164602982598),(1322,1071984270167023791),(1323,60479649595433),(1324,69521019982594984262156422),(1326,4058770141607484588068),(1327,1612358493842235462),(1329,573457),(1331,14094969866804146307119),(1334,71335183677959147806695588),(1335,576949881743031782161312530582),(1336,101167016493177),(1337,101167015452695),(1338,1121523316177961144),(1340,1071953480082833553),(1342,9445872502353861918882),(1344,1013431976379195542),(1345,1035944471051493460),(1346,1035945576267300947),(1348,22012264465),(1353,1612349146651090982),(1354,9335047913926496157736),(1356,101167217893526),(1357,76473819184912146277613718),(1359,1612349146651205670),(1360,1657394489109307440),(1361,101167016493119),(1362,999900284091367574),(1364,8117310574342186369157),(1365,1612345298226036774),(1366,197369115754501),(1367,123315045764145496264917068),(1368,139102985871469),(1369,97318457376933),(1370,1135044010866114729),(1371,572025879065829463),(1372,3023169),(1373,1013430872974721164),(1374,38387453520385336395939878),(1376,77380587557302186574282965),(1377,1720444885033402430),(1378,972895731106103367),(1379,138553901416550),(1380,1130533264211607716),(1382,1135032458745126981),(1383,102769025321356900939972684),(1384,1139547610023633080),(1385,50583239688200),(1388,1153058408234655928),(1389,6778429481),(1391,9334975827192111644812),(1392,999917878962077875),(1394,9445872497405791477956),(1395,139104060407987),(1397,1130522268155822230),(1398,115465624213971494951698470),(1399,76473782494107422701142173),(1400,3023129),(1402,118209647976595),(1403,91817341485097),(1405,1531277205727518788),(1406,1585336894333083677),(1407,1585336894333083733),(1408,12148048020),(1409,138552692867125),(1411,140754468692125),(1412,8117540287063797440669),(1413,9335025395928627847325),(1414,68726255427601),(1415,1117015317564457080),(1416,1612358492500041798),(1417,193520556802127),(1418,1585335794821480533),(1422,1657385143259996197),(1423,193520556744781),(1424,24696938593),(1425,1126026365982359730),(1426,1711436585126076507),(1429,1585335794821406800),(1430,1720444883556851799),(1431,3547177),(1432,991273),(1435,1117010915222388856),(1437,8560320698774942032005),(1438,195720251220004),(1439,8560320698774942154901),(1440,140754468577477),(1441,140754200232117),(1442,727939876666342372480336977925),(1443,1612345298024325127),(1445,18790817797),(1449,1612345298024915023),(1453,1139528365549494324),(1454,1603336998922854436),(1455,2751758344),(1457,210015244501051),(1458,13135667103081949831245),(1459,991254),(1462,990910129817288852),(1463,14094897809210108289103),(1464,108312969494662),(1467,1531274456545288211),(1468,1026940575633997924),(1469,1333121018260430853),(1471,76170185763930494244798588),(1474,14094897809208564785231),(1475,8302034751047588880529),(1476,8117535783463230546077),(1478,118210252128422),(1479,972895727079120967),(1481,1720444884026376251),(1482,180326148710470),(1485,99143871148965503710101574),(1487,53332622835720),(1488,7748194937404919201578057411706924),(1489,1531274456948449348),(1490,13578389044424063328273),(1491,9335169515514481582200),(1493,9335115471767049961634),(1494,4058747605463849050150),(1495,180326685523973),(1497,886432171481282684980134993958),(1498,999917878961037335),(1501,188022327394323),(1503,68010268698602297154076817),(1506,810733704968315012),(1507,14942434715138039472204),(1508,14610393321811267543116),(1509,1121517267924459668),(1511,186923151433747),(1512,972895731105652807),(1513,70126220933327874010955926),(1514,7859209291242790887558),(1519,436900847076155474),(1520,1860056473280561214),(1521,126457864577158),(1522,69823657410009289765077124),(1523,1720444885033402462),(1524,8117490718327281189009),(1525,7674638264415596716172),(1526,3022856),(1527,1022594089162317438359349944390),(1528,16040730798),(1529,1585447395251576900),(1530,1026922432013565992),(1536,130307430326404),(1537,99143944944950097314693188),(1538,13209454080476299665487),(1539,1540287703718486023),(1540,18791145541),(1541,8412683654553561759844),(1542,1531292598890307652),(1546,8120967262),(1548,1139547610023657656),(1550,188023401275411),(1552,4685936913315822444552),(1553,1477236208819552264),(1554,69521204589670402033369222),(1555,8486475169637499846790),(1557,196819494387791),(1558,1720444883556876350),(1559,495449291499372592),(1560,1139548160047939757),(1561,1121526065091354820),(1562,92369111253032),(1563,972895731307823254),(1564,6678478045741919027240),(1566,1121523316177813639),(1568,224857241894961),(1570,1153058409308528824),(1571,1720444882952806479),(1575,233662126604368),(1576,990910679573217349),(1578,572013783363747857),(1579,4685936913317969969160),(1583,8449437547608159789189),(1584,972895731307823239),(1586,13135613063734913310788),(1587,1603340847884836900),(1589,1126026915805282482),(1590,990910679573217413),(1592,1531277205324726301),(1594,116562259910788),(1595,8302034753247350751377),(1596,8301967182757513920662),(1597,51682885672982),(1599,226505100247108),(1601,633901773084934034738583503005),(1602,972895731106570390),(1604,193520556679197),(1606,972894631594926228),(1607,1612349146651205719),(1609,1153058409308528856),(1610,60479649595440),(1611,999917878962176135),(1612,999917878962151559),(1615,972895731106242695),(1616,69825498636329),(1620,999887088273317903),(1625,13909417048110218911785),(1627,8117490718327281238161),(1629,24696963089),(1632,202317522141225),(1633,126454307012661),(1634,4685968444013859700798),(1638,999919528296767638),(1642,116011228922006),(1644,1040432680939102358),(1645,32040297616812779986280454),(1646,98967322140813),(1647,981901280825409620),(1648,16040706225),(1649,188022797295635),(1651,4686036004055785652309),(1652,71335183677961894102401192),(1654,127008962560169),(1656,9335178527112722636962),(1661,16711590036),(1662,4161085457),(1664,572024231006363742),(1667,202317522280496),(1669,1720497661725851751),(1672,1531292599292977237),(1678,136904768684201),(1681,111229735725244657940938832),(1682,1477237308465381417),(1685,1540287703248683030),(1687,124807321944214),(1689,202315508604967),(1690,1139534415213011140),(1691,38387305919408949462433845),(1692,911161349673182041492402323532),(1693,4686022490508124471376),(1694,210015244632123),(1695,1720444884026613847),(1697,314468810017979606455237853228),(1699,1022438075987951764),(1700,193520556818509),(1701,136904567357609),(1703,136904701575337),(1704,8781695141205238923414),(1705,130857387729065),(1706,8412679160296561352741),(1707,762601289891174015509872132102),(1708,32038674249289998237229062),(1710,1139547610023649464),(1711,53332622835753),(1712,1008926177124515936),(1715,1387164214124494889),(1716,8560118009301034123397),(1719,1697926886695206991),(1722,32039855016569794759639046),(1723,9224371956933029675195),(1724,1711436585126060123),(1725,32039854985043497118474286),(1726,1477234008789229576),(1727,12839492374438441771036),(1728,117661570228361),(1729,10920927384338698674184),(1732,1720444885033345086),(1733,4686036001307274756144),(1735,68726255525973),(1737,180325276221481),(1738,1013431426018943123),(1740,10920756244804012417032),(1741,1477237308465479748),(1742,229254953099349),(1745,116561924366485),(1749,228701640138788),(1750,69825901371479),(1751,77379554490085665703985309),(1752,224855966539780),(1756,8191327264456402321558),(1758,1720444884832018479),(1759,1035941177348726927),(1761,224857241853998),(1762,262474420123940274566078980100),(1764,37782842978067640652087342),(1765,21475344431),(1766,1319612968828518444),(1767,1711436585126027349),(1768,1720444885033345118),(1769,999917328065298598),(1770,162730942472228),(1772,544992185599803414),(1775,70126147164368727669645445),(1778,981897982156013608),(1779,115461750888668850079776862),(1780,93098061459254595981475844),(1781,702630817612669013),(1783,76170886956420412948971652),(1785,136904701190294),(1786,24696938537),(1788,115465624470698665555320926),(1790,1720444882952634415),(1791,7305658333200229924999),(1792,13429788191944442880044),(1793,14610384314611744284750),(1794,1842028325774876678),(1799,180326282944580),(1800,981897982156111924),(1803,8120967260),(1805,1657381293090275375),(1806,1657385141381210181),(1809,210015244730415),(1810,222108462784558),(1811,92369446740008),(1813,1603338098971279396),(1816,32039854985043497118507054),(1818,1603350193599184932),(1821,6494042131851214160008),(1822,8449419526606472929332),(1823,15369412777),(1824,12819202210),(1826,108209708004950944006864902),(1827,127005942448278),(1828,8120680495),(1833,123155436830816),(1835,8117526747124300128389),(1836,1720444884831682607),(1838,127008962363561),(1840,1657394489108856879),(1843,136349576364152),(1850,233653603672112),(1852,202318663221295),(1855,1612358492500041815),(1857,138548599619708),(1858,1121490876557967510),(1859,38387490427379883442651180),(1860,309517049787042102961060036652),(1863,1040457419950727318),(1864,140754200338601),(1867,1616862092127354942),(1868,69825901322327),(1869,9335183032362221281449),(1870,1531270608053379077),(1875,202317522141247),(1879,162738928484393),(1882,1044962122512343215),(1883,9335178526562966929580),(1886,71335183677961894102442152),(1887,139104060399773),(1893,6510329897),(1894,11207573545),(1895,56631359103017),(1898,5132024103121443089840328007811204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c3f984b50c7d 0xbd427f40879006 0xc444d68e11031a 0x5fc5288a5506aa) (w 0x15e425a80f5029e 0xbec277872d0092 0x91c15280870a76 0x1fcc21087a90fae)) (q (w 0x1fcc2108d4b00ae 0xa8c358404980ae 0x252451d82ff13da 0x12d40a884df073a) (w 0x1dc44ff844d0fee 0x108402487f7161a 0x200c00387f10002 0x1fe2024c0570fe6))) (q (q (w 0x6ec00040579926 0x199a043c0490fea 0x42f781318c32 0x59435e41a38092) (w 0x105c1de8bde82cb 0x21c02487f501ea 0x200c00387f10932 0x28c430c80568377)) (q (w 0x177402485ef0fee 0xba202bc0011006 0x228c49c805709e6 0x1fd458a86f50df2) (w 0x12640d187d70092 0x200c00387f10376 0x13a44cf40578002 0x2ed44eb41bb8b46)))) (q (q (q (w 0x21c03983ab0aa2 0x1fd402b81a30fae 0x279c3fa40578092 0x1c020ecc0730092) (w 0x1fd418f84c9165e 0x1fd20ecc1d90092 0xd12151c049080e 0xa8c17f87ab063e)) (q (w 0x1cbc3a883ed0b6e 0x76422680ff0ca2 0x40b587f105be 0x1fd402b87f300e6) (w 0x4c43eb416b8092 0x12400085ef02d6 0x270c2f887e68263 0xeac00081a30fae))) (q (q (w 0x1f5a0b5c0490fea 0x366c3fc8d931a9e 0x5ac4bd86f91272 0xeac09880570fe6) (w 0x25e202bc0490fea 0x1243fa84a1000a 0x4c63f980059006 0x21c000870d0fe1)) (q (w 0x1243fa8057083e 0x3a4444d87d682d7 0x17bc0b587f70c32 0x4c400080490fea) (w 0x1fdc0b581308347 0x5ae33084048263 0x1242f785411569 0x10da000c0010262))))) (q (q (q (q (w 0x27a43eb413181de 0x21c02487f50002 0x1552000c0050fe6 0xc0c4bd86f71186) (w 0x21c3f880010612 0x1fe400287f3083e 0x1243fa87fb0346 0x11441f1400180ae)) (q (w 0x231c5b784c51a92 0x171439e87471146 0x22440084a10bba 0x1640180010ffe) (w 0x88c17f82a708d5 0x260472b870701e2 0x202473c8771029e 0xd042ae8773089a))) (q (q (w 0x1fd411f87f10ff6 0x1d14397873d070e 0x170439f888d057a 0x237a024c0010ffe) (w 0x84c1538d3f1a7a 0x354c72e8e3d0af2 0x6ac15e80490fee 0x1cf41c388a30ff6)) (q (w 0x1404488010b82 0x12600087ff1006 0xe745f384991b5d 0x66429c83450af2) (w 0x185c0a78a2505fe 0x1fec404824702be 0x1d2433a823f0fe2 0x1d14397873d1146)))) (q (q (q (w 0x200c04488010b82 0x13bc03980010ffe 0x1f5c28a808d0fee 0x1600287f50092) (w 0x8a413181dd0e0d 0x397429e851f1d1e 0x3d40d584ef1aa6 0x1fd40a880b08093)) (q (w 0x8cc1ce83ab00be 0x292c4f68c2319c2 0x1c3f882ff0622 0x153460a40579006) (w 0x1ffc00387f50856 0x110c47940878002 0x230c02b8087096a 0x261454487710e7e))) (q (q (w 0x1c3f885c70e8e 0x1ffc40180050fe6 0x16dc08840578002 0xa04611408d8a72) (w 0x6ac25a808d05fe 0x1fdc39f88831186 0x1fc42e38747130a 0x23600087ff000e)) (q (w 0x2343fa86f3010d 0x1243fb89b300ae 0x1fc42e38747130a 0x200c00287f3000e) (w 0x1fc410080010ffe 0x200c00287f3000e 0x83a002c0010ffe 0x2d8c26b8747118e)))))) (q (q (q (q (q (w 0x12842e2873d1146 0x9042d489c68093 0x15e07f88f300d2 0xfe54f803f1ab1) (w 0xf2a043ccbb0ee1 0x27b43b887f70a02 0x10642d982ff174a 0x117424c878b082a)) (q (w 0x385c2158c15089a 0x26143d484bf0756 0x1d143978747118e 0x1ffc01680f50b8a) (w 0x155a046c00107ae 0x1f141ee828f0642 0x230c14f8897058e 0xef43e489130e7e))) (q (q (w 0xf5c01680f50b76 0x1714401873d1146 0x43ff80050ff2 0x52416b8dbe82bf) (w 0x54417f83b9058e 0x13ac362803e8347 0x19543fd815f03f6 0x5ec489873f1106)) (q (w 0x1dc40d181111a7a 0x1d1439787c91976 0x228c3fa84b501ea 0x200404688030e7a) (w 0x1fe42e287490d3e 0xf5c3ff8005005a 0x3a240dd403f8002 0x2a7c28e84690fee)))) (q (q (q (w 0xa640e581c50a42 0xb2c14782890332 0x362469e82bd058e 0x1cfc44687fb0f92) (w 0x171439e88a31226 0x1401680f50ff2 0xfc00083d70ffe 0x21a046c8030b76)) (q (w 0x106c5e387f50346 0x126415e81f103ea 0x1f246e885dd1b12 0x3d401f808d1006) (w 0x1d14451872f005a 0x1fec1eb85c50e7a 0x43ff80050ff2 0x138c1578a38805b))) (q (q (w 0x1c3f98485029e 0x2d6c40088090fe2 0x43ff87f1000e 0xfc24c8d00807f) (w 0x185c40085dd0ff2 0x1ffc3f8800716b6 0x18cc3ff403f8002 0x1fd2043c7c90002)) (q (w 0x20043f98087007e 0x1ffc3f8800716b6 0x6002802d0002 0x1610a82190a41) (w 0x1cf44898221121a 0x440140078b92 0xb60718dd88003 0x117c26183590be5))))) (q (q (q (q (w 0x21e74d8602807f 0x148a046c1ff1a0d 0x230c4f688f305fe 0x57e3a389850e7e) (w 0x16620bdc4850201 0x24fc1ee41a383fa 0x31e1ca80c68377 0x5a0e2c0d116fd)) (q (w 0x209a0e5c2d905b6 0x8fc40e41d988ba 0x1b82100c08b03bb 0x8864c0820f81e2) (w 0x2de2111c5c5109d 0x302a114c4b1096e 0x12e45bc424181e6 0x29c1cd42818976))) (q (q (w 0x8ac118805d014f 0x3cc00b81490626 0xca409186e10216 0xa04049807f029a) (w 0x9040a1428f810a 0x534140828f023a 0x906049807f010a 0x47608e82210285)) (q (w 0x29a147c07f0441 0xe2405840a7809e 0x8c411380a700ba 0x5c14781490456) (w 0xca409186e10216 0x1fc042814d023a 0x88411240a78126 0x47603f814d044e)))) (q (q (q (w 0x29e2112c47d1315 0x2c2052c0a5009a 0x90404980a5023a 0x2de41c583970452) (w 0x29c042814d044a 0x2944c086e0814b 0x1ef472040a580fe 0x2c61108140814f)) (q (w 0x2940fb8109014e 0x25403f80830f7a 0x2140a6822516f2 0x46c0a680b0814b) (w 0x29406786e10122 0x20c3de8e4100fe 0x38c4598222814b 0x437c8909116e))) (q (q (w 0x1ef472082b9162a 0x116c1df84990106 0xa0441680bb10a2 0x207404282291076) (w 0x99434740a5814a 0x2de40fb86e10bd6 0x1ef404a80930122 0x29e03f80850106)) (q (w 0x51c0a48107041d 0x29403f814d014e 0x2963de80831c82 0x49423f82b910a1) (w 0x41c5bc80a5029a 0x29e0668001012a 0x2142058c2b90001 0x33405380b115be))))))) (q (q (q (q (q (q (w 0x47c08380a5029a 0x29e08380a5029a 0xa041ae80bb1059 0x5340a180a50452) (w 0x2c4428411d903a 0x334092811d0926 0x534053811f019e 0x29e0758107014a)) (q (w 0x28c208ec56303dd 0x1254413411f94be 0x33c0f74143906e 0x2ddc4a0420f81aa) (w 0x88e5898a3e8443 0x20a2098c0f70261 0x1e3a114c839047e 0x1e3a120c791047e))) (q (q (w 0x20ba132c45b08c6 0x43c415428188da 0x806100882c851f 0x13fc28682f10aed) (w 0xa7e0c8853b09de 0x11342fd896711fd 0xa964a983e08547 0x1f5446f839f1abd)) (q (w 0x2c7c57f82ad0472 0x195434e8701056a 0xabe03980ff0ca6 0x30ca162c89b0fb9) (w 0x377c4a682f706de 0x324a16dc53b09de 0x7ba174c4bf0c32 0xb6e27788e705b6)))) (q (q (q (w 0x37ca183c89b0fd5 0x824473430f9402 0xa7c0f481e709de 0x292c61e4323801e) (w 0xa7c0f3832303de 0x12fc007830f084a 0xba429d84ef013a 0xc8e2bb8ce8853f)) (q (w 0x16546f7833f0b1d 0xe4c09881ef04c6 0x13bc04e829f083e 0xc1a14fc2e90a76) (w 0x13fc0c382e98572 0x3c000829f05ea 0x2741cc858e860f 0xeda1a2c53b09de))) (q (q (w 0xd14056435d871a 0x14ec277809d06ba 0x19c41744345897e 0xc1c4a18b710056) (w 0x2c006853b09de 0xa7e0078001053e 0x352c6768177061d 0x14ec27782950356)) (q (w 0x5de297817685d3 0x17d463584091c8d 0x2dc4286891d060f 0x29d42128393188a) (w 0x3c76a800d097e 0x13bc29d829f05d2 0x30cc2b7830686bb 0xcfc1cb828506ba))))) (q (q (q (q (w 0x10940bb8535045e 0x27425f8a75188a 0xba414f853b09de 0x231c419860082ef) (w 0x20341d5859d0e66 0xa45598285868a 0x30cc27f855b19ba 0x3c76a809d0af2)) (q (w 0x13bc29d829f05d2 0x156c1288284860f 0xac018850d123a 0x16cc1e8830716e2) (w 0xe5c20d8ed50b9e 0x6c4141833f0e22 0x2742bc8535045e 0x5dc00782e9053e))) (q (q (w 0xae29d84ef0726 0x102c0a5844110ad 0x58413e89910b9e 0x33a42b68ed50022) (w 0x292c09081e70466 0x27401583110a5e 0xba414f853b09de 0x71a015c177001e)) (q (w 0xa7c174802b1136 0xc614187108057 0x7ba0bbc2e90589 0x17d42fd88e71bbe) (w 0xf1c2c781e719d2 0x107c4be83930792 0x13bc29d800f05d2 0xa7c044817684a3)))) (q (q (q (w 0x2740158251001e 0xae14f853b09de 0x2dc413183d118d5 0x27629d84ef0726) (w 0x64419f800b0a1d 0x30cc27f8943041a 0x21120bbc53b09de 0x9f621082518572)) (q (w 0x78a142c0b103c5 0x9f464986190572 0x26fa13ec00f0002 0x1de214fc6150842) (w 0xaac05682c594c6 0x3ad452a8233053e 0x179c1e7896103ee 0x54277856d0022))) (q (q (w 0x8340c8802919ba 0x14ec27f800f1866 0x9f613e831105fe 0x10843ef806d0ef1) (w 0x1b40188a7480db 0x8bc5f88399015a 0x14d429881b11566 0x8340c8802904fa)) (q (w 0x30cc27f816719ba 0xa629d800f09de 0xc60b083550c31 0xb12036c2f50021) (w 0x7a42f686150266 0xdac2de8ebd19d2 0x1e463a8be507a2 0x68403681ef05f2)))))) (q (q (q (q (q (w 0x29d413d803109b6 0x3c1c980151926 0xbfc29980f50052 0x13bc29d85310622) (w 0x91c03986728063 0xbfc01884210fbe 0x13bc29985310332 0xc601482df0a76)) (q (w 0xae41e081d30031 0x230c15b83dd07c2 0x3b3429a40198d62 0x1cb400c832b05fe) (w 0x206c123807305f6 0x13bc210841f0fbe 0x292c57540198a76 0x1434674809d03ce))) (q (q (w 0x1b6007853b09de 0x292a04ec9911ac1 0x1854191822f03ce 0x1c44036836b013a) (w 0xc42bc80191926 0x4dc01482df01ea 0x429d84ef07ee 0x52a00cc02b001e)) (q (w 0xe6416d85bd0192 0x30f413d827f072e 0x292c1e6858f0412 0xc8c014c1e703d2) (w 0x14ec53a84ef0c2a 0x1862018cc93001e 0xc2036c82b0112 0xa4674403186d6)))) (q (q (q (w 0x13bc03686150062 0x3c29d8a751926 0xa0c3a58a348053 0x5da014ca750052) (w 0x18544154031801e 0x346f7409d8112 0x17b42de82db07aa 0xcfc1a4832303d2)) (q (w 0x14c40da827b1416 0x27401880290a66 0x14ec2778c9314ea 0x78c422400d801e) (w 0x4018c2b90053 0x20aa064c02b001e 0x122c55d41338176 0xadc5a087911b46))) (q (q (w 0x174427f414b8342 0x91c21180730296 0x22404e87dd1056 0x400c800d0192) (w 0x36174802b001e 0x16e43a6840f061d 0x6ac14a8287051a 0x374a00cc53f1a3a)) (q (w 0x292c09083970356 0xae14a80190462 0x3ada036cc9500d9 0x97413783e7040e) (w 0x8dc212861900da 0x9bc1038e4080db 0x292c3a685b9002a 0x14fc14a80190462))))) (q (q (q (q (w 0x1eec30a8284813b 0xa54036809d0a7e 0x15e41638d1d0f76 0x16e42d88121067e) (w 0x641188a4b0e9a 0xae015853f001a 0x35a40f0804b0a59 0x33640d580150056)) (q (w 0x8c4525874d0b72 0xae14a853f0032 0x38c16382371425 0x35a406140198032) (w 0x6ac14a80150032 0x24046a880590a7e 0x14fc14a81ab0056 0x395c19481ee8033))) (q (q (w 0x12e36686bc8057 0x396202ccbc703a9 0x23cc71281f50b4a 0x1a5c45188c3056a) (w 0x116402c8bc70d2a 0x1b617283ab11fe 0x75447983c30c51 0x18c034869f1186)) (q (w 0x131c49d87010dee 0x1b617283ab00da 0x43204ec6551369 0x122c30240c399c6) (w 0x1934226862c8193 0x2242090c0ff15a6 0x37220a5c5df0936 0x13e415885810b06)))) (q (q (q (w 0x125422a8465048e 0xaf41c241618176 0x74e0b389d482ef 0x96c67d89570405) (w 0xae400081e18526 0x119c025899883d3 0xa4c4ab404b8aba 0x27ec0f7420984b6)) (q (w 0x836211807d0412 0xa2c16381990d21 0x27ec06e80bd1166 0x91c1068cfb00e6) (w 0xa4c12d81e9001a 0x2c40f480191c4e 0x1ce43368d8283d3 0x1cc2788873048e))) (q (q (w 0x11d2106c0010c2a 0x8343ca882d0842 0x3792106c0890c2a 0x2654273822f876a) (w 0x19343db876f02a6 0x108414f82e50c5a 0x1e243ed81c70916 0x3430a820d0fc2)) (q (w 0x8360f481e30032 0x9763c780bb0f21 0x8341498d5d1906 0x78c30a8019001a) (w 0x27240e7420d83d2 0x9c406e80bd00e6 0x96c08b89c113f6 0x2f61498d5d038e)))))))) (q (q (q (q (q (q (q (w 0x2f406ec2b70001 0x7a40f18019041a 0x1ce41238daa817b 0x203c3ee882d1aaa) (w 0x120c0308b430002 0x78c30a80bd0846 0x2f600c800d03d2 0x31b408ec1310239)) (q (w 0x29ba0e7c49106fe 0x476098811d04c6 0x27ac1fe86fb098d 0xeac03984070876) (w 0x91c428883702de 0x355451741e98572 0x6400081e90112 0x836006829303d3))) (q (q (w 0x22413dc2b90fd5 0x400c820d0fba 0x114c24f420d8526 0x9fe2488bca84fb) (w 0xa0e1498adb0001 0x2074142c2af10a5 0xa4c000800d0506 0xa0e10683f7026e)) (q (w 0x1f6c14fc06d0fd9 0x3414182ab8fc2 0x4dc14980010032 0x101a141c20d07ee) (w 0xf2407a841705fe 0x83419c8282855f 0xf2420f81ce858b 0x641628438839f)))) (q (q (q (w 0xa0c0e782930002 0x280c04f4283841a 0xa0c19c827a858b 0x641498001041a) (w 0x233c5e8812e841b 0xb6e039868101c6 0x2c0c15c84f110a1 0x64006827b041a)) (q (w 0x83614182930002 0x1f6a141c61915b1 0x1fac3f082831b1e 0x2a5407a8c848507) (w 0xf24511811d18da 0xaac000411d883e 0xb94520878903c2 0xa0c1d5811d0fb6))) (q (q (w 0x2f400c800d0fc2 0x4761fb8137041a 0x1c20f0c1890001 0x4741d582db0b76) (w 0xfdc27881e08507 0x2155c11d001a 0x341558189050a 0xa1608e83f7026e)) (q (w 0x107c14289bd1039 0x3d408e800d0506 0x3413381e9023b 0x1f7403081c683d3) (w 0x340f4811d04f6 0x99c4ec41e98032 0xafc49387888507 0xa163ee80610fd6))))) (q (q (q (q (w 0x71c3ed821f0fd5 0x1f8444f87ed050a 0x26f4429421f84b6 0x7ba142cecb0942) (w 0x96c13880d10412 0x624142821e8413 0x4740f48001043e 0x47600c800d041a)) (q (w 0xafc40d89270f25 0x96c6ea866d05de 0x82406c81d3048e 0x2d0c3ef883b084a) (w 0x206a0c4c5ef0c32 0x62442280bb00c2 0x4c403840619056 0x18412d87df13f6))) (q (q (w 0x20ea038c0b100c3 0x18400087df09e2 0x3400c80708313 0x1e4a038c11d017a) (w 0x20ac0e781d3856e 0x206c03888450112 0x3403080010312 0x18600c80bd023a)) (q (w 0x1e4c0e784f11035 0x2114044882b056e 0x18414980010572 0x2f408e883b0fbe) (w 0x2062006c00d0032 0x344424a401981fa 0x18542e940618176 0x2f6245850480e3)))) (q (q (q (w 0x3f61e4841f07d9 0x9fc1bf80d503dd 0x62615a8e86823b 0x240a099c1331035) (w 0x4400b801b086e 0x1f6a008c4870906 0x10bc1f541cf85ca 0x12443c841e9898e)) (q (w 0x163c11980ae8413 0x389c3f5420d99c2 0x8ce15f8790843f 0x11e400bc0170805) (w 0x5a13fc4891b2a 0xed408040178036 0x4062ae89828037 0x1ac41d08377064d))) (q (q (w 0x178415442858e56 0x40617281008557 0x3252111c45d0445 0x300a10ec215043a) (w 0x123400b42db86b6 0x12e46b042e988f6 0xbee69e8d5885eb 0x90c2b0817314b9)) (q (w 0xc1e1a587dc82e7 0xa2187c499096a 0x24ac25f861513b2 0xa2c16881b68647) (w 0x1b1c13182890657 0x34c0584339986a 0xd162f786190646 0xa8e1518b3b0251)))))) (q (q (q (q (q (w 0xa8c2dc832b1a5d 0x172c3ed806d0fc2 0x3d452c8c27083e 0x41d58dad0fba) (w 0x1fac30a896d0fbe 0x1f8c3d287e5068a 0x1fc0a6800b001a 0xa8c03687e08657)) (q (w 0x309c08e85b70fb6 0x1f74000861901ea 0x36b42e782930b9a 0x1f8c3f287ed0656) (w 0x1fc0a6800b001a 0x1fb2151c7df0756 0x10fc092432b8656 0xcac14980b0868b))) (q (q (w 0xa8c25f86150052 0xed413f83448163 0x1fc0a6800b0766 0xa8e24c809a84ff) (w 0xcae3b783bb1af9 0xd161e784b91aed 0xfb21aecc6d0d8d 0x25946e8436b89b6)) (q (w 0x55623d815486df 0xdde17484db01f9 0x3ea1bfc8150001 0x2c7427e438980d2) (w 0x181c69c438b8ac2 0x1cf424c83eb02be 0x21c6c7450e5e 0xb7c27b8b8904d6)))) (q (q (q (w 0x44417f83271736 0x116c39b87db0792 0x18d44c2838d0bba 0x1d2439e8747089a) (w 0x12641d585c10dfa 0x2f1c24e84a3022e 0x2dc05c80e30d4a 0x1f945e480ff034e)) (q (w 0x7421c6c89f01f2 0x2f8a002c2d5000a 0x20c20880a9009e 0x8fc3ee40a9818e) (w 0xe942f243938fb6 0x308c1938063073e 0x1b1a1cac2e5175e 0xcac0a68e570652))) (q (q (w 0x1d1c4c282ff089a 0xc5c00687e90b92 0x3765ea80dc8653 0x1e9406e864f16d9) (w 0x1d1c4c282ff089a 0xc5c00687e90b92 0x292206ec3290f12 0x25546f2856d001a)) (q (w 0x116c3f087890fd6 0x3743ed839508ba 0x230c25f87e50622 0x261417f844d0e7e) (w 0x343f485c90e8e 0xb7c31b83fe81bb 0x35c58483f5077a 0x118c3c482b90002))))) (q (q (q (q (w 0x10a411f856b0fb6 0x12fc22680dd0fba 0x1d1c4c2873d1116 0xbfc00687e90b92) (w 0xbcc096852481bb 0x164c03f8b6d003a 0x37470b412d829a 0xf2a06ec00d0fd2)) (q (w 0x35c207870903ce 0xca61e484911616 0x37a21cac23f0ad5 0x196433080b71c8a) (w 0x389432086430c52 0x1c0348063055a 0x407f8b67056a 0x1f8c3d287e50652))) (q (q (w 0x1d2431a865501ba 0x2614195873d1226 0x1fac17f85c90e8e 0x1fb2003c3950fba) (w 0x1d2432a80b7871a 0x1c3ed88c7163e 0x1e2e487470932 0x11746388c090991)) (q (w 0x2f1c00243298f12 0x16c02a82c70fda 0xfb45b6840f17aa 0x1f9419284c9089a) (w 0x3743f185bf0f4a 0xbfc39e89130d3e 0x1e2415b80011912 0x1c19487db0792)))) (q (q (q (w 0x1cfc4618747118e 0x1f742e487490caa 0xbfc4e782df072a 0x276c2e48747130a) (w 0xbfc2e48747130a 0x2dc3c44005982a 0x1d2432a8b9508c6 0xbfc2e48747130a)) (q (w 0x1660a8e17000a 0x2003c3050809 0x35c00040558bae 0x17bc10f82b9016f) (w 0xc150836e81af 0xaf43f683ab08b6 0x1f6c00687e30fca 0xa863f5835301bb))) (q (q (w 0x107c1e480d71919 0x33ea150c7eb0542 0xae43f5800101ae 0x227c58a43298fd6) (w 0x1f7403088c30dee 0xa8419487db00c3 0x30e410f42a18fd6 0x379425d84190626)) (q (w 0xae400080f51322 0x2150c2a10fd6 0x35c3ed43299166 0x107c06e406180c2) (w 0x3763f580610542 0x37417083a511fd 0xa8420f87db08b6 0x2762030c7eb00c2))))))) (q (q (q (q (q (q (w 0x18603087eb19f6 0x10f406ec4bb1bc9 0x97e12f80008543 0xcae1f785bb04e1) (w 0xdbe0068dad0fc5 0x10fa1c6c9fb0001 0x5140a48b870122 0x16cc301414585ae)) (q (w 0xb5e21386170222 0xe5e2c182170b3d 0xe66431808b1041 0x4fc1d2ccb7002d) (w 0x5440b684df0962 0x1cf43a0881e8777 0x255440c85c30112 0x5b41dd83b519be))) (q (q (w 0x21cc41482c702a2 0x185421343bb822e 0xf364aa83fb078f 0x13c089857305ad) (w 0x80c09d88d1015e 0x21cc0008445024a 0x2143d88151022e 0x37a089c4cd0c2a)) (q (w 0x2ac1138709004e 0x2be083813b015e 0x337c18982310735 0x46c04281ef0e12) (w 0x4ec08380af00fe 0x20c08140af8f62 0x109c05781250f62 0x136408b887302a2)))) (q (q (q (w 0x2be30a8267099a 0x6d4007854717a5 0xc4c07983730f46 0x337c04a8427092e) (w 0x133405780010226 0x2be0a8861509b2 0x138c04880f30292 0x12d44aa8343092e)) (q (w 0x44e08b887302a2 0x109a08dc3b50801 0x12641a5881f001a 0xf1c271413b9032) (w 0x21cc0a8811b0276 0x40898829022e 0x6d626c83cc8227 0x912089c113160e))) (q (q (w 0x4ec41442278406 0x5441e384e30277 0x1522118c11710e6 0x2440a88231096a) (w 0x138c25a813a8463 0x54411883cd015e 0x192209dc11710e6 0x24409d811b01e2)) (q (w 0x13642c5811a8277 0x21cc0da84e28463 0x6d61188151022e 0x9160a380950749) (w 0x1c240fb8959002d 0xb5e03f8093012a 0xb5c0a480f5084d 0x914084810703de))))) (q (q (q (q (w 0x4ec3d881b5015e 0x45c43984e30c2a 0x207a057c23102a2 0x20a440c80890696) (w 0x99c0578499096a 0x3c2a340af8226 0x1d46c0804d0a6e 0x207c044822711a2)) (q (w 0x21430a820d0696 0x46c00b8819017a 0x126425884b51052 0x45c43980af02da) (w 0x33c40a3404d82a2 0x49475f809106e2 0x179c3d88001044e 0x2bc26f811b0216))) (q (q (w 0x1340a8811710e6 0x207c0168144817b 0x2f413380890776 0x209448d8819077a) (w 0x46c30a810b12aa 0x2bc02684df09c2 0xb608b815110e6 0x2026c17d0001)) (q (w 0x9cc000408984de 0x2f643b8000815f 0x2089c8790001 0xa4c000411b84e2) (w 0x51613a80008277 0x36a0a3c2770001 0x99c06f40db84ce 0x34e069800081bf)))) (q (q (q (w 0x2066c0cd0001 0x36400040d181a2 0x5f60c1800081b3 0x20c1c2910001) (w 0x61400041b584b6 0x62e0c58000830b 0xa620c7c18f0001 0x99c0c8420d84ce)) (q (w 0x89e4e080008323 0x2118c6890001 0x25b400042459256 0x9be4ea800084b7) (w 0x2138c9af0001 0x2bd400042739532 0x9de580800084eb 0x203ec07d0001))) (q (q (w 0x56c0004291924e 0xa4e5fa800082b7 0x214ccc390001 0x317c00042d793a6) (w 0xdc63e780008687 0x21cdca9b0001 0x238c00043a59c7e 0xb0616080008777)) (q (w 0x2f121e3cb430001 0x239400043cd84ce 0x80e1018000879f 0x2133c2670599) (w 0x3c00042cd8aea 0xf562b88000801f 0x21ecca1b0001 0x2c2400041c5838a)))))) (q (q (q (q (q (w 0x6195800087cf 0x860118021123d 0x8e412800d103d 0xcae07880eb0dfd) (w 0x113440b88f91331 0xfbe2ff86010ab6 0xb8c1fac69f00b1 0xeac2cb88850e6a)) (q (w 0xa7410b8d7a85c7 0x22346b785991af2 0x22bc3a2872f0e7e 0x7c439e88a317ce) (w 0x20ba0f8c5dd0b86 0x237a14ec0230176 0x22346e78e8912be 0xf241b543fb8aba))) (q (q (w 0xac40bb436b883a 0x28465482d482ef 0x15946e689ca8143 0x283c06143fd8aba) (w 0x30e34a86991116 0x1c0457e8d491741 0x192c32a83f91146 0x43443682390576)) (q (w 0x30e35d885f0186 0x43641382791089 0x1e7213cc0bb0929 0x133420d42418482) (w 0x82441b43f9882e 0x20da104c2b9056e 0xadc15c87910192 0x225c5c983828193)))) (q (q (q (w 0x90c1d083a71146 0x58c442870b047a 0x15ec27582e5102e 0x157422d81648707) (w 0x5962ae81648803 0x386a201c24b1929 0xfc1f144058476 0x287c321816a807f)) (q (w 0x48c08481f70426 0x1243ef8485029e 0x1e943f28305054e 0x17bc10f85c50e7a) (w 0x9dc0c582bd0562 0x1f841ca82b901ae 0x8fc3ed8913191e 0x112a024c5c50e7a))) (q (q (w 0x301c1ff85a9057a 0xb24024860b060a 0x244c44587e50596 0x1261ca85c50e7a) (w 0xc142c382a7143d 0x1f94024887b115e 0xe542e2873d1146 0x1dbc1ce8c768093)) (q (w 0xb7c544832702d7 0x38c20c82ff07da 0x10741e484b501f2 0x26143a486550196) (w 0x389a065c5c90e8e 0x1edc3b783b302f6 0x10742e487490caa 0x115a0bdc0cb0966))))) (q (q (q (q (w 0xb7c544876f02a2 0x5ec3f58d350906 0x17243a389850196 0x22c10f40cb883a) (w 0xb020bdc0cb0fba 0x1243f182b9001e 0x5ec0a784850fda 0x12606587dd072a)) (q (w 0x32e024875d0fbd 0x1fb20bdc18b0289 0x12e406e40cb8196 0xa9e2478be881bb) (w 0x7b2160c2171219 0x32c3ee83c9000a 0xd72024c0490fbe 0x12ec07980ed152a))) (q (q (w 0x107c1e483e5082e 0x2b2065c0490fd2 0x32ec683876f046e 0x15ec58889130e52) (w 0xd843f0800d0fc6 0xfb4027836d09b6 0x1f7c3f68a95063a 0x12d425c84bb01ba)) (q (w 0x31c17f841f0792 0x1243f4800d0196 0x1fa420f83c907d2 0xeac662404f8092) (w 0x18405187de815b 0x13e02780490fd2 0xae4242813b0001 0x1fa421180d7043e)))) (q (q (q (w 0x1fb2000c5ef0092 0x544406876f18aa 0x78c30a848309c2 0x1f7400687e30002) (w 0x1243f48423009e 0x1fa41b787dc8003 0x1f7c02787ed0092 0x26c3f140018002)) (q (w 0x126402487e9001a 0x602787dd0002 0x1fa415c813b0489 0x37443b189090b86) (w 0x3794187801a8093 0x1f743b7845705b2 0x124101834b1976 0xae43b2872f0af6))) (q (q (w 0x17bc03087df043e 0x1d8c48485c30fd2 0x108418340499ba2 0x1f7c10f814f0092) (w 0x17bc2e187e900c2 0x1266e887631212 0x2e346ac82b50369 0x66410d82c7008e)) (q (w 0x1a4c5b18613023e 0x170c39e89131146 0x5a2027c57b0fca 0x35643ef83ab0486) (w 0x47c48280470842 0x1fa43f289130d26 0x28c42d18d3d009e 0x184c07a82cb058e))))))))) (q (q (q (q (q (q (q (q (w 0x166204dc7dd0af6 0x9416983df1c02 0x196c15a8de904d6 0xad41c289dd0e4a) (w 0x26c34386c90e52 0xb1c16580f50652 0x184c69e85a70b4a 0x1fa42bd87e51462)) (q (w 0x1f6c13c87dd009e 0xeac69940258002 0x11c2108d590fbe 0x178c312851b120a) (w 0x1f742bd87e50b46 0x6dc2e78c9e8197 0x16cc2da88d50512 0x39e42ad86030c0a))) (q (q (w 0x3a746f440d78426 0x16ac4ee865b04d6 0x1f9448280dd8b52 0x1f6c13c87dd09e6) (w 0x1f7a076c3290002 0x13c3f484210d42 0xab407641ed8fba 0xca406580d703da)) (q (w 0x13c3f4857b0a2a 0x230c3b486350fba 0x1cbc3b187190ec2 0x9e43f580250eca) (w 0x13cc02480010fb6 0x1f6c13c81c88197 0x11c6ac40d78002 0x72655e851b01db)))) (q (q (q (w 0xf1c30a80ad0fbd 0x13c3f487eb01ba 0x230c3b486350fba 0x7242d181ed0ec2) (w 0x13cc01287630e32 0x1f6c13c87e50af6 0x62c11840dd8002 0x72609d827303ee)) (q (w 0x1fa43d2829b055a 0x372027c7dd009e 0x32c163804f1b96 0x943b4869f01ae) (w 0x12400087db04f2 0x1cbc2bd846109e6 0x13cc02480250eca 0x69c3e240498fda))) (q (q (w 0xf042f085af04ae 0x311c1ed404f8e7e 0x1a1402788df08de 0xadc39f88c313ba) (w 0x2d8c15a86230d82 0x37f2027c73d1146 0xe9c60140cb8596 0x1ab4027833105c2)) (q (w 0x261411f82b50c46 0x228c0658b630e8e 0x1f9400782b90e7a 0x43ed85c109e6) (w 0x12fc3f1800d0fd2 0x1f7a027c0490fda 0x343f4804f182a 0x1fa2024c0490fc6))))) (q (q (q (q (w 0x1fac22d800d1c2e 0x1c8a027c0010fb6 0xdc17c8353011a 0x13cc2ad850b0a1a) (w 0x128c3a2872f0a2e 0x1fa402485c5093a 0x13c2bc85ef0002 0x2363f6800d09de)) (q (w 0x143401b842b02fd 0x13bc24c87a50a16 0x400684bf0092 0xd1452a81f6806f) (w 0x15bc2b68de50bce 0x2342988311006e 0xde27787a5009e 0x15b40fb89631bc9))) (q (q (w 0x13e27787a50ade 0xc440078a5504f6 0x247a046c4ef0a62 0x1d2439f86351186) (w 0xb7c0b3800f0b82 0x1fa4046850b0a1a 0x13bc00087db001a 0xb7c0b3891e811b)) (q (w 0x165a065c50b0a1a 0x10d4065855b11fa 0x230c3a486350fca 0x17143a2872f0e7e) (w 0xfdc02480010fb6 0xdc00687e909de 0xde007808d0af2 0x23620c852b1b71)))) (q (q (q (w 0x9b43208213009d 0x1fac15a82ad0cb2 0x16d400f82b91bd2 0x159c14586c704a6) (w 0x1f9418b83110a56 0x3c3a4863509e6 0x1fac5778788809f 0x24640d882b9056e)) (q (w 0x234027841b0b66 0x12400787a50932 0x343f480370b92 0x3c006820d01ea) (w 0x23545d2876e806f 0x79c16881b10796 0x1e243f58a7d01ea 0x1f7c30d82b70572))) (q (q (w 0x12424c87a5006e 0x1d143978747118e 0x3c00687e90b92 0x13e3558c02806f) (w 0x7e472082b50651 0x237a046c0f50f4a 0x1ccc463808d163e 0x1f6c1d587e50b2e)) (q (w 0x2934001408d8002 0x15ec3f283850f7e 0x81400087db0756 0xe3f1857b011a) (w 0x2314046cb1f1a71 0x1d14463872f0a2e 0xc3f485c50e8e 0x1f6c1d5849d0946)))))) (q (q (q (q (q (w 0x32e3f1857b0002 0x167c2cb81ff0c85 0xaa425483a70dde 0x1cbc2bd83f70fca) (w 0x10d206bc5c10e8a 0x1704024873f1186 0x37600087db0fd2 0x13cc02480cb01ae)) (q (w 0x35e01b87e30fd2 0xe8416f84e91a45 0x1cbc06b8e0f16a6 0x1d1c3a28913130a) (w 0x1fa42a285c10e7a 0xdc3f1857b0092 0x28ec16c831c81af 0xb1c265417f8842))) (q (q (w 0x15ec48983b90363 0x1dbc0a88bbe83db 0x37940f687291976 0x12641ba837d02fe) (w 0x7b621087e30af6 0x10b426f8457045d 0xfdc24c84a902a2 0x7fc32186ef0fbe)) (q (w 0x32ec2cf85970ede 0x7fe3ef84210fca 0x1fac2ed86150c01 0x228c2bd8d890c1e) (w 0x1ca448981b10e52 0x7fa0d8c4210af6 0x7b40d88cbb02d6 0x32c3ef80d70842)))) (q (q (q (w 0x15ec024849909e6 0x87a065c0370fc6 0x13740a980d78c2a 0x5fc6f241ed89be) (w 0x1dbc0f683b50766 0x17043f484211976 0x1d8c3b289090e5e 0xb243f1857b1726)) (q (w 0x1cf44518d3c83db 0x2320ffc7e90b8a 0x1d943b3872f118e 0x7fc03085ef1a7a) (w 0x1f7c1d5849d0946 0x126400087db03da 0x3252046c7e30af6 0x7b62bd82cb047a))) (q (q (w 0x7fe1cb8d330c49 0x7fa101c1ed0fc5 0x1cf445189130af6 0xaa20ffc7450e5e) (w 0x7fc1bc83a701ba 0xfdc3f287e90b82 0x23406582030fc6 0x376024803709e6)) (q (w 0x8f465d816b0b3d 0x126406e84210362 0x80c3ef87e30af6 0xdc279808d0196) (w 0x144449640378092 0x2362d9841309ba 0x32e10b82150c49 0xe4c01bc0370fd9))))) (q (q (q (q (w 0x203462a40dd8002 0x20c092416b8ede 0x30d46f283cb0216 0x2c40b6801b0217) (w 0x6e0a787a509c2 0x4c1e580df05ad 0x2c419c8c350646 0x5ac00d87a50b9e)) (q (w 0x1f743f6800d0fc6 0xdc0e380610fbe 0x126406e87e90002 0xecc085401b8092) (w 0x6c271827f076a 0x343f187a502d6 0x1843ef87ed029e 0x1f7406e87e9038e))) (q (q (w 0x12424c8001006e 0x401b81c7043e 0x12f45788cba8037 0x10644ca80e30ede) (w 0x1fb42bd892d1bca 0xd8c272800d0fc6 0xd240bf40378842 0x35c01b4049801a)) (q (w 0x71c10f40378092 0x1f7201bc001006e 0x12d400687e30546 0x1bc5f68cba8163) (w 0x15ec0a8876f01af 0xdc3f6800d0fc6 0xf42aa40378162 0x195446180f901fe)))) (q (q (q (w 0x1f942e287490e7e 0x1f6c01b87e9089a 0x11dc6f283750002 0x6c71387eb090e) (w 0xee01d8554806f 0x43ed87e50532 0xf44077841a8163 0x37401d86c681bb)) (q (w 0x12cc3f28277031e 0x230c058823f0fba 0xa0c3f485c10e7e 0x122423c8de506ea) (w 0x43ed848b0fd6 0x1b1a01dc01b089a 0xc4c13b818f04ea 0x2c411f87dd0076))) (q (q (w 0x1fa42e0873f1186 0x11e46f283750506 0x1f6c24587eb0912 0x6c22680370002) (w 0x56c16b8e408077 0x1fac14187a50276 0xce2085c01b0916 0xa0c0da813b0686)) (q (w 0x3400d848b0fd6 0xde01b803b0216 0x1843f486cf0035 0xee01b87df0bde) (w 0x127469e81ed0005 0x343f180250af6 0x228c48485c10fd2 0x9e43ee86f50df2))))))) (q (q (q (q (q (q (w 0x1324001c0010fb6 0x11fc2498de506ea 0x1134279803b0fd6 0xdc3ef83ab0036) (w 0x742012c4390fda 0x228c3f281f50582 0x169415d85c50e7a 0xf041f082e10d06)) (q (w 0x1f9439f88c312e6 0x17143a388c70a06 0x1f7c00d844d0fd2 0x1fb400087db006e) (w 0x14570410b8f12 0x3264363818f028a 0x1f7421582750542 0x230c01280b104f2))) (q (q (w 0x1d1c46385030e7e 0xdc3ef87e90b8a 0x11343f680010fb6 0x42c23f84931bca) (w 0x1601d87eb0036 0xc45184a30135 0x1134279897b0dea 0x1f6c01d82790036)) (q (w 0x343f187ed0002 0xe01b87df000a 0x15ec2d28d0b09a9 0xea41c588de800b) (w 0x1b1469e849d0946 0x244c451809b0e5e 0x1c0437a86fb0d3e 0xc3f084eb0fca)))) (q (q (q (w 0x35fc1ab401b8af6 0x1b041f083dd02be 0x3d408181f90c46 0x1e943f28b63096a) (w 0x1cf445188c3022e 0x26140e78a890ede 0x172439f84bf0e8e 0xc3f080010fb6)) (q (w 0x35bc1fd40258bde 0x177415e82b11cf2 0x1d14397873f0aba 0x220c4618c64806f) (w 0x943ef403b8e7e 0x73c5d18afb085e 0xdc3f5873f1186 0x1f6c00187e10b92))) (q (q (w 0x392204dc7e50002 0x172401d869b0596 0x164433c804e8163 0xb2444b803b0abe) (w 0x1f9405885e31a7a 0x261439e88a307ee 0x43ed85c90e8e 0x1f7a01dc0030fc2)) (q (w 0xec707802517e6 0x231c4c281cf0136 0x172401b87eb0e8e 0x43ed80030fc2) (w 0x6a012c7ed0fca 0x38aa00dc6f71106 0x173c441808902ce 0x176c30783e90ec2))))) (q (q (q (q (w 0x180c0fa85b30b6a 0x113424c8bc70c0a 0x158400d897b098e 0x15ec442855b0abe) (w 0x1f941d580610fda 0x1f8c27581cf07ee 0x1fa4001800d0fc2 0xf6200dc001004a)) (q (w 0x150c00d87df0842 0x943f48003001a 0x1084038827a8037 0x1fa4001800d0a86) (w 0xa7a012c01b004a 0x1f8400087db0fca 0x6c01287df0006 0x966ce86d68037))) (q (q (w 0xcf43348b4510d1 0x177425284a703d6 0xffc6958bbb0fda 0x9e43f28305004a) (w 0x343f184eb077e 0x43ed823f0fd2 0xc3f0801b0fba 0x1f6c05d821e8037)) (q (w 0x87a012c01b0002 0x27cc3ef842100e2 0xc3f081cf0a86 0x6c3c480010fb6) (w 0x9600680250fba 0x230c44182b700ad 0x17243a4873f0caa 0x1f6c00187e1039e)))) (q (q (q (w 0x1fa400d87890002 0x11dc0084001804a 0x4625b88c88007 0x342df83ef0539) (w 0x18045a088d68037 0x2c42012c48315ca 0x354096403782b2 0x161425383808077)) (q (w 0x13e451888b06f6 0x15ec48988a315d9 0x22611e80ec80c3 0x204dc51d0a36) (w 0x7643cf40b1874a 0x2ec41c410b84ca 0x390414440bb9052 0x89c1c6818b0656))) (q (q (w 0x4b609d87b5036a 0x191a0acc0610cd5 0xeac0398a570c42 0xfd439a415f848e) (w 0x5ae1238cc102d2 0x20bc41c857b02bd 0x20afc001001a 0x34417857b122e)) (q (w 0x91c1d5816882db 0x3441780010af6 0xd6c49c8d9282ff 0x1304660816b0e5a) (w 0x4418816d02fe 0x20e4006882f0af6 0x19420afc15f0276 0x27d407f85191cea)))))) (q (q (q (q (q (w 0x5ae1238073080e 0x20bc5508b2f0e69 0x20e4064855b001a 0x20ac30a8001048e) (w 0x4b42a1416d82be 0x20ac30a800d04e2 0x7ba096c16d02be 0x57e0ad832901d6)) (q (w 0x8c41c6804d1c82 0x20b20b6c12d0f6a 0xf5c03684251a96 0x21a036c831097e) (w 0x313c28940878ade 0x3e417b81870ca2 0x1ed474280e30656 0x1b440c83ab0a82))) (q (q (w 0x20bc41c857b02da 0x21a0bfc12d001a 0x5fc2b7818114da 0x1b440c85411a96) (w 0x21e096883902da 0x15ec5038ab11a75 0x1a540fa8be082ff 0x180c02c8bc70bb6)) (q (w 0x5fc171855b0abe 0x15ec0b984eb0756 0x2064043882d0412 0x20e4096883100da) (w 0x1b60b6800d105e 0x206400d85f90191 0x3a4441686670846 0x5b4036882b0c2a)))) (q (q (q (w 0xbec54f401b825a 0x1c5c39587611cf2 0x6c302862d0ab6 0x6e4418812100c6) (w 0x2064172857b02e6 0x3a4441686670846 0x1b4096882b0c2a 0x34417816d1072)) (q (w 0x1b60c280008037 0x21e4148a831a0d 0x232c22784591345 0x8a064c4030762) (w 0x92461041219b5a 0x4b6423883d0ef2 0xbd20b6c1df0001 0x8e46e1417f8976))) (q (q (w 0x62e1ac8346830b 0x5a0c7c00d105d 0x10c41641b18622 0x71e04288d08087) (w 0x2e320e7cad104b9 0x33409141d19d5e 0xb1c0e840cd820e 0x76604580ba83a3)) (q (w 0x34920efcac90c05 0x124406d41ed8d62 0x18b206dc3f107da 0x9e41cc420385ca) (w 0x84e07a832a8413 0x5fa10ac2810539 0x343d7417f896a 0x460a88010842f))))) (q (q (q (q (w 0x9e20e7cd5d039d 0xafc13c421f8aa6 0xae0a6802a845f 0xff2065c2190195) (w 0x11440a542198a96 0x86e10d821c8297 0xdca027c30b009d 0xb942c440998132)) (q (w 0x9261278000843b 0x2026c04d0001 0x14f4000424f8a82 0x99614a800084a7) (w 0x2126c24d0001 0x1d4000407780ee 0x5f60be800080eb 0x20c1c1830001))) (q (q (w 0x6b400041a5834a 0x6ae0d58000835b 0x20c0c1810001 0x6a40004187830e) (w 0x6a60dc81b68003 0x6420c9c1b90325 0x6e403d41918372 0x6de0dc854480f7)) (q (w 0x1e2136c1b90a85 0x6e410640798372 0x1ae539806a8373 0x29e3ca80a70ef5) (w 0x20412480770165 0x8365e786288103 0x9c642f800d10a9 0x132426384a30f7d)))) (q (q (q (w 0x210c2678a4884e7 0x1d9c38e811e84ef 0xbcc06a83f2823f 0x2e9c412827b8792) (w 0x30744fc427f867e 0x1cc18286d90cde 0x2faa141c9391a4a 0xbc0c84295849a)) (q (w 0x9e0138078805f 0xfdc11a808b0429 0xb1c2dc880a80f3 0x8b4071828d0516) (w 0x646451888b0356 0xf2461b8c850a11 0xa6612b826a845b 0x106020804501f5))) (q (q (w 0x30da022c0d50181 0xbdc50e40c1984a 0x228c002873681f7 0x6645d9429b9226) (w 0x228c6fc86f10932 0xee214ec57b1226 0xa7e4518c2d171e 0x7ba150c66b0381)) (q (w 0x9ba151ca4718c2 0x2c420f2c0d903ca 0x57417f84991d2e 0x228c6f3426f986e) (w 0xf2406042a98cd6 0xa2411581a88183 0x8ae13180ef0ace 0x702131c6930541)))))))) (q (q (q (q (q (q (w 0x2a820acc24702b2 0xa862bd81c19162 0x15ec48985590771 0xb0603681468577) (w 0x1347298e410225 0x44e11887b902fa 0xfdc09980d503a5 0xd346de42d98226)) (q (w 0x23c69e8db1070a 0x1c6c36e87290eca 0x39fc0b9871d1226 0xd2c253857b060a) (w 0x144c2fd8d46811f 0x93c08c82f70baa 0x211c047883b030e 0x20f441f801f05b2))) (q (q (w 0x44c1fb8133001a 0x46603a867a803f 0xf2c0f782490106 0x1de40e9814d1302) (w 0xd2c24c8a631ca6 0xc14089801f108e 0x20f41fb87b90266 0x84200fc265001a)) (q (w 0x44e0c080830492 0x4ce2b781810a19 0xf52026c04d044d 0x3de0c1800101ee) (w 0xcf2026c1830099 0x7f441141819882 0x1fc03b80aa83fb 0xb6621884328157)))) (q (q (q (w 0x5a171c2b70f3d 0x30aa179c3b50766 0xc941ee42f58b52 0xbee0cc8a9285f3) (w 0xeda089c56f0225 0x2cc527821106ca 0x255400b42118106 0x20c12480b2860f)) (q (w 0x3cc6ff40b3829a 0x6b618b81ad00ea 0x2e545b2857903ad 0x8dc40841d78752) (w 0x180a185c5990b2e 0x2aa40a2430f8c76 0x74416a40d381a6 0x1d2432a827c83a3))) (q (q (w 0x9f62e48747118e 0x7ba032c0651ae9 0x46203bc07500ee 0xec00b81ef010a) (w 0xb7c0678b6c8077 0xbfc18b89db03de 0x33e1e481310836 0x1d1c46381e90df9)) (q (w 0x35400e41e98b92 0x35658f8058803b 0x32c1218d3d0ed5 0x21c40f8a830f1e) (w 0x1a7c36f84a301aa 0x1cf445189130e92 0x1cbc5908747118e 0x1bf460a85c10e8a))))) (q (q (q (q (w 0x37ac41440878756 0x145c1af80588197 0xc1a189ca8301ab 0x113c256886f06ea) (w 0x25ec60a8b1f1656 0x231c1fb88290756 0x1d143978b210e8e 0x5e414c43078b92)) (q (w 0x18c0fe81a70bca 0x1f145e4865f0042 0x1d2431a8b1f04e6 0x1d1c463873f1186) (w 0xeac2e487450e5e 0x2c0a18ecc150946 0xc4a191c31d12aa 0x1d1439787490d3e))) (q (q (w 0x17243a388c712f6 0x5c38a831d182a 0x10ac60a84990646 0x1cbc59084bf0b7e) (w 0xc1e18385c90e8a 0x196c0d389110531 0x842518bc90bca 0xc940dd402180c6)) (q (w 0xc4e065897a8377 0x10641888ccd002d 0x305424c842f010e 0x38c3a388c712f6) (w 0x17243a4865501f2 0x12fc2df842b060e 0x94c2778132810f 0x15b404980c71756)))) (q (q (q (w 0x8dc3ec814d06ce 0x10644328bf30f0a 0x12b4437805f00de 0x3e459587c501c6) (w 0xd4c19f83f71052 0x12fc2df842b010e 0x2c844c287490caa 0x12641d587450e5e)) (q (w 0x231c4bd842f089a 0x5460a85c90e8e 0x21c1a98c1500b2 0x1cbc59087490d3e) (w 0x3052063c5c90e8a 0x1a7c043835300b2 0x1d143978b210e92 0x17243a388c70626))) (q (q (w 0x12ec0814087818e 0x14e02981a8818f 0x15bc4aa80c7002d 0x442063c0150ada) (w 0x77a02dc1a900b6 0x16c40d081f3005e 0xcb2017c6030252 0x37a032c32700ca)) (q (w 0x15cc09280bf12ba 0x5341688e410e12 0xc3a05fc015010a 0xa342da8261034a) (w 0xdd400b80bf0512 0x2fe00a82370302 0x2fc64a82b50209 0x32407a89550f0a)))))) (q (q (w 0x11341eb83f7055a 0x12b205fc459089e 0x156c44281970afa 0x214c3ec860309d6) (w 0xa342da81a515de 0x11341fb80f50512 0x541d58459089e 0x99442e80bf058e)) (w 0xfdc09b886d001a 0x5fc45b10de 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,11208286248),(1,139103322218702),(2,115465624614849587759079507),(3,15238334719805694337064),(4,387322213545590788),(6,2040039),(7,15504023604),(8,1153045214430617745),(10,163),(11,14631420108),(12,1121521665903853652),(13,139104932773974),(14,8449599695888791609477),(15,9335174020755993845800),(16,462835196866442521843343297015120715382793),(17,116556286443604),(18,9445872501804441993429),(19,81922811281449),(20,138555176222816),(21,990909026547146886),(22,9335065927771961303124),(23,42041622582407463009726069855901622313),(24,138555175993397),(26,1139537164662710374),(27,4686022490508392906822),(28,59243416400319521383055493),(29,36225824130628465555026617768793481256),(31,63478344985927296229833876003705536590),(32,18791063559),(33,1026938368556703785),(34,75263823593770421912314005),(36,136904298946775),(37,68726255427613),(38,11610259496),(39,15237582630763155349583),(40,1139547059529613432),(41,569505617227557096896641204265),(42,1013428127953821748),(43,881516076996489590781547806760),(44,96718751519599949393788981),(45,69521425950599284870406185),(48,1860056472005099558),(50,6652892820490043647825519931891730),(53,455615735456476973395154903063),(54,125905154768936),(56,1139547610493493464),(58,79723788034088),(59,80274080735272),(60,1139477233024032821),(61,9664798761),(62,1026939476591665204),(64,7674624745369370665000),(67,7933054781343073214504),(68,32039153918681859261530151),(69,139102516093015),(70,5192918373956085552022920720220375),(71,38387305946434395517132804),(76,69521425950598187573313671),(77,7261375016956275485885103673278504),(78,3547287),(79,9187478468785342161058),(80,6491044579651192404832099579863048),(81,15101255893),(82,1026907036435193956),(83,1026901535856230416),(84,69520577224711166858862737),(85,62870046285209169761968168),(86,572017632325910590),(87,828760198978109492),(88,15368355880),(89,7674624743720103247912),(91,117108525670452),(93,139102583947390),(94,828757449729155124),(95,4361106816043035723893783497449512),(96,8486475169637701173382),(97,982999349021063523815769055261),(98,53332488618006),(99,9335119980317230997649),(101,954848891366023261),(102,990879889489027124),(103,6653202345399398269137081626296417),(104,117107988783156),(105,8117369121137342062644),(106,7464719054156410893284109502357557),(107,901137),(108,117107988668468),(109,626462949731920448158346281013),(110,122060220711059),(111,954845044417790005),(112,3481929),(116,572025880273846364),(118,32039153918680209994088487),(123,118206560108584),(125,8449581681490282053765),(126,1121517267924459716),(128,572025878931538005),(129,8191322737215798485137),(133,1135023664799686749),(134,1134975282261442644),(135,1139533859148005463),(136,122060220809414),(137,9335083920729994043432),(138,1040449723772059783),(140,6493974569610130808872),(141,101167016345652),(142,76473745542069733964357766),(143,1927610466415919174),(144,7821991510382733877332),(147,11073994836),(149,871548174962827122477841588253),(150,69521499417757328163020808),(151,43985162911752),(152,14429642884),(153,9335097462319832473640),(154,125358352932996),(155,876630),(156,12617996332616565530693),(157,16711622708),(158,1860043277530226697),(161,138552828133500),(162,97867541938228),(163,101166076821556),(165,563009333559517271),(170,140754468692181),(171,1139534415213011092),(172,4685936899571457507336),(173,136901949448244),(174,1121518367436087446),(175,136901949423668),(176,38387305937422798216142889),(177,4685959440113609506864),(178,563006585048891477),(180,495449291633590320),(181,6913007657),(182,8560118003803140194344),(185,495452590638014509),(186,31133455853815995061370920),(187,224858517356590),(188,10773348923201055662084),(189,1031422182813761588),(190,90718635196456),(191,122609976574048),(192,3911115110478942519345),(193,12415565864),(194,15090877874001274118185),(195,125905155432488),(196,38387490427379883442651189),(197,37480722248666069948809260),(199,136903559790678),(200,124830114099704672834740264),(201,1026915284114505769),(202,99143871148965503038455812),(207,1324083581899038726),(209,202317522370605),(210,11745419304),(211,26642366473),(213,15503515688),(214,1040449721154461736),(216,1040451375120089287),(217,127006345150599),(218,1466420),(219,136355080093737),(220,136351857418281),(221,6896281734222558835433707942232068),(223,116558702551124),(224,61147063979168172919012365181259218988),(226,9298118361792853803060),(227,62871706505693199774843015),(228,9187509975287478796340),(229,8302007728900404772999),(230,3800484180133484576809),(231,9335174021311655804956),(232,11807249390873260458025),(233,123155772080181),(234,1819630179841818677),(235,61151709215533958245505578239466905677),(236,1139528361925615703),(237,6788973842805157511255),(238,1026937271394009175),(240,1026874047126208553),(241,138555177050236),(242,1121514519010517044),(244,2515318404382427461080311929602076),(245,4612235513112969232461),(246,1873554075673985065),(247,9798992004),(248,4686036011203483762794),(250,1819524075560099884),(251,102266259734690),(253,13578406989543475290157),(254,24696717357),(255,1697926885419909167),(256,1139536064412590180),(257,15385737618081358585941),(260,68177841971287),(262,14943393974161281957892),(263,117108525670534),(264,554650336719225534652355846280),(265,10134519894),(266,1139537163924963430),(267,1121515068900688019),(268,37782953514402599168942084),(269,6509944871),(270,463926292795531286),(271,1878068120661958733),(272,462801633372736456280669692492248284061700),(273,871612556682229075378531115037),(274,986405427121201300),(275,12349374516),(276,117661972283513),(277,8486470648991214256169),(278,69521204589672050697109654),(279,5839167517),(280,16711450676),(281,117658214178902),(282,139103723774005),(284,175930383654953),(287,8120885333),(288,1117010369560412188),(290,12349243444),(292,97318390079528),(294,97318524297256),(295,136904835899432),(296,138553498271797),(298,10470015101),(300,1787960941393371154),(301,101165606936628),(302,1139528367697264668),(303,12013690932),(305,38387195225408416468221960),(306,16711622696),(307,85771907293237),(308,1612358492500017239),(310,128108541542441),(311,5050854846393859012713110408306750),(312,8053940326),(313,123323420680535500646948944),(314,118208037281844),(315,111230510574063048761212969),(316,8322211925),(317,8117535783463834329221),(318,4612231012262926278697),(319,626472621212241802047096029268),(320,1139537163924217958),(321,127243242994126701935853609),(322,228705666981956),(327,1139533865389334624),(328,959367887646335028),(329,1026922426577354792),(330,7674633752568625463336),(331,4161142825),(332,169328347742227),(333,1022603762376655272967016300594),(334,124829560837025389836492903),(335,124829560837006696595120190),(336,7464241208394294090344547429515308),(337,534855084593230300673674985604),(338,180875837481028),(339,7859236301295347466385),(340,89772077221857980117270622),(341,314473948358581881094726598732),(343,972895731306995753),(345,13909417057456269074461),(349,15237839349687421558854),(352,1031425479670136872),(354,75263749806794127073615913),(358,8449568153646620778548),(363,125906430828596),(364,1860040528415645746),(365,812187196989062725698027372621),(366,77380587557302186171629781),(369,138548935098421),(372,139103053717710),(373,3726625153942196494372),(375,229256563826773),(377,123709689569425),(378,196819494264911),(380,1531270608053739529),(381,1612380483202375767),(382,136349911810101),(384,69824827482120),(389,111227079015748392039858284),(390,1860047126156468231),(396,126458200178887),(397,18790817814),(404,136901949571124),(407,180325276221445),(409,12839492374438441811996),(410,486444290798125097),(413,4058770141607283441705),(414,1837526928123871308),(416,1711437685778587740),(421,69825901346903),(423,572025879065829446),(424,64080337249461892902092932),(426,1013430327178879126),(435,67707446749699107198189704),(436,15238595941778422685775),(437,69219305198682468769243342),(440,1153060607123234868),(443,76473745600618178522292430),(447,101167016222772),(449,38387379746922589688864830),(450,1842030525603495980),(451,227057674674255),(452,18790662149),(454,16711196724),(455,32040334654437557770166290),(461,76473819184907197804101684),(477,101165607051316),(483,140754200231988),(485,8191129076933927813265),(486,702644564997996597),(487,117110337593396),(489,572025879065509936),(490,101166211055668),(492,136904768684084),(499,8117540287063797243956),(501,307041169708493863709275947036),(506,130870905923713223579238453),(508,9482639882014462361750),(509,8458074321772828756794144199131180),(512,563006585048932437),(514,1657381293090267177),(515,6510133289),(560,24696963117),(569,633901772974213054940499288148),(617,1139547610023649437),(630,213861857525859),(632,55531041890345),(634,1139534415213011077),(643,68010268414839232853581966),(659,1139547610292166869),(660,1711436586065436741),(679,991249),(682,12544263402266236141574),(691,118209849376915),(703,13909844948905871671304),(717,8449613206687674122437),(727,1878068121400131634),(744,90712930852872),(766,1013428127954239645),(774,116558702215221),(783,2891784),(788,222652312633348),(791,2793513),(792,53332622753860),(794,3547445),(796,136353669955671),(798,3481873),(800,1751958533056086060),(803,15938558890169411821616),(804,8302021207809422663822),(809,3514649),(810,3547417),(811,69824827482160),(813,3252517),(817,3252519),(826,3547433),(828,1769972933713313868),(831,1819512527466643500),(833,1824016129241759820),(845,4021845121114304888878),(847,3547457),(850,3252549),(854,3318087),(857,9445746397711977652305),(859,2941257),(860,14056914439506230026321),(863,1783483732595425356),(864,3318109),(866,1612464595372122159),(869,136349106503689),(877,138555109081141),(879,10470015029),(900,8117351107838344331409),(913,37480722248671019093557292),(919,3481969),(920,119696643221691613122904093),(928,1860056472005304382),(936,3481897),(937,140754468700371),(950,1013429776952729726),(966,7220787912409933663545093641322532),(987,2293777),(991,15053020599040051159118),(993,1612345298226176079),(994,991240),(1004,125352781979717),(1031,9335174022963675193557),(1033,1116972980930379896),(1035,1603340847884836949),(1062,153937466695687),(1067,9445872497404046262422),(1081,1139534415614607388),(1085,1720444885033271358),(1089,3416421),(1091,53332488617992),(1092,6510313480),(1093,3383639),(1094,3416445),(1095,572025878931578972),(1097,4612235513113774637133),(1099,1720444884832018494),(1104,186923151450197),(1105,3383679),(1107,4686036004056188289104),(1109,1612349146651205702),(1117,210562987049040),(1119,69825901289489),(1121,3416405),(1122,4612176960270029504558),(1123,3514721),(1132,572017632124321840),(1133,3137905),(1135,32039854985043497118449708),(1142,9445872497403173912738),(1144,9335025395928627650708),(1145,186923755413586),(1146,3416373),(1151,436899747094724676),(1157,2629753),(1158,8120680496),(1161,3383655),(1162,1616862093603823717),(1166,9335097462319832473764),(1168,4686036005155095838768),(1169,111225750629473961313173532),(1175,77380587539285585618550941),(1180,3449161),(1186,1661854653530554376),(1194,139102919516317),(1204,33249260523574189116170278),(1211,14906410433264178561068),(1213,23623114844),(1214,1153058409375523029),(1216,14295474323),(1218,3514697),(1220,5369282568),(1223,4686022493256701829161),(1225,180325276237865),(1227,193520556818449),(1228,186923755470933),(1230,218254266122244),(1232,9150598490336890331256),(1236,2293801),(1237,1603350193733673028),(1244,1237113),(1245,154487088627780),(1246,6778789929),(1254,16912465973),(1261,180326417088580),(1262,1783483730447679532),(1263,4612235516961729716306),(1264,563005484933226578),(1272,14093884496543895789647),(1273,53332018757661),(1274,3221561382),(1283,495455339148984400),(1287,3449113),(1288,4161142792),(1291,2576175538225186111841110199746604),(1292,202326045212720),(1295,38388006936216696827510830),(1298,162730942472230),(1299,1612349146651058246),(1300,15237506057473788264470),(1304,1720444884832018526),(1307,187472101801992),(1329,573457),(1331,14094969866804146307119),(1336,101167016493177),(1342,9445872502353861918882),(1344,1013431976379195542),(1345,1035944471051493460),(1346,1035945576267300947),(1353,1612349146651090982),(1359,1612349146651205670),(1360,1657394489109307440),(1361,101167016493119),(1362,999900284091367574),(1365,1612345298226036774),(1366,197369115754501),(1367,123315045764145496264917068),(1371,572025879065829463),(1372,3023169),(1376,77380587557302186574282965),(1377,1720444885033402430),(1378,972895731106103367),(1379,138553901416550),(1382,1135032458745126981),(1383,102769025321356900939972684),(1384,1139547610023633080),(1385,50583239688200),(1388,1153058408234655928),(1395,139104060407987),(1399,76473782494107422701142173),(1403,91817341485097),(1409,138552692867125),(1415,1117015317564457080),(1424,24696938593),(1425,1126026365982359730),(1426,1711436585126076507),(1430,1720444883556851799),(1432,991273),(1435,1117010915222388856),(1438,195720251220004),(1439,8560320698774942154901),(1443,1612345298024325127),(1445,18790817797),(1454,1603336998922854436),(1455,2751758344),(1459,991254),(1462,990910129817288852),(1467,1531274456545288211),(1469,1333121018260430853),(1474,14094897809208564785231),(1478,118210252128422),(1482,180326148710470),(1487,53332622835720),(1493,9335115471767049961634),(1494,4058747605463849050150),(1507,14942434715138039472204),(1509,1121517267924459668),(1511,186923151433747),(1526,3022856),(1527,1022594089162317438359349944390),(1536,130307430326404),(1537,99143944944950097314693188),(1538,13209454080476299665487),(1542,1531292598890307652),(1546,8120967262),(1548,1139547610023657656),(1558,1720444883556876350),(1559,495449291499372592),(1560,1139548160047939757),(1563,972895731307823254),(1571,1720444882952806479),(1576,990910679573217349),(1579,4685936913317969969160),(1584,972895731307823239),(1587,1603340847884836900),(1590,990910679573217413),(1596,8301967182757513920662),(1597,51682885672982),(1599,226505100247108),(1602,972895731106570390),(1607,1612349146651205719),(1610,60479649595440),(1611,999917878962176135),(1616,69825498636329),(1625,13909417048110218911785),(1629,24696963089),(1632,202317522141225),(1633,126454307012661),(1634,4685968444013859700798),(1642,116011228922006),(1645,32040297616812779986280454),(1651,4686036004055785652309),(1662,4161085457),(1687,124807321944214),(1690,1139534415213011140),(1691,38387305919408949462433845),(1693,4686022490508124471376),(1694,210015244632123),(1697,314468810017979606455237853228),(1707,762601289891174015509872132102),(1708,32038674249289998237229062),(1710,1139547610023649464),(1711,53332622835753),(1715,1387164214124494889),(1719,1697926886695206991),(1729,10920927384338698674184),(1732,1720444885033345086),(1733,4686036001307274756144),(1740,10920756244804012417032),(1741,1477237308465479748),(1750,69825901371479),(1761,224857241853998),(1762,262474420123940274566078980100),(1768,1720444885033345118),(1779,115461750888668850079776862),(1780,93098061459254595981475844),(1786,24696938537),(1788,115465624470698665555320926),(1791,7305658333200229924999),(1792,13429788191944442880044),(1793,14610384314611744284750),(1794,1842028325774876678),(1803,8120967260),(1806,1657385141381210181),(1809,210015244730415),(1810,222108462784558),(1816,32039854985043497118507054),(1818,1603350193599184932),(1821,6494042131851214160008),(1824,12819202210),(1827,127005942448278),(1833,123155436830816),(1835,8117526747124300128389),(1836,1720444884831682607),(1840,1657394489108856879),(1843,136349576364152),(1852,202318663221295),(1855,1612358492500041815),(1857,138548599619708),(1860,309517049787042102961060036652),(1868,69825901322327),(1875,202317522141247),(1894,11207573545),(1895,56631359103017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753263 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b625185810159 0x60464a85831c61 0x2f1c2c08a068193 0x7e42ad81f511be) (w 0x9840d281f70c06 0xb1c144828d0b6a 0x41600a82cb0592 0x41415680ad0191)) (q (w 0xeac1fb813701ea 0x2fc22c844f089a 0x181406387808193 0x80c507884f0f6e) (w 0x1a0c0ea86970d32 0x186c1fb8137015a 0x231c08f40ad897e 0xe14251830304e6))) (q (q (w 0x4161d582430302 0x41432383f502d1 0xb2c16483ab0af6 0x21640d58856820b) (w 0x3d405682c7020a 0x113406482650c36 0x4dc22c844f097e 0x602056c0bf07ee)) (q (w 0x62466288d90746 0x2e1460240c9855a 0x47e380871f0ed2 0x3fa0b4c0b503dd) (w 0x23d44618a0f0042 0x32402c86970d32 0x8609b8459089e 0x1e0436583ad173d)))) (q (q (q (w 0x1b0434f81d48193 0x47e1f58471023e 0x1cb417f89391729 0xd7c58785970222) (w 0x21642bd811f06a6 0x20941e4885f022e 0x6c408841898756 0x128c0d680c8832f)) (q (w 0xd4c13f83eb03de 0x68642f81170bde 0x26040d08b0f032d 0xf242f7818912aa) (w 0x62643680ad104a 0xb7c5b681ad041d 0x24e40ea86ad1806 0x1c0437c88590d3e))) (q (q (w 0x178426380c91a76 0xeac0c48337093a 0x209442f844d07ee 0x34ea064c86d015a) (w 0xeac08f849d0bc2 0x18415a8088823f 0x1ca44518d3d192a 0x442044c3ab0b2e)) (q (w 0xb1c13280f519aa 0x2e5417f80890223 0x165c24c872d1272 0x208408f835f140e) (w 0x8c08b85ef0756 0x32400688291506 0x24e44ed4089815a 0x131c20b86f905fe))))) (q (q (q (q (w 0xb7c24c83ab01e6 0x107c1e4809f01fa 0x27461b40ad802a 0x18c426382ff0e02) (w 0x126420f809d8756 0x2b408e40f385be 0x11340648089083e 0x1d40008dfe8113)) (q (w 0x2b604482fc80eb 0x1e5c010c1050041 0x113c22e84590f32 0x1834065800d07ee) (w 0x302064c0ad0112 0x2f2c63683cd04ce 0x3406483c9083e 0x2262268089015a))) (q (q (w 0x126404e40ad8db6 0x3f416f841f013e 0x175204ec44d002a 0x8405f40c9849e) (w 0x216c431810b07ee 0x209c22c844f001a 0x224056809d0572 0x7dc13082888043)) (q (w 0x166a044c0151c82 0x5ac010409d8976 0x19443978276815b 0xae443584bf1352) (w 0xb1205fc44d0042 0x38143df40cb802a 0x357c1be821b008e 0xeac123840713ea)))) (q (q (q (w 0x8422680cb0046 0x2b405f800d10aa 0x7342d682ea8043 0xd441e402382de) (w 0xddc1c88c60808f 0x344be826d05ba 0x27441d40ad883e 0x83c05680bf8c2a)) (q (w 0x5404f80fd1796 0x330455c81848197 0x1dd441483af1506 0x206c210861508e6) (w 0x32e00680cb1042 0x1cc12382a91b05 0x126460088470af6 0x3f420f8c6d101e))) (q (q (w 0x11c27983c9013e 0x1c2082c015001a 0x206c210811d84da 0x3406584f3020a) (w 0x416407883a8197 0x5cc0fa813104dd 0x414423883f0af6 0x107c636809d101e)) (q (w 0x11c1e4809f01fa 0x357204ec015001a 0x27440d809f84ca 0xccc37686c10196) (w 0x45c010844d0bde 0x28c204ec0210062 0x156c2ed8aa111b6 0x32e12386050c02)))))) (q (q (q (q (q (w 0x3f607a83cb0ef1 0x248c39a86550f6e 0x17bc08b80cb0932 0x113453e81e7048e) (w 0x32e0068047002a 0x1c947008bed1541 0x98c0cd82b51b86 0x91c41f85ef0932)) (q (w 0x416039800d008e 0x40c20a85b31861 0x298a08fc01501ea 0x47c20c877905fe) (w 0x20ec226810501ea 0x1de40638602820b 0xa342da82c719fa 0x103413181990516))) (q (q (w 0xa2a08fc2470932 0x2bbc57385b300b6 0x34063814d154a 0x35c3bc801501ea) (w 0x4142e78073023e 0x11342bd883b0196 0x11ba02dc00d008e 0x1b8c34380cb85b2)) (q (w 0x66c6e286411ace 0x5cc4b4835b05da 0x16c2758023055a 0x11c2f781170af6) (w 0x211c123883f001a 0x93c13285d88047 0x416011883b00b7 0x1dc0838e410281)))) (q (q (q (w 0x2eac126809306ce 0x5340bf84bb0ada 0x35c3bc8113081a 0x3f208bc0150af6) (w 0x45c00a857b01ae 0x41406b87790226 0x11342bd80231076 0xda07ec00d008e)) (q (w 0x23cc2d283bd158a 0x99407a829d0d92 0xb941de8c7e806f 0x99407a8415053a) (w 0x37e201bc0370932 0xa22082c7170ec2 0x156c5738125027e 0x9940828883102e))) (q (q (w 0x5fc0a680850932 0x15ec06b8779081a 0x842082c00d008e 0x41c03b81ef0066) (w 0x53438481250232 0x54041824903ce 0x1de408281030067 0x15ec07e803701ae)) (q (w 0x8c226800d008e 0x8404e8847002a 0x23604686008047 0x8aa011c4d30045) (w 0xc2009c00d0026 0x222011c0210046 0x34bc1468133034a 0x3d43a984148113))))) (q (q (q (q (w 0x27630a8421096a 0xae40e9844d0052 0x41604f802881fb 0x8e011802101f9) (w 0x8442180a31049 0xbc40e540fd8046 0xa2c1038052822f 0x1c2457385b1167e)) (q (w 0x40c55280831862 0x35c3c080f5018e 0xf5c28a857b036e 0x14e00a84f1109e) (w 0x1e040c6820706a1 0x14ac67e891d0a16 0xa2c1fc8027058e 0xbc2d981150512))) (q (q (w 0x15bc618892f15ce 0x6e407a8e47154a 0x54277814f096a 0x12d40a7805310b2) (w 0x13c442781b907ae 0x8442180fd004f 0x282017c023089a 0x194c31e869d01ea)) (q (w 0x37403b40538ca2 0x40c12480b30152 0x141c0f74083802a 0x264050c0ab166e) (w 0x7da04cc153012a 0x41c08480df0102 0x21414a8709024a 0x25544d08099002e)))) (q (q (q (w 0x12d4040c01502a6 0x21642bd80d70f02 0xbc22680fd07ae 0x26601180211086) (w 0x2860a784b50141 0x42403b80b303ed 0x5c0428125020e 0x26840508093012a)) (q (w 0x544aa814f035a 0x1edc1d78052810b 0x2143c086cb0496 0x264029c4b5029e) (w 0x84421844d005e 0x21b401186db0046 0x8601182fd0046 0x27c2011c24d1c75))) (q (q (w 0xdaa017c39f1176 0xcba042c4af0966 0x160c50b409385ce 0xf0c1e0838e812b) (w 0x1b2c1d688868133 0x93447640a18f02 0xcc08184bb0076 0x540a6849112aa)) (q (w 0x18a405a86db0077 0x1a7c42f81d50c36 0x84421897b0e02 0x3fc01e806910da) (w 0xadc3ce80a1018a 0xeac4bd87010caa 0x355a050c0211086 0x3fc01e8b770b5a))))))) (q (q (q (q (q (q (w 0x23fc07c83db1332 0x18d446180a1104a 0x25ec38086f70caa 0xf642180210756) (w 0xf4050c0731111 0x24a01ec0211086 0x7da054c2e7054a 0x541cd40ab802a)) (q (w 0x31e00a8e408167 0x29f206ec015125d 0x541e540df802a 0x40e00a870881fb) (w 0x112083c0150391 0x541514045802a 0x21464b820e802b 0x20941e4841d02ae))) (q (q (w 0x1e0208ac03d0916 0x2164040857b01ae 0xbf424584b500a6 0x21b41eb8053807a) (w 0x17f2040c2fd022a 0xf427a8d35026a 0x20417e80530233 0x21b2029c6db10da)) (q (w 0xbf42458115004e 0x2092013c053007a 0x9c42784f10232 0x9e36d82fd00a6) (w 0xf6c5678059188d 0x195446188a3026e 0x1c0437b86f50d3e 0xeac47f84c905c2)))) (q (q (q (w 0x1b7c0e9860d007b 0x3b4088806080a7 0x37e415d849905fe 0x228c1328d3d01ea) (w 0x1bd411e82431226 0x2a0c4bd83ab185e 0x34010881f1042 0x222040c027083e)) (q (w 0x93c063826501ea 0x2041fb803c8113 0x22441d40818042 0x1de441d81130842) (w 0x3441e857b01ae 0x1b1407640898842 0x15ec4558a9f02e6 0x1b2434f8913055a))) (q (q (w 0x22417283e10da6 0x20441f881b107a 0x108420f800d0042 0xbd45674089804e) (w 0x230c48982e107b6 0x1bdc37a88ff0caa 0x20a44bd83ab0e02 0x22442e884710ce)) (q (w 0x3401083f700a6 0x14e0138421083e 0x9c210808104a1 0x14e02989cd00a6) (w 0x206006816b103d 0x101411d819b1289 0x107c01e80808113 0x28dc1f0408187ee))))) (q (q (q (q (w 0xad4156822081af 0x19d4461831b144a 0x330439a872b0caa 0x206c41f80a9048e) (w 0x108441e857b083e 0x289c1ed40a9801a 0x193432588c31226 0x44656980ff063e)) (q (w 0x107c40d80730152 0x1084040883d0af6 0x2644c94081801a 0x194446180e107b6) (w 0x26603980d70c9a 0xc245a386b700c9 0x2ddc2aa85a90782 0x6745d6406587b6))) (q (q (w 0xe841f08555063e 0x21740b588468153 0x3401080530102 0x9aa029c0270842) (w 0x7f42d6865d02f2 0x230c39783db041a 0x1bdc37d80630c6a 0x221c17282e70e02)) (q (w 0x2061d588ff12f6 0x217442d888f1091 0x3cc1f640d7801a 0xf244788491008a) (w 0x11600682b70f2e 0x35c070c24f0ba5 0xf440f80450c32 0x12fc00683f710ba)))) (q (q (q (w 0xba462889da808b 0x24e461b8c8505fe 0x25ec06286f901c6 0xa7206bc3c90756) (w 0x1bd4062826501c6 0x8406b882912f6 0x14c02283ab004e 0x840408021004e)) (q (w 0x2c0c1328ad8808b 0x18641fb89cd007a 0x9c0108045097e 0x8b201ec0210142) (w 0x3d4006826f058e 0x20ec41e884704ca 0x116006805b101e 0x3441e82651831))) (q (q (w 0x206c01b883a8103 0x2041328c19108e 0x14c01e804500b6 0x1ae44534037804e) (w 0x1162ae83410af6 0x207a040c0a31079 0x28642e88490202 0x9c01e80370061)) (q (w 0x2b405f80da806f 0x57410b80c10016 0x13cc1e4800d01ea 0x120400b400b8062) (w 0x2a042c4b3010a 0xdc013803d00a6 0x20ec0b78b5e8017 0xf400580a300e6)))))) (q (q (q (q (q (w 0xa6c394400b806e 0x16b42d285a91982 0x91c31783db0152 0x206c41f88470af6) (w 0x330a054c00d107a 0x27201ac00d006a 0x230c032409d90e6 0xc395831b06ea)) (q (w 0x4440468cc10132 0xadc04e84b500e6 0xfdc09b8615001a 0x9c01080350af6) (w 0xadc26987a08007 0x2a402480270006 0x14c01e80370016 0xf401880270042))) (q (q (w 0xbec5f74003804e 0x2e182857b1226 0x83c17b81870071 0x260403b80f11cce) (w 0x8408980fc8043 0x39843a087288043 0x389439181f50302 0x217c34182b5055a)) (q (w 0x8d442c834b094e 0x21b4001883510d6 0x1ca470e8d9a804f 0xe9c38e8913130a) (w 0x3304141872c8063 0x8417e4035848e 0x213c01383a7006a 0x14424c857b04f2)))) (q (q (q (w 0x216445f87810696 0x20d4436886b046a 0x2ab404740218006 0x217c1828021191e) (w 0x21ac11a88590af6 0x3a644368003106a 0x21b4435823510b2 0x8615c8003106a)) (q (w 0xa32013c2d118f1 0x36b443740358002 0x3441b885b006f 0x1e5c6d687a08073) (w 0x1e146d68778807b 0x1e42024c7770efa 0xf2028c8370586 0x34001801b056e))) (q (q (w 0xe2029c1d30042 0x14c028803d0586 0xf6010800d0006 0xf43c982c30051) (w 0x231201ec02100a6 0x2b4400c4051894e 0x185413280c900a7 0x15ec59681c080cb)) (q (w 0x9940e7408d848e 0x9b2047c4bf0052 0x108c30a80711582 0x9740478099801a) (w 0x8400184bf0052 0xf615c82b7007a 0x34da047c01b106d 0x217404ec3ab0942))))) (q (q (q (q (w 0x20f4054c00d10aa 0x36b400f40ad801a 0x192c07c40bf815a 0xeac182812f027a) (w 0xcc07e40c189d6 0x3040718a630092 0x3427581750932 0x840478305007a)) (q (w 0x40a019c3ab0006 0x1240d28001041e 0x124402f806f02da 0xcc429824f1312) (w 0x124413c800d024e 0x2b41828265017e 0x8401e8003011e 0x84047801f0756))) (q (q (w 0xdc01440338006 0x8404780ad0066 0x3b3c05440338006 0xcc0108003011e) (w 0x360c3528194806f 0x19ac35786bf0712 0x28a425283a70c96 0x15ec1a5865718ae)) (q (w 0x211c024c073060a 0x9e4006883d107e 0x84001808f048e 0x1ca46c182a08153) (w 0x52416387410cd6 0x3f40fc802b0122 0x4b424c84a5029a 0x20f4123834b0cae)))) (q (q (q (w 0x3442380730922 0xdc05480e30052 0x84001808f007a 0x16c00c40338066) (w 0x23c13c8033084a 0x206c76780030042 0xcc413800d042a 0xc010808f04f2)) (q (w 0x185407080248067 0xcc0f180990846 0x1940f140258042 0x8404782790066) (w 0x3f43ba40378006 0xd2c45f80e30932 0x2ec12388210092 0x11c00c80dd03ce))) (q (q (w 0x185401e800d097e 0x9e4012803303c6 0xdc0018021011e 0x3c40f740038572) (w 0x2cb40288aa08043 0x1d5c451872f1ba2 0x128c01740258e9e 0x18c020832c805f)) (q (w 0x1d1c4c287490caa 0x128c35682da8067 0x27460a81d500b2 0x1d2434f83ab1c2e) (w 0xc2e28747130a 0x17143a2872f1642 0xdd40f440378006 0x214c0aa81d7002e)))))))) (q (q (q (q (q (q (q (w 0xf5c067801d04f6 0x21bc11a8839010e 0x220c0d583ab10ce 0x1d1c46389850e7e) (w 0x11342e487450e5e 0xc60a84990f42 0x186c70b82b70572 0xc2df803710ba)) (q (w 0x385c06a8c14803b 0x1cbc3a4869f0af6 0x2c8400185c10e8a 0xc2e087450e5e) (w 0xf60ec8838806f 0x1e1401dc9810075 0x21c1e4857f00de 0x305424c87a10756))) (q (q (w 0x21bc01e886f0006 0x186c15b82b90006 0x16fc00e85c1006e 0x8c06f401d8006) (w 0x23cc03f844d1076 0x2e440d81ef041a 0xec0d6814d016a 0x1de402f80690012)) (q (w 0x1edc01980ff01f2 0x1cfc46187490caa 0xa3c2e082b70f26 0xf0417c40238006) (w 0x1de401d881b0f8a 0xe841d383af0d06 0x1cfc461883f0046 0xa3c2e082b70f26)))) (q (q (q (w 0x75412882350006 0x16fc30d8847107e 0xc2e087490d3e 0x8e00e883d003a) (w 0x1f141ee83251d4d 0x10ac40d8005053e 0x16fc147803b01ea 0x228c489873f1186)) (q (w 0x15ec65d87790e7a 0x1e4c2e087450e5e 0x186c1288003056e 0x16fc00e88470046) (w 0x160018b310006 0x7611d8d991cb1 0xa011c28110b5 0x26e461b40379662))) (q (q (w 0x5a201dc41d0006 0x1a40408009062e 0x13d407f80f900c6 0x17043a48655097e) (w 0x12fc01d810d0006 0x6ea01dc00507ae 0x1dd201ec3a1074e 0xc3c7802d0a9e)) (q (w 0x13b436080ca805b 0xd6c0bc86590cba 0xf0c5e783dd11e6 0xcc00482570532) (w 0x1d2431a873d0126 0x1d1c4c2873f1186 0xf2004c0030b82 0xad4004806300d2))))) (q (q (q (q (w 0x1d2432a8b6701fe 0xadc2e0873f1186 0xb441340098006 0x1425f82b70012) (w 0x71c00b402d8076 0x192418a803385e6 0x38c015809100ea 0x17043a4865501f2)) (q (w 0x260403b814f0006 0xadc3c8854f0eee 0x20dc41784830006 0xec00488188077) (w 0x2cc400284bf005a 0x2615c8003026e 0x67c12b8a9f1bd1 0x277432d8663034e))) (q (q (w 0x3fc03180691a7a 0x244c3a486350caa 0xc2e0873d1146 0xaac616402d8af6) (w 0xb2c71183a1074e 0xb439e88a303fe 0x118400184bf0b82 0x17043a2872f000a)) (q (w 0xb6004857b0006 0xee28d80ed0a39 0x1e844aa876d0105 0x153c3c28151056e) (w 0x20e425a80030a2a 0x24002802d10de 0x15ec23040098572 0x4dc01b8008805b)))) (q (q (q (w 0x24432480328013 0x1dc72b802b1d06 0x53c24289810022 0x185c3db82e30f06) (w 0x1d2432a80050b7e 0x1e41fb81430b82 0xc59880030012 0x8a4045886e800b)) (q (w 0x2346ac401187ee 0xc342d18e231a7a 0xe1c134802d1526 0x14008857b1cfe) (w 0x1cf445189130412 0x242e087450e5e 0x2112001c2b90006 0x28646f34005821e))) (q (q (w 0x2aba004c61305a6 0x6cc0f7401188be 0x89415380168057 0xb600180b0802f) (w 0x3440f740339662 0x60c07b82c1059a 0xa201bc003036a 0x21ac20f805b055e)) (q (w 0x4c00a403d8066 0x4e0da813b03ca 0x204a00ac0d901f5 0x107469a80d1022e) (w 0x106421815709ea 0xcc0b5800f10b1 0xcc0208003006e 0xf6001803d0792)))))) (q (q (q (q (q (w 0xdc01e841f0025 0x187c39840138006 0x1cc42f84a10186 0x166410282a0806f) (w 0xa0c2bd84a50e5a 0x13cc00788590696 0xc0398301048e 0xb4009883507ae)) (q (w 0xce019886d0066 0xcc01480130071 0xca416781068073 0x6d409d82cd1ca6) (w 0x4c047802d1942 0xc01c80330a4e 0xc14203802c807b 0x211c0198013011e))) (q (q (w 0xcc01c803d0a4e 0xcc006803d10ba 0x460bb80108027 0xce12f80d1015d) (w 0xca00ac0030029 0xd5404240338006 0x29c201cc41d1502 0x1b401981ef0002)) (q (w 0xc0c181b5059a 0x5409840339662 0x17200ac41d0072 0x25c18c801700f6) (w 0x4240558027035e 0x53c24280b70246 0x30ba00bc00301e2 0x17742bd802f0022)))) (q (q (q (w 0xeac044886d0756 0x1cc42f8013048e 0x460078859005a 0xcc41a80151086) (w 0xcc00840158006 0x34c40940118006 0x260424281b5002e 0x2dc0bd8003029e)) (q (w 0xfdc016800f036a 0xcc0088843002a 0x4c15f879d0006 0x15442340118066) (w 0x12141f340138006 0x84c19440158006 0x20bc41c83d3058e 0x2a8a00bc003001a))) (q (q (w 0x289416a80278332 0x194432987510d3a 0x6d4123807301fe 0xc01680110276) (w 0xbe13c808e8023 0x2f2019c003015d 0xc08d40398006 0x1060018144807b)) (q (w 0x2da023c003028d 0xc06840498006 0x15600180d880a3 0x89a02cc0030369) (w 0xc118405b8006 0x17e001832880bb 0x96a031c0030489 0xc1c640658006))))) (q (q (q (q (w 0x1b6001827480d3 0x1f2037c00304b1 0xc0f040758006 0x1ee001829080f3) (w 0xa4a03ec00302b5 0xc1bf407f8006 0x20e00182d68103 0x2ca042c00306e1)) (q (w 0xc1dd40878006 0x23600183c68113 0x3a048c003079d 0xc1ea400f8006) (w 0x26600183d8812f 0x4ea04ec0030389 0xc10c40a98006 0x2b6001815e8157))) (q (q (w 0x332057c00302f9 0xc0c140b18006 0x15e00180568167 0x3da026c0030099) (w 0xc06940b58006 0x87c29481ec8007 0x3a2446281a2816f 0x2ee014886a8173)) (q (w 0xf8460683a10171 0x20d2049c2e70126 0x24c05540b9831e 0x70c00e8d3d1542) (w 0x230c45189850e5e 0x1cf43a387450cea 0x15ec03987490e7e 0x350a00ec5dd048e)))) (q (q (q (w 0xaf4158819b043e 0x177444b81590ec2 0x9405b8a1e8127 0xd2c04982cb0592) (w 0x9603982470bba 0x62a049c0f500bd 0x34f42cf8aa108c2 0x1a7c451872f0472)) (q (w 0x13cc3a4873d0e8a 0x2ae2bd802d048e 0x440168b311049 0x2f614b802c816f) (w 0x1d2434f867503a1 0x2e3205fc0590b86 0x2f4060c2c71d9a 0x2f6016824700b2))) (q (q (w 0x20e02f8083018d 0x172061c0110c71 0x2a4041405d82ce 0x171400e80aa8107) (w 0x4dc41788351072 0x2f400780111032 0x9413c4011805a 0x2dc11f885910be)) (q (w 0x30c016800f0022 0x1a40f7400f8022 0x20c078801181d6 0x2040f7400f801e) (w 0x1540f7401d8122 0x2bc019402580a2 0x400e402d80aa 0x16402680c7051a))))))) (q (q (q (q (q (q (w 0x7ba028c0b3003b 0x2cc05a802d0122 0x2ae05f808380b2 0x91c05580791085) (w 0x207a055c00f0106 0xb1c0cc81ab00c2 0x1cf407a82890516 0x206c03c85c50166)) (q (w 0x3c02c80ab104a 0xb410980508157 0x20ac03c80b3016f 0x3c02c80ab1032) (w 0xe601c80c68157 0x3d4036828903de 0x1b605a80b300b2 0x3d4144804d018d))) (q (q (w 0x16405ec0790166 0x1940f740bf801e 0xc8402b40898112 0x6640d5883d1556) (w 0x2d9c07f80e3012e 0x1d2432a883b0166 0x244c39f88831186 0x2cc400785c50e7a)) (q (w 0x210a05fc0ab017e 0x3c02c80bf017a 0x31c1098034817b 0x2cc02680650112) (w 0x231c03c82230f22 0x1cfc3a386551186 0x20c441585c50e92 0x2ac05e8835105a)))) (q (q (q (w 0x2bc0234035801e 0x11e04881ef00aa 0x19613280b50111 0x1e52044c0c700bd) (w 0x2da048c00f057e 0x20b4200881900b2 0x16fc032808f0172 0x1e7a055c00f04ca)) (q (w 0x3c4138acd13e6 0x24402280a0815f 0x3c085800d015e 0x2be055826515b2) (w 0x20b43c884630089 0x2ac057808f0172 0x3c01a85bf0c32 0x11940c08162808b))) (q (q (w 0xb9418182c908aa 0x2b6440d83830202 0xa430c855d069e 0x20ec415883f107a) (w 0xd4132800d008a 0x3d40444045801e 0xd4022801b009a 0x11616380928037)) (q (w 0x2a407a8ecd012d 0xd601a801b048e 0x6c01a80791055 0x4023401b801e) (w 0x31c14340358166 0x214201ac035009a 0x11e007884f0402 0xd2044c1910045))))) (q (q (q (q (w 0x21aa049c0590166 0x1e7204bc4a1182a 0x25c0458085006e 0xde00d861b0126) (w 0xfdc05981db0111 0x2c4001802a810b 0x9741638a83029a 0x91c095890d0012)) (q (w 0x13143ba844d010a 0x231c397899706d2 0x1cf43a387451146 0x20940a188210b92) (w 0xfdc13c8059006e 0xfa004c01b0942 0x223445188c7164a 0x1cfc39e87471ade))) (q (q (w 0x1ec3ca402b8b92 0xde03f82bf00b2 0x1284015403f801e 0x1e72015c55d0bba) (w 0xafc02c80b300f6 0x2400d803f0056 0x212c13e884e807f 0xe8c490407f801e)) (q (w 0xaf415888df0b02 0x217c12388930296 0x1fc2ae802b131e 0x177400d84a1007e) (w 0x339c412403f8012 0x3c0ee884e80ff 0x1574015807e810b 0x1284004803f010a)))) (q (q (q (w 0x16401a40098036 0x6c650800904ca 0x16fc01781208057 0xac00d83f70012) (w 0xfdc212808c806b 0x186401580090036 0x1a52004c0350bde 0xa2c16a819900c2)) (q (w 0x1540568e53058e 0x7c12380a900b2 0x210c422800d107a 0x18c004801b000a) (w 0x6c00288430152 0xafc3c940058012 0x1402c80b300f6 0xf143c6401f8012))) (q (q (w 0x1bc0b88b7b0b5e 0x2d9a015c8830c52 0x13ac027802b01ca 0x195442686750e7a) (w 0xaf411c89dd0cfe 0x20fc41d85dd0e7e 0x17143a4869f0562 0xae007801b0012)) (q (w 0x336a01ac0e50635 0xac40b381bd109a 0x104123802b057a 0x299c0248059003e) (w 0x19d4451872f0f26 0x1cf43a282b30caa 0x20fc00d85c10e92 0x20ec002855d0bba)))))) (q (q (q (q (q (w 0x362200fc00f0012 0x244c4518a9f004e 0x3441e857b000a 0x210c05480591076) (w 0x9e0078009003e 0x9c385805d18cd 0x7c421800d107a 0x2441d80050aba)) (q (w 0x24546474005801e 0x3441e857b04f2 0x1440d823f1086 0x3c004883b0036) (w 0x21c0d58b22800b 0x7bc1e880ef0ace 0x2cc05a804d0102 0x15a004c00f00b2))) (q (q (w 0x6e007810d159a 0x209423382e515a5 0x9b404c401f8f3a 0xb47338050804f) (w 0x267403387c48057 0x195442689dd006a 0x64a01ac5c30e92 0x4a400180410416)) (q (w 0x2d2a001c00f0092 0x39431482ed1376 0x8201fc3bf01ce 0x108c016801d00ea) (w 0x760548059000a 0xaf41a082b10129 0x1a5c451888d1586 0x34f401d40218d2a)))) (q (q (q (w 0x15ec27586c503f6 0x228c489873f1106 0x170c3a2872f0e7a 0x230c441801a8077) (w 0x170c3a4873f0caa 0x1425f800910a2 0x2bdc5c6401b801e 0x6c12382d5058e)) (q (w 0xb5200dc90b00b2 0x16400482470182 0x1425f801b0176 0x283c4d48008809b) (w 0x6c05d804d0d32 0x1e5200dc005097e 0x13600782bf00da 0x39e4744806d037d))) (q (q (w 0x1342ae83411ade 0x223439782b1057a 0x20c2e1873f0e8a 0x2cc400d85dd026e) (w 0xafc036879c809b 0x4040a786b2809f 0x12d4412801f066a 0x157402780730146)) (q (w 0x17bc30b804d109e 0x6e00780050036 0x340f1811d013d 0x7e00780050842) (w 0x17bc0df8383158d 0x19404880450aba 0x9b400f800d0106 0x342108099026e))))) (q (q (q (q (w 0x6e00780050036 0x20bc00fc1ab14e1 0x170c3a4869f0076 0x20c4416808f106a) (w 0x3c05980590036 0xfec03d8818808b 0x160c15882bd0466 0x170c0f8873f1ade)) (q (w 0x177405980591062 0x6c41680450aba 0xaf404d404d801e 0xa1c1638d8b0562) (w 0x13ac48a8a9f0332 0x11402680b90af6 0x6c418882d0166 0x20d2022c00f00b2))) (q (q (w 0x11400d808f1662 0x53c0018818809b 0x3a4119844d012a 0x164418800503e2) (w 0x20b42ae82b1057a 0x3c02680450036 0x20d40348016809f 0x114123804d009e)) (q (w 0x1a6c65940178036 0xec3e18b2d1a7a 0x1a7c48988a30d8a 0x8242e187490e7a) (w 0xfdc2bd85bf008e 0x2cc00f401b802e 0xfdc00d802300b2 0x207200dcb31002e)))) (q (q (q (w 0x6c00b823f006e 0x4e42d0401f801e 0x16a450f887b05a6 0x38d459e84fd16ba) (w 0x6c2ae85dd14ce 0x59c02d4023802e 0x222c451872f0046 0x1cfc39e87451106)) (q (w 0x7c2ae80e90b86 0xd200fc01b0166 0x1cbc15882391bea 0x1d243a282bd0d3e) (w 0x6c00b801f0b86 0x7e55b80168037 0x12400a85bb0079 0xaa00ac0050846))) (q (q (w 0x9e441280590166 0x25da011c0170036 0xcec341869f0ac2 0xc14252871f0062) (w 0x15ec275834b1cfe 0x91c32b884f10be 0x3c00b801b0046 0x6cc1638a108063)) (q (w 0x1744020403580b2 0xc442c8035004a 0x2094011824700e6 0x6c02c801704f2) (w 0x6c02c802a8047 0xe473340258166 0x21640d5828b050e 0x119c38b82411cfe))))))))) (q (q (q (q (q (w 0x20941df89e105de 0x5c1fb80b3004a 0x8c00d884f00b2 0xafc0114025801e) (w 0x12140a780028057 0x16400d802b0f3a 0xb52001c005004a 0x8c427885f0042)) (q (w 0x91c00d8003104a 0x287a010c00f004a 0x7d401f8c7b03d6 0x217c15e80210596) (w 0x9442780230bba 0x5c0018825077e 0x2ea001c00f0036 0x1425f827900a6))) (q (q (w 0x2a400d801707ee 0x7c010c00f0006 0x3c00e8002803f 0xc2c2f888a0803b) (w 0x1b2439480a500ee 0x2c0a780a70ef6 0x15ec00f8795117e 0x8bc01080a9000a)) (q (w 0xc00e83f70032 0x5da002c00f002e 0xa14395833d1cf2 0xb9417781eb08aa) (w 0x9c442480a10aba 0x1774006801b000a 0xfdc00c83bf0042 0x3c00b8003003a)))) (q (q (q (w 0x17c03e8010800b 0x91c00183d3058e 0x2b1a005c021000a 0x2c2f780a9002a) (w 0x460108003001a 0x207c542816113bd 0x9c4424855d0022 0x6c00b83f70016)) (q (w 0x842ee8003001a 0x27ca001c00f000a 0xc41c400585ca 0x18c000809c8017) (w 0x3a0c05980590516 0xb4041800b0116 0x952000c0590166 0x16409380330092))) (q (q (w 0x400183d70166 0xafc03687a08003 0x8fc41c800910de 0x21b400180011052) (w 0x2cc02d40018006 0xc00788528013 0xc09380088017 0x1e84032802e8013)) (q (w 0x217442980050802 0xc0048001001a 0x4140174005801e 0x4600480050002) (w 0x20e437784ab000d 0x380c03286790cc6 0x1c2c142845508ca 0x26ac17781650f42))))) (q (q (q (w 0x1f64008804b0aba 0x219c42e8853108e 0x240028001001a 0x211a000c00f0006) (w 0x26f4000400580f2 0x3c0018853108e 0x4598886c800f 0x108403840098006)) (q (w 0x4625f8029011e 0x12fc41c801304a9 0xc006826d0022 0x20a2008c00f0002) (w 0x2400380110006 0x9b421180988023 0x640078001001a 0x1c004801107ee))) (q (q (w 0xfdc0024007801e 0x16001800f0002 0x340028421004d 0x10c00780010012) (w 0x1600780070002 0x2a410e830500d5 0x1c00087d900b2 0x24005800f0006)) (w 0x24006885d000a 0x6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h10 h12 h16 h27 h28 h30 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h91 h100 h122 h123 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4048,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u30 (R u21 Z1081 21) 30),(R (R Z2193 u44 44) u59 59),(R (R Z3207 u94 94) u122 122)⟩,⟨Z285,(R u91 Z1373 91),Z2366,Z3525⟩,⟨Z618,(R u36 Z1770 36),(R (R Z2567 u52 52) u58 58),Z3764⟩,⟨Z922,(R u37 Z1971 37),(R u56 Z2814 56),Z3915⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4118,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1144 21),Z2255,Z3319⟩,⟨(R Z378 u16 16),(R u21 Z1458 21),Z2388,Z3620⟩,⟨Z719,(R u36 Z1822 36),(R (R Z2619 u52 52) u59 59),Z3810⟩,⟨(R Z960 u27 27),(R u56 (R u36 Z2017 36) 56),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z3960 u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4136,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u56 Z1195 56),(R u101 Z2311 101),Z3408⟩,⟨(R u65 Z440 65),(R u30 Z1517 30),Z2437,Z3666⟩,⟨(R u79 Z771 79),(R u101 Z1890 101),Z2688,Z3860⟩,⟨(R (R Z1014 u28 28) u52 52),(R u57 Z2070 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4004⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4157,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u121 (R u91 Z1274 91) 121),Z2344,Z3500⟩,⟨(R Z511 u76 76),(R u36 Z1723 36),Z2484,Z3733⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1932 101),(R u56 Z2766 56),Z3882⟩,⟨Z1040,(R (R (R Z2143 u10 10) u44 44) u58 58),(R u57 Z3117 57),Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4086,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1106 85),Z2200,Z3226⟩,⟨Z293,(R (R u91 Z1390 91) u123 123),Z2370,Z3564⟩,⟨(R u79 Z647 79),(R u36 Z1775 36),Z2586,Z3774⟩,⟨Z926,(R u101 Z1985 101),Z2851,Z3943⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4123 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1159 85),(R (R Z2274 u76 76) u100 100),Z3325⟩,⟨Z400,(R u85 Z1493 85),(R Z2404 u15 15),Z3641⟩,⟨(R Z723 u94 94),(R (R u36 Z1840 36) u44 44),Z2627,Z3826⟩,⟨(R u91 Z970 91),(R u56 Z2025 56),(R u57 Z2926 57),Z3984⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4141,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u56 Z1201 56),(R u101 Z2322 101),Z3430⟩,⟨(R u65 Z450 65),(R u32 Z1557 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3707⟩,⟨(R u79 Z775 79),(R u101 Z1895 101),Z2700,Z3864⟩,⟨Z1019,(R u121 Z2093 121),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4008⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),(R Z4161 u127 127),(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u30 Z1293 30),Z2349,Z3506⟩,⟨(R (R Z538 u15 15) u27 27),(R u36 Z1728 36),Z2488,Z3746⟩,⟨Z894,(R u101 Z1936 101),Z2770,Z3886⟩,⟨(R u85 Z1062 85),Z2158,(R u121 Z3138 121),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4094,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1128 u94 94),Z2207,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u79 Z331 79),(R u91 Z1422 91),Z2374,Z3610⟩,⟨(R u79 Z657 79),Z1808,(R Z2592 u122 122),Z3780⟩,⟨Z930,(R u101 Z1995 101),(R u56 Z2862 56),Z3951⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4127,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1170 85),(R u37 Z2281 37),Z3333⟩,⟨Z404,(R u32 (R u30 Z1504 30) 32),(R u79 Z2412 79),Z3653⟩,⟨(R u79 Z756 79),(R u37 Z1873 37),(R Z2641 u123 123),Z3830⟩,⟨(R u91 Z980 91),(R u56 Z2031 56),(R u121 Z2939 121),Z3996⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4146,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1230 u96 96) u120 120),Z2332,Z3436⟩,⟨Z495,(R u91 (R u79 Z1596 79) 91),Z2472,Z3713⟩,⟨(R u79 Z812 79),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2720 21) 37),Z3874⟩,⟨Z1030,(R u121 Z2106 121),Z3098,Z4014⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1337 u94 94) u122 122),Z2354,Z3512⟩,⟨(R u91 (R u79 Z555 79) 91),Z1755,Z2537,Z3754⟩,⟨Z899,(R u101 Z1941 101),Z2798,Z3901⟩,⟨(R u85 Z1068 85),(R Z2167 u122 122),(R u30 Z3178 30),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4114,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1133 21),(R Z2221 u123 123),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨(R u79 Z344 79),(R (R Z1446 u76 76) u96 96),Z2382,Z3616⟩,⟨Z698,(R Z1812 u100 100),Z2613,Z3787⟩,⟨Z936,(R u101 Z2000 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3955⟩⟩,⟨⟨⟨Z87,(R Z4132 u127 127),Z87,Z87⟩,(R u32 Z1187 32),(R u37 Z2291 37),Z3384⟩,⟨(R u1 Z421 1),(R u32 (R u30 Z1513 30) 32),(R u79 Z2421 79),Z3660⟩,⟨(R u79 Z763 79),(R u37 Z1880 37),(R Z2646 u123 123),Z3835⟩,⟨Z989,(R (R Z2060 u100 100) u120 120),(R u121 Z2943 121),Z4000⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4151,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1256 u27 27),Z2340,Z3488⟩,⟨Z505,(R u101 (R u65 Z1698 65) 101),Z2478,Z3719⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1908 37),(R u101 (R u85 Z2746 85) 101),Z3878⟩,⟨Z1036,(R (R Z2138 u44 44) u58 58),(R (R Z3102 u122 122) u123 123),Z4021⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u91 Z1368 91),Z2359,Z3519⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R Z1760 u100 100),Z2560,Z3760⟩,⟨Z906,(R u37 Z1960 37),Z2806,Z3909⟩,⟨Z1076,Z2181,Z3192,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4049 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1083 21),(R (R Z2194 u44 44) u59 59),(R (R Z3209 u94 94) u122 122)⟩,⟨Z287,(R u91 Z1375 91),Z2367,Z3539⟩,⟨Z625,(R u36 Z1771 36),Z2577,Z3765⟩,⟨Z923,(R u37 Z1972 37),(R u56 Z2815 56),Z3916⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4119,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1154,Z2261,Z3321⟩,⟨Z389,(R u85 Z1487 85),Z2390,Z3632⟩,⟨(R Z720 u94 94),(R u36 Z1825 36),(R Z2620 u59 59),Z3816⟩,⟨(R Z962 u27 27),(R u56 Z2019 56),(R u57 Z2923 57),Z3981⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4138,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u56 (R u32 Z1197 32) 56),(R u101 Z2316 101),Z3410⟩,⟨(R u65 Z441 65),(R u30 Z1519 30),(R (R Z2456 u44 44) u64 64),Z3668⟩,⟨(R u79 Z772 79),(R u101 Z1891 101),(R (R Z2696 u100 100) u120 120),Z3861⟩,⟨(R (R Z1015 u28 28) u52 52),(R u57 Z2074 57),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4005⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4158,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u121 (R u91 Z1277 91) 121),Z2345,Z3501⟩,⟨Z512,(R u36 Z1724 36),Z2485,Z3742⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1933 101),(R u56 Z2767 56),Z3883⟩,⟨(R u21 Z1044 21),Z2147,(R u57 Z3118 57),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4088,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),Z2201,Z3231⟩,⟨Z300,(R (R u91 Z1391 91) u123 123),Z2371,Z3568⟩,⟨(R u79 Z648 79),Z1782,(R Z2588 u122 122),Z3775⟩,⟨Z927,(R u101 Z1986 101),(R (R Z2853 u120 120) u127 127),Z3944⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4124,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1166 85),(R (R Z2275 u76 76) u100 100),Z3327⟩,⟨Z401,(R Z1496 u94 94),(R Z2406 u15 15),Z3644⟩,⟨(R u79 Z751 79),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2630,Z3827⟩,⟨(R u91 Z971 91),(R u56 (R u36 Z2028 36) 56),(R u57 Z2927 57),Z3990⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4142,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u56 (R u32 Z1202 32) 56),Z2325,Z3432⟩,⟨Z455,(R u32 Z1562 32),Z2464,Z3708⟩,⟨(R u79 Z776 79),(R u101 Z1896 101),(R u37 (R u21 Z2710 21) 37),Z3866⟩,⟨Z1024,(R u121 Z2096 121),Z3095,Z4011⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4165,(R u36 Z157 36),(R u36 Z157 36)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2351,Z3508⟩,⟨(R u91 (R u79 Z550 79) 91),Z1729,(R u57 Z2490 57),Z3747⟩,⟨Z896,(R u101 Z1937 101),Z2778,Z3896⟩,⟨(R u85 Z1064 85),Z2161,(R u121 Z3150 121),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,(R Z2217 u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u79 Z334 79),(R u91 Z1424 91),Z2375,Z3613⟩,⟨(R u79 Z660 79),Z1809,(R Z2593 u122 122),Z3782⟩,⟨Z932,(R u101 Z1996 101),(R u56 Z2863 56),Z3952⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4128,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1171 85),(R u37 Z2284 37),Z3337⟩,⟨Z405,(R u30 Z1510 30),Z2413,Z3654⟩,⟨(R u79 Z759 79),(R u37 Z1875 37),(R Z2642 u123 123),Z3831⟩,⟨Z981,Z2046,(R u121 Z2940 121),Z3997⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4147 u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1235,Z2333,Z3437⟩,⟨Z502,(R u32 (R u30 Z1608 30) 32),Z2473,Z3715⟩,⟨Z818,Z1905,(R u101 (R u85 Z2736 85) 101),Z3875⟩,⟨Z1031,(R u121 Z2109 121),(R (R Z3099 u122 122) u123 123),(R Z4015 u127 127)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R Z1338 u122 122),Z2355,Z3514⟩,⟨(R u79 Z556 79),Z1756,Z2541,Z3756⟩,⟨Z901,Z1957,Z2799,Z3905⟩,⟨(R u85 Z1069 85),(R Z2168 u122 122),(R (R Z3179 u58 58) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4115,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1140 21),(R Z2222 u123 123),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨(R u79 Z346 79),Z1447,Z2383,Z3617⟩,⟨Z702,(R Z1813 u100 100),(R (R Z2615 u52 52) u59 59),Z3789⟩,⟨Z943,Z2009,(R u56 (R Z2882 u52 52) 56),Z3956⟩⟩,⟨⟨⟨Z88,Z4133,Z88,Z88⟩,(R u56 Z1189 56),Z2299,Z3388⟩,⟨(R Z429 u10 10),(R u32 (R u30 Z1514 30) 32),(R u79 Z2426 79),Z3661⟩,⟨(R u79 Z764 79),(R u37 Z1885 37),Z2675,Z3854⟩,⟨Z990,(R (R Z2062 u100 100) u120 120),(R u121 Z2944 121),Z4001⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4152,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2341,Z3491⟩,⟨(R Z506 u76 76),(R u101 (R u65 Z1703 65) 101),Z2480,Z3721⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1910 37),Z2753,Z3879⟩,⟨Z1037,(R (R (R Z2140 u10 10) u44 44) u58 58),Z3105,Z4023⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u91 Z1369 91),Z2361,Z3521⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R Z1761 u100 100),(R (R Z2562 u52 52) u58 58),Z3761⟩,⟨Z908,(R u37 Z1961 37),(R u56 Z2811 56),Z3910⟩,⟨(R u21 Z1077 21),Z2183,Z3198,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4082,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u30 (R u21 Z1085 21) 30),(R (R Z2195 u44 44) u59 59),(R (R Z3210 u94 94) u122 122)⟩,⟨Z288,(R u91 Z1381 91),Z2368,Z3557⟩,⟨(R (R Z642 u5 5) u15 15),(R u36 Z1773 36),Z2579,Z3769⟩,⟨Z924,(R u37 Z1974 37),Z2823,(R Z3917 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4121,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1156 85),(R (R Z2271 u76 76) u100 100),Z3322⟩,⟨Z391,(R u85 Z1488 85),Z2394,Z3635⟩,⟨(R Z721 u94 94),(R u36 Z1831 36),Z2623,Z3817⟩,⟨(R u91 Z967 91),(R u36 Z2022 36),(R u57 Z2924 57),Z3982⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4139,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1199 32),(R u101 Z2317 101),Z3425⟩,⟨(R u65 Z446 65),(R u30 Z1520 30),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3670⟩,⟨(R u79 Z773 79),(R u101 Z1892 101),(R (R Z2698 u100 100) u120 120),Z3862⟩,⟨Z1017,(R u57 Z2076 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4006⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4159,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u121 Z1280 121),Z2346,Z3503⟩,⟨(R u12 Z516 12),(R u36 Z1726 36),Z2486,Z3743⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1934 101),(R u56 Z2768 56),Z3884⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2154,(R u57 Z3124 57),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4090,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),Z2203,(R (R Z3232 u59 59) u64 64)⟩,⟨(R (R Z322 u5 5) u15 15),(R (R u91 Z1392 91) u123 123),Z2372,Z3569⟩,⟨Z650,Z1785,(R Z2589 u122 122),Z3776⟩,⟨Z928,(R u101 Z1987 101),(R (R Z2854 u120 120) u127 127),Z3948⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4125,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1167 85),Z2276,Z3328⟩,⟨Z402,(R u32 (R u30 Z1501 30) 32),(R Z2408 u15 15),Z3649⟩,⟨(R u79 Z752 79),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2636,Z3828⟩,⟨Z972,(R u36 Z2029 36),(R u57 Z2928 57),Z3992⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4143,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1214,Z2329,Z3433⟩,⟨Z491,(R (R Z1579 u15 15) u27 27),Z2467,Z3710⟩,⟨(R u79 Z805 79),(R u101 Z1898 101),(R u37 (R u21 Z2716 21) 37),Z3868⟩,⟨Z1028,(R u121 Z2100 121),Z3096,Z4012⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4166 u127 127),(R u12 Z158 12),(R u12 Z158 12)⟩,Z1328,Z2352,Z3509⟩,⟨(R u79 Z551 79),Z1732,(R Z2511 u33 33),Z3749⟩,⟨Z897,(R u101 Z1938 101),Z2796,Z3899⟩,⟨(R u85 Z1065 85),(R Z2164 u122 122),(R Z3155 u127 127),(R Z4033 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4100,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1130 21),(R Z2219 u123 123),Z3302⟩,⟨(R u79 Z335 79),(R u91 Z1429 91),Z2376,Z3614⟩,⟨(R Z669 u69 69),Z1810,Z2594,Z3784⟩,⟨Z933,(R u101 Z1997 101),(R u56 Z2869 56),Z3953⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4130,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1180,(R u37 Z2287 37),Z3339⟩,⟨Z406,(R u32 (R u30 Z1511 30) 32),(R u79 Z2415 79),Z3656⟩,⟨(R u79 Z761 79),(R u37 Z1876 37),(R Z2644 u123 123),Z3832⟩,⟨(R u91 Z982 91),Z2052,(R u121 Z2941 121),Z3998⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4148,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1242 57),Z2335,Z3439⟩,⟨Z503,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2475,Z3716⟩,⟨Z830,(R u37 Z1906 37),(R u101 (R u85 Z2742 85) 101),Z3876⟩,⟨Z1033,Z2112,(R (R Z3100 u122 122) u123 123),(R Z4016 u127 127)⟩⟩,⟨⟨Z173,(R (R Z1339 u94 94) u122 122),Z2356,Z3515⟩,⟨(R u91 (R u79 Z557 79) 91),Z1757,Z2548,Z3758⟩,⟨Z903,Z1958,(R Z2802 u120 120),Z3907⟩,⟨(R u85 Z1073 85),(R Z2169 u122 122),Z3186,Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4116,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1142 21),Z2250,Z3317⟩,⟨(R Z349 u69 69),(R u30 (R u21 Z1449 21) 30),Z2385,Z3618⟩,⟨Z706,(R Z1814 u100 100),(R (R Z2616 u52 52) u59 59),Z3791⟩,⟨Z946,Z2011,(R (R u56 Z2883 56) u64 64),Z3958⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4134,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u56 (R u32 Z1191 32) 56),(R u101 Z2304 101),Z3395⟩,⟨(R u65 Z434 65),(R u32 (R u30 Z1515 30) 32),(R Z2429 u127 127),Z3663⟩,⟨(R u79 Z765 79),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2677,Z3858⟩,⟨(R (R Z1011 u28 28) u52 52),Z2064,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4002⟩⟩,⟨⟨⟨Z139,(R Z4153 u127 127),Z139,Z139⟩,(R u121 Z1268 121),Z2342,Z3495⟩,⟨(R Z507 u76 76),(R u101 (R u65 Z1704 65) 101),Z2482,Z3722⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1911 37),(R u56 Z2764 56),Z3880⟩,⟨Z1038,(R (R (R Z2141 u10 10) u44 44) u58 58),(R u57 Z3106 57),Z4024⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u91 Z1370 91),Z2362,Z3522⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z1762 u100 100),(R (R Z2563 u52 52) u58 58),Z3762⟩,⟨Z920,(R u37 Z1969 37),(R u56 Z2812 56),Z3911⟩,⟨(R u30 (R u21 Z1078 21) 30),Z2188,(R Z3205 u122 122),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4084,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1103 85),Z2198,Z3225⟩,⟨Z290,(R (R u91 Z1389 91) u123 123),Z2369,Z3563⟩,⟨(R u79 Z645 79),(R u36 Z1774 36),Z2580,Z3773⟩,⟨Z925,Z1983,Z2824,Z3942⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4122,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1157 85),(R (R Z2273 u76 76) u100 100),Z3323⟩,⟨Z392,(R u85 Z1490 85),Z2399,Z3639⟩,⟨(R Z722 u94 94),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2626,Z3823⟩,⟨Z969,(R u56 (R u36 Z2023 36) 56),(R u57 Z2925 57),Z3983⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4140 u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 (R u32 Z1200 32) 56),(R u101 Z2320 101),Z3427⟩,⟨(R u65 Z447 65),Z1553,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3680⟩,⟨(R u79 Z774 79),(R u101 Z1894 101),(R (R Z2699 u100 100) u120 120),Z3863⟩,⟨Z1018,(R u57 Z2080 57),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4007⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4160 u127 127),(R u12 Z155 12),(R u12 Z155 12)⟩,Z1288,Z2348,Z3505⟩,⟨(R u12 Z521 12),(R u36 Z1727 36),Z2487,Z3745⟩,⟨Z883,(R u101 Z1935 101),(R u56 Z2769 56),Z3885⟩,⟨(R u85 Z1060 85),Z2156,(R u121 Z3137 121),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4093,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1112 85),Z2205,(R (R Z3233 u59 59) u64 64)⟩,⟨(R (R Z326 u5 5) u15 15),(R (R u91 Z1393 91) u123 123),Z2373,Z3570⟩,⟨Z651,(R Z1791 u33 33),(R Z2591 u122 122),Z3778⟩,⟨Z929,(R u101 Z1988 101),(R (R Z2856 u120 120) u127 127),Z3950⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4126,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1168 85),(R u37 Z2278 37),Z3331⟩,⟨Z403,(R u32 (R u30 Z1503 30) 32),Z2409,Z3652⟩,⟨(R u79 Z753 79),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2639,Z3829⟩,⟨(R u91 Z979 91),(R u56 (R u36 Z2030 36) 56),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3995⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4145,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1220,Z2330,Z3434⟩,⟨Z492,(R u91 (R u79 Z1591 79) 91),Z2471,Z3712⟩,⟨(R u79 Z807 79),(R u101 Z1901 101),(R u37 (R u21 Z2719 21) 37),Z3873⟩,⟨Z1029,(R u121 Z2102 121),Z3097,Z4013⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R Z4167 u127 127),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R (R Z1336 u94 94) u122 122),Z2353,Z3510⟩,⟨(R u91 Z554 91),(R Z1737 u33 33),(R u121 Z2516 121),Z3752⟩,⟨Z898,(R u101 Z1939 101),Z2797,Z3900⟩,⟨(R u85 Z1066 85),(R Z2166 u122 122),Z3158,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4102 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1131 21),(R Z2220 u123 123),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨(R u79 Z343 79),Z1435,Z2377,Z3615⟩,⟨Z671,Z1811,Z2607,Z3786⟩,⟨Z934,(R u101 Z1998 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3954⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4131,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,(R u37 Z2290 37),Z3341⟩,⟨(R u1 Z420 1),(R u32 (R u30 Z1512 30) 32),(R u79 Z2417 79),Z3658⟩,⟨(R u79 Z762 79),(R u37 Z1879 37),(R Z2645 u123 123),Z3833⟩,⟨Z985,(R (R Z2058 u100 100) u120 120),(R u121 Z2942 121),Z3999⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4149,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1245 57),Z2339,Z3447⟩,⟨Z504,(R u101 (R u65 Z1692 65) 101),Z2476,Z3718⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1907 37),(R u101 (R u85 Z2745 85) 101),Z3877⟩,⟨Z1035,Z2117,(R (R Z3101 u122 122) u123 123),Z4017⟩⟩,⟨⟨Z179,(R (R Z1340 u94 94) u122 122),Z2358,Z3517⟩,⟨(R u91 Z558 91),Z1758,Z2551,Z3759⟩,⟨Z904,(R u37 Z1959 37),(R Z2803 u120 120),Z3908⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2170,Z3187,Z4042⟩⟩⟩,⟨⟨⟨⟨Z35,Z4117,Z35,Z35⟩,(R u21 Z1143 21),Z2252,Z3318⟩,⟨Z353,(R u30 (R u21 Z1452 21) 30),Z2387,Z3619⟩,⟨(R Z718 u94 94),(R u36 Z1819 36),(R (R Z2618 u52 52) u59 59),Z3792⟩,⟨(R Z957 u27 27),(R u36 Z2016 36),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3959⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4135,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1193 32),(R u101 Z2310 101),Z3399⟩,⟨(R u65 Z437 65),(R u32 (R u30 Z1516 30) 32),Z2435,Z3665⟩,⟨(R u79 Z766 79),(R u101 Z1889 101),Z2682,Z3859⟩,⟨(R (R Z1013 u28 28) u52 52),(R u57 Z2067 57),Z3052,Z4003⟩⟩,⟨⟨⟨Z141,Z4156,Z141,Z141⟩,(R u121 Z1271 121),Z2343,Z3496⟩,⟨(R Z509 u76 76),Z1712,Z2483,Z3724⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1913 37),(R u56 Z2765 56),Z3881⟩,⟨Z1039,(R (R Z2142 u10 10) u58 58),(R u57 Z3111 57),Z4025⟩⟩,⟨⟨Z284,(R u91 Z1372 91),Z2365,Z3524⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),Z1765,(R (R Z2565 u52 52) u58 58),Z3763⟩,⟨Z921,(R u37 Z1970 37),(R u56 Z2813 56),Z3912⟩,⟨(R u21 Z1080 21),(R (R Z2191 u44 44) u59 59),(R (R Z3206 u94 94) u122 122),Z4047⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
