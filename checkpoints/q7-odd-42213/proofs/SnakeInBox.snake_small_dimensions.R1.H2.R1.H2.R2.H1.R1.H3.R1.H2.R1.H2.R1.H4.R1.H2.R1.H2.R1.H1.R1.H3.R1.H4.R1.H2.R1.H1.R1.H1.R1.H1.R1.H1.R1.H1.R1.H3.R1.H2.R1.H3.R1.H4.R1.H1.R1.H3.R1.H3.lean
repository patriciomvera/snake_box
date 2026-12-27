import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s2508504 : Store4 := (node (node (node (node (node (lf 57349) (lf 132503030800529) (lf 15638249640) (lf 1597540)) (node (lf 13758734477) (lf 6778560517) (lf 68726725247036) (lf 13758734477)) (node (lf 18143619751945) (lf 14027448463) (lf 3309887) (lf 18143619751945)) (node (lf 1384489) (lf 68725987057741) (lf 15771828248) (lf 1384489))) (node (node (lf 1409359877) (lf 34638307581975) (lf 130307833036972) (lf 15435874404)) (node (lf 936845489248256136) (lf 963883583311200390) (lf 3293443) (lf 936845489248256136)) (node (lf 10335977612) (lf 7583965201) (lf 3178833) (lf 10335977612)) (node (lf 483375) (lf 123710025162959) (lf 11275624488) (lf 483375))) (node (node (lf 4765048839) (lf 4501284810151336230938) (lf 62129856946225) (lf 4765048839)) (node (lf 1220755) (lf 1794253) (lf 3178785) (lf 1220755)) (node (lf 417827) (lf 14497120404) (lf 3178861) (lf 417827)) (node (lf 1433647) (lf 53332488618016) (lf 16107462768) (lf 1433647))) (node (node (lf 22541666164741) (lf 12819325087) (lf 1007667) (lf 22541666164741)) (node (lf 87421443301511) (lf 15906513101) (lf 3162411) (lf 87421443301511)) (node (lf 56628003282983) (lf 15101272279) (lf 100065222246416) (lf 56628003282983)) (node (lf 62125695688745) (lf 59380406452260) (lf 15033172020) (lf 62125695688745)))) (node (node (node (lf 286739) (lf 3557187603) (lf 1958123) (lf 1597564)) (node (lf 96217938927759) (lf 1630279) (lf 8188182622) (lf 96217938927759)) (node (lf 17593863929864) (lf 14966972559) (lf 3195205) (lf 17593863929864)) (node (lf 22542538801160) (lf 1567320846489067596) (lf 11275583528) (lf 22542538801160))) (node (node (lf 4630683653) (lf 34088551759894) (lf 62129856897071) (lf 15772467302)) (node (lf 3422724115) (lf 5436383241) (lf 3178773) (lf 3422724115)) (node (lf 87421577519247) (lf 123709085573265) (lf 3342675) (lf 87421577519247)) (node (lf 1925293) (lf 122609976598687) (lf 12215148598) (lf 1925293))) (node (node (lf 11208351879) (lf 1548349) (lf 508967238280806448) (lf 11208351879)) (node (lf 1237015) (lf 1925327) (lf 3293473) (lf 1237015)) (node (lf 29140078370853) (lf 47834326425623) (lf 3244399) (lf 29140078370853)) (node (lf 4228243495) (lf 140752589668560) (lf 100066832859176) (lf 4228243495))) (node (node (lf 1677860873) (lf 105015642808479) (lf 67076786634802) (lf 1677860873)) (node (lf 100615985488019) (lf 5436465223) (lf 3309867) (lf 100615985488019)) (node (lf 56628540203047) (lf 123159866687640) (lf 9664692240) (lf 56628540203047)) (node (lf 11216124826914795126800) (lf 56631493189671) (lf 16107044916) (lf 11216124826914795126800)))) (node (node (node (lf 1335429) (lf 29140480991253) (lf 62129722662957) (lf 15772336214)) (node (lf 927837190414786694) (lf 5839052807) (lf 17248952545) (lf 927837190414786694)) (node (lf 155037179535378) (lf 7583965263) (lf 3211591) (lf 155037179535378)) (node (lf 15637749927) (lf 53332690001999) (lf 14362591318) (lf 15637749927))) (node (node (lf 13221601413) (lf 1384601) (lf 7449927727) (lf 1925244)) (node (lf 3025491222364862709779) (lf 5369282568) (lf 3162391) (lf 3025491222364862709779)) (node (lf 999903581552459926) (lf 132505178579089) (lf 3342685) (lf 999903581552459926)) (node (lf 3288703013) (lf 1843297) (lf 15033172003) (lf 3288703013))) (node (node (lf 7305658333200028598407) (lf 1423205656064114732) (lf 9445818464107210014928) (lf 7305658333200028598407)) (node (lf 47830433718279) (lf 1679437) (lf 3227941) (lf 47830433718279)) (node (lf 55528894308389) (lf 47834259308566) (lf 3252619) (lf 55528894308389)) (node (lf 7449600047) (lf 1594330349893869602) (lf 11275108392) (lf 7449600047))) (node (node (lf 92918464454791) (lf 2105533) (lf 1007707) (lf 92918464454791)) (node (lf 118208171532423) (lf 7449731143) (lf 3260721) (lf 118208171532423)) (node (lf 88859811120685952352403462) (lf 8255152219) (lf 92369177608216) (lf 88859811120685952352403462)) (node (lf 132503030849681) (lf 56631426072614) (lf 123157516910646) (lf 132503030849681)))) (node (node (node (lf 1335443) (lf 29140413874196) (lf 68726792429645) (lf 126458870415456)) (node (lf 97316511015053) (lf 12027736550504854511622) (lf 3195139) (lf 97316511015053)) (node (lf 14698143899) (lf 5436448785) (lf 3244363) (lf 14698143899)) (node (lf 385069) (lf 6376054863) (lf 1925278) (lf 385069))) (node (node (lf 2617319431) (lf 4094124083) (lf 1080995317913600174) (lf 2617319431)) (node (lf 29138736029701) (lf 745551) (lf 3293463) (lf 29138736029701)) (node (lf 158331889188880) (lf 6107619411) (lf 3162467) (lf 158331889188880)) (node (lf 7315234853) (lf 53332555735073) (lf 15435874339) (lf 7315234853))) (node (node (lf 22541666164743) (lf 4228341815) (lf 9445818464106941382832) (lf 22541666164743)) (node (lf 10256632912558071889926) (lf 6241755205) (lf 3211559) (lf 10256632912558071889926)) (node (lf 88255274378863047984037892) (lf 999917878962077846) (lf 10604380176) (lf 88255274378863047984037892)) (node (lf 16040452263) (lf 59930162274341) (lf 11275305000) (lf 16040452263))) (node (node (lf 9731940485) (lf 1630403) (lf 68726792364093) (lf 9731940485)) (node (lf 1253401) (lf 4058707078566841466894) (lf 3326269) (lf 1253401)) (node (lf 127004935774343) (lf 4501428942933745877018) (lf 117657945423896) (lf 127004935774343)) (node (lf 16174686381) (lf 1071984270166769830) (lf 131953610063926) (lf 16174686381))))) (node (node (node (node (lf 155653) (lf 16174686353) (lf 131957033582760) (lf 15436636262)) (node (lf 918828891648401540) (lf 1459221259950268420) (lf 8255299679) (lf 918828891648401540)) (node (lf 17593863946260) (lf 14966972615) (lf 3326271) (lf 17593863946260)) (node (lf 26940786663461) (lf 1567305453124927564) (lf 131951596797976) (lf 26940786663461))) (node (node (lf 2483101701) (lf 34088551858214) (lf 1957999) (lf 1925220)) (node (lf 936845489248239752) (lf 1035941177349128326) (lf 3318163) (lf 936845489248239752)) (node (lf 12617728148) (lf 62128917192721) (lf 3162451) (lf 12617728148)) (node (lf 1342104577880981538) (lf 123710025162911) (lf 426019) (lf 1342104577880981538))) (node (node (lf 9597689991) (lf 12819341499) (lf 62129722499121) (lf 9597689991)) (node (lf 1253525) (lf 1925325) (lf 3211553) (lf 1253525)) (node (lf 811043) (lf 1761367) (lf 3309933) (lf 811043)) (node (lf 3288719399) (lf 1153045214564909264) (lf 1015843) (lf 3288719399))) (node (node (lf 1677795333) (lf 12819292319) (lf 811091) (lf 1677795333)) (node (lf 118208171548823) (lf 13758931085) (lf 3195179) (lf 118208171548823)) (node (lf 30239321546759) (lf 14564384921) (lf 13087408144) (lf 30239321546759)) (node (lf 62125695672361) (lf 1892455) (lf 819252) (lf 62125695672361)))) (node (node (node (lf 1161947396767268868) (lf 3959873587) (lf 1941613) (lf 123159664394326)) (node (lf 113810124972175) (lf 5839118407) (lf 8188182590) (lf 113810124972175)) (node (lf 972861642219094152) (lf 8781650092566125265038) (lf 3227973) (lf 972861642219094152)) (node (lf 26391030841352) (lf 1826911) (lf 1294388) (lf 26391030841352))) (node (node (lf 4630814725) (lf 104465886920854) (lf 7584211023) (lf 131956831289446)) (node (lf 5570207763) (lf 5369282628) (lf 3227925) (lf 5570207763)) (node (lf 122608365592731) (lf 132505178595473) (lf 3178845) (lf 122608365592731)) (node (lf 1433763) (lf 1008928926708973774) (lf 1597603) (lf 1433763))) (node (node (lf 13355835527) (lf 68723570860085) (lf 62129789599792) (lf 13355835527)) (node (lf 30238247673875) (lf 1794243) (lf 3326241) (lf 30238247673875)) (node (lf 24741763391493) (lf 52232641372183) (lf 3285391) (lf 24741763391493)) (node (lf 3154436111) (lf 1153045214564909264) (lf 13087604776) (lf 3154436111))) (node (node (lf 2751602697) (lf 1564861) (lf 1024123) (lf 2751602697)) (node (lf 118208171532435) (lf 6376005711) (lf 3326251) (lf 118208171532435)) (node (lf 56628540137479) (lf 1794139) (lf 10604445720) (lf 56628540137479)) (node (lf 11879702697) (lf 61029808136231) (lf 1015860) (lf 11879702697)))) (node (node (node (lf 1597573) (lf 33538661720085) (lf 68727060930637) (lf 131955757547606)) (node (lf 1187857) (lf 6912794631) (lf 17248944352) (lf 1187857)) (node (lf 155037179789339) (lf 62128917192783) (lf 3227975) (lf 155037179789339)) (node (lf 15637815465) (lf 6510338135) (lf 15033679968) (lf 15637815465))) (node (node (lf 13221798021) (lf 12215189656) (lf 13503521126143398363182) (lf 16107143280)) (node (lf 84672462880915) (lf 5369266184) (lf 3211543) (lf 84672462880915)) (node (lf 999903581552459918) (lf 132506252353681) (lf 3211615) (lf 999903581552459918)) (node (lf 4094042157) (lf 53332690051153) (lf 15033720928) (lf 4094042157))) (node (node (lf 1122313) (lf 1548475) (lf 9445818464107210014896) (lf 1122313)) (node (lf 47832447000599) (lf 5436448837) (lf 3309861) (lf 47832447000599)) (node (lf 55528088969221) (lf 51682885550102) (lf 3187075) (lf 55528088969221)) (node (lf 4058562945784431820814) (lf 59930162520133) (lf 126455112319016) (lf 4058562945784431820814))) (node (node (lf 92918464454789) (lf 2105521) (lf 1007675) (lf 92918464454789)) (node (lf 118209782210711) (lf 5302181903) (lf 3309873) (lf 118209782210711)) (node (lf 96218610196615) (lf 6241869851) (lf 10200973336) (lf 96218610196615)) (node (lf 11879686313) (lf 60480052314150) (lf 12214632502) (lf 11879686313)))) (node (node (node (lf 1597587) (lf 32988905898004) (lf 68726792429613) (lf 15772418144)) (node (lf 792713258540826760) (lf 127008023109831) (lf 3227907) (lf 792713258540826760)) (node (lf 14698373275) (lf 62128917192781) (lf 3260747) (lf 14698373275)) (node (lf 368675) (lf 12913153249393756520526) (lf 16107421808) (lf 368675))) (node (node (lf 4764803079) (lf 4094124059) (lf 1076488969238724782) (lf 4764803079)) (node (lf 1243006692703223812) (lf 181425459019852) (lf 3195163) (lf 1243006692703223812)) (node (lf 158336117121040) (lf 5839151123) (lf 3228003) (lf 158336117121040)) (node (lf 7315365933) (lf 53332622934096) (lf 15436374118) (lf 7315365933))) (node (node (lf 1677795335) (lf 4228309039) (lf 9445818463007429755056) (lf 1677795335)) (node (lf 10256777027746147745798) (lf 7315497029) (lf 3227943) (lf 10256777027746147745798)) (node (lf 1368103) (lf 122060287959190) (lf 10939924496) (lf 1368103)) (node (lf 16040452239) (lf 59380406698052) (lf 12214255668) (lf 16040452239))) (node (node (lf 11611021453) (lf 1613893) (lf 68727664902236) (lf 11611021453)) (node (lf 18143619768341) (lf 14027448519) (lf 3162431) (lf 18143619768341)) (node (lf 127005875364007) (lf 14967070875) (lf 123155503644696) (lf 127005875364007)) (node (lf 132503030833297) (lf 127558852591782) (lf 12214829110) (lf 132503030833297))))) (node (node (node (node (lf 286725) (lf 3691421747) (lf 16108036264) (lf 1925315)) (node (lf 87420906365063) (lf 13758931077) (lf 8255168575) (lf 87420906365063)) (node (lf 13745371906056) (lf 13893165199) (lf 3350935) (lf 13745371906056)) (node (lf 26940786647049) (lf 1567320846489067610) (lf 10201563160) (lf 26940786647049))) (node (node (lf 4630585349) (lf 34088551858198) (lf 7584211047) (lf 16107044964)) (node (lf 1204243) (lf 5436399685) (lf 3326211) (lf 1204243)) (node (lf 12617728140) (lf 101553901350691461298487312) (lf 3227987) (lf 12617728140)) (node (lf 1417379) (lf 123710025097375) (lf 1335348) (lf 1417379))) (node (node (lf 10134560903) (lf 12685107355) (lf 62129789829200) (lf 10134560903)) (node (lf 10268876933) (lf 1695939) (lf 3244321) (lf 10268876933)) (node (lf 1351843) (lf 52232641470535) (lf 3342701) (lf 1351843)) (node (lf 4228259887) (lf 123709958062288) (lf 1335420) (lf 4228259887))) (node (node (lf 2751537157) (lf 12819226783) (lf 811059) (lf 2751537157)) (node (lf 118207768879239) (lf 1062963875027648652) (lf 3244331) (lf 118207768879239)) (node (lf 56628540153895) (lf 123709622509721) (lf 15771762704) (lf 56628540153895)) (node (lf 62125695639569) (lf 61029808365639) (lf 15435874356) (lf 62125695639569)))) (node (node (node (lf 1106053) (lf 3691405331) (lf 68727060930661) (lf 14362116182)) (node (lf 96217938911367) (lf 6912860231) (lf 8188051518) (lf 96217938911367)) (node (lf 1269787) (lf 1712209) (lf 3293509) (lf 1269787)) (node (lf 26391030824968) (lf 53332690034775) (lf 12215107638) (lf 26391030824968))) (node (node (lf 10000343173) (lf 1499305) (lf 7584210991) (lf 15436054630)) (node (lf 3422740499) (lf 43985163288584) (lf 3277077) (lf 3422740499)) (node (lf 855771350710796430) (lf 132506252353741) (lf 3244381) (lf 855771350710796430)) (node (lf 1053944579064430754) (lf 1008928926708908190) (lf 14362001443) (lf 1053944579064430754))) (node (node (lf 13355901063) (lf 68723570810925) (lf 62129655382064) (lf 13355901063)) (node (lf 47830433718291) (lf 1925339) (lf 3178789) (lf 47830433718291)) (node (lf 55528357437477) (lf 51682885648454) (lf 3309935) (lf 55528357437477)) (node (lf 7449468967) (lf 140752589619408) (lf 117659019165736) (lf 7449468967))) (node (node (lf 2751668233) (lf 2105535) (lf 8389615707) (lf 2751668233)) (node (lf 118209782145171) (lf 7449747535) (lf 3178801) (lf 118209782145171)) (node (lf 88858040197222780681601030) (lf 6376104027) (lf 10200834072) (lf 88858040197222780681601030)) (node (lf 11879702673) (lf 60480052543558) (lf 13087719478) (lf 11879702673)))) (node (node (node (lf 1335431) (lf 32988906012708) (lf 68727060930605) (lf 14362312790)) (node (lf 26940249612297) (lf 56630687948871) (lf 3162371) (lf 26940249612297)) (node (lf 10671579283) (lf 6510223437) (lf 3162443) (lf 10671579283)) (node (lf 15637749897) (lf 6510338127) (lf 1294436) (lf 15637749897))) (node (node (lf 1105927) (lf 1531963) (lf 132507192058063) (lf 1105927)) (node (lf 1220629) (lf 647245) (lf 3227927) (lf 1220629)) (node (lf 999903581552427150) (lf 1008921229322190992) (lf 3293535) (lf 999903581552427150)) (node (lf 7315267629) (lf 53332690051105) (lf 819235) (lf 7315267629))) (node (node (lf 13745036271623) (lf 1548461) (lf 8892402629997261095088) (lf 13745036271623)) (node (lf 47832446984211) (lf 6241787981) (lf 3326245) (lf 47832446984211)) (node (lf 55528894341157) (lf 119311441649815) (lf 3219847) (lf 55528894341157)) (node (lf 12819243183) (lf 59930162520101) (lf 15771959336) (lf 12819243183))) (node (node (lf 756683911430455428) (lf 140750240579760) (lf 68727732019293) (lf 756683911430455428)) (node (lf 118209782145159) (lf 7449862223) (lf 3326257) (lf 118209782145159)) (node (lf 127005338443943) (lf 6376087635) (lf 100065759117336) (lf 127005338443943)) (node (lf 97318390276241) (lf 130857454854342) (lf 126456051843126) (lf 97318390276241)))) (node (node (node (lf 873787397950718084) (lf 1499191) (lf 13429734148748914294828) (lf 131956428636256)) (node (lf 936828446616682632) (lf 118211393151111) (lf 3252619) (lf 936828446616682632)) (node (lf 981886983952621714) (lf 7584096337) (lf 3293515) (lf 981886983952621714)) (node (lf 483373) (lf 123710025195735) (lf 1294460) (lf 483373))) (node (node (lf 2617434119) (lf 8254890043) (lf 1974385) (lf 2617434119)) (node (lf 1243022085866012676) (lf 1695949) (lf 3244315) (lf 1243022085866012676)) (node (lf 303139) (lf 6107586579) (lf 3309923) (lf 303139)) (node (lf 12685025453) (lf 53332622934048) (lf 1925283) (lf 12685025453))) (node (node (lf 2751537159) (lf 1432179320012849198) (lf 1007715) (lf 2751537159)) (node (lf 10256777044238822162438) (lf 7315628109) (lf 3309863) (lf 10256777044238822162438)) (node (lf 30239724216359) (lf 118761685827734) (lf 92368640737296) (lf 30239724216359)) (node (lf 8781505959783715618958) (lf 59380406698020) (lf 1597492) (lf 8781505959783715618958))) (node (node (lf 13758505101) (lf 6778626117) (lf 68727664902204) (lf 13758505101)) (node (lf 13745439023113) (lf 14966989007) (lf 3211583) (lf 13745439023113)) (node (lf 127005875298439) (lf 14899962010) (lf 10201366552) (lf 127005875298439)) (node (lf 11879653521) (lf 130857387475110) (lf 14362894422) (lf 11879653521))))) (node (node (node (node (lf 155655) (lf 3959857203) (lf 1941739) (lf 16107724912)) (node (lf 113809185431687) (lf 112163408068740) (lf 7449862207) (lf 113809185431687)) (node (lf 17593863946248) (lf 16040845519) (lf 3178821) (lf 17593863946248)) (node (lf 26391030841380) (lf 1567320846287716428) (lf 1335454) (lf 26391030841380))) (node (node (lf 2483200005) (lf 30239925518358) (lf 62129856897103) (lf 1015908)) (node (lf 1543675923) (lf 5436399625) (lf 3350935) (lf 1543675923)) (node (lf 12617678988) (lf 132506252353743) (lf 3277139) (lf 12617678988)) (node (lf 1532077) (lf 122610245099679) (lf 12214255651) (lf 1532077))) (node (node (lf 13355786375) (lf 104466222637210) (lf 62129789829168) (lf 13355786375)) (node (lf 1220741) (lf 1794255) (lf 3277089) (lf 1220741)) (node (lf 1368227) (lf 52232641470487) (lf 3211631) (lf 1368227)) (node (lf 7449485359) (lf 140752589668568) (lf 11274715176) (lf 7449485359))) (node (node (lf 22541666230281) (lf 105015911309471) (lf 679987) (lf 22541666230281)) (node (lf 118209782161559) (lf 1695823) (lf 3260715) (lf 118209782161559)) (node (lf 56627600613383) (lf 15101272217) (lf 131951059927056) (lf 56627600613383)) (node (lf 11215841098488869093392) (lf 61029808365607) (lf 1925172) (lf 11215841098488869093392)))) (node (node (node (lf 1204357) (lf 33538661834789) (lf 62129722662989) (lf 126458199326806)) (node (lf 113811198828687) (lf 6912925767) (lf 7382745150) (lf 113811198828687)) (node (lf 155035032051730) (lf 6510223439) (lf 3342661) (lf 155035032051730)) (node (lf 128104984289447) (lf 6510338139) (lf 1597598) (lf 128104984289447))) (node (node (lf 13221568645) (lf 1499289) (lf 7449927759) (lf 16108052592)) (node (lf 5570224147) (lf 4698177544) (lf 3293461) (lf 5570224147)) (node (lf 999886538786652302) (lf 123709085556881) (lf 3293533) (lf 999886538786652302)) (node (lf 1417261) (lf 1004422578034032798) (lf 14362632278) (lf 1417261))) (node (node (lf 13356032135) (lf 1423171021246464044) (lf 141303419314385) (lf 13356032135)) (node (lf 30238247673863) (lf 1053962173398220994) (lf 3195173) (lf 30238247673863)) (node (lf 29139809902597) (lf 51682885648406) (lf 3342703) (lf 29139809902597)) (node (lf 4228243471) (lf 6913040483) (lf 123156577386536) (lf 4228243471))) (node (node (lf 84122371432583) (lf 1548465) (lf 8389615675) (lf 84122371432583)) (node (lf 100615985488007) (lf 6375989319) (lf 3211569) (lf 100615985488007)) (node (lf 88859811084653856798556166) (lf 6241869907) (lf 10939990040) (lf 88859811084653856798556166)) (node (lf 16174686383) (lf 60480052543526) (lf 117659958689846) (lf 16174686383)))) (node (node (node (lf 1597575) (lf 32988906012692) (lf 62129722466349) (lf 15033204832)) (node (lf 44533509529617) (lf 56630687883271) (lf 3187075) (lf 44533509529617)) (node (lf 12550660251) (lf 7583965261) (lf 3195211) (lf 12550660251)) (node (lf 8560081976655523119240) (lf 6376087639) (lf 15436333158) (lf 8560081976655523119240))) (node (node (lf 1543577607) (lf 4228358203) (lf 132507192058031) (lf 1543577607)) (node (lf 29138736029715) (lf 745549) (lf 3277079) (lf 29138736029715)) (node (lf 53328528744465) (lf 1080978823360118928) (lf 3318163) (lf 53328528744465)) (node (lf 4094009381) (lf 53332689952801) (lf 1335396) (lf 4094009381))) (node (node (lf 1140924423) (lf 1564735) (lf 9445818464107209818288) (lf 1140924423)) (node (lf 47832446984199) (lf 7315529805) (lf 3162407) (lf 47832446984199)) (node (lf 55528894275589) (lf 122060287959238) (lf 83572547584016) (lf 55528894275589)) (node (lf 11745419407) (lf 55531981545509) (lf 131952670539816) (lf 11745419407))) (node (node (lf 756688309476966532) (lf 1614019) (lf 68727731888189) (lf 756688309476966532)) (node (lf 7896026202252887867526) (lf 7449731087) (lf 3178813) (lf 7896026202252887867526)) (node (lf 127005875314855) (lf 6376087579) (lf 13087473688) (lf 127005875314855)) (node (lf 11879686289) (lf 130857454854310) (lf 15772074038) (lf 11879686289)))) (node (node (node (lf 1089541) (lf 34638307680295) (lf 13429788191944442740780) (lf 15033401440)) (node (lf 936845489248256140) (lf 127008023044231) (lf 3260675) (lf 936845489248256140)) (node (lf 12684845197) (lf 6510223377) (lf 3342667) (lf 12684845197)) (node (lf 385059) (lf 123710025195679) (lf 11274616867) (lf 385059))) (node (node (lf 4764917767) (lf 4228341811) (lf 62129856946257) (lf 4764917767)) (node (lf 10268876947) (lf 1679555) (lf 3293467) (lf 10268876947)) (node (lf 319523) (lf 1522266157846519826) (lf 3342691) (lf 319523)) (node (lf 15906250925) (lf 53332622835744) (lf 16107044899) (lf 15906250925))) (node (node (lf 1140924421) (lf 12819325111) (lf 1007699) (lf 1140924421)) (node (lf 118207768879251) (lf 14027432133) (lf 3326247) (lf 118207768879251)) (node (lf 25841275035655) (lf 122060220711062) (lf 9664102416) (lf 25841275035655)) (node (lf 1450033) (lf 55531914428452) (lf 14362001460) (lf 1450033))) (node (node (lf 11610988677) (lf 5167947781) (lf 68727664771132) (lf 11610988677)) (node (lf 18143619768329) (lf 16040730831) (lf 3277119) (lf 18143619768329)) (node (lf 6715398561535624495238) (lf 68725987057755) (lf 126454038577176) (lf 6715398561535624495238)) (node (lf 16174686377) (lf 132506789404841) (lf 15033983072) (lf 16174686377))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3231ac28f0699 0x11ac24646378722 0x18ee22f848c8c73 0xd4a31ec2e30105) (w 0x574111463f851e 0x13940ac81a304b6 0x126c24b849d099a 0x122a320c00b092a)) (q (w 0x91408e4643884a 0x892122c121024e 0xe7c167464588c2 0x119c1a74647874a) (w 0x192e10282248c93 0x193613082650359 0x145a327c3cf07d9 0x8c42e446518aaa))) (q (q (w 0x8b42b84653845e 0x195e32986558aea 0x86232cc46b0911 0xe8c1ad465b8042) (w 0x197e22f84888cbb 0x11ac2454661869a 0x12ee2aa84ba8cc7 0x6b206cc4b301b1)) (q (w 0x81410c41f383e6 0x199e01180210ccb 0x72e0e781cb0445 0x171a0e7c4a30971) (w 0x109422544a38462 0x13a429b851c8973 0x1982334c1a30576 0x13aa179c2f305ee)))) (q (q (q (w 0x42a17bc1a3094e 0x11941ef44eb8186 0x12d62a884b48cc3 0xd62335c40d0af9) (w 0x11c4246466d8746 0x19c6230848c8cdf 0x68a339c3a30b11 0x46409744e989d2)) (q (w 0x161c2c7801c8ceb 0x38c07280df0b1f 0x19e6235847c8cef 0x4b4181837b0755) (w 0xe4c1a643ab826a 0xaec32885468cf7 0x154424d467d8866 0x62233fc00b09ca))) (q (q (w 0x81410a46818056 0x1a1622e83dc8d07 0xdf2343c24908f9 0x1194111437d8232) (w 0x1a2e10282228d13 0x1292346c15107bd 0x98c2b544a5894e 0x1a3e0a88186894f)) (q (w 0xeea348c46b08f5 0x5441f04693863a 0x17cc20685f88d2b 0x1a6618e83c08d2f) (w 0x108422c81bf08a1 0xc7415841bf88a2 0xac234ec06d0d37 0x34c1a9469f80da))))) (q (q (q (q (w 0x105423e46a18726 0x127424d800a8d47 0x116417084208937 0x1b415742e188a6) (w 0x127608b81308843 0x1642352c067020d 0xb6c23d46a78726 0x1aae18684548d53)) (q (w 0x68a356c1170249 0x13940d1467f8cfe 0x1abe22e83da89cb 0x157228cc5190575) (w 0x2a358c06d00d2 0x42224ac497092a 0x34c1a8449780da 0x1ad606483528d67))) (q (q (w 0x97235bc0cf020d 0x9e415046b989fa 0x1aee10282268543 0x89a35ec1510311) (w 0x41a35fc35108ce 0x103423d46c180da 0x1b1605c81088d87 0x48a027c04f0541)) (q (w 0x1ec04f46c7822a 0xd4c07f82b08d93 0x1b3603f81268d97 0x1732367c06d0d79) (w 0x45405946d18726 0x46409140b38182 0x1054126847c8da7 0xaec32885328dab)))) (q (q (q (w 0x1b5e0eb80908ca3 0x1b6612982550359 0xf7236dc27b0681 0x62a36ec21908ca) (w 0x118c1f646df80da 0xc8415846e186a2 0x1b9621284888dc7 0xd5a373c3a106ad)) (q (w 0x117423d46e9873a 0x1422376c3db0dd7 0x10c433445098aaa 0x118c1f846ef885e) (w 0x1bce21283ec8de3 0xfb237ac425088d 0x191c2c546f788ba 0xf2a323c5dd0bce))) (q (q (w 0xf1a1d0c3270742 0x103423e46f9873a 0x1bf620683e08df7 0x1ac37fc3210565) (w 0x1c0e04481dc8e03 0xd42382c46b08fd 0x45c12347078de2 0x1c2e1b0835a8e13)) (q (w 0x1962386c28f0c25 0x1294005470f884a 0x1c46326858c894b 0x4d2389c28f07e5) (w 0xc8425c47158112 0x1c5e20584568973 0xfc238cc3cf07dd 0x7942c1471b879e)))))) (q (q (q (q (q (w 0xc431e45578aae 0x12602486d68c7b 0xa8a21dc4090875 0x9dc14342a384f2) (w 0x5fe0a3817e850f 0x5b221cc4090871 0x4fc0b8416d827e 0x5be09f816e82e3)) (q (w 0xbca0acc13d02b1 0x17dc38842f38732 0x190609e86408daf 0x2a250c4a10015) (w 0x127c00544998932 0x127e27081a28017 0x68a270c4e30345 0x145415d41a389ce))) (q (q (w 0x139e28b82ba89c7 0xaea28ac51b0575 0x147c15d45178a3a 0x146e292833e8577) (w 0xcfa28ec527067d 0x148c19f451f8a52 0x148e29d83d0867f 0xf42292c53f07a1)) (q (w 0x14e41e845278a7a 0x13ee2a984fa87a3 0x135a258c5530961 0x154c24f44d78aa6) (w 0x138e2a984e2893f 0xf4219fc553067d 0x155426743d18aa6 0x12662aa8498899f)))) (q (q (q (w 0x139a270c55509c1 0x154425544e78aaa 0x13462a884d08957 0x142a26dc55109b5) (w 0x1544289450b8aa2 0x146e2a8851a8a27 0x13c2291c5510a45 0x152c00544f18a96)) (q (w 0x68e2a581a28017 0x12ba28ac54b0a29 0x14dc25f44af8a6e 0x132629b84c8897f) (w 0x14ba286c5370a19 0x14dc29a45298a6e 0x128629b84a08a5f 0x140a28bc5370a2d))) (q (q (w 0x141426a45038a0a 0x137e28284de89ab 0x132a27cc50509f1 0x141427a44cb8a0a) (w 0x1416302801c89eb 0x72162c2c50039 0x9e400e427784ee 0xafe15f801c84f3)) (q (w 0x72165c2cb0039 0x180400e45358b96 0x14e6304801c8a6f 0x7229dc6070039) (w 0x17b400e453d8bfa 0x152e301801c8a7f 0x722a8c5770039 0x177400e45538bfe))))) (q (q (q (q (w 0x762b1801c8aab 0xb3a00dc01b059d 0x4c16745638b56 0x5e00b82ce8027) (w 0x1412167c5bd0ac5 0x50c29245058b7a 0x149e0a185268a4b 0x148a1e8c14307a1)) (q (w 0x168429a45238286 0x14de2db85368a6b 0x14ea29cc5c50a71 0x16bc29e453b8b82) (w 0x14fe2d4853e8a7b 0x15422a5c5bb0a95 0x16cc2a945518ade 0x15562d285548aa7))) (q (q (w 0x1b5a00ec55b0039 0x54436e455b8b52 0x54433082148ac7 0x824103867e8aef) (w 0x86c10b814f0b53 0x16f610282168b57 0x126a2e0c28f0bc9 0xd3c1a9833b0522)) (q (w 0x17a421285e48b97 0x17b60bb83f68bbb 0x17f60f280670319 0x11842ffc1510429) (w 0x1bac1ee46018df6 0x181618e82b28c07 0x181e0b081670cfd 0x18260fb81ed0359)))) (q (q (q (w 0x19ba36bc0cb0935 0xc6c15d466f871e 0x11c41bc43138626 0x1b76207844486f3) (w 0x61a375c52708d1 0x12da388c13f027a 0x107a25bc0dd0016 0x89220fc5170a86)) (q (w 0x1c7e065871d841a 0x12b2390c4670449 0x14ac1c347238016 0x1c9e1b6872589c6) (w 0x1bca394c06d0319 0x118411146f3879e 0x1cb60b182268e57 0x1cbe042807b0135))) (q (q (w 0x4f40a183dd0b69 0x1b5e06786d68e63 0xf6a399c4250889 0x11ac37d4735881a) (w 0x1ce627b824e8e6f 0x120423d823d093e 0x1cf60c282b28e77 0xa1a39fc25704e9)) (q (w 0x11a23a0c2e30062 0xea41ac47438416 0x1d1e237847e8e8b 0x122a3a4c40d0d21) (w 0x123a3a5c1c5038e 0x115a3a6c1c5038e 0xa24158474f8846 0x70c395874a8ea3))))))) (q (q (q (q (q (q (w 0x127c276472b838a 0xa41f0475383d2 0x148627185208eab 0xaea381c2690e05) (w 0x714111475789ea 0x4fc09e81888eb3 0x106416986ec8eb7 0x13ce28684f28ddb)) (q (w 0xfc2391c7230179 0xf3c1ee475d807e 0xbbc17a83ec8ebf 0x1d7601e875c8ec3) (w 0xf6a3b1c02907bd 0x54c3aa4765879e 0xb6416e83e08eab 0x1da612e848a8ecf))) (q (q (w 0x1dae1b780ab067d 0x12323b6c06d0eb5 0xb741ed476f88e6 0x1dce1e7875c8ee3) (w 0xe541df82ed0911 0x106c0d9847c8eeb 0x11d41ea84688eef 0x11d6357847c87ab)) (q (w 0x1c8a357c30f0561 0xcc13b4779814e 0x1dee18f82b28067 0x1a1620d86850eed) (w 0x14da3bec0270311 0x1dfe009801b002e 0x1e060a980610319 0x1e0e1ca830f077d)))) (q (q (q (w 0x51401947858a32 0x516079822a8067 0x324144838b06b1 0x1e262a484328f0f) (w 0x27a3c5c4730915 0xc2a3c6c08b0656 0x22c19584350536 0x150c20e478f8752)) (q (w 0x153c21947918a2e 0x4c00b853c8f27 0xaba3cac6110036 0xf3c1ef47978502) (w 0x1d3e205874e8f33 0x27a3cdc20304e9 0xe3c28b479d80f2 0xe3c28c479f872a))) (q (q (w 0xa2415747a1872a 0x1e96206844c8f47 0x7e60fc81ef0359 0xd7a3d3c31f077d) (w 0x1eae06487a98512 0x111a3d6c46d08f5 0x60e1ee87190306 0x27a38cc07d024d)) (q (w 0x26a3d7c1f10112 0x10940c147b1810a 0xbfc21c4183879e 0x1dee034877a85ff) (w 0xf6a3d9c2ef077d 0xefa3dac27d0832 0x5ac11347618ec2 0x139425086d70f6f))))) (q (q (q (q (w 0xba41f647b989d2 0x1d863b087bb85da 0xa8a3d3c1370f4d 0x38c32e47bd808e) (w 0x39c1ad465d86ca 0x1f0618e83be8f7f 0xfb23e1c0890259 0x1f1e21387c5851a)) (q (w 0x14d2378c6f10c69 0x12223e4c0e901de 0x34425247cb8856 0x146415d85cb019a) (w 0xbce17982f88f9b 0x1cd217cc42b0516 0x1a437f4735879e 0x1b8e03486e28f9f))) (q (q (w 0x1f4609f81410445 0xf223e9c46b08d1 0xcc417247d58666 0x1f5e18683c485cb) (w 0xc0e1ad830306b9 0x1f661ab804d06b5 0x65e0298201032d 0x41a3edc0f106bd)) (q (w 0x109433147dd80d2 0x1f8624883cc8fbf 0xcc43f1c07d0145 0x1f9e0ad818a8fcb) (w 0x89a1d6c2c10759 0x7ac0f947e98c92 0xb741b682ba83d7 0x96412d866883e7)))) (q (q (q (w 0xfc40e6816c8fd7 0xb64155416d87da 0x1fb6209831708f6 0x1fbe15880ff077d) (w 0x4c00b801b0aa1 0x192411247f18b02 0x12940f947f381a6 0x11fc10b847d004e)) (q (w 0x16a410b47f5842a 0x386070810a8b53 0x96417682f70f25 0x1fde246848904b6) (w 0xd7a3fcc24d08fd 0xc26048829b0612 0x5623fdc2a50775 0x128426880d70e5a))) (q (q (w 0x12023fec4e909ca 0x120612682150372 0x35c113804106a1 0x200620686028fff) (w 0x200e1c98137077d 0x42232fc65f069d 0x4fc113406780ce 0x34c11348058282)) (q (w 0x9d2403c141027e 0x1db42cf480983be 0x203616d82aa9017 0x1222407c5150a39) (w 0x124a408c46b0726 0x7a413a8367087a 0x14c03581df0216 0x1f443ad871104ae)))))) (q (q (q (q (q (w 0x8c42cf88050192 0x169a0cdc19f0336 0x12b4278819b045e 0x86410a82490176) (w 0x2400280f90186 0x160a085a3027a 0x16d4398840d0b7d 0x202a0cfc3ff0337)) (q (w 0x13c6002856d045a 0x15b427888070b4d 0x89c2d34005800a 0x16fe1c983ba89e3) (w 0xf32402c0b50db5 0x142c3d042fd85fa 0x32407384f0900f 0x142d68141027e))) (q (q (w 0x95c124880881cf 0x49c3a0834089e3 0x8b43e885a68e83 0x20260ff827504ae) (w 0x854124876d0b3e 0x202e0a085a3027a 0x169c3e884f10e21 0x15b4404859f045e)) (q (w 0x50410a82491016 0x170c0cd85a3027a 0x13c612487408337 0x146c3d04711842a) (w 0x260028009071e 0x12241dd84230d55 0x1ed420584790012 0x8540cf85b50e62)))) (q (q (q (w 0xd840ff85b1027a 0x11ac23480050b5a 0x167c0a181410b86 0x1fea0cfc5a30eda) (w 0x1d7c1ef800908f2 0x16d40a1813d0f6a 0x11a40cf85b907e2 0x50c09f85c308d6)) (q (w 0x16c409e8141042a 0x142d685a306c2 0x142d683610926 0xd8c2b640098336) (w 0x1600285ad0012 0x8b42d3813d0cc9 0x50438840098b46 0x2d42d18005027a))) (q (q (w 0x39c08540098012 0x14c002876d0ada 0x167c10c80b50eb6 0x4f42d181410012) (w 0x260d88684800b 0x1bb2073c39905f1 0xc44073413d85aa 0x4fe0a8866481cf)) (q (w 0x1d4a0a0c3cf0d19 0x50e002824b049a 0x8dc053875d0cfd 0x61c10c8215038a) (w 0x594102868b044e 0x6cc10a419b800a 0x594102819b030e 0x5940c482050cb6))))) (q (q (q (q (w 0x1494234419b879e 0xbe60ab8218833f 0x15b60b380590311 0xd422cfc0d30c7d) (w 0xa3c2d1c33b019a 0x8dc11c82228b4f 0x71434483ee8b5b 0xa3c1f645b1838e)) (q (w 0x4122dcc3cf0b6b 0x188c3bf45c381a6 0x19fe066834e8cb7 0xf6a342c28f06a1) (w 0xf6e231827d081e 0x1a2606a820d044d 0x5c009801b0039 0xbf41e3468d8aca))) (q (q (w 0x1aae19683c885fb 0x1bb61b783750775 0x1c460e181cd0895 0x1472398c45f0f95) (w 0x3ac1ad475b86ea 0xe5c244476d8746 0x1914245477f88e2 0xe5c1cc86688c8b)) (q (w 0xb541de47cb800a 0x1437747d1877e 0x16ae00285aa8ddf 0x1252303c0050c0d) (w 0x140054495800a 0x126600284988017 0x126a252c0050949 0x14250449b800a)))) (q (q (q (w 0x13a600284e88943 0x139217bc00505ed 0x1424f44e5800a 0x138600284e0893f) (w 0x172a0d1c0050345 0x1439d45cb800a 0x12de00284b68e77 0x1d4a334c0050cd1)) (q (w 0x143914753800a 0x1de600287788e47 0x1ee236bc0050dad 0x143e647b9800a) (w 0x1fde00287f68f9b 0x16a23f5c0050fd5 0x143fa45a9800a 0x1600287fc8feb))) (q (q (w 0x14d23fdc30f0cd1 0x13740b747fd8182 0x128427448098942 0x204e18f85689017) (w 0x134a21dc43b08a9 0x112a40ac1590942 0x5c2a94817863a 0x206630d801b0026)) (q (w 0xaaa40dc4a50575 0xfba40ec30f0516 0x1a2a40fc22708ca 0x862410c16904b6) (w 0x14ac1c1482382a2 0xdce1b9882589c6 0x85410b80271029 0x12241758444902b)))))))) (q (q (q (q (q (q (q (w 0xa2c1a648278856 0x126406c48298732 0x20ae0aa821481b3 0x20b610280d30449) (w 0x632417c3930c71 0xa7c3ed483182a2 0x20ce15083fc8fb7 0x88a41ac3e70445)) (q (w 0x166241bc20502ca 0x1054334483981e6 0x20f60b286ba9077 0x175241fc1510e51) (w 0x5442f3484180da 0x77c4208843831a 0x1a3a420c6230baa 0x8bc2fb85e702ca))) (q (q (w 0x188c0ef88410b02 0x77c25c48418baa 0xb3416481fd0d1a 0x21040ff862f0586) (w 0x210612585bc8973 0xfe2422c28f0555 0x34c3f448478512 0x212e20483f49093)) (q (w 0x175403481fd0ac9 0x1752426c69f0562 0x56c0bb884f8dbe 0xfda428c40907ee) (w 0x7f42ea86df02b6 0x114431783210aca 0x101c0ef884d061a 0xa2420484b90c52)))) (q (q (q (w 0x102425c862907ea 0xb0c16482cd0fe2 0x56c0c7884e90a7 0x7f4202418f83be) (w 0x213431783210aca 0xb2416687f110a6 0x1a4421484d8586 0x7fc34685d50cb6)) (q (w 0x210e0ef884d0406 0x213617b84130f25 0x1ad611582890d69 0x63c1fe82891085) (w 0xb2416687f110a6 0x12e431484090586 0x1034223418f84e6 0x196c035883084e7))) (q (q (w 0x1fc616682c90586 0x188a0c7c231031d 0xfdc2ea815b0d1e 0x18a420481df031e) (w 0x10f4202418f8972 0x210e19d84688973 0x18bc10187f10d19 0xb2416181df0972)) (q (w 0xb362ea818f059a 0xd3a25cc1510c45 0x64c166468d81aa 0x12c09a418f831e) (w 0x63e0c785e68327 0x1aca166c4090bd9 0xf722f6c0d30e42 0x181a3f8c1b70376))))) (q (q (q (q (w 0x1bc2427c2070412 0x35c38346f1851e 0x13442724707852e 0xd743de810a90a7) (w 0x215617b854e8f7b 0x1d7a42bc4290cd1 0x137242cc40d02a2 0x21760b6885b8942)) (q (w 0x1a4a42fc37f0ddd 0xa3c37948618726 0x18d423185b48de7 0x219618b844c90c7) (w 0x179a433c04b0545 0x188c1fe815b0d7a 0xc3434f828900da 0x114c1ff85d508ae))) (q (q (w 0x18bc2038409031e 0xe8c1b0835890d3 0x32406986110b32 0x21b610e823290d7) (w 0x1b5a434c8690b01 0xfac3d082b100c6 0x1a2c331863b044a 0x2dc3dc486f840a)) (q (w 0x85c41588718172 0x95c12c82750492 0x1ed4410846910de 0x179c102863108d6) (w 0x186c1868623079e 0x101c20484570c52 0x17da439c62f031e 0x21de2008875845a)))) (q (q (q (w 0x18bc204845310e6 0x1222439c18f080e 0xfac234800b0eb6 0x414113846b016e) (w 0xf3c140886b0c62 0x81414782930512 0xac415985e70c46 0x15940348629061a)) (q (w 0x101c20484570666 0x21a44398877031e 0x63c203840908a6 0x1392434c5810c5e) (w 0x1b5c3328217036e 0x21ae102806301fa 0x89c12d82590562 0x8141fb815b0d16))) (q (q (w 0xa2418684090bce 0x10240c784551096 0xe4c2cf484b880e 0x21ce1bf83ba8b3f) (w 0x20aa43bc7a10a32 0x1bbc3e2482b849a 0x21bc12c882b0cd2 0xf3c23487b50dda)) (q (w 0x1f162358821040a 0x210607e884110d5 0xc342f387c50c45 0x101c204818f08aa) (w 0x1d42425c84b0c52 0xb342ea83f500da 0x2dc10d42cd8812 0x50c14083d90936)))))) (q (q (q (q (q (w 0x1d7c0c6816110ee 0xacc0a886bd04fa 0x1a7c146829300da 0x21be138812690d7) (w 0x24c2f3886b0c45 0xb2419a822d0baa 0xc3416686290586 0x101c204818f08aa)) (q (w 0x186c318884b0bee 0x147a166c62f0922 0x2e417c4335894a 0xe2c31c82590f72) (w 0x29407581150262 0x28403c80850a0a 0x15940ca826d0146 0x1664308831f1056))) (q (q (w 0x167c3e282051042 0x179c314818f10ea 0x18c422783ff0c46 0x206a136c4910c36) (w 0xf8c2004407816e 0x852200c62f04da 0x50c3a9844f840e 0xfc28982988287)) (q (w 0x41c13e83930f42 0x1dec3d3869f0eea 0x240a1831f026e 0x188c0a8818d0e96) (w 0x18c423585e70802 0x175403684910c36 0x50e31782cd04da 0x9b61ca842f0911)))) (q (q (q (w 0x50e2c0814310d1 0xa0a166c0290ef1 0xf12200c4a50a1e 0x202a22ac3a306c2) (w 0xe5c40d451f8012 0xce41cb834c8acb 0x127c2a0459f851e 0x1f1641287048c5f)) (q (w 0x2ca192c5210649 0xa5c38d40b381d2 0xb641e040e982ce 0xf02290c3150566) (w 0x1dc618a827d0ee2 0x160420288510465 0x4ea415c143087a 0x2146274884b8992))) (q (q (w 0x11ac37d8639046e 0x78c0f081e50c62 0x21a60a185d51056 0x21ae15d84cb0275) (w 0x21ac16c86950bcd 0x11ec1b681e5104e 0x50c318846b081a 0x20ae2ea882b10d2)) (q (w 0x103441581830c51 0x188c2ea81430c62 0x21a6177869e9057 0x112a43bc28f0d3d) (w 0x188a43cc2eb0856 0x1de243dc143081a 0x63401e80270426 0x1b7c03681070212))))) (q (q (q (q (w 0x18c4235887b08fa 0x20ae41585810baa 0x149c23483450d3d 0x14cc11f839b10ee) (w 0xdb428b84e70cd2 0x110c0f181e10e0a 0x1224331840d0826 0x18c4235882b0882)) (q (w 0x14ce0a185d50b02 0x138427e886d04b9 0x784299886d846e 0x20ac220866303c6) (w 0x21a42ea81430c62 0x11ac22084430912 0x20ac2c081430c62 0x21b423e44418baa))) (q (q (w 0xaca299c63108d6 0x14cc31c486980da 0x50c31881e303c2 0xb5443445338baa) (w 0x14cc1b6882505b2 0x20ac220882708f6 0x16042ea863108d6 0x7240c544418286)) (q (w 0x13940b1849a8a67 0x63c39f86389057 0x92421e83b10926 0x11ac0a1887b08fa) (w 0x19a412585e68e7f 0xecc22681e103c6 0x11f41bf83810e7e 0x11ac43d847b104e)))) (q (q (q (w 0x17540a184410c62 0x11b41b6847a8883 0x33406884a48e7f 0x11bc125847c90db) (w 0x110243dc66910ef 0x10b4272487d845a 0x22060d9866890ff 0x136427383db0c45)) (q (w 0x50c372873102de 0xce422f84410302 0xd4c1a781c90082 0x21f42fb80d30fd2) (w 0x18e431847318b02 0x188a398c7311107 0x221623586238df6 0x924443c0c70e81))) (q (q (w 0x1db43ec8505110a 0x16641d1814306c2 0x18c439886110c36 0x89410285e68e63) (w 0x11123b6c70b0192 0x1a8a442c44b036a 0xe0413a87eb0492 0x10ac18e83bb06fe)) (q (w 0x63c23584930912 0x1cc431883b1087a 0x21f42fb82570286 0x126a351c6310c72) (w 0x138426c47318522 0x222e20988249113 0x104c23d82d50889 0x223436a87ea911b))))))) (q (q (q (q (q (q (w 0x11ac1cc8397090e 0x20b40a186310d46 0x179c43e85f70b02 0x20e4385487d8c22) (w 0x2226444816e9073 0x188e0a186230c61 0x20e2447c093066d 0x20e630d86a30716)) (q (w 0x112c276888f03cd 0xb0c12d8487093e 0x11040c0843d0592 0x1db418681430d46) (w 0x17dc311824b078a 0x11ac1b086d51072 0x50c31886a30716 0xb0e2f3887d0c36))) (q (q (w 0x1b5444687eb10e9 0x11ac1c78395090e 0x50c31886a30882 0xff2164c5e70586) (w 0x8940ad88410ea2 0x8b42fb82050d16 0x1f7c2168629063a 0x1104204846b0916)) (q (w 0x50c31885e70592 0x1c420a1c5810586 0x8bc0a142c38642 0x10261b381428593) (w 0x85425c82310ba9 0x17dc2f382050286 0x1bc07044418592 0xc431e850500df)))) (q (q (q (w 0xd040918127022a 0x10240a181a90186 0x186c2cc84410492 0x6a60ad822881c3) (w 0x1b94204c45d07dd 0x13dc12844b9884a 0x124c13a4505893e 0xec40c782490b03)) (q (w 0x63e21e825701c2 0x1427280d50b95 0x85401381510292 0x81407083930b7a) (w 0xac22ccc25b04b2 0xa2c09c861b80d6 0x3e43fb8433077e 0x188e07083930286))) (q (q (w 0x188c314c1650de1 0x13a417b84c90a9e 0x18c42358811049a 0x96412d8599031e) (w 0x220c2f380e10726 0x3841c982c90bee 0x3860a182310baa 0x1c1a0c7c0d70935)) (q (w 0x7441f742c982d6 0x6ec22643ef8392 0x1d0406181428b33 0x18441b184410492) (w 0xd6a070c14301c2 0x344082414386c6 0xa5c1a8444180b2 0x11a22eac86d094a))))) (q (q (q (q (w 0xbc432c437186e2 0x17de1cc834d0bcf 0x5c22f3c2ef0bcd 0x18460c4818d0386) (w 0x622311c2570cc5 0x11bc23e46318082 0x1c1e03681048d47 0x4b23b6c1b30899)) (q (w 0xa4425247f7822e 0x6cc28248398576 0x8dc0e8825c9083 0x11a243ac6590c72) (w 0x843be487d847a 0x84013818c8efb 0x223e26c86109107 0x224617482f10889))) (q (q (w 0x632449c4710575 0x9643b74895836a 0x8140a486408edf 0x8bc2fd464182a2) (w 0x21402848978b0a 0x11cc11b848c9133 0x62c0e684489137 0x5c048444983c2)) (q (w 0x4d41938333065a 0x149a048c0e10792 0x784272489d8a2e 0x92c227489f83c6) (w 0xaec26f8170889f 0x18c2450c28b051e 0xdc0c446318076 0x18c63188351007a)))) (q (q (q (w 0xc4c15d82db0899 0x229616d841e9147 0x67a453c0d50161 0x89c1128165090a) (w 0x22a601b82b0833f 0x22ae148805d055d 0x1baa456c16507e5 0x1c72241c483084a)) (q (w 0x3840d646eb81aa 0x1936070864c835b 0x1b62170c0e105c1 0x3840df46d981c2) (w 0x4e0708012837f 0x5a304c0e10c11 0x38400d401781c2 0x7e607081f88037))) (q (q (w 0xaaa070c0e103d5 0x82c43e41eb85aa 0x87e10f846885ab 0xd4206cc0a701b1) (w 0x1d0a38ec0d70522 0x4c2aa474388de 0x7340e48662915f 0x1ce624f87389163)) (q (w 0x1ffa459c01b0a71 0x5c45747ff840a 0x15c15848af8036 0x4c00d8534916b) (w 0x5b63ae816c916f 0x22ca45cc4610429 0x14fa459c013002e 0x14fa45dc0190022)))))) (q (q (q (q (q (w 0x45c08a81ad00fe 0x1fe45d81270246 0x41a45dc0890135 0x45c0d6405580aa) (w 0x9a413381ac917b 0x5cc046805084cf 0xca419788b280a3 0x22ce00b88b682e7)) (q (w 0x5ba214c4290895 0x1a2437588b78392 0x2306216848a917f 0x230e1cf83a5115d) (w 0x6b2462c1b90429 0x111a24ec267093a 0x6ec39c48c7885a 0xaaa465c1d11193))) (q (q (w 0x1c439748cd85ae 0x233e21286f68e5f 0x1cba468c74b118d 0x104c41d41f583ea) (w 0x20ee38888088e5f 0x412469c21107bd 0x108c1fc48d580b6 0x18be317841c91af)) (q (w 0x236609b83230781 0xf32134c2690455 0x46409048db865a 0x237e0b5880a91bb) (w 0x56246bc28911ad 0x6dc282485390a6 0xac2471c23711c3 0x53c32048e5863e)))) (q (q (q (w 0xa8602582a08c83 0x19a352c1370d49 0x34c3834067826e 0x9d438481f88e0f) (w 0x235e0ad88d68e13 0x5c202cc059020d 0x5ec134485b90b6 0x109e213885684d3)) (q (w 0x47242bc1490429 0x1740c5411d86f6 0x2340ed883286f7 0x834453408d811e) (w 0x2360eb808c811f 0x22fa0ebc1690b61 0x5440cd4007800e 0x76e14888a08337))) (q (q (w 0x206a047c33b011d 0x111a2d8c31700ca 0x1c5424e481b8376 0x16c4157426784ce) (w 0x46409845b18556 0x20ce0a782188e2b 0xfea450c39f078d 0x862453c67b0512)) (q (w 0x3441a748bf8412 0x23a619483c491cf 0x1842475c43708b1 0x126426b88ed829e) (w 0x49a26bc4c30982 0x4ea477c079018e 0x6c422644d789ae 0x7540d648f18372))))) (q (q (q (q (w 0x23ce18b844483ab 0x95c21186b507f1 0x229c22f863b0912 0xce41bc46b58726) (w 0x103c4794379872e 0x1982207c77f0576 0x19860ab82f90502 0x172c19c83db0a31)) (q (w 0xa1a1edc0e7069e 0x12ec08948a785be 0x85a25dc34f06ee 0x211c2f648f3840e) (w 0x6a406986450846 0x12ec26c41a981a6 0x20240b7833b011e 0x72402d8063046e))) (q (q (w 0x20b411385c30b7a 0x2022047c0d3040a 0x235c32f44bb8676 0x211e35087e90b87) (w 0x1b1a47ac0c10aa9 0x96c25d46c78182 0x34c3f987e9069e 0xe4c06988468977)) (q (w 0x23de0208352908f 0x20e247cc0d7044e 0x20e615982b104fa 0x197c2e582f10f11) (w 0x16c083478986a6 0x18460a8861091f7 0xaca447c499111d 0x141c14148fd8202)))) (q (q (q (w 0x166068805891ff 0x18ea47dc0d111f5 0x1e2432f834f03a2 0x5440a480048f13) (w 0x1fa447b84ba800b 0xb3c13c44bb81a6 0x16102800491ef 0xd3a45ac3211169)) (q (w 0x240e1cb89018672 0x1254254c4a90175 0x112c20b887e920b 0x146444f8317089a) (w 0x24140138214882f 0x1a3619d868c90ff 0x241406c833b069d 0x241e053890481b3))) (q (q (w 0x242612d815d0d15 0xbda485c0850139 0x1bac346819f0392 0x190419d80d50d12) (w 0x16f40db8205027e 0x35c396419f8cca 0x67e102819f0e5b 0x89424683470905)) (q (w 0x128412c84730f16 0x120e102872d0c82 0x5442bb88050435 0x1e4e17b8792921b) (w 0x17fa43fc87f0b79 0x118c1a6490f840a 0x244e19c82ba9223 0x239248ac1c30ea5))))))))) (q (q (q (q (q (q (q (q (w 0x9ec34a491780d2 0x246e19688b29233 0x54e0a9828107bd 0xf2e19383a50795) (w 0x12821efc25909d1 0x2104441491d8c62 0x7c40d6491f920a 0x2486346890483e3)) (q (w 0x248e372845f0c69 0x207a25cc1650971 0x1812492c42502ca 0x21b2493c0650502) (w 0x184362492980c2 0x24ae23385fe80c3 0x24b624481d10865 0xd0231dc45f0c76))) (q (q (w 0x126c262492f8186 0x24ce03281889263 0xd4a49ac4950a0d 0x18d4147846302da) (w 0x63e06a818e926f 0xac415580250505 0x2e405b84a49273 0x21fe102887e9277)) (q (w 0x96011802507c1 0x8aa49ec28f0841 0x121410f40ef81de 0x1c84342421f8c8a) (w 0x1c860d886f4890b 0xd4a3cbc0630f2d 0x19fa49fc0d1052e 0x169c42e467f8676)))) (q (q (q (w 0xa5c370485d851e 0x121c370429781a2 0x17b606985ed0c7e 0xfda123c25f048d) (w 0x5c2027c3f5009e 0x5f40774171839a 0x5f624f84ec81df 0xf2212fc36106ad)) (q (w 0x2e424d49418922 0x20ae0ae882a9287 0x23a24a2c39f0789 0xb6c20e48e9874a) (w 0x1eec1758910928f 0x6b60fd81ac9223 0x2e441586d7044d 0x4224a4c205016e))) (q (q (w 0x1f64151494b80d2 0x253e3d582b0929b 0x70c0c64951820e 0x254e0a8806d0d7a) (w 0xa8a4aac3a30b1d 0x163a4abc2fb002e 0xe8c1e349598cba 0xe54215848e92b7)) (q (w 0x10542068814891f 0x215e126885692bb 0xaea06cc92101b1 0xec1f8492186fe) (w 0xfc63b981070072 0x20923b9c27906ad 0xc6c36e495f8732 0x1b7636c81268637))))) (q (q (q (q (w 0x258619c836d0699 0xe6a0f5c2d903d5 0x88431f46518ca2 0x1eec14682aa92c7) (w 0x259617786688f77 0x259e0b5829307e5 0x97a4b4c2310add 0xbec151496b8546)) (q (w 0x64131858e92db 0x14fa4b7c0150022 0x3cc2c74971845e 0x2540c081e692e7) (w 0x13bc1fb82b1080a 0x19a427085bb05e2 0x71c2118877084e 0x103422684450012))) (q (q (w 0x17142aa838106fe 0x14dc18e8147087a 0x25d600a80110032 0x71c0bec17d03cd) (w 0x1034125844d088a 0x1f044ba83ba92ef 0x21dc2d24975863a 0x1cfc34883810cd2)) (q (w 0x4400c8537081a 0x2417a81c7002a 0x14dc206844d088a 0xc7400a80110032) (w 0x1e2a4bac5c512ea 0xc74222497984b2 0x1eb61bf87ac92f7 0x92c05c80b71015)))) (q (q (q (w 0x1a0c411885702c6 0x1b40a889530d7a 0xe744b546bd840a 0xe5c473480b858e) (w 0x2dc1c184a10672 0x16da473c5290172 0x16de2e2846b0df6 0x6342fe81e110a1)) (q (w 0x25d408381050426 0x6400880150aaa 0x3242a8853500da 0x25bc115822f045a) (w 0x16dc125824d028e 0x6400885c50aaa 0x23a416745fd802a 0xd9c1a082e30c7a))) (q (q (w 0x49c091856f0232 0x67c27280b51292 0x48e2c381a51212 0x12ec3e584871119) (w 0x20b4047825b0172 0x48c2d082310aa2 0x92423585fd0a7e 0x15542db824b049a)) (q (w 0x4400c80150b8a 0x1c4a091c9750b66 0x1c3c44687cb0392 0x92c09184250fbe) (w 0x155423585b7049a 0x5400c80110b8a 0x16cc4ac856e8247 0x44091853d12ea)))))) (q (q (q (q (q (w 0x1bea0cfc0150032 0x1af4158806912ee 0x10942dd83fd0512 0x51c29b840d088a) (w 0xbfc186846b0daa 0x161c4ba85b308aa 0x48c29e8555033e 0x6ac00a80190022)) (q (w 0x8aa0cfc5c5087a 0x16820d2c0f304c6 0x4429f8497045a 0x163a17fc019002a) (w 0x51c0cf853f034a 0x6400881230a7a 0x3cc1334123802a 0x56c1fe854a833f))) (q (q (w 0x19141148423084a 0xd7c06480f30a7e 0x19b2114c12304f2 0x11ea133c36501c6) (w 0x9e41ae43658826 0x16ce1b186770246 0x1e9c46c839503e5 0x21a434086d683e7)) (q (w 0x79c492816500da 0x138417b84ef03e6 0x205c22281b509ca 0x97a2dbc425063a) (w 0x16dc2fec8190746 0xafc16582c504f2 0x9642d985510246 0x17f231ec58f04b6)))) (q (q (q (w 0xafc16582c504f2 0x10e22fec58f0246 0x7661fd83f503b2 0x227a322c6cf0a69) (w 0x4fc0c381e31292 0x14d412c855502a2 0x15440bd81750a7e 0x5d60ad85370b66)) (q (w 0xb140ec819102fd 0x5d421e812304f2 0x5fe20281d882eb 0x10f40918279058a) (w 0x5d60ba81770323 0x79a0c8c22d0321 0x138417b84ef03e6 0xc7440b8445036a))) (q (q (w 0x70421181810bfa 0x9640ba83fd0872 0x9e416285b30aa2 0x64429f843d0246) (w 0x5d60c885b30466 0xd7c31e89730a7d 0x48c13c86590716 0x14e40ba854b084a)) (q (w 0x646114858e82eb 0x5d41c586390a71 0xd020bac1750322 0xe443344191816a) (w 0xefc0e3838106fe 0x7ce222844d0782 0x1b5412681551171 0x16ce21285b48453))))) (q (q (q (q (w 0xc5c18889130ffd 0x108c0c0844502de 0x152c1fd83fd080a 0x10342aa8279087a) (w 0x5d43ca85390a6e 0x48c16582bf058a 0x1e5c3dc45fd82b6 0x136c2fe828f0b4e)) (q (w 0x89c0e484e505ee 0x8a40698205105a 0x14dc20688770aa2 0x5d43ca85390aaa) (w 0x48c16582bf058a 0x109c39f893e8bfb 0xf3c3cb827d10ba 0xa3c42c87650b72))) (q (q (w 0x101231ec40d10ee 0xff61fe83f502ee 0x19160ad81770c89 0x19b619c873f0699) (w 0x5f421e81c10871 0x19141fd84050302 0x108c22284470642 0x14fc31e854b07fa)) (q (w 0x103411488770bfa 0x10f42a885550a6e 0x5d43ca853904f2 0x48c16582bf058a) (w 0x10e61b3892e8453 0x18f61bf85fd9032 0x11b431e86c30cb5 0xafc162853904ee)))) (q (q (q (w 0x18f611481230596 0xb140ba88610f29 0x191609182cb057e 0xd4c140818f0a7d) (w 0xed4145881d07fa 0x7cc27286690a96 0x21dc21181c7084e 0x14dc2068445089a)) (q (w 0x19141c085550daa 0x14e413c843d063a 0xafc16281750f2a 0x17f431e81230596) (w 0xb2c15f82c50452 0x14e4235812304ee 0x5d622f83508247 0x7ce08382cd0211))) (q (q (w 0x2172114c0b70931 0x145a15fc06300b6 0xe041e042c58516 0xc0404d42cb862a) (w 0xe9c1ad42cd8146 0xff605b88088603 0xc1e1fa830706ad 0xfd602d803d020d)) (q (w 0x1b9a213c0b71285 0x16c35b45fd8536 0x1916125882a8c7b 0xd6a32dc2d30505) (w 0x6c410d4677873a 0x38c2c546818366 0x1b9e1d1858a8d6f 0xd6c07880eb0ee5))))))) (q (q (q (q (q (q (w 0xc9c19688ae8e27 0xf1c1e6839d0ee7 0x17942e0871a879b 0x186c2af471b8bc6) (w 0x6fc18683330c37 0x1c6c2da842307d6 0x178c1e785c711b6 0x102c33641bf8bca)) (q (w 0xc3424d84510a32 0x1a7c0a98423085e 0x17042d387b50b72 0x17941e783670ae6) (w 0x171c2f180e9037e 0x60a074c5eb0bca 0x3a42f48153881a 0x17ac2f285c70bc6))) (q (q (w 0xccc2e0861a81d3 0x1a1c13a4183861a 0x102c211866304ae 0x17ac235845b08b2) (w 0x15ca0dfc0e903fe 0x157c15880690946 0x6fc18683330b82 0x87a0dfc0e90302)) (q (w 0x197c40f834507d2 0x15cc2ed80d30bda 0x87e0c084a3045a 0x3a42f281bf0bba) (w 0x177410f85e481d3 0x178a0dfc0e90922 0x17a40df85c702a6 0x17942f580e90922)))) (q (q (q (w 0x1cbc1c1847a81d3 0x87e079870a837f 0x22b414482670465 0x177c2c5821f0bb6) (w 0x99e2e3870f0716 0x99a228c30510cd 0x17a42ee85e501d2 0xd841e642678bd6)) (q (w 0x177c13383cd8922 0x6c43af40e981d2 0x1c0a0d8c4110dea 0x9d2133c6d902f6) (w 0x11b43e644118db2 0x16e6078858a8b6b 0x1b6412a843705c1 0x4ce08c813285c3))) (q (q (w 0x11322e0c119115d 0x1cc4157461b83c6 0x1c0e079835e8d0f 0x1c6e031805b0935) (w 0x3cc098473192a2 0x89426c88b68f2f 0x142c49c47ff844e 0x1ede3ae87b69033)) (q (w 0x207e1d383a9115d 0x13a2415c0eb0aa9 0xaf41d6485d885a 0x219e1ca8724875b) (w 0x123245cc81f0b15 0xbc415548d9925a 0xbc61ca830f0912 0xaac159803b0531))))) (q (q (q (q (w 0xe5418783ba8533 0x11ec465865891d3 0x11ac31c8705046e 0xdd4055880e9197) (w 0x249614f835c9227 0xcc4457881f0ce9 0x19d63d3855f0142 0x26c09a807b0c99)) (q (w 0x245c2af492d8b4a 0xa241c5858b125a 0x245e02680470096 0x7fc48b86750b15) (w 0x134023804b053a 0x25e438885b68ceb 0xc7411685db07e6 0xa2433a85e90bba))) (q (q (w 0x2822dbc29f0bca 0xc7c2f4855f0406 0x1b4158869d061a 0x12c14485b70b8e) (w 0x1e8c1ae45b7808e 0x30c2eec34104f6 0x13ac35b805306c6 0x23d233ac3630d6e)) (q (w 0x3c441546b7818e 0xc7410085e88f47 0xaac415c0a30b8e 0x1774144805300da) (w 0x1dec2af87a306ba 0xeb416f82e3050a 0x15cc2f0834104f6 0xeb637388b90cea)))) (q (q (q (w 0x10842af830d1055 0xbc018877b0556 0x162c1ad82890f46 0x15cc2f0827b06ae) (w 0xbe1a083ad0cea 0xaaa1adc3ef0915 0xd5c13d82890fae 0xbe1d6802f0682)) (q (w 0xeb628b850110e9 0xbc1ae85b70d6d 0x16de2f086750ae6 0x19422eec49111b5) (w 0x1c3c36187c706da 0xb441a185dd0bd2 0x24942f283cf0762 0x16dc2f5846b0bc6))) (q (q (w 0x1ada2dbc02f0d6e 0x16de01785b70b72 0xa742dcc37d115d 0x162c40f80f106b2) (w 0xbe2db802f0d6e 0x7d402888bd025d 0x26a028c0f1010a 0x1e409081fd0252)) (q (w 0x14435b835f0f46 0x27417d80518b4a 0x14c46e88af0116 0x15cc2c580690abe) (w 0xa7402841298cea 0x22c09781150aaa 0x157c03c87a300a6 0x16e433a857300d2)))))) (q (q (q (q (q (w 0x4ba094c58b0252 0x3c4042829d0b82 0x157c09486b700a2 0x15cc2c5805300d2) (w 0x253c08240518cea 0x14633a857300a2 0x1b434f87ab0209 0x19d42b980510b8e)) (q (w 0x1e4029809c80a3 0x27606487a3020a 0x1e43ce87af0359 0x45408b829d0aaa) (w 0x22c04e812f06be 0x16e433a85730b4a 0x157c18e85e9061a 0xd842f08051063e))) (q (q (w 0x1e82028c58b005e 0xb34457409d8e62 0x2d40fe807911ba 0x1442c587a300e6) (w 0x6b609b87dc8253 0x6b42af81290465 0x3241aa858b0e06 0xd842f086750ae6)) (q (w 0x22c2e04129805e 0x49a0fac1350262 0x7d4326807b04aa 0x6b42af85a50b16) (w 0xd842f080b50252 0x14433a8573005e 0xac401f81f2859b 0x14622dbc31f0ef6)))) (q (q (q (w 0x7d418782570cde 0x2f42c582b10956 0x29c07e8001007e 0x7cc3d482ae817b) (w 0x14842db855f017a 0x4a416680fd01f6 0x178433a857300a2 0x17a2028c02f06c2)) (q (w 0x11f437d840b05ca 0x155414285eb08d6 0x48409381150492 0x162c05ec6b700fa) (w 0x4a6028829f0bc6 0x26c09781170c11 0xa8c02580470b16 0xbc2d283550252))) (q (q (w 0x4a6028807d057a 0x178c1af80f10179 0x14602881290b16 0x4dc034831f12a1) (w 0x19d42b980510abe 0x14601783610bc2 0x1f409387af0db1 0x27a05ec5a50d6e)) (q (w 0xcc410180bd010a 0x1b6435640bd80fa 0x1602094c1ed0c12 0x169409481250256) (w 0x11ac37d85e28257 0x17a409582490bd6 0x162c40f807d017a 0x1441c587a70abe))))) (q (q (q (q (w 0x15cc01783610bc2 0x1ac09c402f8cea 0x2f605c822880a3 0x752095c2e91221) (w 0x16c2097c243037a 0x19920dec3390676 0x75636280b90046 0x7b630482610fed)) (q (w 0x45c11580490259 0x7ce35881048093 0x7d6348866d1049 0x236444d81d110a9) (w 0x11ac1cb877f0c72 0xd34231816c8453 0xadc1c2416d86a6 0xed408342438712))) (q (q (w 0x14ea130c0cd0cfe 0x108c31142a38246 0xb9611b88c8859b 0xba601d80390d7d) (w 0x9614080250565 0x1fea1aac4670e39 0x1f441de83bf06fe 0x89445b8226870b)) (q (w 0x1a4413f88cc8713 0x1bbc27481eb0942 0x20d43a1427f8862 0xe5c13f83470416) (w 0xa3c31c86eb090a 0xce413f44858592 0x964243868d0c6a 0x121614782c9090a)))) (q (q (q (w 0xbb420e82810555 0x2132255c51701ce 0x151427484ab056a 0x9449c42b585ee) (w 0x1a440f5851705da 0x13a428684a1056a 0xd1c13f863904b6 0x2032012c33b01ae)) (q (w 0x9fe0f5869105ae 0x12ac17688a90935 0xd3419c833b0cd2 0x1f2c2a2865906a6) (w 0xad627482f709ca 0xd1e31c81d10cb1 0x13aa10fc3a3043d 0xa6c18344ab86ce))) (q (q (w 0x13ae1318796860f 0xafa29dc3030f79 0x46c12342bf80da 0x4c151411b8db2) (w 0x155608c8115048f 0x11a2087c10f06f1 0xe5c46c4581913a 0x16de449854f0576)) (q (w 0x93433c81b90d05 0x14ac23581be8b73 0x209434841bf89c6 0x11b41b6847e8b83) (w 0x1ab63ac81868c47 0x8e611c82370449 0x19621b2c2d906c9 0xfca175c2ed05d6)))))))) (q (q (q (q (q (q (q (w 0xaba1f9c1c903a2 0xd5a35bc2b10cb6 0x4dc2b44357929a 0x197e1f5865e8d7f) (w 0xba2362c63f0f11 0x24a408442e9806e 0xbc2ef471d8206 0x106c3f886788e63)) (q (w 0xe4c1bf88ca8eb3 0x1e8e1c983468f2f 0x1ea61e786ef06b5 0x177c2af83231005) (w 0x1eae0ef88168647 0x16438e88830949 0x19fc22683b90626 0x1e5c1c9872f1196))) (q (q (w 0x171c3d5842d0856 0x177c11a832303fa 0xc8e2b981df0bd6 0x34406688830e45) (w 0x171c2af86a500ce 0x15cc19180e10c12 0x19e0ef85df0b4a 0x17a4226831d0bd1)) (q (w 0x125c1dc88ca81c3 0xabc26d802902da 0xc5415f85190f9a 0xce43f780d30256) (w 0xe4c31a835308c6 0x5b62f5828f0ae6 0x17b421783ad0f89 0xfb419c85eb04fe)))) (q (q (q (w 0x15ca15fc463051e 0x1f9c1fc4323845e 0x1de2352c289054e 0x41c206875500b2) (w 0x1cc42f5849700da 0x1cec13088388e47 0x249c30d84490516 0x1eb4036831d0d3a)) (q (w 0xbc2ef85eb081a 0x11262da86c284c3 0x12840c584dd02e1 0xd3c01f80ff01a6) (w 0x1124412836f0cda 0x9cc226813d05da 0x19fc130840d0f02 0x1c8c01785df0bd6))) (q (q (w 0x1cdc44d873882e3 0x5c40f081e305db 0x1cf20b8c5730bd6 0x20943b3813d06ca) (w 0x1cfc23586910732 0x177c224c5eb081a 0x5c42b98261005e 0x101435281f489bb)) (q (w 0x9cc211843d0302 0x21e4206844d027a 0x177c130817109ba 0x17ac2f28573005e) (w 0x17841b383c482e3 0xc340b8838b063a 0x53413d86fc83eb 0x231c44d87390872))))) (q (q (q (q (w 0x7d407085e10e6e 0x17ac206843d089a 0x1d242f540e182e2 0x614448869a829b) (w 0x117423783dd0cd2 0x1eb407081e303c2 0x17ac0a68381081a 0x1ce41c9889a829b)) (q (w 0x78c0f0814d0df6 0x5c433a85df01c2 0x1124176414d8bd6 0x78c33a85df029a) (w 0x17ac0b880e103c2 0x3840a985ea81c3 0xadc09e883881c3 0xaca0a6c4a50b6e))) (q (q (w 0x1a4209ec27d027a 0x2a4412846907a6 0x19fc19d8105072e 0xa44140814d10da) (w 0x16dc235869f10d2 0x1aba054c06d027a 0xa141a0414d8516 0x6160fd81f082a7)) (q (w 0x12920ecc30703b1 0x10fc33c41f191f6 0x11ac40883ad11b2 0x15341c0837f0726) (w 0x8741df87750a2e 0xdfc1c9846b07c6 0xe4c1de85eb0702 0x1a44172847e83eb)))) (q (q (q (w 0x179c365426188d6 0x1e8c31c82610772 0xa162f581f50726 0x19c249826704e9) (w 0xec41a185a5087a 0x17ac408842304c6 0x19c142867c80cf 0x18e4130837f0702)) (q (w 0x157c2c588110f46 0xf8c1c981f5026e 0x171a033c0f90bd6 0x5dc11541f58d3e) (w 0x95c1a980c903ea 0x17ac31c85e705d6 0xdac3b941f58732 0x102c16e84570cfa))) (q (q (w 0x8dc35181f90e0a 0x108c281825d046a 0x23641a386590a9e 0x17a4248846b0b4a) (w 0xc3405485e28457 0x2a62e385eb07c6 0xf241c5822b0c71 0x17a41f184910152)) (q (w 0x7d411685eb0bc2 0x5c42f140a9843a 0x3e41f1822d0b8e 0x19e39880670152) (w 0xc92054c3330789 0x226c3c9417185d6 0xc8a0fac8e90e0a 0xb5c23d406780ce)))))) (q (q (q (q (q (w 0x5b2115c3810776 0x19c2f285df045e 0xafc31a416d805e 0x15cc0c183c90716) (w 0x8b42e385e5045e 0x19c0b685e10922 0x177c1e685e08307 0x3a20c1c16d0306)) (q (w 0x5b42f0822d0806 0x1962033c0670306 0x105430d40e98f3e 0x194346893482db) (w 0x5341c8893905d2 0x179c33e41838516 0x10ac0b687ea84cf 0x1d640c14285863a))) (q (q (w 0xc3c2318353004a 0x18a433e88290516 0x18e43b7822b050a 0xe4c3d188110f2e) (w 0x176c017846b0bbe 0x17ac03385c70bc2 0x176c4238572804b 0xe3c397418380ce)) (q (w 0x1fac3b68678850b 0x96c073822b0e5e 0xc7431c879704b2 0x176c23583930bd2) (w 0x258c37842bf80ce 0xffc251818285cb 0xb9401281810bca 0x19c2ed8639057e)))) (q (q (q (w 0xbc2ef83930bd6 0xd2423440258bc2 0xafe1b380248307 0x9437389410049) (w 0xb4419c826685db 0xd4c32c863f068e 0xf241c588c3069e 0x177c06985eb0b16)) (q (w 0x94248843d05da 0x92133c0670bb6 0xdf42c542ed8c8e 0x99c196877305da) (w 0x33c46a4267804a 0xf1c2ee864685db 0x15cc0128491057e 0x384251426784ce))) (q (q (w 0x178c070c2670bd2 0xce41a780d30ae6 0x230c3b782d1037e 0x10ac21683b10716) (w 0x19c2ed858b004a 0x99c2f4802f0bbe 0xa9435942bf8bd6 0x6dc231844d07c2)) (q (w 0x8e439c87590012 0x941b3857301a6 0x99c2f4840d0e6e 0x15ca152c0670bb6) (w 0x1ce411c80d301c2 0xf14186844d0eee 0x178c39b840d054a 0x11ac03385db057e))))) (q (q (q (q (w 0x99c2f4842d0bd6 0x386012802f0bbe 0x1dfc1cc84150b81 0x196401785df0f96) (w 0x198c446825904b6 0xec403385db01c2 0x11ac13385e9004a 0x57435640258bd6)) (q (w 0x19e16c86a8805f 0x17b2070c5af0db1 0x126c20b4267851e 0xafe23888d8854b) (w 0x90216cc3610df1 0x82e239820b04b2 0x22ea183c3550e59 0x1b62191c6d90252))) (q (q (w 0x19a208fc11f0f86 0x99436c435580ce 0xdf646786e484cb 0xa8a072c0e51249) (w 0xb821c8c0c70182 0x3f40c442e184de 0x32c06786410cca 0x594345883d04b2)) (q (w 0x18e411587ea879b 0x74a201c46b0b72 0x72c218816903ae 0x75436b416984b6) (w 0x74e39581d2882b 0x2382224c24b0e8d 0x89c11282390392 0x11e448c83408947)))) (q (q (q (w 0x89c0e488de89bb 0x210a2afc2050c96 0x3b415145738412 0x102c33c458b81ea) (w 0x6e410d45a58492 0x217a2dac24d0cf2 0x138435c45c18702 0x101a2edc6390b8f)) (q (w 0x2dc40a44078172 0x1b1c09145df842e 0x2dc0f845e191de 0x2d426e41f18172) (w 0x13760a886030ac6 0x1c722b1c7671049 0x39c3e641f183e2 0x17961fa888e8bc7))) (q (q (w 0xfe22f4c28b0569 0x240221ac4350536 0x54c009438d871a 0x20604081268bd7) (w 0x35e06b829106a5 0x164a2f6c6d510f5 0x1374300462981c6 0xddc1204647881a)) (q (w 0xdde17a87930cfa 0x854322c24d0c89 0x19d607187448cdb 0x11d620686db08e9) (w 0x91a34dc727077d 0xcda123c01b002e 0x342aa812100f2 0xcde17a8650801b))))))) (q (q (q (q (q (q (w 0xf822aac3190575 0x1c6c3d042818502 0x1aa6215872e8d4b 0x1dba356c1370211) (w 0x19b411346af8f42 0x1b5c325466d840a 0x2f43ff46b98fd6 0x13944a487068d97)) (q (w 0x814069822702ba 0x1b6e27188fe82bb 0x11f612688c508f9 0x576102885702b9) (w 0x1b9e2ca83a30c19 0x1e72378c3271165 0x1ac447246f9830a 0xf2c459471d8aba))) (q (q (w 0xf2e2c488a10bba 0x1c8e20684131271 0x1c9e2e8827b0e69 0x412395c2030fc5) (w 0x14d2398c0630172 0x226c334473581d6 0x173436887a30456 0x11ac23d847f0376)) (q (w 0x18e43f583ac8e77 0x237412a80828e7b 0x1d22041c2c10da6 0x96c0df4255904a) (w 0x198c4bc888d0732 0x1d16235877f0cb2 0x1d1e216874d0895 0x24e41eb82190049)))) (q (q (q (w 0x11a438182890556 0xc741e0872508d6 0x16241c783950716 0x1c6c05680af0a16) (w 0x42403186d70b92 0x1d3636881030f42 0x22cc29a80c711b9 0x28c04d8331010a)) (q (w 0x1d342eb81fb0f1a 0x2942e4819f00f6 0x18c38d86b10dae 0x1684084810300a6) (w 0x1e842c486d10716 0x14d40d386f883f7 0x1c742d080b3033e 0xa2414e82fb060a))) (q (q (w 0x1da0cfc3a90e06 0x25b203bc0a10f3a 0x1ec364809b008e 0x25b403b409b88a2) (w 0x464096407788a2 0xcc44ab85890c9a 0x1dc023804d0142 0x114438e82030136)) (q (w 0x11e14480f90b42 0x77c09a804d00ed 0x3e438e881708a2 0x95c1be85890716) (w 0xa241f6845d0916 0x174c02385d7084a 0x19640e881f4808f 0x14d2026c38f0cde))))) (q (q (q (q (w 0x1de2e480b311de 0x1a2c03b409b8fd6 0x6840e68249049e 0xa7c04d86630cfa) (w 0x13e4124871d0b12 0x6ec1f1804d0576 0x23a413f86910e0a 0x13439d80470512)) (q (w 0x6ec02388e907c6 0xeea026c6910e0a 0x13418e8723100e 0x1764144827f0d22) (w 0xc8c079811e809b 0xa7c2f0823304d6 0x173436885e280ef 0xac4029806300ee))) (q (q (w 0x3e42d0831d0b12 0x11c14481eb0e3a 0x1de02685d906fe 0xd4c33e82eb0fdd) (w 0x173436888110f46 0x139c2a388d88137 0x14d2059c30f0766 0x47a0d3c8ef0d8e)) (q (w 0xc8c13280790e6a 0x14c2c485a1034e 0x26c14f80b30562 0x1764235837f00ee) (w 0xf8c38e804d03d6 0x1ff2023c289008e 0x136449b404d818e 0x15c203bc4e70cfa)))) (q (q (q (w 0xea4459409b8186 0x7ae1bf83bc8167 0x1b720fac46708f9 0x4b2127c07d0b42) (w 0x61408b8125025e 0x214485809f008a 0x93c06380c10a6a 0x11603e85a10f5e)) (q (w 0x45e1b380c502a5 0x1624131839f0e29 0x1aac37841258192 0x952096c4911282) (w 0x4be07383db072e 0x175c096838b0d89 0xa440978400830b 0xc843e782b106ca))) (q (q (w 0x95435b412f88d6 0x172c148839704fe 0x130c2628509017a 0x614073812f0276) (w 0xec408280b9016e 0x103c125885c825f 0x93e23586d50df6 0x10b41cb888d0575)) (q (w 0x56422784e9068e 0x21b425084d3049e 0x11ac36a80d1019a 0x9ae261813a849f) (w 0x223422584e70642 0xd1c216874b072e 0x1f2a14ec46b01ce 0x97431c834b04fe)))))) (q (q (q (q (q (w 0x257217dc1a309fe 0xbec12586a3040e 0x93c0318109053a 0x34c23580e70daa) (w 0x93c05c80d1019a 0x1592127c0e7004a 0xa7613f83530b46 0xbee216874b0895)) (q (w 0x92c10387370bbd 0x2c21b2c46b0daa 0xd1410480b70226 0x172c24d84bf072e) (w 0xbec1b284e509d2 0x11ac36a829d054e 0x1bd2058c0e700b6 0xc740b641138372))) (q (q (w 0xaca14ec669037e 0xd421bec067062e 0xfcc0de8581015a 0x9cc15382a90936) (w 0x230417d8417111a 0x39c235842d0e96 0x15ca056c06500ba 0x1ce417b86950a4a)) (q (w 0x223418b84250c36 0x105c14e849b00ce 0x11ac056872f0cf2 0x2b6032805d01ce) (w 0x68c0c784ff04b9 0xd3c153816d09ca 0xe5c1a68639068e 0x2b603280ad0672)))) (q (q (q (w 0x6f63b580ab0951 0x11ac24583370c71 0xbac2f382b0853b 0xcde36b81048553) (w 0x19e21a6c1490435 0x9be124826f0e2e 0x196413184230e12 0x1aac196838b075e)) (q (w 0x16bc30a82bd0582 0xfac35b43af8922 0xb9c287854f0866 0x53c0a4879505ee) (w 0x62c41882350236 0x77c0fc81ef0e52 0x744211826f04ea 0xe2c31c865904ae))) (q (q (w 0x15e403686151282 0x124411685cd045e 0x46e30985af075e 0x92c3c889530cd1) (w 0x2094348847f0ff2 0x1e542f3806706d6 0xc34193869f10d2 0x173423583af0236)) (q (w 0xec4117822d0af2 0x46e01286150c26 0x13a41b5852f0735 0x1fd4193824b0f2a) (w 0xe2c17a86ab0792 0x11ac3318639039a 0x33c3268615035e 0x1c7c32582230b22))))) (q (q (q (q (w 0x12442d783b104ae 0x15e401282050c26 0x6be08d85ef0462 0x198c31c842f0fe9) (w 0x88c067880908d6 0x1a0c01382050c96 0x70412485bd016e 0x17bc012861501c2)) (q (w 0x9d411885790236 0x17340ff8491035e 0xffc17041ef8c26 0x16e412c87b90c1e) (w 0x2dc07081c103de 0x1a0c2de8615004e 0x16bc0d782750492 0x81430981ff0922))) (q (q (w 0x17341188579004a 0x8ca070c11b0bde 0x46e07081810236 0x20ca0d7c2590c81) (w 0x1cfc12a41ef8172 0x88e235840d104e 0x1cfc11b874b1101 0x198c33c8827088e)) (q (w 0x9be235888d0cb2 0xebe3f485c306a5 0x198a1d9c8110e89 0x6d433c43ed8fd6) (w 0x61e0a4824d030e 0x3ec24d87d10a31 0x87c2fd41b58172 0x187c200c59d0c2a)))) (q (q (w 0x225c36f85d8881f 0x7140e485fb045a 0x52444a41c584b6 0x12a616e841c888f) (w 0xa1225fc79f0709 0x1a4447483bb05f6 0x11ac18e87050496 0x7340e8868a850b)) (w 0x134e0f0844b0777 0x113c43b81510951 0x78421444a9833a 0x13e633285fa8853))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1764713253186938012756388855562244),(3,10847144930335655264275),(4,68726255132717),(5,220453289377796),(6,72543260843754245170823301),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(18,52),(23,247725470450524196),(25,108312969494662),(34,72845455400646364208701480),(35,896308691333349401),(36,62266690315175158430744720),(38,92368977051688),(39,1071984270166900942),(40,1297059234885861385),(42,144128933447737351),(44,391835709717291015),(48,238713322386694149),(51,68727664648261),(55,7969709596305851031687),(59,18611443521214758982747969207746805800),(63,56826228920444157758062646),(64,112712559730836),(65,986375739501838468),(70,1040449173412110479),(71,30830818381368988665061396),(72,5192893613644031871403799874887830),(77,92368976281624),(78,4503227275547519914993012489527314),(84,1085491220154351761),(86,4612194973017929228297),(88,2535581001201429410583261841793028),(89,67405658192317795200655400),(94,1769943792292634630),(107,51682885427207),(108,3468379712220525805572),(112,1013427571419430952),(114,1040450275608043655),(115,7584014415),(116,1824026575944556620),(119,1040435979809448071),(135,10404378038771523207186),(137,508963385963290661),(139,123708816695429),(141,1013427574103998550),(142,1004404982089474194),(143,57430950030625308885000333),(145,80273342496881),(146,8302021222104280924183),(148,797226205157925004),(149,56630687965263),(150,8892344075504584032296),(151,306290355099484080793967863374973503717384),(153,999919526551478414),(158,68726255362056),(159,454893802491289620),(160,463926291520200745),(161,122060220342422),(162,968378385771577503),(166,53332153065480),(169,118761014329477),(172,10773348923201055662084),(174,37782141857665005685907481),(180,56628540227631),(182,563012081197359145),(183,10847144907794660253702),(184,37783064366024720336388112),(185,1013429776952729724),(186,67625804152854),(190,2140043014223769698320),(191,1080990917987975336),(193,4501446954582133850135),(194,557138910334200580750742568964),(195,562979093499682854),(199,1787976884513071108),(200,14497120277),(201,8191250689517163823239),(203,72846340682231216505757705),(205,463926290647785513),(207,4888593091265608715769686752821273),(209,220455974060076),(210,118209782268063),(211,6936732463873095942184),(212,8560329629548071542809),(214,53327991848977),(215,19042611039491840274481158),(216,62129320009773),(218,16118796218247631296296920847959080966),(222,3431481752909273800708),(223,309519165517929411003717992494),(226,8322015279),(229,30239925592079),(231,3318039),(233,4058562949632722518030),(234,247727118711201797),(235,56628540219439),(236,8855482117502225014982),(237,27204041017110589860069415),(245,563003286044237856),(246,6530877072654057218190),(247,238718270792998917),(248,15089828494601804316697),(249,756683903913345044),(250,563017029201076269),(252,132503634845858),(253,415977173156237096692467572756),(261,32989308706842),(271,123709488029855),(273,4612194980717061201996),(276,309518863507839944778502873132),(277,563017030140936269),(284,33539064520726),(289,191323345518685),(290,981871590118670476),(291,131956026753228),(295,37783101259511215736168471),(298,37783101282034165031223372),(303,123709958054086),(304,563000535184474158),(306,105016045355167),(307,56630687752217),(308,1040432130981879958),(309,215510721765392),(310,67077122302031),(311,68727060938860),(313,563012083211083824),(315,887298196832829572),(316,896305396087570564),(319,8389238854),(320,59380406190085),(322,563012082338594869),(323,13691822212),(331,495452589698260999),(332,12027736550504988786756),(334,4612118413475410706494),(336,117661570228367),(337,131951194325124),(338,279801652587390578101906882564),(340,8389255176),(346,309517956260005348253733601324),(349,224306412503116),(351,13503521121195059273806),(353,62125561405457),(354,1824007332947394631),(356,56630687752199),(357,68725986926624),(358,16040583293),(359,119860593524899),(362,441397847553171511),(364,140752589643991),(368,9445818460808339234978),(370,463922444504653879),(372,47832446869511),(373,8389271631),(374,30238247649287),(376,67076719501380),(377,4058707082415199346758),(379,224854020571180),(380,454892702778163205),(381,67077793251375),(382,140752589619407),(383,734116428223029268),(384,986407080079646870),(385,118761685901462),(387,47832447131655),(388,69823398966405338145874054),(393,1837530776884428881),(397,508967237811183693),(401,6973598930422750871688),(402,33853465129440271045066768),(410,3320801288466613714948),(411,14646962506250126950404),(415,1751949738842415122),(419,8389378095),(422,270245117720600596),(426,309521885379608566890307633196),(427,1035949974583173326),(429,549499634591744047),(434,37783101092859337825787910),(440,441403896880578610),(441,432396696753373211),(443,166076406500958993480489496562583478845484),(444,50583642497050),(445,26391030841351),(446,563017031214538760),(450,37782510954677715259981856),(452,88859811125191751070040070),(454,53332421566486),(456,16107348102),(464,9445818456959042117839),(469,67707742001203571594543246),(470,37782400256209871622873142),(471,8560329633398039961622),(473,563012083210969143),(477,61026586763311),(485,9445818456959041732648),(486,463901001746030617),(488,213861857525859),(490,37782953708079925550268453),(493,4169419075903608242180),(495,1819488887765319724),(502,37782990552020230328475692),(503,56631426015279),(504,3800484196624749502471),(505,56629546967087),(506,21442624430087),(510,2068937015120757474300021983723524),(512,123703380328502),(513,37782510954695309593600053),(515,27203708975707365537128454),(516,67627347927078),(519,68176164077622),(520,1153025970024071330),(522,14646962521644095184919),(523,14610330262619115962409),(527,37480722248671019093557292),(528,38487470710809),(531,1787958190802116614),(532,508963388110790697),(538,8892375605649576943782),(540,15101100185),(541,596758434119235748101247860910),(544,391835709247488007),(547,490921499461754888),(548,68725651234869),(551,68723436593188),(552,15436669071),(554,123709488234655),(570,7969660041314437996604),(574,563017027187785773),(576,563000534513369133),(577,2292159899516661791140634542882820),(578,4612185974616713781292),(583,62128917176382),(586,213856219611140),(587,22542136057876),(588,216055242866692),(589,218254266122244),(590,67102135280663800927477910),(591,213858904293420),(592,222652312633348),(593,4575067280097163911190),(594,224851335888900),(595,105015642619928),(596,110016861775403971802210345),(597,123705327009928),(599,3318037),(600,3186967),(602,3252503),(603,3173083187703512612868),(604,508963389050380329),(605,30831076779902308186267652),(607,1002769214332031635590257934368),(612,3318049),(613,3350817),(615,3219749),(616,3252517),(617,4169324478868675223593),(618,3350821),(619,16949604191293171962596845208933040134),(621,3252519),(622,65286606431652692009328681),(623,3350823),(624,216057927548972),(625,213861052039244),(626,217707194990636),(627,216060075294796),(628,222105241501740),(629,999917327058460826),(632,14496727101),(633,2662705),(634,3350833),(636,819723305459417108),(637,3187007),(641,3350847),(642,558479892791279660),(645,3252549),(646,3318085),(649,3252551),(650,220458121805900),(651,222657145061452),(652,217709342736460),(653,1787978535861379090),(654,1801489334743490578),(655,309515537338333352333466976260),(656,53331481591816),(657,218259904036963),(658,224307217989731),(659,222108194734179),(660,3318109),(663,3318111),(665,283753167957860360),(667,80273342496868),(668,80273342496892),(669,8486475169633674641556),(670,963850593599782998),(671,819735405523927094),(677,1035908187637710950),(680,684627416702812184),(681,1008886589873487968),(682,1837518131426869265),(683,8855121781692070961176),(685,105015575674934),(687,255033179546553311831286497284),(689,3726674699586888122404),(694,463893304023654407),(697,549493036447866899),(699,454900949786730537),(704,302088200883787143912926838834),(709,1080982120351064196),(711,86871217586308),(716,508950742452011053),(719,6912958551),(722,15906349181),(723,56630687506451),(724,18135842856281024290144260),(725,18135842856281025699545094),(726,33539064520742),(728,279801652587444636142385905670),(729,62129319985239),(730,68723033874452),(731,15053047623386191741004),(732,68723168157741),(734,32989040254996),(735,53332488675408),(736,37783027504065619404734508),(739,283758665985802284),(741,1787980734951243780),(746,123616465476733266517180420),(749,4612109388681822191660),(750,132506252411085),(751,247606143699950350403966803974),(752,846764150851944561),(754,16948752297899146146178560586592354308),(755,8389255239),(756,309517956260018862351150596140),(757,981903479848206469),(758,2535603291982183741980529763196974),(763,68725315878991),(766,1040455223477985487),(767,454896551270432809),(768,4612194980714644938793),(769,563009333827960868),(770,62128917086216),(771,31131979875570177766735876),(772,102266460979345),(776,727939574434689301093657149446),(785,68725852823612),(788,1008924524299870304),(791,33853944789819433645621292),(792,391858250309730311),(794,56631157776466),(795,436896998114320454),(796,8389378110),(797,13503521121195059208270),(798,30238717452295),(799,56631157776406),(801,67077793439806),(802,309503447969474753250602401796),(803,7969556451925133008937),(804,51682885394454),(805,34088551882774),(806,105014904504479),(807,60480052568134),(808,3542202753600629358668),(809,10268098600),(810,83566507917336),(811,3624206360),(812,8389509214),(813,1459221260285812740),(814,123709487833241),(815,3800452665382661316630),(816,55528894136325),(817,8389509182),(818,30240126828564),(819,30240126607365),(820,3320765255823988736044),(821,684615870421245976),(822,309501634506904309066553769988),(823,6510305342),(824,6308741171),(825,1013432526134640680),(826,7969961827575153287321),(827,1013430327178879126),(828,8389492796),(829,53332153090118),(830,33854018585810625662386222),(831,51682885181459),(832,29140346839060),(833,32989040255012),(834,56630687973398),(835,14647106645077568585732),(836,47832447107091),(837,34088551882790),(838,51682885427219),(839,454892702644117542),(840,8389492828),(841,62128917299292),(843,1080963974516547638),(844,62128917282848),(845,37480279495282555114586144),(846,508960088904769561),(847,43985163067417),(848,436896997308817433),(849,68726724984891),(850,3579096234047372935177),(851,117658348167263),(852,37783101327077308130345006),(854,436862909092601864),(855,1783478783853420599),(856,92368640614409),(857,391858252256043033),(858,8560329682331609342039),(859,1459221259547115524),(860,8052339465433642162068132878032900),(861,30240126844950),(862,4612140912229879193625),(863,648586522572103705),(864,22542136057878),(865,563017031214735452),(867,12617769107),(869,2068941968996903739531796521590790),(870,103365704056965),(871,454892702174330905),(872,963862685744357416),(873,120409141010580),(874,563017031214342189),(875,1787959290313760772),(876,12685000866),(877,3689754181594427990020),(879,26391030841369),(880,495452589698629654),(881,62127104794641),(882,67077793439838),(883,123710024220758),(884,1013430327178879174),(885,47832917008403),(886,53332421533776),(887,4095641104608263618604),(889,62129320009815),(891,67627347927110),(894,563012082606833700),(895,62126970511368),(896,62126970707985),(897,999917328065290399),(898,8389361724),(899,391843406902665236),(901,123709958054038),(902,1080981565830127687),(903,68727060881502),(904,62127776063527),(905,8191327264454925869188),(908,112712559526033),(909,218254735982601),(911,34088551653395),(912,508966138433347621),(913,11954053171846933250118),(914,558497487125069900),(915,7268773838506022461480),(916,26391030824985),(917,1085481873164083336),(918,391843407506776071),(919,37783101318059662709833774),(920,29138736037893),(921,62129655570512),(923,68727060865084),(926,37782400256209871622873132),(927,68726725271643),(928,14497054868),(929,563003834994483255),(931,62128715857967),(932,68727060865116),(933,8187682863),(935,9445818447610508075117),(936,13355319304),(937,4132331908230449299472),(938,486444287844851717),(939,167681563672652),(941,1801492083522560018),(942,56631425687559),(943,59380540940324),(944,463924644199129120),(945,454917440850272261),(946,59380540940356),(947,55531578957860),(948,11732678730510846312494),(951,6308716599),(952,454917444944371744),(954,67076719501344),(957,53330877554705),(958,22542538678277),(959,7382720599),(961,6510207008),(962,1783478784793083936),(963,972895723387936791),(964,4132530091355816509444),(965,7382483003),(967,8892371093253319286929),(968,33853944789827131569438764),(969,33854018585804027250196524),(972,56631627382820),(973,1153054008510218385),(975,222657614962764),(976,217709812637772),(977,68725987008559),(978,563012082606932016),(979,53332622385169),(980,302088503152135532417762320428),(982,68726725288027),(984,6493970066010503446663),(985,436893149622231072),(986,68726255534157),(987,463924641380319239),(988,2089231806845254059076751080964100),(989,56631426146372),(991,999917878961954969),(992,62128917299232),(995,62129319985231),(996,6752265023136403062824),(997,3505273228957730586668),(998,28413077566733106960080900),(999,62126970576913),(1001,68726054076466),(1002,1153054010859307153),(1004,122060287959175),(1005,1040453574142976135),(1007,68727060881470),(1008,132506252411088),(1010,1085480221950484616),(1012,423386197419933718),(1013,3320765255824324354092),(1014,563017031214538822),(1015,3579091732649788776471),(1016,55531914371117),(1017,423386197889835033),(1018,2535603286540910613948541442342918),(1020,563017029805056045),(1024,563012082607030308),(1026,14496079893),(1028,30829305680793252013326340),(1029,1035951624051941510),(1031,3320801288470640820242),(1032,68726859505751),(1033,79173159493713),(1035,62129789739056),(1036,1787984033016807494),(1037,508967235126427693),(1038,53332153065540),(1040,56628540252207),(1041,454892702778335252),(1042,432396697558696012),(1043,67077793480783),(1044,5839142991),(1046,391847256133115929),(1047,68725987008574),(1048,454892702644117512),(1051,463904850171043881),(1052,250091091976681944363867111428),(1053,279805279438555332391464910852),(1054,463901001746030614),(1055,454892702644117529),(1056,558479892791304238),(1058,56630687957060),(1060,423386197419933721),(1061,222657547345936),(1063,31131795439656287464644612),(1064,3542036096222341898256),(1065,30225285519868054475153412),(1067,562979093835259945),(1068,4612194981816908029993),(1069,30829600855720029130375172),(1072,62128917282903),(1073,60480052510807),(1074,62129655357488),(1075,4575229431676867919948),(1077,3542180229004751282192),(1079,17248190604),(1080,2089231806845364757556692634509333),(1081,563003286044237904),(1083,68726724976693),(1086,441397847553171506),(1087,2213857015963320467462),(1089,26391030702085),(1090,62129789599789),(1091,14497054853),(1092,30829748429675369062522886),(1093,37783101318062962251612238),(1094,563017031214809165),(1095,252556090025577527100190015492),(1096,62129655373895),(1100,59847953106111429574983815),(1101,6308732987),(1103,1783487578738401321),(1104,1153045214363582623),(1105,123314603001751481291939888),(1106,37480722248671019093499948),(1107,14027366532),(1109,47833319546887),(1110,495452588557656105),(1112,8388993063),(1113,981897982156013608),(1114,62127104729095),(1115,10847144917140509089798),(1119,29139474219027),(1120,67077793103919),(1128,67077793480751),(1129,3726683693039764267029),(1131,1044962114592628775),(1132,13503566162689428013134),(1133,1153054010859258061),(1134,120407194763404),(1136,558479892791279653),(1137,558480992504234021),(1138,53331011706888),(1139,1002760449472315026431040233493),(1140,6510313551),(1141,77380144830941916288123055),(1142,727939572700690847966047551493),(1143,12617654405),(1144,62127776047141),(1145,32989308690452),(1147,65894058146399393546289284),(1148,423386197420032007),(1150,360325355799781397),(1152,51683154124822),(1153,6107619350),(1154,108097937136992260),(1155,108099036849946628),(1156,30240126918697),(1158,972833048876195881),(1159,454896551404675113),(1161,3505268729207736336405),(1162,4132331908230315040784),(1165,72846082648514208631947304),(1166,122406949338767741249798148),(1167,2515169837068721618490681435766790),(1168,15053106167432971141196),(1169,62129319952471),(1170,1040450275608019079),(1173,454909196123938857),(1176,158880638222340),(1177,22542538801157),(1180,1459221260218761286),(1181,1842001386330562566),(1182,463918594938707993),(1183,463922444504342535),(1184,132506252460240),(1186,1013430327178821791),(1187,13429734148748914237484),(1188,982941922646356913473246666773),(1189,17593863929873),(1192,8191322686629538373640),(1193,454892702577008665),(1194,8302039254093500825732),(1197,1153045214162247839),(1199,3542202755250165309516),(1200,51133398310982),(1202,28715308972093318854197292),(1203,60480052191239),(1204,11342733336),(1208,689131016330182710),(1212,7382458423),(1213,62129789829217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2508504,get4 s2508504 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2508504 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae2284c6bf0b09 0xe543d083b503aa 0x1a8432f84ba8a6b 0x12ee1c980d31092) (w 0x226c28245658172 0x16be32e85888b47 0x5c2054c0a903e5 0x9ec15782ab00d2)) (q (w 0x9fc05480b50682 0xe7437482890bb2 0x16bc2b883b106d6 0xf0a054c361087a) (w 0x5c619683610922 0x17f405488b30ce6 0x1622054c0c906c2 0x22ca0f9c32708aa))) (q (q (w 0x5c633981f302e2 0x5c4163839d06ad 0x19cc38583610152 0xd843ec804c8153) (w 0x11d2026c5890746 0x1342ec85d109e2 0x13605485d706c2 0xf12054c7270681)) (q (w 0x5c61948589074a 0x1b5432582591111 0x9406486530d76 0x1bfc02980570956) (w 0x11ac21c827b108a 0x201408241f38642 0x15c4358824f0f9e 0x175c19082fb03e6)))) (q (q (q (w 0xec423582fd0922 0x157402685cd0bb2 0x12441e5417182e2 0x18c058802483e7) (w 0x175c1d8824f020a 0x1342e685d903e6 0x174a04dc09b016a 0xaac422828902fe)) (q (w 0xc3404d834104f6 0x1342e681f302e2 0x13c211826e8137 0x174c2e88405081a) (w 0x5c42ec85d70152 0x15c2027c04d03e6 0xce41a780c3049e 0x39c1d882550446))) (q (q (w 0x17342ec81f30bae 0xb442e8804f009a 0x91c4a28588809f 0x26c0f98171009e) (w 0x13c1b38232809f 0x2c409781068137 0x2a62ec8731030a 0x46406387c90261)) (q (w 0x7e2097c39f0da6 0x1e6c13a83a50092 0x93c2eb8491025a 0x9409780a90192) (w 0x17342ec83b10b42 0x13c1b38571009a 0x1624124809b04c6 0xd3c069825c8093))))) (q (q (q (q (w 0x19f42db83390a06 0x93c48081be8137 0xa2c2ec86590136 0x188c41240a9851e) (w 0x11fc16e80a9025b 0x15c4024867908d6 0xa2c1d885d906ce 0x2a602685cd009e)) (q (w 0x11fc16e83b10259 0x239c10b412f88d6 0xec446c80250a9a 0x5fe39b85d082e3) (w 0xb7411f812f02e2 0x12433c846b08fe 0xa2c2ec83670ae2 0x13c02685cd051e))) (q (q (w 0x2a40968346825f 0x11fc16e828b025e 0x1764024867908d6 0x2a61d8804d0b9a) (w 0x14aa096c3b112bd 0x34c1c1825d09f6 0xb74096834706a6 0xec41b385710cf2)) (q (w 0x12423f80a912c2 0x17342ec804f08d6 0x39c412404f809a 0x258433c82dd0762) (w 0x1764235804908fe 0x115a097c04d0b9a 0x7e409282e71236 0x8d421185c9104a)))) (q (q (q (w 0x13c32c876f06a6 0x4bc2eb8491025a 0x102c2d080a912c2 0x19e4235847f05ba) (w 0x1342e685d90092 0x188c096404f8762 0x11fc16e804f0c72 0x176423580490cf2)) (q (w 0x92024c04d0b9a 0x2124015825d089e 0x1c6c27e88b70c0a 0x146427387cd09b6) (w 0x19fc3d1886106fe 0xe4c235822b0c72 0x1362ec80490b9e 0x26c130824b08fd))) (q (q (w 0xa44026867d06fe 0x18e43d18811051e 0x179c1c9846b0456 0x13602485cf0bb2) (w 0x13e1d681b5042d 0x94027830f0fdd 0xd4c233833901a2 0x8ac02686a10cf6)) (q (w 0x176423583930cfe 0x112026c0490b9e 0x100c32b40458662 0x173c1a186d101ce) (w 0xb9403b404f8bb2 0x1dbc27440778cfa 0xdc02f86530942 0xcec1a9847d029a)))))) (q (q (q (q (q (w 0x1dc414828b08ce 0xc7c2df837f009e 0x20440268571004a 0x11ac11586390f46) (w 0x1242e783430da2 0x32408f409b8bb2 0x22cc1a986d311ba 0x30c2d082e70516)) (q (w 0x1e4a054c04d0ae2 0x18d43fc847f0476 0x1dc19c837f06f2 0x942eb80450152) (w 0x11ac11587a31022 0x1242e7863904ae 0xdfc02740778bb2 0x1342ec807710c2))) (q (q (w 0x173c1a186d1004a 0x162404d855d0092 0x114403d8308809b 0x2d409a81270096) (w 0xe2c0fd835f093a 0x172432c858901e6 0xe0412b87eb03a2 0x16840e086d906fe)) (q (w 0x172402387028097 0x18e41c585350b12 0xaec17b804b8096 0xdfc23587750702) (w 0x13c20d85d0809f 0x1342e6867908fe 0x13e02485cf08d6 0x11ac3ba804b0b99)))) (q (q (q (w 0x1e3c459404b849a 0x2d436985d3008a 0xc7c0fd87a90aba 0xef42c485d7083a) (w 0x12c34c86910782 0x173427186690a82 0x173c2358775009a 0x12e12682490092)) (q (w 0x12a03bc38f03d5 0x173c02780770596 0x1c0c119404b8092 0x1734115838b008e) (w 0x162407c846b009a 0x22ca027c0490b9e 0x95c1738135074e 0x18e439e80f1010a))) (q (q (w 0x173c1bf83b5034e 0x162402685cd0092 0x67c45940778492 0x173439e836b0466) (w 0x9342c480f9009a 0x26e02485cf11d2 0x1fac054c3bb0915 0xe3c38186690b92)) (q (w 0x1dc474809b0716 0x11ac02685cd008a 0x93409b855d0b12 0x1de02485cf008e) (w 0xdfc23c88270cd1 0x175c142831d05f6 0x11ac02485cf00ee 0x13e025804f049a))))) (q (q (q (q (w 0xc2a03bc3a70165 0x22cc045832b008e 0x173403b80490b9e 0x13ac1194047809a) (w 0x1dc02381190117 0x74435485d7008a 0xed432c86390846 0x13c33c847f06fe)) (q (w 0x12c09b85890aba 0x3e4235804d0b9a 0x1722023c0490b9e 0x46410588b3033e) (w 0x11403b808b021a 0x1342e680490b9e 0x5fc2eb404581f2 0x92c3d3855d008a))) (q (q (w 0x11602485cf0b12 0x244c26883d502b1 0x2e402283950f42 0x113c23f82170702) (w 0x67412586a3040e 0x13402485cf008e 0xf542e8404588d6 0x11fc10b8027037a)) (q (w 0x92c3518207089e 0x11e022804d08d6 0x8540ab81bd07a9 0x12c23288d28097) (w 0x30c2e8834104f6 0x1342e6857106c6 0x744178867c8097 0xe2c32c86390dde)))) (q (q (q (w 0x12c2de85c90f7e 0x11ac33c87370836 0x9ec1bf8381008e 0x173c06185d10682) (w 0x1142b883630092 0xd8c278804d0b9a 0x15c4061804d0b9a 0x13c423f4047808a)) (q (w 0x15c41b180c3008e 0x11ac02685cd008a 0xe2c4a84045804a 0x14841c78866808f) (w 0x11602285d88093 0x109417d87110811 0x1d2c0e184088097 0x1a2c01e864a809b))) (q (q (w 0x1de1788518809f 0x112045c0411169 0x96c054409b8462 0x146419288188153) (w 0x10bc1cc82f28167 0x9fc3cf410d85d6 0x32c0678494824b 0x96c2dc83de825b)) (q (w 0x5c601f84b6825f 0x16c20bfc3990fd5 0x1aec188865b0692 0x125432284d30a0e) (w 0x1cb40a78151000a 0x92c19c833b040a 0xdf416282ae830b 0x241427480650052))))))) (q (q (q (q (q (q (w 0x92c0c28665005e 0x117c19d833910fe 0x61610288570e5a 0xc5c234846d0a2d) (w 0xacc37e85250516 0x1df40148165055e 0x1cfc2b1419f80ca 0x11a4292840d0d86)) (q (w 0xd4434282ef08d6 0x67c24d818f0d1a 0x113c27284e905ee 0x215c3968665005e) (w 0x148c3e9419f840a 0x69e0a8820509ca 0x1e4a0dec2370f15 0x71446041bf85ea))) (q (q (w 0xc7420687328387 0x7ce209873283a3 0x7e60278027120d 0x7ee20c80670ec9) (w 0x92058c0630161 0x1af401241418282 0x161a111c0450a6e 0x8c6453827708aa)) (q (w 0x95c1c584910121 0x16ec1ff81a9075e 0x3e4069826701ee 0x14f429f81ab0546) (w 0x15bc1b387e08123 0x3dc048822281ef 0xb7c160853f0b0e 0xa8c13b82310a72)))) (q (q (q (w 0x3de117856e8123 0x16dc26f86110049 0x1b4210893d0516 0x114455821d01ee) (w 0x9ec0918091045a 0x8c429e853705a2 0x9da048c28704ee 0x65c15740f78b8a)) (q (w 0xa2400e8421008a 0x9ec15183fb0ef6 0x154c13b81470066 0x6ec3a940338122) (w 0x1ca41f0844f12a6 0x943bd81510aee 0xa8c01983ff008a 0x3dc29b827b0246))) (q (q (w 0x1caa019c0910aa6 0x7aa07bc2a3032a 0x229c07b41478c46 0x9ec3bd801d050e) (w 0x10ec02280910aa6 0x1dec15e801d0402 0x6ac1518287114e 0x1d94205804504ee)) (q (w 0x152c13d80910aa6 0xcc2a581410a6e 0x49a019c53704f6 0x17fc4118249016a) (w 0xa1c1718969008a 0x15bc0128971040a 0xce29b82770066 0x47a048c0c70bd5))))) (q (q (q (q (w 0x71c02640f784ca 0x43614a810c809b 0xb82002c14f0009 0xf3c1f8411f84e2) (w 0x50615c8228824f 0x1120cac4dd1219 0x7fc022419783fa 0x6ae1ff80448353)) (q (w 0x1120ddc22d0089 0x1cc02241c78402 0x1c6038804480e7 0x1120bcc1790089) (w 0x604202404582ee 0x1d60c0807482ef 0x163a0c0c1810465 0x19e20f5c2790e06))) (q (q (w 0x14fa0fec24d088e 0x80633281ff8376 0xd6a111c0330871 0x1ee412e42298862) (w 0x138423484fd067a 0xef4125820f0272 0x145c31c837f0e0a 0x11ac11484c90f3e)) (q (w 0x8b63cf88d8841f 0x153c21c855311d2 0x11e420c84e905ee 0x24340ca844f0336) (w 0x54423585b9005e 0x26c29c80330246 0x14f41b18971040a 0x18c4482402f8a6e)))) (q (q (q (w 0x86c23382090052 0x3e40a885ff0aee 0x14dc0cd89708067 0x23a433e42318136) (w 0xf72119c6030832 0x1e4c23c882908c6 0x1e8c40881410466 0xcc227824d0462)) (q (w 0x14e409182230aa6 0x26c29b8151005e 0xf428f402f804a 0x1b3c4a98831089e) (w 0x14dc019c06d02a2 0x18424b86c1016e 0x88e01785510a72 0x154428c86d703fd))) (q (q (w 0x1ecc1584231805e 0x84c0a38231061e 0x88c08481070a42 0x55c01785510a72) (w 0x1c6c0a387848467 0xbc2a880b70426 0xbfc0f5423b8a72 0xbc2a880cb0a7e)) (q (w 0xbc2a8838b0d4a 0xef41bf823083d7 0x154429c810303d6 0x8ec3c181eb805e) (w 0x8ce11981570446 0x86c232847907b9 0x2dc04e423b8432 0xf041df838b0476)))))) (q (q (q (q (q (w 0xbc2a882cb0466 0x8c4083409d8a72 0x8c605c80b70e36 0x88c1bf823b0a32) (w 0xbc2a882cb0466 0x8ce04e830f0a72 0x146401782310aa1 0x42433081ea8463)) (q (w 0x8cc1de838f0462 0x14e4165809d061e 0x14dc111802f0aa2 0x6240048914813b) (w 0x544227806d031a 0x27409b85390246 0x2629b802f0aa2 0x7ec1e7826d041d))) (q (q (w 0x92c274846b1112 0x1aec2de81c90072 0x3fc0dd853f0c96 0x8040aa8157026e) (w 0x154404e80090a72 0x198a01cc537005e 0x92c27283bb025e 0x32c2de86d70942)) (q (w 0x8040aa8157019e 0x14dc0048039020a 0x7fc01785510a72 0xed432c40398012) (w 0xfdc38280cf8846 0x63615185390356 0x2c23f836f0a39 0x157c0b5846f0e86)))) (q (q (q (w 0x5540c6854b079e 0x2dc05c83430d06 0x6ec29f86bb02b6 0x2404e803901f6) (w 0xbc2a885390a6e 0x10d447b83fa82d7 0x1c642af854b0356 0x924126824b0da6)) (q (w 0x14fc35d815b02d6 0x2e405b80fb0376 0x163c0048039016a 0xa8c04e8137003a) (w 0x2601785510a72 0xd842488955078d 0x2615180090aa6 0x86c29f81510375))) (q (q (w 0x20b429f40398b7a 0xbc2a8825704c6 0x6a204ec0090a7a 0x92413a81df107e) (w 0xbc2a882a30072 0xa8c2488537013a 0x1d3c32c40398b1e 0x1e6c1c582490cf2)) (q (w 0x14e419982030faa 0x115a0b5c2a30922 0x6a20c6c2750b4a 0x6320f5c1df1062) (w 0xf241c586590846 0x63615184910a72 0x7042a384330efd 0xa4436c8839017a))))) (q (q (q (q (w 0xac4167828f0516 0x6341868327065a 0x20c03481eb04ea 0x163c04e816b003a) (w 0x2429e81230a6e 0x124405a80b70172 0xbc2a880390546 0x9744a48664803b)) (q (w 0xe627284e109fa 0x2e4233891d0a01 0x16e42da847d04ba 0x18e433f87a30072) (w 0xbc2a8846b0726 0x2429e8539089e 0x11f201cc01d0aa6 0x2f427080d10c92))) (q (q (w 0x2e425d825d09fa 0xe4c31c87a308d6 0x19942da85c6813b 0x1e8c2278039013a) (w 0x742a983930c72 0xbc2a880090a7a 0x34432440398a72 0x7fa04ec2170b52)) (q (w 0x14f429b81570976 0x154400e85530012 0x54429b4009805e 0x94004c0390012) (w 0x1ca40f188d8803b 0xa3c3f588b70296 0xd4c3f985cb08be 0x136c1a780d70fd2)))) (q (q (q (w 0x240c27385470a32 0x1cc4404403981a6 0x1ada091c041051e 0xc4449c414b8a1e) (w 0x1c6c25285190a1e 0x27a0b5c06300b6 0x1ada021c0a30086 0x7bc2c087cd068a)) (q (w 0x27e28c850b00da 0x34c35983e90d75 0x104c432418d88c6 0x14c4276838303ce) (w 0x16520f5c2f7093e 0xd9c06184f10e6e 0x1fd20fdc59d0b36 0x223415a84650496))) (q (q (w 0x16cc36a826f052e 0x434212870f051e 0x16742cd85a708d6 0x16ac1b241ff8ad6) (w 0x80612580010172 0x2094293833908d1 0x1cdc04e841311ce 0x81c43b87050402)) (q (w 0xd1c31c85c70496 0x2c204ec46b0daa 0x9fc1be834b00da 0x27c0ac40b188d6) (w 0x1f2c103844f0402 0x95423586d503fe 0xaec26a83430d4e 0x10f42b5859d0162)))))))) (q (q (q (q (q (q (q (w 0x6ea04fc39701ce 0x23042c681c90dbe 0x15ac04f80a90e96 0x19a204fc59d08d6) (w 0x11ac36a87cd0402 0x1b403481ea8163 0x8ac1be847b10ee 0x1b5407380b10826)) (q (w 0x171a058c34708d6 0x10fc43941eb8daa 0xe40f58877013a 0xd1c31c80b1056e) (w 0x39c04f89230cb2 0xe62b5859d08d6 0xe4c430837f0805 0x16742c681fb0b26))) (q (q (w 0x8bc0738039087a 0x9c0ac40398072 0x92c103844f042e 0x223a04ec4cf09c2) (w 0x414104884f007a 0x1b40a888230cc2 0x10434f403d8d9e 0x213c1ee888f0886)) (q (w 0x2dc367806d08ca 0x1ca40f1803d0172 0x1cfc31c409f82a2 0x9d441385ed04ae) (w 0x124c235840d06fa 0x27c2ff82490c3e 0x1b44a9872903be 0x22fa04fc1510c3a)))) (q (q (q (w 0xfc08240b1816e 0x114409a403b8076 0x24cc25041e386b2 0x20dc344812f035e) (w 0x8bc2f881650592 0x59630f80250136 0x1c25081570501 0x136c27481650c2e)) (q (w 0x16e423580a909ca 0x7ae30f822f0be2 0x1d543b387cb01b1 0x11ec0f5813f02a2) (w 0x16e423580a901f2 0x8bc2f8861f0c2e 0x10343e588d881b3 0xbdc2a7846b0832))) (q (q (w 0x364396809a827f 0x8142dc8617027e 0x187c0b2846b0152 0x1d8a06cc22f0be2) (w 0xd4c0c782f902ae 0x17dc1cc85e708c6 0x16e430b84e501b2 0x17c423580a9040a)) (q (w 0x1fd206cc61f045e 0x92c1cc86eb009e 0x81406c876f04b2 0x187c11785f108d6) (w 0x73434740d9804a 0x199209fc1e104e6 0x67a014c02b0052 0x92c0024165830a))))) (q (q (q (q (w 0x23ca0cfc6650b7a 0x63c1ed41cd8496 0x7ee03887b083d7 0x25920ffc5a70e35) (w 0x122c327865907de 0x80e23583cf0dde 0x83e20d815507b9 0x22111c393127d)) (q (w 0x8c6009801b002e 0x6c00b80130039 0x2200bc3270027 0x6e00c8011002a) (w 0xf1a119c8db0025 0xd844ad423b86ce 0xe8416c8232847f 0x7bc3e6423386c2))) (q (q (w 0x93e31a84670672 0x98645083a50025 0x10dc0bd808d03b9 0x8cc131801b0822) (w 0x364305401b8bf6 0x3660d98598811b 0x91a138c36f06e1 0x10c050807d010e)) (q (w 0xcbc19482468087 0x17c37f40438086 0xa4333860480bf 0x28620a8102810f) (w 0x19940e6824d10a5 0xc7441d42478b7a 0x3c444c4273810e 0x3c614f817900e2)))) (q (q (q (w 0x126a13bc2911169 0xdea003c4db000e 0x5dc46b416782ce 0xc8436f869f0896) (w 0x22442f641e583ca 0x67a13cc13f081a 0xa06102872d120a 0xa16448882508f5)) (q (w 0x29e10680a7044d 0x1392106c20510ad 0x1cc1514287866e 0x454004428b80e2) (w 0x1f403880730242 0x72004c1c70fca 0x4600c8011002a 0x1c7c345804f04e5))) (q (q (w 0x20942408668802b 0x1c638d82ae8033 0x1aea03ec69b0781 0x1e4443b41c78dae) (w 0x3140174273833a 0x3160dd85fa805f 0xa5633288e10b79 0x25e412c84250029)) (q (w 0xa8e0de8504853f 0x9b4217828d0ded 0x10b40f08816856b 0x85c4718218857b) (w 0x143414182f08583 0x17fc2a1814f0f22 0x21dc12584a9089e 0xe04235819d040e)))))) (q (q (q (q (q (w 0x56c0d242c586fe 0x1d7406e42c7830e 0x30c071853a8593 0xb7e061857e859f) (w 0xb86194832f0025 0x101a171c24d0699 0xa0a172c28d0526 0x8740c0402b8056)) (q (w 0x1b1c132813085cf 0x99600880eb022a 0x47c13a86cd0c99 0x1cc19142ef8022) (w 0x1ce00888ef00f2 0x45436380f70241 0x1c0a060c0110182 0x47409040f78326))) (q (q (w 0x3c477807904a6 0x2e410c400f818e 0x21ba03cc2830056 0x1244119402d805a) (w 0x72c38881d2818f 0x30400e411d84b6 0x92c12684e48243 0x7b404c81288327)) (q (w 0x1d4c0c540998022 0x72e02082b08253 0xc220e9c4510e05 0x193207bc13501ee) (w 0x4436c41ed8022 0x94e00886088467 0x1c4a141c0110939 0x4408f42f38022)))) (q (q (q (w 0x460088410823f 0x1cba0e9c1d30269 0x6ec2fc42f58496 0xbfe0dd85f085fb) (w 0x98c184c0f303a5 0x584026818a8617 0x17d410f859682c3 0xc4c0f9421f8c32)) (q (w 0x171a188c38f0f3e 0x73412e43138862 0x18e43e680b90b7a 0x97628a84ff068e) (w 0x171a191c34b0209 0xc961cb8639068e 0xca623585c70c85 0xbbe0d581a905dd))) (q (q (w 0x4202ac13700a9 0x1e22008c49111d6 0xc14150432b83de 0x2540be42a18756) (w 0xf64222844d085a 0x364282409582aa 0xbe05f802e82fb 0xe542f682f50b79)) (q (w 0x208418e81f3071e 0x1c8a05fc70f08d6 0x1e8417287330a16 0x1c3c18e81f3071e) (w 0xb942d540bf817e 0x10a4235838f0daa 0x214a17ac293063a 0x542dc830584b6))))) (q (q (q (q (w 0x15f43128617053e 0x1a0c10b80270c4e 0x72c113432f840a 0x139436b871b0936) (w 0xa7c18e801504b6 0x96e31981cb840a 0xf541ec851b00ed 0x19e4235838106fe)) (q (w 0x1de34182050e0a 0x85c05b802704b6 0x12ec3418155040a 0xcbc1028217004e) (w 0x1cdc30f425b8d06 0x96e197825b0c3a 0xcbc198c7370b09 0xc1212dc25b0b06))) (q (q (w 0x5600a8087053e 0x2e418e80d90395 0x5410c41cb816e 0x5618e81cb01b2) (w 0x1ada182c565011d 0x54312432f8082 0x3ac0604015840a 0xcde0cb827481d7)) (q (w 0x16b200ac0150c2d 0x94426c81a102de 0x4b406584f70932 0x71a096c1b70946) (w 0x2a40c9816f9112 0x6dc096846b0496 0x814176821905f2 0x95c19b85668343)))) (q (q (q (w 0x126c36b804f00aa 0x18cc23580a90326 0x2e405b81cb0926 0x15600a82490342) (w 0x4ea0b7c16f09c9 0x131c31e82270116 0x64c0d1816f0dae 0x16e4235824b0152)) (q (w 0x18740d080b90c3e 0x56102801500aa 0x15610283bb0239 0xe041bf88270a2d) (w 0x92c3a4840d09d2 0x1542c2808b88d6 0x15ec18e80d90afa 0x5612d80150b06))) (q (q (w 0x1ee208ec63d02dd 0xc7414f8425110a 0x2dc341802702d2 0x12f20e3c205042e) (w 0xe3c32581110dae 0x11cc3b782590482 0x85c05b8683004e 0x16e43194111840a)) (q (w 0x71c08887b90397 0x1a0c10b8027016e 0x5f20e3c20502d2 0x5a405f831d053e) (w 0xfac09240bf840a 0x95c34586390cc6 0x124c2b3819704ea 0x13a447080a1026e))))))) (q (q (q (q (q (q (w 0x71c124816909ca 0x1ab20bec2050432 0x92c319422780d2 0x5f60e380bf02fa) (w 0x3ec36b85210f41 0x1ee411c889b01fa 0x5a40be80b9016e 0x2fc0e581c7040a)) (q (w 0x75c40b40bf838e 0x6e4390417d8776 0x85c01380b70f72 0xa520dcc2050d06) (w 0x10944bc820502d2 0x103403c87ce838f 0x11ac137813b111a 0x139428580a1038e))) (q (q (w 0x10944bc84e90992 0x1394213820502d2 0x25e44b3820502d2 0x6cc40d41c7884a) (w 0x25e40dc81c70397 0x2fc30e842502d2 0x56205fc015040a 0x1c3a0dcc6830662)) (q (w 0x14140dc41d78622 0x221427284d1010e 0xbdc0eb8979063a 0x5f4442897909d2) (w 0x160c2bd831d084a 0x37200ac015017e 0xe4c08282b10076 0x85c10486710e36)))) (q (q (q (w 0x228a01dc4b5063a 0x1484302813703ce 0x145c01d80b70e36 0x171c276866f091e) (w 0x139427482f7093e 0x6b40f3844c8077 0xc7414c84b707b2 0x177c24c851109de)) (q (w 0x85c05b8215004e 0x11a4376833e810f 0x2fe0ac84cd07a2 0x11a40f386ed0ead) (w 0x9f41ec83d7089a 0x1814158803f035a 0x2dc05f808700b6 0x81c10a8217004e))) (q (q (w 0xfe18e803b08e6 0x21e21583950911 0x314439838104b9 0x21c01f839310c2) (w 0xfe18e803b08e6 0x12942ef831b0575 0x85c05b8215004e 0x18141ec88a4804f)) (q (w 0x11ac10a802700b6 0x25ec1c7839508c2 0xfc216874705f6 0x6ec2f7403f863a) (w 0x118436a80c482fb 0xc7401f88f1042a 0x20bc1aa8298807f 0x64c2e385130cde))))) (q (q (q (q (w 0x10ac062846b0496 0xc7401f80d9085a 0x198c17d85c6835b 0x6b40de80c508d6) (w 0xbf418e803f01b2 0x16c158403f802a 0xe3c01340d98526 0x11cc10386e504da)) (q (w 0x1094442804b0076 0x1412013c31d01b2 0x221401381bd0652 0xbf418e84250096) (w 0xbfa013c015007e 0x5432b8027002a 0x1a62013c181002b 0xee03687c10092))) (q (q (w 0x26413a82690465 0xe4201fc26301e6 0xfc1b4834101de 0x1674316850904c6) (w 0x181413d803b0926 0xee013801500da 0x9e401fc2010db5 0x1a4c31c837f0b8e)) (q (w 0xc740b682bd0c0a 0x179c235806d06fa 0xfc33440498d3a 0x179c024838f04f2) (w 0xec235816d06fa 0xc7434e8027043a 0x5415e806d0c0a 0xe1c18782be804f)))) (q (q (q (w 0x153c3d083bd077e 0x148449d86d70a62 0x1b424b86c10c7a 0x189201dc20503de) (w 0x125c36080b70066 0x33c0ee403f80c2 0x8cc382808902f6 0x12613182750492)) (q (w 0x53c30983930f11 0x26439480c901e6 0x4dc2b3804903be 0x124c2cd8181007e) (w 0x54013862b0c66 0x1a4c2388724804f 0xb6c34e828d0dca 0x1b4302842512f6))) (q (q (w 0x81c0de85fe8113 0x2241c78669083e 0x10944bd888505b6 0x1b418e84290c0a) (w 0xbd2044c69d051a 0x1c3c0f985c7046e 0x10a434e83cd0fbe 0x9c044831d02da)) (q (w 0xb142e34089802a 0x18e412484310e0a 0x2641c582750cb2 0xf8c07982c703a6) (w 0x2662fc859b04c6 0x1c341c9827f049d 0x4dc2b380990c26 0xf342498633007e)))))) (q (q (q (q (q (w 0x540138089056a 0x2dc0198616804f 0xfe0838061092e 0x226173809f0c2d) (w 0x1434250832f0311 0x112423f84e90426 0x78429988c08133 0x540138088813f)) (q (w 0xaa044c585004f 0x17b414c844f081a 0xe4c285851309d2 0x1f043d0879f071e) (w 0xae235831d0596 0xc742ab87a50af9 0x8d427040cf8b06 0x4e402484c304a6))) (q (q (w 0x33c0c0856b0126 0x1b5424980870056 0xaf42bf808908d6 0x9c2c180150af6) (w 0x2240e8857c802b 0x9c2c1857b002a 0x9e0c881cc802b 0xae00180dd0e61)) (q (w 0x23c069863d0d95 0x24c409d4049840a 0x1b543f687ea810f 0x1acc0ba87c70672) (w 0xa3c069882d031a 0x40c1fe86ba8113 0x16741d1870b0192 0x31431e81d500aa)))) (q (q (q (w 0x33e22a859c80ab 0x15602a80dd861a 0x96408080950cc9 0xa2415582250562) (w 0x1c2c12f86270192 0x374102859d0746 0x5402a8015018a 0xa241ae40558c2a)) (q (w 0x1a7c14486e8812b 0xd84067830d02e6 0x18b430a81e50ad2 0x5ba02ac01500aa) (w 0x18f40ea80a906ca 0x1562067c46b0daa 0x2941d1801d001e 0x32425b870b124a))) (q (q (w 0x424081805b00c6 0xf12007c3611296 0xbec32c830d0716 0x1a5a031c46b085a) (w 0x1d0412486790376 0x33c10f800f016a 0x32007c3b106c2 0x17c09d400d82a6)) (q (w 0x13a40b784c90052 0x2a42dc81cd05da 0x22d4425405f88d6 0x894404812f0082) (w 0x2e405b80fb0d76 0x81423580a900be 0x97a06ec3b100bf 0x4ec1c586e30512))))) (q (q (q (q (w 0x13a42e384c90c72 0x1f3c13540ef8762 0x9c39b827b013a 0x1b5403180ef0496) (w 0xec400780dd08d6 0x9340b7400f86c2 0x5f2013c5bd05da 0x5f2031c00f019e)) (q (w 0xec4007806300be 0x1082007c055002a 0x18e1a0827b012a 0x6ba04ac1cd050d) (w 0x1aec112866d02c6 0x7bc04a80b701f6 0xa240ec4095840a 0x9ec21081770c42))) (q (q (w 0x1b408280b50682 0x324373870a819f 0x541b08647019e 0x9c2067c055001e) (w 0x1041c181890422 0x148c24d85290d6e 0x1b427284e90a16 0xdf436a8099016e)) (q (w 0x183206ec0b700da 0x125c08380b70066 0x2142077c06d00c2 0x180430641538daa) (w 0x3bc0f281530496 0x183c036846b013e 0x541d8800f019e 0x44c10d400f80aa)))) (q (q (q (w 0x6c431340558d02 0xec40e3840e819f 0x33e0078015019e 0xfca02ac1cb00a9) (w 0x71c2e3804b054e 0x1b543ef81cd0212 0x5ac15840ef88d6 0x1c3c32882e505d6)) (q (w 0x9bc206846b111a 0x41a089c0b7084a 0xfcc14982a7096e 0x188c12585c70096) (w 0x2e405b81c70226 0x1b5438787df01de 0xac0ac40ef88d6 0x130426784b10057))) (q (q (w 0xa4c09d82190986 0xfbc1f9832108ca 0x1f7c0e385c70096 0x9bc206846b0daa) (w 0x54e0e680ef084a 0xfcc1908293010d 0x188c12585c70096 0x54c05c80b70226)) (q (w 0x11ac36a80ef038e 0x1d42025c7df0e1e 0xd8422a8359061a 0x12c06740878746) (w 0x12e00780150762 0x171a02ac42500a9 0xdb404c40ef839a 0x3bc05c80b70226))))))))) (q (q (q (q (q (q (q (q (w 0xf3423586d5013e 0x216403687df0e1e 0x541d8804b019e 0x23c062400f801e) (w 0x23b424d404b801e 0x79426b40cf89b6 0x1c1c2208105019a 0x18b4025806d092e)) (q (w 0x12e00780150762 0x70c24581bd0b8d 0x154232845d042e 0x12c13384250b66) (w 0x222c33c404b801e 0xa1202ac0e70e0a 0x1b8c17d837d0e5e 0x3be235832100d2))) (q (q (w 0x1ec1cf855b0265 0xa2c04281fb0086 0x1b1c2b081970bc2 0x15412480ef0376) (w 0xec407385b5064a 0x10e01c808f039a 0x227c09d82c30dbd 0x33406784c509ca)) (q (w 0xb8c3838441020a 0xec4021806d092e 0xfcc2e34043839a 0xa3c0e687df0b6a) (w 0x5402580430112 0xc5c4354043801e 0x202409182b104ee 0x240c35d81c50202)))) (q (q (q (w 0x2e4069882d0092 0x12e06280e7016e 0xc1c48182590549 0x2dc05c80d3105a) (w 0x924495405581ce 0xa442f083510d6e 0x142c067803501a2 0x22603680b70172)) (q (w 0x3be25e810f082d 0x54435b85250305 0x11cc103888f0a1e 0x3bc02c81f1020e) (w 0x1314296813b0486 0x1540f285690112 0x2dc05c804b00da 0xec4316803901ce))) (q (q (w 0xe600780150086 0x1b8449d80fd0295 0xa3c21286f3052e 0x10c05c800f0072) (w 0x12602f80488073 0x12e36d86870a31 0x240c19280d106c9 0x12a02ac46b0daa)) (q (w 0x104c468405986fa 0x1c6c1b2851909ca 0x17e23586d500b6 0x17c1be825500b1) (w 0x39c235804900aa 0x81c29382708093 0x26402c80dd11ce 0x1b5407380b70172))))) (q (q (q (q (w 0x11ac036837d013e 0xf6c39f85ec80ab 0xdf402a840d0066 0x2e4024806d013e) (w 0xec4073846b016e 0x3c0218039002a 0x9fc0b580588093 0x11ac07386f30b3e)) (q (w 0x2dc01c8049051e 0x3e00780430172 0x18ca01cc661111d 0x1f6c00e4043801e) (w 0x32412b8131022a 0xe8c00f87310d16 0x2a42cd816f1112 0x11ac0e6862b05da))) (q (q (w 0xbca024c2fd0b72 0xd8422a85fd001a 0x166c1d18049016a 0x3c00a80430c56) (w 0x10e4848094801b 0x171c31c81bf0cc5 0x70413180f68093 0x28c016801c80ab)) (q (w 0x1ec170808504ea 0xa0c02a823303ee 0x46408a80490382 0xe8c13184eb026a) (w 0x166c2fc86330c56 0xb8c08280c90086 0x18cc03681cd092e 0x9242bb8624805b)))) (q (q (q (w 0xd841a0874104f6 0x54006802d016a 0x23c17e400d801e 0x4ec18c82ac805b) (w 0x1f2c264805580ce 0xfd423e812f04b2 0x20241a9817500b6 0x20b435d81c90246)) (q (w 0x18cc1d8820501a6 0xbf401680b70172 0x3c0068613002a 0x11242a284a8805b) (w 0x1c1c183815d1276 0xd2c13f851880b3 0x139419283470732 0xb8c08280cd019e))) (q (q (w 0x1640368441039a 0x57c3fa405f8c66 0x1ca40c582130422 0x1b41a3874b0732) (w 0x150a03dc46b016e 0x21dc25482dd11ce 0x16403680990092 0x1ec23580b70172)) (q (w 0x113c3e58788810b 0x2140a88033027a 0x2e4036807b03fa 0xec402f8033816e) (w 0x34309802d0c66 0x21a006c00f002a 0x4ec03481050192 0x13a42cd80a10992)))))) (q (q (q (q (q (w 0xec4102816909ca 0xb631985b5039a 0x9c4412405f85fa 0xf3c3cc87bb0422) (w 0x1c1433c862505ba 0xd043a0827b0492 0x18cc02f80b506c2 0x3c00a86130762)) (q (w 0xfcc331405f801a 0x9fc2da86ef0cd2 0x734147810d0b3e 0x1124240820280f7) (w 0x1754412804b08ce 0x146415d80b903fe 0x4342cf827f00f6 0x18cc025c5a7051e))) (q (q (w 0x3c00a83b100be 0xe8c185405f801a 0xf8c01685f90b36 0xb403d8612805b) (w 0x202c122402d8c66 0x3cc07a80ed0062 0x18c1a085f90b16 0x2d41f18361079a)) (q (w 0x12c309402d805a 0x17c31983b1005a 0x3600a800f001a 0xe8c1b0888705e5) (w 0x9242bc8015001f 0x342b5800d0b7a 0xaba016c00d0cae 0x8c23483890692)))) (q (q (q (w 0x91c29180010052 0x64c26d8665040a 0x121c11240318b7a 0xc4330818f07b6) (w 0xecc2de80a90326 0xb432a846b040a 0xb600685850b06 0x15f2007c249001d)) (q (w 0x3c39b405f801a 0x542c2857900be 0x342b5800d0b06 0xa43e581ea801f) (w 0x84c0c983e10ece 0x1cdc20687490496 0x1b5401680a900be 0x160c007858508d6))) (q (q (w 0xb60068655001a 0x9ba02fc00d0b09 0x342c184250cd6 0xb6016805f00c7) (w 0x19940e68185034d 0x1602042c909041a 0x120c19d80d51206 0x19e43418413029e)) (q (w 0x592043c46b040a 0x180404340898426 0x21607380850112 0xb42c183b10aea) (w 0x340078585002a 0x27c3e585da802b 0x11ac36a80ad06fa 0x92c300857c810f))))) (q (q (q (q (w 0x16140168583010e 0x3400a821d001e 0x187a006c05f00c6 0x3e0348109026e) (w 0x4b400f86c70039 0x15a430a859d01e2 0x19941768249001e 0x1e9a007c2050b7a)) (q (w 0x18544098509008e 0x5603480930c3e 0x4c00e83a704c9 0x1e3c078800900e6) (w 0x542b486150b3a 0x34316800f016a 0x8fc2ce40098bf6 0x3e21e849101c2))) (q (q (w 0xaba004c00d0012 0x2200ac10702e2 0x11435a40098376 0x7e31683050bf6) (w 0x95c0d4811f04e9 0x187c2fd882d0922 0x6ec31681ab003e 0x2102004c009001a)) (q (w 0x179200fc0fb0472 0x2c4367806d00c2 0x7c487402d82a2 0x10f42fd84f90076) (w 0x20c44a98151001a 0x167200fc00900da 0x1b3c0ad801f034a 0x1854004861f0c4e)))) (q (q (q (w 0x60410e8400803f 0xcaa00fc009003e 0x1e2201dc20501a6 0x3ec01c40458e62) (w 0x544016804501a2 0xe4c33f803b0c4e 0x6a016c06d087a 0x20c40ef859d0922)) (q (w 0x187c0c0821d0c4e 0x24036800d005a 0xfb2004c01f0c5a 0x1dd446c8433071e) (w 0x2fa00dc46b0596 0x1c1405c80b70772 0x81423585bd0d06 0xae431d401f8b72))) (q (q (w 0x9a016c51b0eb6 0x11a40168003016e 0x92c0c981a30a46 0x2742a3801b003e) (w 0x11ac05485b9040a 0x152405e80a0803f 0x16e400d863d0a8e 0x1da01cc46b0152)) (q (w 0xee06580fb0342 0xac43cf82eb11b1 0x153c080804104fe 0x4bc17b802702de) (w 0x1cc432586bb04b2 0x2a400f80390076 0x18642fa801f8b72 0x11ac00f403b88d6))))))) (q (q (q (q (q (q (w 0x10641b6829c803f 0x21dc22482590ede 0x17e0ea811c808f 0x2362013c661004d) (w 0xbac34882bb06da 0x9fc15882af07a6 0xb435d804108d2 0x2e405b80fb02de)) (q (w 0x17c09d8069004e 0x68c272854f0986 0x185c02382f709c2 0x11ac05485b9040a) (w 0x34004843d003e 0x9e40783d4803f 0x21dc2248147016e 0x92c10381cd089e))) (q (q (w 0x19e2016c46b0eea 0x72020c24d0836 0x3c425b80a500e6 0x4243308561006e) (w 0x16342f982270206 0x1e8446c40378bde 0xd403f40478a92 0x2e405b80470936)) (q (w 0x7041198037016a 0xb2c3ba802d0092 0x16342f9804108d6 0x3ac00e402d887a) (w 0x4dc2b080f100e6 0x17bc2f8858d005a 0x3421e803b003e 0xe200fc1bb0012)))) (q (q (q (w 0xb603681fd0086 0x254c01ac44f0091 0xde03681fd02a2 0x3421e802d0be6) (w 0xfa016c01f0012 0x7f401685f10086 0xb600f800900da 0x11ac3a588b10315)) (q (w 0xee16284488073 0x1b401c81fd0092 0xfc01b8616807f 0x2410e8037887a) (w 0x7e00f802d001a 0x46a016c00d018e 0xb401fc00d087a 0x124411f401f803e))) (q (q (w 0x11641668010805b 0x16c02a40118922 0x48c1cc87eb0992 0x11409784a107ea) (w 0x2e405b89030d76 0x16e4069882d0152 0x11ac1828043811e 0x5e40398120808f)) (q (w 0x95c06482a107f2 0x18e402284230ac2 0x6ac1c988110f4e 0x11c2fa85f10b1a) (w 0xd0c004800d087a 0x11ac0214045803e 0x122021c3b1087a 0x4a023c5b5039a))))) (q (q (q (q (w 0xccc193832d0106 0x6ac05a801105de 0xac202ac1a90922 0xc342b080690646) (w 0xd1c1c580110faa 0x12440d48055008e 0x10c2fa858d0356 0x24006843d008a)) (q (w 0xda021c1bb003e 0x11a01bc43d00b2 0x16403680390066 0x2402180370762) (w 0x26006843d003e 0x7e14a80a10d5d 0xaec3d082710779 0x7c05b893b0936))) (q (q (w 0x5a40ea87610ee2 0x7e10283cf0f6e 0x1c7c337833505a9 0xa5416082170cc2) (w 0x1fc43414033840a 0x192c12c87b902aa 0xcc05c80b701f6 0x5a41e7801f0f6e)) (q (w 0x187c0048627040a 0x3c006401f818a 0x92c088400f803e 0xce1028870803f) (w 0x11a401bc33d0405 0x157c12383cf0f6a 0x16e423580330e62 0x1a4201cc20502d2)))) (q (q (q (w 0xacc18a83b90c5e 0x1b5c07f802905f2 0x139401980a10072 0x7c2dc820502d2) (w 0x19641f28270803f 0x145c317873f0d22 0xabc159828d0632 0x3fc09d802905f2)) (q (w 0xe426480a10dae 0x5a40e684e909ca 0xdca01cc5b9040a 0x25e410582dd085e) (w 0xcc12588770892 0x5a42dc801f0072 0x364015401f840a 0x1e7c34883150832))) (q (q (w 0x134433186390b82 0x13a427285c7039e 0x17ca015c5b5039a 0x11ac0158229079e) (w 0x1c6c16481048057 0x8a427484e5039e 0xce058821908ca 0x11ac01981bb0055)) (q (w 0x734006843d003e 0xae00780090b6a 0x128431c82930249 0x23f2019c4e90b8e) (w 0xe618a82cb00ce 0x19641f9838f05c9 0x11ac01c84310cc6 0xdfc01382728087)))))) (q (q (q (q (q (w 0x81c22788770892 0x146436d8070804f 0x1043fc837f05ca 0xe405b80b904da) (w 0x10c013803308d6 0xe405b80b904da 0x7c015802788d6 0x3421e8009001e)) (q (w 0x2421e801f05fe 0xfa007c00d001e 0x3e006800f018e 0x1c6c14981270d6d) (w 0x7e272850d0942 0x1284015c2930d6d 0x7c27440338a1a 0x99c03d80c4803f))) (q (q (w 0x18fc21781b48073 0x169c1c9822310c6 0x12c062403f8b3e 0x3c1338039007e) (w 0x1a04282400f8012 0x1ca410d8207009a 0x21f201cc14f03de 0x524151850507ca)) (q (w 0x82405880af042e 0xf340828039096e 0xe6149806d02c2 0x171c0c583eb0cc5) (w 0xe40e682e30ea6 0x89c0368161079a 0x119444d8216807f 0x1060b3875d0ea6)))) (q (q (q (w 0x10602085a30b55 0x10e0a486810e51 0xedc02081cd0bb5 0x125c113803f0d3e) (w 0x5841e68043020a 0x11943ae403f80da 0x62a020c5ab042e 0x132c1f3813b012e)) (q (w 0x196c1ba850f08d2 0x8f444d81ef0ca2 0xa8c282842f040e 0x10401f803d092e) (w 0x41402183cd02c2 0x108434f82d300da 0x18bc39f40398072 0x14bc217839b056e))) (q (q (w 0x13a42e3848d0916 0x10401c824b08d6 0xf340b0803d007e 0x10f4021806d020a) (w 0xe60078009001a 0x49c03c84f303d1 0x12dc00a831f02ce 0x7c290820700fa)) (q (w 0xf3403681610d82 0x181c0944015856a 0x12243ad8468803f 0x7a40c583eb07d2) (w 0xa4c05e800b09de 0x58400f8473040e 0x2e03680b9016e 0x125427a81e902cd))))) (q (q (q (q (w 0x17fc35b85070a1e 0x2c34f83b71136 0x5409b801f040e 0x58405b80b9004e) (w 0xca005c3cd00da 0x1b430384e90d9e 0x103a00ac0b70172 0x2e1e6843d0016)) (q (w 0x150c24a850d0055 0x11242ff84a90a82 0x54103800b0496 0x58405b80b9087a) (w 0xfac3b4400b80da 0x143c27e84610d6e 0x6cc49d80bd042a 0x1ca42b681890ebe))) (q (q (w 0x2c0ce8149088e 0x1b40b083cd0172 0x3c004800d0072 0x12c4a0861e8017) (w 0x93c1c5830d0726 0x1a7c095893d05a6 0x24007800b051e 0x2e2c28009801a)) (q (w 0xacc2f3827d0459 0x3e18f846b11ca 0x11a41eb82f10531 0x15c1c4849b015e) (w 0x198409c831f001e 0x13242a7857d0036 0x13a417b84db0a26 0x73423580a90326)))) (q (q (q (w 0x16f4102843d0016 0x340dd85750cca 0x31c2bd40158012 0x242bc8015003f) (w 0x6dc3324015801a 0x6ec2ba80150b7a 0x222405340158012 0x3c01080570176)) (q (w 0x13242a7801b0272 0x9e27482f7095e 0x1124125838106ed 0x9c12c89790ede) (w 0x81400a843d0afa 0x15d4005846b0152 0x7c004800d0376 0x56004800d0af2))) (q (q (w 0x242ba85b90b09 0x5600a80278376 0x35c027813d02fd 0x13940a0800705d2) (w 0x7342de803102ae 0x1e23580a90cca 0x1e4c48280291039 0x2044346876f11f2)) (q (w 0x11ac05482050726 0x19641a282aa8057 0x108c18683d507b2 0x102c229845b0afa) (w 0x6ac38286830cf2 0x242c2800d0afe 0x5a018c205002a 0x7b400886d30102)))))))) (q (q (q (q (q (w 0x1244018824904ea 0x1c05a802b0af6 0x15fc0d5843d0ad6 0x5400681a90b0a) (w 0x16e400486570012 0x1e00485850cae 0x1aec1f5831501d1 0x4606d82af0566)) (q (w 0xc00080290046 0x11a401b84a0802b 0x91c1e787b70f6a 0x138427484b3002a) (w 0x20841028665039a 0x84008401588d6 0x1962001c0030052 0x11a41f383e9024a))) (q (q (w 0x81423580a70156 0x2ec00080028023 0x68c27484ad0022 0x7e411240019042) (w 0xe1028259089e 0xc27084b30001 0x1c0048821002a 0x15ec063800c8003)) (q (w 0x242bc80010023 0x2432a40018016 0xf3c10740018002 0x5e2dc8656802b) (w 0xfb2000c0270001 0xa3c13f810d090a 0x161432b80218b3e 0x5c00480070002)))) (q (q (q (w 0x19ea000c0090b0a 0x3a003c46b03ea 0x151c00d813900d6 0x242427084e90986) (w 0x1a3a007c151089e 0x5e235874b1162 0x544227800f0092 0x4006843d0afa)) (q (w 0x200dc0090016 0x6c008402385ce 0xc4c31c40118012 0x15ac184838b0cb2) (w 0xec2ba84a707c6 0x4006843d0046 0x242bc800b0022 0x242bc800d003e))) (q (q (w 0x129c0a2856a8023 0x8340c3857502b6 0x242bc80110016 0x130c028400b8002) (w 0xe143c984e1029a 0x1e8c1c988110076 0x6e004857c8023 0x6c0a880170069)) (q (w 0x10f400085850046 0x216a00bc009001a 0x61c104805d00ca 0x11f40cc81fd041a) (w 0x42c2846b002e 0xec27440178012 0x584334401b8f46 0x9fc059827300d6))))) (q (q (q (w 0x5442278202803f 0x9fc28b801b003e 0x6e147859f021a 0x7f4003806b0165) (w 0x43413f801b002a 0x5c00ac28f0b3e 0x24000800b0b0a 0x2482000c00d087a)) (q (w 0x4fc04540098702 0x2e23586d50c02 0x3642b84610da9 0x12e441e87871159) (w 0x6e04d8000802f 0x8ea00fc6290001 0x8e24885dd04c2 0x9e00d819b0b29))) (q (q (w 0x5e21280170035 0x6c316819b0c4d 0x9e01385968057 0x8c434882d10c5d) (w 0xbdc1d483a70012 0x9b412b825903c6 0x242410688370336 0x4071846b0036)) (w 0xc416f853a8063 0xc600080e301f2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1245237),(1,4611951761045529493525),(2,215419098289421144135301373970),(3,4612122915424696705069),(4,1837537373954220110),(5,4612194980717127966761),(6,563012079385419817),(7,20771459316585216471288390294276743192),(8,2535578529856446188540635015094296),(9,14631420108),(10,4612190478216341135401),(11,7969961775891730587701),(12,2535538912147710571716303238086702),(13,434216),(14,9798992004),(15,1008924524165201973),(16,563006584109064236),(17,1085491219751231641),(18,52),(19,126454440845365),(20,37936842579973),(21,126452159143989),(22,132506252402847),(23,10268876934),(24,4665489063922484913699914577797173),(29,4612190474915927203881),(55,7969709596305851031687),(58,648593671881523241),(66,2535581005736487865814137509847064),(70,123159664861280),(72,119861264629893),(96,87421241942161),(114,1040450275608043655),(139,123708816695429),(159,4612194980714175127593),(160,37783064393046868258955308),(161,122060220342422),(195,562979093499682854),(202,7969556449176353939497),(205,463926290647785513),(207,309511305987302251089151295506),(230,68723436593172),(237,27204041017110589860069415),(241,69521425955105634350522518),(262,562980193548214313),(277,563017030140936269),(280,119860593524789),(316,2535603291981925487562397982302249),(320,2535516618647980040922327681220612),(340,8389255176),(357,68725986926624),(359,1035946675980722329),(364,140752589643991),(379,224854020571180),(384,986407080079646870),(385,118761685901462),(454,53332421566486),(513,37782510954695309593600053),(540,15101100185),(551,68723436593188),(589,218254266122244),(591,213858904293420),(607,1002769214332031635590257934368),(612,3318049),(626,217707194990636),(628,222105241501740),(657,218259904036963),(682,1837518131426869265),(697,549493036447866899),(750,132506252411085),(752,846764150851944561),(755,8389255239),(756,309517956260018862351150596140),(766,1040455223477985487),(768,4612194980714644938793),(795,436896998114320454),(803,7969556451925133008937),(818,30240126828564),(820,3320765255823988736044),(826,7969961827575153287321),(827,1013430327178879126),(833,32989040255012),(838,51682885427219),(840,8389492828),(894,563012082606833700),(896,62126970707985),(918,391843407506776071),(937,4132331908230449299472),(951,6308716599),(958,22542538678277),(977,68725987008559),(982,68726725288027),(1020,563017029805056045),(1024,563012082607030308),(1047,68725987008574),(1048,454892702644117512),(1051,463904850171043881),(1056,558479892791304238),(1089,26391030702085),(1156,30240126918697),(1159,454896551404675113),(1167,2515169837068721618490681435766790),(1187,13429734148748914237484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2508504 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x95c0f183a30c2d 0x38c00d88370336 0x1862019c0310002 0x10f40188033005a) (w 0xac000802706c6 0xae00b859a804f 0x6c0cd80170c49 0x165a016c0270c5a)) (q (w 0xca015c0270056 0x191c3104017802e 0xac00b862b0036 0x41b18027005a) (w 0xd8c00082cf0b1a 0x210441840178002 0x14c3b78627121e 0x38c0a1810b0716))) (q (q (w 0xbc00d89090b3a 0x41b1801701ca 0x1654323800e804f 0xd8c1f1801b01f2) (w 0x9c10680170002 0x30403a40278036 0xae0858091003a 0xb607183010606)) (q (w 0x394017801b004e 0x9e0008363002e 0x16542ee86470b35 0xc0c2c986770462) (w 0x9c00083630036 0x12442cd40318b3a 0x1654009864705b2 0x7c00e85fd022e)))) (q (q (q (w 0x39400d803101be 0x9c0008363002e 0x394017802d0b3a 0x5c00d800106c6) (w 0x7614d86748027 0xaa009c0130b19 0xc0400e80e50186 0x38c00b801b06c6)) (q (w 0x411780010026 0x1a0c48f86648027 0xe4c3b7868d000a 0x81400080f90e5a) (w 0x4c30a801b1212 0xd9c01140058bf6 0x9244878626802f 0x1c042b4806f0bc2))) (q (q (w 0xd9c061843904f6 0x5c319801b0002 0x4c000808d0b3a 0xaca002c5fb000a) (w 0x1a4420e894705ae 0x12fa004c2a90012 0x2403581390596 0x127c17b84c90a82)) (q (w 0x407c803b09d2 0xc0e640098036 0x3a001c00101f2 0x407c80090336) (w 0x2600d8909041a 0x6c004800b0c19 0x179c20140098026 0x1df4110838d06a6))))) (q (q (q (q (w 0x1a34272819f0936 0x242441783930006 0x6c102872d041a 0x5c2c840098012) (w 0x1832005c0130002 0xd9c00586130c8e 0x400d8009011a 0x15543a9400b8026)) (q (w 0x19444182a90566 0x67c14083390052 0xbdc291857308d2 0x2424102800309ca) (w 0x6c106802108d6 0x62001c00101f2 0x113c0a084190bd2 0xc0a8890f032a))) (q (q (w 0xd9c10682050042 0x40098009011a 0xe005801b1212 0x83407c80210109) (w 0x2400180010036 0x76a001c0050016 0x1c0c387f906fe 0x407c80150022)) (q (w 0x8ac3d1846b0036 0x17bc000808d0726 0x1423580130006 0x1c00b858c800f) (w 0x1e00185f90002 0x19a2004c0030be5 0x11dc13c84630c6e 0x113c3d683dd04fa)))) (q (q (w 0x103409f86fd1002 0x23400481510c02 0x3400185ef0002 0x6c0098005000e) (w 0xd9c32385f28013 0x1400180070012 0x2001c01b0002 0x128003045e)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h33 h36 h44 h52 h53 h58 h59 h63 h64 h78 h80 h92 h96 h100 h106 h110 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u127 := (R u63 Z3211 63)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2508504 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1227,(R (R (R Z2697 u100 100) u114 114) u124 124),(R Z4088 u114 114)⟩,⟨(R u78 Z293 78),(R u36 Z1728 36),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u78 Z293 78)⟩,⟨Z576,(R u101 Z1988 101),Z3611,Z576⟩,⟨Z989,Z2343,Z3935,Z989⟩⟩,⟨⟨(R u1 Z37 1),Z1358,(R (R Z2804 u114 114) u126 126),(R Z4141 u114 114)⟩,⟨(R Z404 u80 80),(R Z1813 u100 100),Z3325,(R Z404 u80 80)⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R u36 Z2030 36),Z3689,(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨(R u21 Z1050 21),Z2413,Z3982,(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1470 u157 157),Z2863,(R u1 Z104 1)⟩,⟨(R u106 (R u78 Z492 78) 106),(R u101 Z1891 101),Z3469,(R u106 (R u78 Z492 78) 106)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u106 (R Z2165 u105 105) 106) u110 110),Z3810,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1129,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4010,Z1129⟩⟩,⟨⟨Z155,(R u96 Z1582 96),(R u57 Z2925 57),Z155⟩,⟨Z543,(R u101 Z1934 101),Z3517,Z543⟩,⟨Z943,(R u106 Z2250 106),Z3902,Z943⟩,⟨Z1189,(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4041 u90 90),Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u57 Z1245 57),(R u101 (R u85 Z2742 85) 101),(R Z4100 u126 126)⟩,⟨Z334,Z1765,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z334⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1999 101),Z3633,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R Z2355 u14 14) u42 42),(R Z3963 u15 15),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2813,Z4149⟩,⟨(R u1 Z414 1),(R u36 Z1831 36),Z3412,(R u1 Z414 1)⟩,⟨Z761,Z2046,Z3706,Z761⟩,⟨(R u85 Z1064 85),Z2426,Z3986,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1500,(R (R Z2882 u52 52) u184 184),(R u65 Z126 65)⟩,⟨Z512,(R u101 Z1896 101),Z3473,Z512⟩,⟨Z894,Z2185,Z3821,Z894⟩,⟨(R u21 Z1140 21),(R (R Z2485 u80 80) u110 110),Z4018,(R u21 Z1140 21)⟩⟩,⟨⟨(R u36 Z159 36),Z1596,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u36 Z159 36)⟩,⟨Z550,(R u37 Z1959 37),Z3524,Z550⟩,⟨Z954,(R (R Z2274 u100 100) u124 124),(R Z3916 u126 126),Z954⟩,⟨(R Z1206 u32 32),Z2610,(R Z4046 u90 90),(R Z1206 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1296,Z2766,Z4128⟩,⟨(R Z349 u69 69),(R u36 Z1774 36),(R u96 Z3310 96),(R Z349 u69 69)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z2017 36),Z3644,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u92 Z1024 92),Z2387,(R Z3971 u15 15),(R u92 Z1024 92)⟩⟩,⟨⟨(R u65 Z68 65),(R u96 (R u92 Z1437 92) 96),(R u63 Z2824 63),(R Z4159 u126 126)⟩,⟨(R Z429 u137 137),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3422,(R Z429 u137 137)⟩,⟨(R Z773 u80 80),Z2053,Z3749,(R Z773 u80 80)⟩,⟨(R u21 Z1077 21),Z2435,Z3999,(R u21 Z1077 21)⟩⟩,⟨⟨Z139,(R (R Z1524 u14 14) u32 32),Z2906,Z139⟩,⟨Z521,Z1905,Z3491,Z521⟩,⟨Z898,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3854,Z898⟩,⟨(R u21 Z1144 21),(R (R Z2511 u33 33) u53 53),(R Z4026 u114 114),(R u21 Z1144 21)⟩⟩,⟨⟨Z173,(R u96 (R u92 Z1645 92) 96),(R u63 (R u57 Z3117 57) 63),Z173⟩,⟨Z556,(R u37 Z1970 37),Z3548,Z556⟩,⟨Z962,(R u37 Z2284 37),Z3922,Z962⟩,⟨Z1218,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4056,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2770,Z4134⟩,⟨Z382,(R Z1791 u33 33),Z3319,Z382⟩,⟨(R u78 Z648 78),(R u36 Z2024 36),Z3665,(R u78 Z648 78)⟩,⟨(R u21 Z1044 21),(R u63 Z2399 63),(R Z3976 u15 15),(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1452 21),(R Z2856 u127 127),(R u1 Z91 1)⟩,⟨Z473,(R u37 Z1879 37),Z3428,Z473⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u57 Z2076 57),Z3765,(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨(R u21 Z1083 21),Z2450,Z4003,(R u21 Z1083 21)⟩⟩,⟨⟨Z149,(R u63 Z1566 63),Z2910,Z149⟩,⟨(R Z533 u15 15),(R u37 Z1910 37),Z3500,(R Z533 u15 15)⟩,⟨Z906,(R Z2218 u105 105),(R Z3897 u15 15),Z906⟩,⟨(R u85 Z1168 85),Z2560,(R Z4032 u126 126),(R u85 Z1168 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u101 (R u65 Z1698 65) 101),Z3178,(R u78 Z284 78)⟩,⟨Z565,(R Z1983 u167 167),Z3604,Z565⟩,⟨Z972,(R Z2299 u173 173),Z3930,Z972⟩,⟨(R u96 Z1223 96),(R Z2643 u113 113),Z4061,(R u96 Z1223 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u96 Z1228 96),(R (R Z2698 u100 100) u124 124),Z4090⟩,⟨(R Z296 u69 69),(R (R Z1737 u33 33) u42 42),(R u63 Z3225 63),(R Z296 u69 69)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z1995 101),Z3612,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z990,(R (R Z2351 u14 14) u42 42),Z3936,Z990⟩⟩,⟨⟨(R u1 Z38 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2806,(R Z4143 u114 114)⟩,⟨(R Z405 u80 80),(R Z1814 u100 100),Z3326,(R Z405 u80 80)⟩,⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z2031,Z3697,(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2415,(R Z3983 u90 90),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1475 85),Z2875,(R u65 Z115 65)⟩,⟨(R u106 (R u78 Z498 78) 106),(R u101 Z1892 101),Z3470,(R u106 (R u78 Z498 78) 106)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2170,Z3816,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1130 21),(R Z2482 u110 110),(R Z4013 u126 126),(R u21 Z1130 21)⟩⟩,⟨⟨(R u36 Z156 36),(R u96 Z1585 96),(R u57 Z2926 57),(R u36 Z156 36)⟩,⟨Z545,(R u101 Z1938 101),Z3519,Z545⟩,⟨Z944,(R u106 Z2253 106),Z3905,Z944⟩,⟨Z1195,Z2594,(R (R Z4042 u90 90) u114 114),Z1195⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u57 Z1248 57),Z2753,Z4124⟩,⟨Z335,(R u36 Z1770 36),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z335⟩,⟨(R Z613 u80 80),Z2009,Z3635,(R Z613 u80 80)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2382,(R (R Z3964 u15 15) u90 90),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1393 u89 89) u123 123),(R u63 Z2814 63),Z4150⟩,⟨(R u1 Z415 1),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3415,(R u1 Z415 1)⟩,⟨Z766,Z2047,Z3742,Z766⟩,⟨(R u85 Z1065 85),(R Z2429 u127 127),Z3992,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1507,(R (R (R Z2884 u52 52) u64 64) u184 184),(R u65 Z127 65)⟩,⟨Z515,(R u101 Z1898 101),Z3475,Z515⟩,⟨Z895,Z2188,Z3823,Z895⟩,⟨(R u21 Z1141 21),(R Z2486 u80 80),Z4021,(R u21 Z1141 21)⟩⟩,⟨⟨(R u36 Z160 36),(R u96 (R u92 Z1633 92) 96),(R u63 (R u57 Z3106 57) 63),(R u36 Z160 36)⟩,⟨Z551,(R u37 Z1960 37),Z3525,Z551⟩,⟨Z956,Z2276,(R Z3919 u15 15),Z956⟩,⟨(R u96 Z1213 96),Z2613,(R (R Z4048 u90 90) u126 126),(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1305,Z2767,Z4129⟩,⟨Z353,(R u36 Z1775 36),(R (R (R Z3311 u124 124) u126 126) u127 127),Z353⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z2019,Z3645,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u92 Z1033 92),(R u63 Z2388 63),(R Z3972 u15 15),(R u92 Z1033 92)⟩⟩,⟨⟨(R u65 Z71 65),(R (R u92 (R Z1444 u90 90) 92) u124 124),(R Z2829 u53 53),(R Z4163 u126 126)⟩,⟨(R (R Z455 u89 89) u105 105),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3424,(R (R Z455 u89 89) u105 105)⟩,⟨(R Z774 u80 80),Z2057,Z3752,(R Z774 u80 80)⟩,⟨(R u21 Z1078 21),Z2437,Z4000,(R u21 Z1078 21)⟩⟩,⟨⟨Z141,(R u96 (R u78 Z1529 78) 96),Z2907,Z141⟩,⟨Z522,(R u37 Z1906 37),Z3495,Z522⟩,⟨Z899,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3866,Z899⟩,⟨(R Z1154 u151 151),Z2547,Z4027,(R Z1154 u151 151)⟩⟩,⟨⟨Z179,(R u96 (R u92 Z1650 92) 96),(R u63 (R u57 Z3118 57) 63),Z179⟩,⟨Z557,(R u37 Z1971 37),Z3550,Z557⟩,⟨Z968,(R u37 Z2285 37),(R Z3923 u90 90),Z968⟩,⟨(R u96 Z1219 96),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z4057 u114 114),(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2771,Z4136⟩,⟨(R Z400 u80 80),Z1808,Z3321,(R Z400 u80 80)⟩,⟨(R u78 Z654 78),Z2025,Z3666,(R u78 Z654 78)⟩,⟨(R u21 Z1045 21),(R Z2404 u15 15),(R Z3977 u15 15),(R u21 Z1045 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1455 21),(R Z2858 u127 127),(R u1 Z92 1)⟩,⟨(R (R Z481 u14 14) u42 42),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3443,(R (R Z481 u14 14) u42 42)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u57 Z2080 57),Z3769,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u21 Z1085 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4004,(R u21 Z1085 21)⟩⟩,⟨⟨(R u36 Z150 36),(R u63 Z1571 63),Z2911,(R u36 Z150 36)⟩,⟨(R Z534 u15 15),(R u37 Z1911 37),Z3501,(R Z534 u15 15)⟩,⟨Z936,(R (R Z2219 u105 105) u123 123),Z3899,Z936⟩,⟨(R u85 Z1171 85),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z4034 u90 90),(R u85 Z1171 85)⟩⟩,⟨⟨(R u78 Z287 78),Z1712,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u78 Z287 78)⟩,⟨Z566,(R u101 Z1985 101),Z3606,Z566⟩,⟨Z980,(R u101 Z2317 101),Z3931,Z980⟩,⟨Z1224,(R (R Z2644 u113 113) u123 123),(R Z4063 u126 126),Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z1239 57),(R (R (R Z2699 u100 100) u114 114) u124 124),Z4094⟩,⟨Z331,(R u106 Z1756 106),(R u63 Z3227 63),Z331⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1997 101),Z3613,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z1001,(R (R Z2352 u14 14) u42 42),(R Z3938 u126 126),Z1001⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u63 Z2811 63),(R Z4144 u114 114)⟩,⟨Z406,(R u36 Z1819 36),Z3327,Z406⟩,⟨(R (R (R u78 Z721 78) u80 80) u110 110),Z2035,Z3701,(R (R (R u78 Z721 78) u80 80) u110 110)⟩,⟨(R u85 Z1061 85),Z2417,(R Z3984 u90 90),(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1481 85),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u65 Z116 65)⟩,⟨(R u106 Z500 106),(R u101 Z1894 101),Z3471,(R u106 Z500 106)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2181,Z3817,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1131 21),(R (R Z2483 u80 80) u110 110),(R Z4014 u126 126),(R u21 Z1131 21)⟩⟩,⟨⟨(R u36 Z157 36),(R u96 Z1587 96),(R u57 Z2927 57),(R u36 Z157 36)⟩,⟨Z547,(R Z1957 u110 110),Z3521,Z547⟩,⟨Z945,Z2256,Z3913,Z945⟩,⟨Z1201,Z2606,(R Z4043 u90 90),Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u57 Z1251 57),Z2764,(R Z4125 u114 114)⟩,⟨Z343,(R u36 Z1771 36),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z343⟩,⟨Z618,Z2011,Z3639,Z618⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2383,(R Z3965 u15 15),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z63 65),(R u96 (R u92 Z1425 92) 96),(R u63 Z2815 63),(R Z4152 u126 126)⟩,⟨(R u1 Z420 1),(R (R (R u36 Z1840 36) u44 44) u164 164),Z3417,(R u1 Z420 1)⟩,⟨(R Z771 u80 80),Z2051,Z3745,(R Z771 u80 80)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2432 u127 127),Z3997,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1518,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u65 Z129 65)⟩,⟨Z516,(R u101 Z1901 101),Z3488,Z516⟩,⟨Z896,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3824,Z896⟩,⟨(R u21 Z1142 21),(R (R Z2487 u80 80) u110 110),Z4024,(R u21 Z1142 21)⟩⟩,⟨⟨(R u36 Z161 36),(R u96 (R u92 Z1639 92) 96),(R u57 Z3111 57),(R u36 Z161 36)⟩,⟨Z554,(R u37 Z1961 37),Z3545,Z554⟩,⟨Z957,(R u37 Z2278 37),Z3920,Z957⟩,⟨(R u96 Z1216 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4052,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2768,(R Z4131 u126 126)⟩,⟨Z370,Z1782,Z3317,Z370⟩,⟨(R u78 Z645 78),(R u36 Z2022 36),Z3661,(R u78 Z645 78)⟩,⟨(R u92 Z1035 92),(R u63 Z2390 63),(R (R Z3973 u15 15) u114 114),(R u92 Z1035 92)⟩⟩,⟨⟨Z88,Z1447,Z2838,Z88⟩,⟨Z459,(R u37 Z1873 37),Z3425,Z459⟩,⟨(R Z775 u80 80),(R Z2059 u100 100),Z3755,(R Z775 u80 80)⟩,⟨(R u21 Z1080 21),Z2439,(R Z4001 u114 114),(R u21 Z1080 21)⟩⟩,⟨⟨Z146,(R u96 (R u78 Z1540 78) 96),Z2908,Z146⟩,⟨Z528,(R u37 Z1907 37),Z3496,Z528⟩,⟨Z901,Z2205,Z3868,Z901⟩,⟨(R u85 Z1157 85),Z2548,Z4029,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z190 u100 100),(R u96 (R Z1656 u80 80) 96),Z3166,(R Z190 u100 100)⟩,⟨Z558,(R u37 Z1972 37),Z3551,Z558⟩,⟨Z969,(R u37 Z2287 37),Z3924,Z969⟩,⟨Z1220,(R (R Z2641 u113 113) u123 123),Z4058,Z1220⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1341,(R Z2776 u53 53),Z4137⟩,⟨(R Z401 u80 80),Z1809,Z3322,(R Z401 u80 80)⟩,⟨(R Z670 u69 69),(R u36 Z2028 36),Z3668,(R Z670 u69 69)⟩,⟨(R u21 Z1046 21),Z2409,(R (R Z3979 u15 15) u126 126),(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1456 21),Z2859,(R u1 Z102 1)⟩,⟨(R (R Z484 u14 14) u42 42),(R u101 Z1889 101),Z3445,(R (R Z484 u14 14) u42 42)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u57 Z2083 57),Z3773,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1104 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4008,(R u85 Z1104 85)⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1574 u15 15) u32 32),(R u57 Z2923 57),(R u36 Z151 36)⟩,⟨(R Z538 u15 15),(R u37 Z1913 37),Z3505,(R Z538 u15 15)⟩,⟨Z941,(R (R Z2220 u105 105) u123 123),Z3900,Z941⟩,⟨Z1180,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z4037 u90 90),Z1180⟩⟩,⟨⟨(R u78 Z288 78),(R u36 Z1724 36),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u78 Z288 78)⟩,⟨Z567,(R u101 Z1986 101),Z3608,Z567⟩,⟨Z982,(R (R (R Z2325 u105 105) u110 110) u125 125),(R Z3932 u114 114),Z982⟩,⟨(R u96 Z1225 96),(R (R Z2646 u113 113) u123 123),Z4084,(R u96 Z1225 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1242 57),(R u101 (R u85 Z2736 85) 101),Z4096⟩,⟨Z333,(R (R Z1761 u100 100) u114 114),(R u63 Z3231 63),Z333⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z1998 101),Z3632,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R Z2354 u14 14) u42 42),(R Z3962 u15 15),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2812,(R (R Z4146 u114 114) u126 126)⟩,⟨(R u1 Z408 1),(R u36 Z1825 36),Z3328,(R u1 Z408 1)⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),Z2045,Z3703,(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨(R u85 Z1062 85),Z2421,Z3985,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1496 u89 89) u125 125),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u65 Z118 65)⟩,⟨(R u106 (R u78 Z503 78) 106),(R u101 Z1895 101),Z3472,(R u106 (R u78 Z503 78) 106)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2183,Z3820,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1133 21),(R (R Z2484 u80 80) u110 110),(R Z4017 u90 90),(R u21 Z1133 21)⟩⟩,⟨⟨Z158,Z1591,(R u57 Z2928 57),Z158⟩,⟨Z548,Z1958,Z3522,Z548⟩,⟨Z946,(R u106 Z2262 106),Z3914,Z946⟩,⟨(R Z1203 u32 32),Z2607,(R Z4045 u90 90),(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1293,Z2765,Z4126⟩,⟨Z346,(R u36 Z1773 36),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z346⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u36 Z2016 36),Z3641,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨Z1022,(R u63 Z2385 63),(R Z3968 u15 15),Z1022⟩⟩,⟨⟨(R u65 Z65 65),(R u96 (R u92 Z1426 92) 96),(R u63 Z2823 63),Z4155⟩,⟨(R u1 Z421 1),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3418,(R u1 Z421 1)⟩,⟨(R Z772 u80 80),Z2052,Z3747,(R Z772 u80 80)⟩,⟨Z1076,(R Z2434 u127 127),Z3998,Z1076⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1521 u14 14) u32 32),Z2902,(R u65 Z130 65)⟩,⟨Z520,(R u101 (R Z1904 u69 69) 101),Z3489,Z520⟩,⟨Z897,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3825,Z897⟩,⟨(R u21 Z1143 21),(R u57 Z2490 57),Z4025,(R u21 Z1143 21)⟩⟩,⟨⟨Z172,(R u96 (R u92 Z1643 92) 96),(R u57 Z3112 57),Z172⟩,⟨Z555,(R u37 Z1969 37),Z3546,Z555⟩,⟨Z959,(R u37 Z2281 37),Z3921,Z959⟩,⟨(R u96 Z1217 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4055,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2769,(R Z4133 u114 114)⟩,⟨Z373,Z1785,Z3318,Z373⟩,⟨(R u78 Z647 78),(R u36 Z2023 36),Z3663,(R u78 Z647 78)⟩,⟨Z1038,(R u63 Z2394 63),(R Z3974 u15 15),Z1038⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1449 21),Z2839,(R u1 Z90 1)⟩,⟨Z462,(R u37 Z1875 37),Z3427,Z462⟩,⟨Z795,(R Z2060 u100 100),Z3756,Z795⟩,⟨(R u21 Z1081 21),Z2444,(R Z4002 u114 114),(R u21 Z1081 21)⟩⟩,⟨⟨(R u36 Z148 36),Z1553,Z2909,(R u36 Z148 36)⟩,⟨Z532,(R u37 Z1908 37),Z3498,Z532⟩,⟨Z903,(R (R Z2217 u105 105) u123 123),Z3895,Z903⟩,⟨(R u85 Z1167 85),Z2551,Z4030,(R u85 Z1167 85)⟩⟩,⟨⟨(R Z191 u100 100),(R u101 (R u65 Z1692 65) 101),Z3168,(R Z191 u100 100)⟩,⟨Z562,(R u37 Z1974 37),Z3598,Z562⟩,⟨Z971,(R u37 Z2291 37),Z3927,Z971⟩,⟨(R u96 Z1222 96),(R (R Z2642 u113 113) u123 123),Z4060,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨Z35,Z1352,(R Z2778 u53 53),(R Z4139 u126 126)⟩,⟨(R Z403 u80 80),Z1811,Z3323,(R Z403 u80 80)⟩,⟨(R u78 Z705 78),(R u36 Z2029 36),Z3670,(R u78 Z705 78)⟩,⟨(R u21 Z1049 21),Z2412,Z3981,(R u21 Z1049 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1458 21),Z2862,(R u1 Z103 1)⟩,⟨(R u106 Z489 106),(R u101 Z1890 101),Z3447,(R u106 Z489 106)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2086 u33 33) u42 42),Z3774,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1106 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4009,(R u85 Z1106 85)⟩⟩,⟨⟨(R u36 Z154 36),(R u96 Z1580 96),(R u57 Z2924 57),(R u36 Z154 36)⟩,⟨Z542,(R u101 Z1932 101),Z3506,Z542⟩,⟨Z942,(R (R Z2222 u105 105) u123 123),(R Z3901 u90 90),Z942⟩,⟨Z1182,(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z4040 u90 90),Z1182⟩⟩,⟨⟨(R u78 Z290 78),(R u36 Z1725 36),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u78 Z290 78)⟩,⟨Z570,(R u101 Z1987 101),Z3610,Z570⟩,⟨Z983,Z2332,Z3933,Z983⟩,⟨(R u96 Z1226 96),Z2680,Z4086,(R u96 Z1226 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
