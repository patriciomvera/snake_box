import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2752600 : Store4 := (node (node (node (node (node (lf 57349) (lf 1433773) (lf 6510223377) (lf 3195163)) (node (lf 9731956871) (lf 3959873587) (lf 1810525) (lf 15771762704)) (node (lf 14429905047) (lf 4094074925) (lf 1062977070777794724) (lf 13087719478)) (node (lf 88253503491431971867082756) (lf 963883583311200390) (lf 67076786634802) (lf 88253503491431971867082756))) (node (node (lf 1597587) (lf 7315365933) (lf 8043744303020015894674) (lf 3244331)) (node (lf 1543675923) (lf 32988905898004) (lf 6241755165) (lf 16643981340)) (node (lf 972878685320429704) (lf 1564859) (lf 1071984270166769830) (lf 15435874371)) (node (lf 25841275035655) (lf 1679555) (lf 1153058409375531192) (lf 25841275035655))) (node (node (lf 13221798021) (lf 7449600047) (lf 51682885648406) (lf 3293515)) (node (lf 29139004465157) (lf 855785096552530086) (lf 53332622934096) (lf 15301640227)) (node (lf 104464343318678) (lf 680003) (lf 1925347) (lf 126458199326806)) (node (lf 127005875364007) (lf 14832771277) (lf 16846282943) (lf 127005875364007))) (node (node (lf 13356032135) (lf 3288703017) (lf 16711885015) (lf 3252619)) (node (lf 47832446984199) (lf 4094124083) (lf 6913040483) (lf 126455112319016)) (node (lf 319523) (lf 125907840311429) (lf 16040911023) (lf 16643981419)) (node (lf 101716168335497) (lf 16040730831) (lf 3318163) (lf 101716168335497)))) (node (node (node (lf 548871) (lf 1433763) (lf 114912791199888) (lf 3195173)) (node (lf 11745222791) (lf 12550840499) (lf 6241869909) (lf 11274616860)) (node (lf 12416376969) (lf 499757) (lf 60480052543526) (lf 125356540198966)) (node (lf 95119098552453) (lf 4765294601) (lf 1859795) (lf 95119098552453))) (node (node (lf 2483101701) (lf 15906250925) (lf 50583239802900) (lf 3227955)) (node (lf 10134659219) (lf 828761849185206420) (lf 1008927827197329612) (lf 12080930868)) (node (lf 12550627475) (lf 4228358177) (lf 136904835915945) (lf 1925315)) (node (lf 56627600613383) (lf 1794255) (lf 2056411) (lf 56627600613383))) (node (node (lf 2617319431) (lf 12819226791) (lf 119311441649815) (lf 3211615)) (node (lf 10182836931262867980292) (lf 855784546461073558) (lf 123709890961617) (lf 1925155)) (node (lf 1318945) (lf 1728707) (lf 7315693645) (lf 125359358771296)) (node (lf 8486322024707362447522) (lf 15906480325) (lf 17181819070) (lf 8486322024707362447522))) (node (node (lf 1140924421) (lf 3288670225) (lf 16711950553) (lf 9663963152)) (node (lf 12282159251) (lf 12819341499) (lf 59930162520133) (lf 100067638165556)) (node (lf 1368227) (lf 1026937276495052932) (lf 7449747505) (lf 1368227)) (node (lf 6789194545579406164104) (lf 16040714383) (lf 3211529) (lf 6789194545579406164104)))) (node (node (node (lf 1106053) (lf 1925307) (lf 5704933395) (lf 3326245)) (node (lf 1187857) (lf 6863008549520194945170) (lf 6510321749) (lf 1597468)) (node (lf 14563942549) (lf 4094009373) (lf 131407277777095) (lf 136351656640566)) (node (lf 125905424130181) (lf 5369282568) (lf 2039929) (lf 125905424130181))) (node (node (lf 4630814725) (lf 12684992653) (lf 990910679573217476) (lf 3350935)) (node (lf 14161207443) (lf 34638307680295) (lf 53332690001999) (lf 1335363)) (node (lf 51129505521685) (lf 4161241136) (lf 136355080093864) (lf 123159530176596)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 7315628093) (lf 88859811084653856798556166))) (node (node (lf 4765048839) (lf 16040583343) (lf 972895731106496662) (lf 3318163)) (node (lf 117110136283283) (lf 12416639145) (lf 141302345474209) (lf 98967321215016)) (node (lf 6509830161) (lf 6778626117) (lf 7315693613) (lf 136354475212896)) (node (lf 26940786663461) (lf 1695823) (lf 3162371) (lf 26940786663461))) (node (node (lf 9731907719) (lf 97318524493969) (lf 8255152219) (lf 100065222246416)) (node (lf 1761431) (lf 12550824091) (lf 59380406698020) (lf 117659824472116)) (node (lf 29140078370853) (lf 6912925767) (lf 7382630448) (lf 29140078370853)) (node (lf 8560118009301034123400) (lf 663631) (lf 3277077) (lf 8560118009301034123400)))) (node (node (node (lf 1204359) (lf 4094042157) (lf 14698586323) (lf 3309863)) (node (lf 7674638247921714299016) (lf 33538661720085) (lf 6510321693) (lf 15301640220)) (node (lf 828750302433935496) (lf 4228309039) (lf 131407143297191) (lf 14362894422)) (node (lf 6641602578041397330052) (lf 647235) (lf 140754200363224) (lf 6641602578041397330052))) (node (node (lf 11074117765) (lf 4228259887) (lf 990910679573102740) (lf 3342661)) (node (lf 1220629) (lf 34088551858198) (lf 1843297) (lf 14362001443)) (node (lf 10403111055) (lf 4026925088) (lf 876643) (lf 15772319828)) (node (lf 127005338443943) (lf 6241755205) (lf 7248511036) (lf 127005338443943))) (node (node (lf 11208351879) (lf 3288719401) (lf 136903762043093) (lf 3309923)) (node (lf 117110136283269) (lf 136901614280873) (lf 1013430876934635680) (lf 116559507521576)) (node (lf 15100813457) (lf 55531042086981) (lf 7449927759) (lf 136354743648356)) (node (lf 22542538801160) (lf 6375989319) (lf 3227907) (lf 22542538801160))) (node (node (lf 11342520453) (lf 1466419) (lf 16846135515) (lf 117657408552976)) (node (lf 14429642899) (lf 4094124061) (lf 1062977070778040516) (lf 12080472116)) (node (lf 55528088969221) (lf 127008023109831) (lf 1007667) (lf 55528088969221)) (node (lf 876589) (lf 53331750395921) (lf 3227927) (lf 876589))))) (node (node (node (node (lf 548869) (lf 1417379) (lf 123709085573265) (lf 3211553)) (node (lf 113809185431687) (lf 3691405331) (lf 53332555817045) (lf 136349106503696)) (node (lf 118209782145159) (lf 4094074909) (lf 1892455) (lf 116560447045686)) (node (lf 88255274378863047984037892) (lf 1035941177349128326) (lf 2056419) (lf 88255274378863047984037892))) (node (node (lf 873787397950718084) (lf 11879686309) (lf 1744981) (lf 3260715)) (node (lf 3422724115) (lf 103915996995749) (lf 105180088500219139439820828) (lf 11274616867)) (node (lf 972878685320413320) (lf 12819292335) (lf 1071983720075411622) (lf 15436636262)) (node (lf 56628003282983) (lf 1794253) (lf 2056315) (lf 56628003282983))) (node (node (lf 7231862348606289805445) (lf 11879702695) (lf 47834259308566) (lf 3342667)) (node (lf 46731190509573) (lf 855785096552530070) (lf 53332622934048) (lf 15302156388)) (node (lf 104464343318670) (lf 811075) (lf 2056427) (lf 14362173526)) (node (lf 127005338427527) (lf 15906513101) (lf 17181917422) (lf 127005338427527))) (node (node (lf 7305658333200028598407) (lf 3288702993) (lf 136904298930389) (lf 3187075)) (node (lf 1252030384766599174) (lf 4228341811) (lf 106993846205060452603936802) (lf 11275165736)) (node (lf 417827) (lf 125908377182341) (lf 1076488969238724782) (lf 16644923512)) (node (lf 128104447402121) (lf 14027448463) (lf 3326211) (lf 128104447402121)))) (node (node (node (lf 286739) (lf 1532079) (lf 1728595) (lf 3227941)) (node (lf 13892706439) (lf 12148170899) (lf 51133398294557) (lf 12080021532)) (node (lf 14563860617) (lf 499741) (lf 56631426072614) (lf 126456051843126)) (node (lf 125905692598437) (lf 5436399625) (lf 1859763) (lf 125905692598437))) (node (node (lf 4630585349) (lf 12684992677) (lf 46734747664404) (lf 3277107)) (node (lf 14161191059) (lf 846776247694688404) (lf 123160135155916) (lf 12214255651)) (node (lf 14698111123) (lf 4228259873) (lf 136904835899561) (lf 16643981379)) (node (lf 56628540203047) (lf 1925327) (lf 2056379) (lf 56628540203047))) (node (node (lf 4764803079) (lf 11745419407) (lf 118211661586583) (lf 3244383)) (node (lf 10182981046450943836164) (lf 101717107974313) (lf 141302345474265) (lf 1335403)) (node (lf 2214830097) (lf 1859779) (lf 893005) (lf 126458870415456)) (node (lf 8486285992611741450374) (lf 13758931085) (lf 16779165886) (lf 8486285992611741450374))) (node (node (lf 2751537157) (lf 401449) (lf 1117015867454570708) (lf 10939924496)) (node (lf 14429642899) (lf 12685107355) (lf 59930162520101) (lf 12080144436)) (node (lf 1466531) (lf 1630279) (lf 7315529777) (lf 1466531)) (node (lf 8560118009301034123428) (lf 1071971074416623758) (lf 3293449) (lf 8560118009301034123428)))) (node (node (node (lf 1204357) (lf 1053944579064430754) (lf 6107619411) (lf 3211559)) (node (lf 114908697059465) (lf 1482805) (lf 53332555767837) (lf 14227767324)) (node (lf 12416360585) (lf 12685099180) (lf 131407277777063) (lf 14227767363)) (node (lf 125906229502117) (lf 5369266184) (lf 141303956185305) (lf 125906229502117))) (node (node (lf 10000343173) (lf 15906349229) (lf 990910679573217428) (lf 3178821)) (node (lf 12013756563) (lf 30239992635415) (lf 12913153249393756520526) (lf 1597603)) (node (lf 51131384602653) (lf 4161241120) (lf 1925227) (lf 125358553464916)) (node (lf 88859811120685952352403462) (lf 5436448837) (lf 8188166236) (lf 88859811120685952352403462))) (node (node (lf 10134560903) (lf 16040452239) (lf 118761685827734) (lf 3342687)) (node (lf 12147925125) (lf 136901614297257) (lf 141302345441489) (lf 100066832859176)) (node (lf 1297089471455658000) (lf 6778691653) (lf 130307497500845) (lf 126459138850916)) (node (lf 22542605918217) (lf 5436465223) (lf 3187075) (lf 22542605918217))) (node (node (lf 92918464454791) (lf 97318390276241) (lf 6376087635) (lf 9664225296)) (node (lf 12282159239) (lf 16845856923) (lf 55531914428452) (lf 123157382692916)) (node (lf 55528357437477) (lf 5839052807) (lf 7248412720) (lf 55528357437477)) (node (lf 8560118009301034107016) (lf 6510223439) (lf 3293461) (lf 8560118009301034107016)))) (node (node (node (lf 1335431) (lf 7315267629) (lf 14295916691) (lf 3326247)) (node (lf 7674638256168252850312) (lf 32988906012708) (lf 6241820749) (lf 15435874332)) (node (lf 972865490509791368) (lf 1432179320012849198) (lf 1071984270166999238) (lf 15033172035)) (node (lf 8412490009117514285188) (lf 745539) (lf 140754200363192) (lf 8412490009117514285188))) (node (node (lf 13221601413) (lf 7449485359) (lf 1761367) (lf 3162443)) (node (lf 29139004465171) (lf 30239925518358) (lf 53332690051153) (lf 14362632278)) (node (lf 12819030159) (lf 1597507) (lf 1007723) (lf 136353669906516)) (node (lf 100616656707719) (lf 7315497029) (lf 17249034479) (lf 100616656707719))) (node (node (lf 13355835527) (lf 401455) (lf 14564384981) (lf 3342691)) (node (lf 954862087049461892) (lf 16711622837) (lf 1153045214430691488) (lf 117659019165736)) (node (lf 15100813457) (lf 55531042021381) (lf 7449927727) (lf 15435915366)) (node (lf 26391030841352) (lf 7449731143) (lf 3252619) (lf 26391030841352))) (node (node (lf 11342585993) (lf 3691421747) (lf 14832853147) (lf 123154966773776)) (node (lf 118209782145171) (lf 499771) (lf 1062977070778040484) (lf 15772057652)) (node (lf 29140078338053) (lf 118211393151111) (lf 811091) (lf 29140078338053)) (node (lf 483375) (lf 794705) (lf 3277079) (lf 483375))))) (node (node (node (node (lf 155655) (lf 1532077) (lf 123709085556881) (lf 3244321)) (node (lf 11745239183) (lf 92484965266054652776169490) (lf 6510321755) (lf 286748)) (node (lf 12416376981) (lf 499765) (lf 56631493189671) (lf 117659958689846)) (node (lf 88255274414894044026257412) (lf 1035945575395639430) (lf 2056403) (lf 88255274414894044026257412))) (node (node (lf 1089541) (lf 12685025453) (lf 51132995510293) (lf 3309867)) (node (lf 3422740499) (lf 846777897163571364) (lf 123709890978005) (lf 11275624488)) (node (lf 1269787) (lf 1564855) (lf 136904835916005) (lf 1925187)) (node (lf 30239321546759) (lf 1925325) (lf 1007707) (lf 30239321546759))) (node (node (lf 1105927) (lf 12819243183) (lf 51682885550102) (lf 3178845)) (node (lf 46732801187861) (lf 828762948696850582) (lf 53332622835744) (lf 15435874339)) (node (lf 104464343285902) (lf 1614019) (lf 1941613) (lf 15772336214)) (node (lf 127005875298439) (lf 14027432077) (lf 140754267521214) (lf 127005875298439))) (node (node (lf 1122313) (lf 401453) (lf 15101272277) (lf 3219847)) (node (lf 1252047976952643590) (lf 8254906427) (lf 15504023779) (lf 15771959336)) (node (lf 811043) (lf 954875284410613892) (lf 7449976913) (lf 811043)) (node (lf 128104447385737) (lf 16040714439) (lf 3350935) (lf 128104447385737)))) (node (node (node (lf 548883) (lf 1925295) (lf 5839167571) (lf 3260709)) (node (lf 13892968591) (lf 12550856883) (lf 6241869853) (lf 12214255644)) (node (lf 14564139159) (lf 4094074925) (lf 60480052314150) (lf 12214689846)) (node (lf 99517145063557) (lf 5369282628) (lf 1728691) (lf 99517145063557))) (node (node (lf 2483200005) (lf 11611185293) (lf 50583239688212) (lf 3309875)) (node (lf 10403111059) (lf 846777897163456660) (lf 121510666338508) (lf 12215148598)) (node (lf 119859250946194) (lf 4094042145) (lf 136355080093924) (lf 16644595832)) (node (lf 56628540137479) (lf 1794243) (lf 8255283293) (lf 56628540137479))) (node (node (lf 2617434119) (lf 16040452263) (lf 118761685926086) (lf 3277151)) (node (lf 12147925139) (lf 12416639157) (lf 141302345474257) (lf 1925283)) (node (lf 53328528777233) (lf 1613893) (lf 892973) (lf 15033262176)) (node (lf 8486322024707295297670) (lf 15906611405) (lf 17249018081) (lf 8486322024707295297670))) (node (node (lf 2751602697) (lf 3288670225) (lf 1794139) (lf 92368640737296)) (node (lf 1237127) (lf 16845873339) (lf 59930162274341) (lf 13087703092)) (node (lf 1859747) (lf 5839118407) (lf 7382859856) (lf 1859747)) (node (lf 8560081976655523119240) (lf 1712209) (lf 3178773) (lf 8560081976655523119240)))) (node (node (node (lf 1335429) (lf 1417261) (lf 5839151123) (lf 3227943)) (node (lf 6493974569610265067656) (lf 33538661834773) (lf 6510321741) (lf 14362001436)) (node (lf 14564139157) (lf 1564735) (lf 128108608413863) (lf 14228676692)) (node (lf 125905692565637) (lf 647245) (lf 141303956185273) (lf 125905692565637))) (node (node (lf 11074084997) (lf 15906218125) (lf 972894631594852500) (lf 3227973)) (node (lf 14161240211) (lf 34638307581975) (lf 1576312652513886286) (lf 14227767331)) (node (lf 51131384569877) (lf 34088887386144) (lf 893035) (lf 126458065109076)) (node (lf 100617059377319) (lf 6241787981) (lf 8188166204) (lf 100617059377319))) (node (node (lf 11208302727) (lf 1450033) (lf 118211594469526) (lf 3162467)) (node (lf 14295408773) (lf 16711622839) (lf 141302345441441) (lf 11274838056)) (node (lf 1319057) (lf 5704818693) (lf 130307833036972) (lf 15301697636)) (node (lf 26940786647049) (lf 6376005711) (lf 3195139) (lf 26940786647049))) (node (node (lf 11342520455) (lf 97318457409704) (lf 8255168603) (lf 13087408144)) (node (lf 14429642887) (lf 1548349) (lf 59380406452260) (lf 125356405981236)) (node (lf 29139809902597) (lf 56630687948871) (lf 1007715) (lf 29139809902597)) (node (lf 385069) (lf 6510223437) (lf 3326229) (lf 385069)))) (node (node (node (lf 1597575) (lf 4094009381) (lf 14698602707) (lf 3162411)) (node (lf 7674638256168252833928) (lf 32988906012692) (lf 51132995575837) (lf 876572)) (node (lf 972878685320429716) (lf 12819325111) (lf 1071984270166999206) (lf 15033983072)) (node (lf 1368103) (lf 12175328519692063703106) (lf 140754200232120) (lf 1368103))) (node (node (lf 11074183301) (lf 4228243495) (lf 52232641470535) (lf 3195211)) (node (lf 46731190509587) (lf 34088551759894) (lf 53332690051105) (lf 15033172003)) (node (lf 855771900466610318) (lf 565315) (lf 1941739) (lf 123159664394326)) (node (lf 127005875314855) (lf 7315628109) (lf 17249034431) (lf 127005875314855))) (node (node (lf 11208417415) (lf 3288719377) (lf 136904298930391) (lf 3285391)) (node (lf 1237015) (lf 16711622825) (lf 1153045214162190496) (lf 123156577386536)) (node (lf 1335331) (lf 97926681115943859833552900) (lf 13503516619794991923246) (lf 15772467302)) (node (lf 26391030824968) (lf 7449862223) (lf 3260675) (lf 26391030824968))) (node (node (lf 756683911430455428) (lf 3959857203) (lf 14698569883) (lf 125353990062096)) (node (lf 12282159239) (lf 4094124085) (lf 1044961022799544484) (lf 136351522422836)) (node (lf 55528894341157) (lf 127008023044231) (lf 811059) (lf 55528894341157)) (node (lf 876603) (lf 6510223377) (lf 3293463) (lf 876603))))) (node (node (node (node (lf 286727) (lf 1925293) (lf 123159329751244) (lf 3178789)) (node (lf 13892722831) (lf 12282405043) (lf 53332555816989) (lf 1335324)) (node (lf 10805764233) (lf 4094009373) (lf 60480052543558) (lf 123157516910646)) (node (lf 99517413531813) (lf 5436399685) (lf 2056371) (lf 99517413531813))) (node (node (lf 1409359877) (lf 11879686285) (lf 50583239802948) (lf 3326251)) (node (lf 3025491222364862709779) (lf 846777897163571348) (lf 123709890928845) (lf 12080021539)) (node (lf 1270064574820999186) (lf 1564847) (lf 128108608659625) (lf 1597547)) (node (lf 56628540153895) (lf 1695939) (lf 1007675) (lf 56628540153895))) (node (node (lf 1543577607) (lf 16040468655) (lf 119311441748119) (lf 3342685)) (node (lf 46732801122309) (lf 855785096552431766) (lf 53332488618016) (lf 15436374118)) (node (lf 104463940632718) (lf 1630403) (lf 893029) (lf 136353804124246)) (node (lf 6715398561535624495238) (lf 14832738501) (lf 17181917374) (lf 6715398561535624495238))) (node (node (lf 2751537159) (lf 3288702993) (lf 16711885013) (lf 9663905808)) (node (lf 1237139) (lf 4501284810151336230938) (lf 1876069) (lf 136350717116456)) (node (lf 1351843) (lf 1026932878448541828) (lf 7449976881) (lf 1351843)) (node (lf 128105521160329) (lf 13893165199) (lf 3178761) (lf 128105521160329)))) (node (node (node (lf 9518817198302440767492) (lf 1532067) (lf 6107603027) (lf 3309861)) (node (lf 927837190414786694) (lf 12282388627) (lf 53332555767885) (lf 548892)) (node (lf 12416458901) (lf 4094074909) (lf 495452590436827174) (lf 15772074038)) (node (lf 125906229469349) (lf 4698177544) (lf 137454121795762) (lf 125906229469349))) (node (node (lf 4630683653) (lf 15906218149) (lf 121510330671253) (lf 3277119)) (node (lf 12013723795) (lf 1499191) (lf 53332690034775) (lf 1597475)) (node (lf 33537319477269) (lf 34088887386144) (lf 128108541542568) (lf 117661971955796)) (node (lf 88858040197222780681601030) (lf 1053962173398220994) (lf 8255152189) (lf 88858040197222780681601030))) (node (node (lf 4764917767) (lf 12819226767) (lf 118761685926038) (lf 3293535)) (node (lf 14295408787) (lf 136901614297269) (lf 123709890896033) (lf 16644333688)) (node (lf 6509830173) (lf 5704884293) (lf 7315693645) (lf 15772418144)) (node (lf 1384489) (lf 15906480269) (lf 17249009888) (lf 1384489))) (node (node (lf 9740061023700435124228) (lf 401425) (lf 6376104027) (lf 98965710602256)) (node (lf 1499287) (lf 12819325083) (lf 59380406698052) (lf 116560312827956)) (node (lf 1351717) (lf 6912860231) (lf 7382859824) (lf 1351717)) (node (lf 8560118005452542083208) (lf 6510223439) (lf 3227925) (lf 8560118005452542083208)))) (node (node (node (lf 1597573) (lf 3288703013) (lf 14430150867) (lf 3260711)) (node (lf 7674566190327676371080) (lf 29140480991253) (lf 53332555702301) (lf 15033171996)) (node (lf 14564139145) (lf 4228341815) (lf 127008828350631) (lf 14362001475)) (node (lf 125906229436549) (lf 745549) (lf 141303956054201) (lf 125906229436549))) (node (node (lf 13221568645) (lf 3288719399) (lf 990909030104334484) (lf 3293509)) (node (lf 7748434236364146507923) (lf 34088551858214) (lf 1576312102422495310) (lf 14228414548)) (node (lf 12819112087) (lf 4161142816) (lf 909419) (lf 14227955796)) (node (lf 96218610196615) (lf 7315529805) (lf 8188035132) (lf 96218610196615))) (node (node (lf 13355786375) (lf 3288719401) (lf 123709622509781) (lf 3228003)) (node (lf 14295670933) (lf 12416622761) (lf 1153045214430691536) (lf 13087604776)) (node (lf 1843361) (lf 6778560517) (lf 1957999) (lf 15772450916)) (node (lf 26391030841380) (lf 7449747535) (lf 3219847) (lf 26391030841380))) (node (node (lf 9731907717) (lf 97318457409680) (lf 14832853203) (lf 116557896908816)) (node (lf 14429905047) (lf 4094124085) (lf 128108474179749) (lf 126455917625396)) (node (lf 55528894308389) (lf 56630687883271) (lf 1007699) (lf 55528894308389)) (node (lf 483373) (lf 663629) (lf 3211543) (lf 483373)))) (node (node (node (lf 1335443) (lf 7315234853) (lf 14430134419) (lf 3195179)) (node (lf 1204243) (lf 29140413874196) (lf 6241820701) (lf 1925148)) (node (lf 972878684649324680) (lf 12819325111) (lf 1044962122311188646) (lf 15302418532)) (node (lf 30239724216359) (lf 1695949) (lf 136904768684216) (lf 30239724216359))) (node (node (lf 13221666949) (lf 7449468967) (lf 51682885648454) (lf 3244363)) (node (lf 46732801122323) (lf 105015642742935) (lf 53332689952801) (lf 15033720928)) (node (lf 87971266216078) (lf 581699) (lf 1958123) (lf 125358687682646)) (node (lf 127004935774343) (lf 14027432133) (lf 17248936127) (lf 127004935774343))) (node (node (lf 13355901063) (lf 3288703017) (lf 15101272279) (lf 3342703)) (node (lf 47832446984211) (lf 1116994424628740264) (lf 1859683) (lf 125355600674856)) (node (lf 303139) (lf 125908377247941) (lf 16040911055) (lf 136354877866086)) (node (lf 101716705222823) (lf 14027448519) (lf 3293443) (lf 101716705222823))) (node (node (lf 112161729912964) (lf 3557187603) (lf 1126020867820241050) (lf 126453501706256)) (node (lf 14429642887) (lf 4094124061) (lf 1062975421309026468) (lf 12214362166)) (node (lf 55528894275589) (lf 1035945575865442498) (lf 679987) (lf 55528894275589)) (node (lf 10994736881380318609442) (lf 663569) (lf 3326231) (lf 10994736881380318609442))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10fa3b2c371087d 0xb0a3b3c3750962 0x10342204769850e 0x16cc2bb84268ed7) (w 0x151c1a984f48edb 0x142c2be82ba8edf 0x1dce1b884448ee3 0x14723bac253011d)) (q (w 0x16142e147778b16 0x1dee2bc82b88ef3 0x10ca3bec57f0881 0x9ec15c477f8b0a) (w 0x1e0e20684288f03 0x8a3c2c0f1089d 0x8a3c3c0cd01a6 0x4b23c4c0e701da))) (q (q (w 0x185a3c5c28f051a 0x55c09046178cba 0x1e3e27085068f1b 0x10fa3c8c0d70865) (w 0x199431e4793881a 0xb5c16d86e68f2b 0x1e660ab811a8f2f 0xb0a3cdc325058d)) (q (w 0xb7437e479d864a 0x18023cbc7970da2 0x17dc07146018cca 0x1a8416e86888f3f) (w 0x61e0c382128f43 0x1e8e34580d70d25 0xa7a2fbc5f701c9 0x35c38147a584f6)))) (q (q (q (w 0x35c39d47a78dd2 0x17842fe47a98dfa 0x189432886408bc3 0xa9a2fec1ff073a) (w 0x189a3d5c0d10516 0x10ca313c1ff0bca 0x6ec16347ad882e 0x1ec62be84f28f5f)) (q (w 0x1bc23d9c315066d 0x1ba23dac6db05ae 0x1b4a3dbc6d105a2 0x1ede3db82d7059a) (w 0x1ee634482d10d19 0x17e62fc86610c95 0x84a2ffc5e50bfd 0x1cb401142238446))) (q (q (w 0xb44386472d8d9e 0x103421547bb8dc6 0x1efe0da82c68f7b 0x7ba3e0c31f0425) (w 0xb123e1c16702d2 0x9e416247c58b1a 0x1f262bf842a8f8f 0x1372312c62503fd)) (q (w 0xb743a847cb82ae 0x1c643c447cd8dba 0x1e223e7c0f10d76 0x1ab23c4c7150d6e) (w 0x1f460b4816b058a 0xa723e9c5470b71 0x52419c47d584f6 0x26c08481448faf))))) (q (q (q (q (w 0x1f660a481510cf2 0x1cca3edc3630869 0x16142e547dd89f6 0xb6c37447df8f0a) (w 0xb5438147e185aa 0x1f960bb829a8fc7 0xa723f3c3c90aa9 0x19842ec47e98afe)) (q (w 0x1fb600786210fd7 0x13e427e822f0aa9 0x8a411781f28fdf 0x120421b47f18aaa) (w 0x3c3f5863e8fe7 0x175c3cf47eb873a 0x172a2ebc00f0baa 0x16f416147f58b0e))) (q (q (w 0xaa23fbc28f0b1e 0xd8c3f74187830e 0x1fee13d829a8ff3 0xaa23fec57509e1) (w 0xbd415347ff850e 0x200e2be82b69003 0x178a402c27b056d 0xa2c05b45e38bca)) (q (w 0x13f411487e6816f 0xb640c784fb03e6 0x1f9e2bd84ee8bcb 0x8ac1094807884e) (w 0x1da415482a7063a 0xa342c7431d850e 0x202e0bb81d69013 0x10a2406c28d0425)))) (q (q (q (w 0xa72407c493018a 0xfec2634811860a 0x90c0ef81c69027 0x20562d5821283bf) (w 0x76a40bc3050671 0xfec1c8481984d6 0x20762a685b49037 0xd4c213481f860a)) (q (w 0x176c2ec800e9043 0x176e18285b68bb3 0x1bd2411c0410331 0xd4c384482586a6) (w 0x20a61dd85b2904f 0x5a40e0880d0585 0x20b602083689057 0x8a417c2870549))) (q (q (w 0x6e410948318516 0x1fb63f681fe9067 0x13f401b83c906c9 0x17960c785e509f6) (w 0x131a41ac2cf0ffd 0x15e414e483787fa 0x20ee1fd838c9073 0x13ba310c62103fd)) (q (w 0x18fc1ce483d8aea 0xa9c0c688308c7f 0xbb40c34831855a 0x16da0c3c5430b0e) (w 0x2106213883f8aee 0xd92421c3530719 0x9ac40548458082 0x212601e82a6908f)))))) (q (q (q (q (q (w 0x204a425c22b054d 0x2cc148484d8926 0x20be167882e8167 0x109a427c2cf0ed1) (w 0x17440074851891e 0x124c26145d18ba6 0x214e19285ca8ba7 0x8c05580a90fed)) (q (w 0xb3c41782a7007a 0x150c40a40ab850e 0x20562d485ca8fef 0xe020efc16903bd) (w 0x9ec15d4855868e 0x2e4240843290af 0x110c2bf82ba90b3 0x21761b184fc90b7))) (q (q (w 0xa9a42fc57f0885 0xc142da48618fea 0x21962bc85b690c7 0xd8c21c4867853a) (w 0x21ae19085ca90d3 0x26a436c7f70426 0x53c426486f82aa 0x21c62498688909b)) (q (w 0x462439c4610b3d 0x1dc04b487581de 0x206a43cc03b10ef 0x119c2cf487b80da) (w 0x21fe135833890fb 0xa72440c2490289 0x16ca441c30f018a 0x53c26148858a8e)))) (q (q (q (w 0xb7443e48878932 0x222e20b844e9113 0xbce17982f10b1d 0x110a446c2690671) (w 0x1e54324488f81ba 0x172a3cac4b7073a 0x82c2d581c7063e 0x19440d431f82d2)) (q (w 0x90c113886c9123 0x5a4448809b012e 0x16ac435486d8292 0x224e03c802290d7) (w 0xf7c1f3886d0ccd 0xd1c1b583810756 0x21b60a8814f00c2 0x21b244ac24b011d))) (q (q (w 0x9bc19a486d8a32 0x22662488812912f 0x226244dc26f0ce1 0x12ac219486d90da) (w 0xd1c1f38380913b 0x15dc21f489f80c2 0x228e0a786929143 0x19dc452c26f0671)) (q (w 0x37442d48a782aa 0xc54453814510b7 0x67443e88a3100a 0x229e44f830506d6) (w 0x1b6413588a3102d 0x2276087889c9153 0x216c1c0839f028a 0x172c2c285a91152))))) (q (q (q (q (w 0x165c0e3824b0492 0xdac0b4819d05ba 0x12e428c8061068e 0x145445382af10da) (w 0x1fd43ce485b90da 0x21f438180ef064a 0x26a453c5190a2a 0x206c3388065113a)) (q (w 0xe041cf83df10f6 0x9242e585850b52 0x1f8c0e386d30496 0xb5416e81df0b2e) (w 0xdac0b4885b114e 0x12e428c8061068e 0x1f6419c47e390da 0x92c124838107be))) (q (q (w 0x77c36d81c704d6 0x1cbc43e82d505ba 0x1841a381690fc6 0x1f66182886d0a2a) (w 0xb740e382490fbd 0x11840b4859f05aa 0x14543ec87e380c2 0xb6c2cf47d98a32)) (q (w 0x146428a87e290b7 0x19bc032886e8fc7 0xe041ef887b1036 0x131a436c34706d6) (w 0x1006200886f82a2 0x92c436487b8922 0xb743cb81df038e 0x16440b482d505b6)))) (q (q (q (w 0x77e3f187d900c2 0x92c0dc886d0da1 0x1f643f180610486 0x22760a7868a90db) (w 0x229e0a180e70259 0xea41f3886b028a 0x55403083470702 0x22a443d866e9153)) (q (w 0x25243dc87d0dde 0x9cc03d81f3045a 0x227c41b866f02aa 0x21ac1928213038e) (w 0x5a4436889d10f6 0x124437d851900c2 0x14540ef887d0dde 0xc4a116c7d90fc6))) (q (q (w 0x2ac18f87d98456 0xd1c0b481bd106a 0x2ae28c851700c2 0xaa40f9828b1125) (w 0x804105831290db 0x53c24c881290f7 0x21f444fc6931127 0x2182454c51503be)) (q (w 0xa9c14381c70492 0x16e2418c1691062 0x168c2db48ab8a8a 0x124443e84210b1e) (w 0xd943f7819a915b 0x1fd415488ad0026 0x145c10082490372 0x22a417a83a910fa))))))) (q (q (q (q (q (q (w 0xe041d5839f1062 0x8b40b487870fc6 0x18428a851903be 0x2c421041b9868e) (w 0xbb4174858f1056 0xa1c41a822b0426 0x2c628b834702d2 0x84c115822510d9)) (q (w 0x71c0c385cb05d2 0xea441881b90162 0x8b43c383810756 0x5a43f181df10fa) (w 0x146428a8061068e 0x61e16e859a8163 0x14540308169038e 0x3bc16141b98162))) (q (q (w 0x145416a859a83bf 0x211427d422d8162 0x6e412485c885db 0x2c628c80b1045a) (w 0x166c16a82dd038d 0x1840b485c90492 0x13ea0dcc5190a2a 0x208c27d422d8792)) (q (w 0x216a3f1c5550fde 0xd3421c482388d2 0x5a43c380aa9057 0x2ae0dc8061068e) (w 0x19ec418c3ff0ae5 0x13ec2a282290132 0xdc01d82130082 0xf9c3f7831f06ca)))) (q (q (q (w 0x11841c0839f07be 0x1bcc42387490b3e 0xb540e0887d0156 0x1841a38169033a) (w 0x1d3c28c85170a2a 0x1734058826b039e 0x155417640ab8372 0x119c1c0839f0fde)) (q (w 0xe02176c34708c2 0xbb43f1839f0fbe 0x67437988470e92 0x1d3c030834702d2) (w 0x168c2da431f839e 0x151c43085cb05ea 0x216c16d82ed0e92 0x804124831f0f0e))) (q (q (w 0xd1c0b480ab038e 0x146428b851500c2 0x173405881cf0e9e 0x105c21a40ab8372) (w 0x9ec441869685db 0xe0624f8820863f 0x17943c3c6970e92 0x1cc4206831f0de6)) (q (w 0x14542c887cd10fa 0x6f4383874f0a2e 0x173439e80ab0dba 0x145e1a380b10372) (w 0x164428b87cd10e5 0x6e42e680b10a2a 0xb540ef40ab8156 0x77e24f85b68373))))) (q (q (q (q (w 0x31428bc49f0f05 0x1f362bd85068bcb 0xffc1c847df8886 0x211624f84288fc7) (w 0x147a423c4630b39 0x2186292885b89ca 0x20ba436c5610425 0x1132417c2871092)) (q (w 0x3ec3964849883a 0x22b61a684fe9153 0xb12457c4e10a11 0xab2458c05f00c2) (w 0x15ec28548b382de 0x22de0d3850c916b 0x34c09180350551 0x22ee2ba85069173))) (q (q (w 0x22f620688250855 0x16d245fc0f70fa1 0x151c27a48c18a8e 0x484019811c9187) (w 0x231e06a8432918b 0x167a464c4810871 0xba43ec48cb8a4a 0xe4a3ecc2a9054e)) (q (w 0x233e03688cd87fe 0x222a468c8b50885 0x2e445948d388ae 0x235e1b8844291ab) (w 0x1a82111c2450445 0x147a46cc0b9108a 0x35c21a48db80ae 0x237e2c582a491bb)))) (q (q (q (w 0x2372470c58b0551 0xf3c03f48e3882e 0x178e2f1800e91cb 0xb12473c06d0725) (w 0xdc428648e9838a 0x1f0619187c091d7 0x1712476c1970551 0xb12477c3150aae)) (q (w 0x23c614387690492 0x22ca425c84b0551 0x155c2e548b385ea 0x23d6268812291e7) (w 0x142a3b4c7c10ed1 0x23e61b888f789c2 0x22fa18ec8f10639 0x31442248bf855e))) (q (q (w 0x23ee01b843491e3 0x1a3247ec0ef0239 0xc2c34d48ff8616 0x240e18a85c69203) (w 0x241614380ef0f39 0x171a483c58309fd 0x24263fb82130642 0x22523bac3e90ee9)) (q (w 0x5a40e4489580b2 0xa460b582908393 0xdfa2b1c53f0ac5 0xd1c1c1437f868e) (w 0x10861a484208707 0xd9a1b2c34506c9 0xd141b44367868a 0x71e0b481c686d3)))))) (q (q (q (q (q (w 0x72a0e6c1690399 0xd1c1c241cb82d2 0x155629e8554870b 0x6620cdc1670335) (w 0xd14416419982ce 0x2ce17880b2905b 0x238a178c2cd1209 0x59c11148e388b6)) (q (w 0x6be0b081ae8447 0x6c20d9c1610365 0x58c14241b182c2 0xd7619e835c850b) (w 0x15720c0c15f0301 0x14e4271455d8a6e 0x60e0af818289c7 0x20ba0c2c15f0309))) (q (q (w 0x14f43f8482f859e 0x177e2ef800e8fe3 0x3a2eac5d5001d 0x18740ff400f8bba) (w 0x187630f81fe8bbb 0xa120ffc62303fd 0x18ac142461f8c52 0xa1631682848c47)) (q (w 0xe72314c63b0739 0x19041ce462b8c7a 0xe76321839c8c5b 0x138a31dc65709c5) (w 0x1964271463d8cb6 0x138e32a84e28c83 0x18a22eec6630bb9 0x198c27146298cc6)))) (q (q (q (w 0x1826332860889c7 0x18722eac6650ba9 0x1994315461d8cca 0x17be33085ee8c57) (w 0x1852305c6610c15 0x198431a46158cc2 0x187e330861e8c6b 0x183231dc6610c75)) (q (w 0x1974007460d8cba 0x7fe32e81fe801f 0x17ca2f5c6510bd5 0x194431b45f38ca2) (w 0x190e328864e8c6f 0x18b22efc6510bbd 0x18c4308462d8ca2 0x186e318861a8c23))) (q (q (w 0x8a2fac6310be9 0xe9c01146318e52 0xd261a48022874f 0x8a1a2c3450045) (w 0x1c9c011464f8d5e 0xcee19d80228ca3 0x8a1a3c3470045 0xe84011434b8696)) (q (w 0xeb61d680228743 0x8a32ac6d70045 0x1c5401146578e3e 0x196e38c80228cb3) (w 0x8a32ec7010045 0x1c7401146618e46 0x199637680228cc7 0x8a33ac6750045))))) (q (q (q (q (w 0x841d740238d22 0x1a4635983ae8043 0xeba00bc017075d 0x1b34348401d803a) (w 0x18c63668630875f 0x193a059c16b0165 0x1b2c328464f82ba 0xcee358833a8ca3)) (q (w 0x18f21a5c16d0695 0x594320463d82ca 0x138e0b284e28c83 0x195231dc1650c75) (w 0x1b0c32b46558d4a 0x196635b86588caf 0x197232dc6bb0cb5 0x1b1c330465d8d5a))) (q (q (w 0x198e35f86628cc3 0x19d2332c6a90cc9 0x1a1c011466b8cd6 0x16e42a284fe8047) (w 0x10d424085890ceb 0x1ec414d46918872 0x9f43f646ad82ee 0xa740ba86af84fe)) (q (w 0xd40cd46b38542 0x1cb236bc2a91096 0x1d8c00b801d0042 0x3cc07483448ddb) (w 0x1c5618183388e03 0x1c6607980e90e59 0xa9a38ec1bd0a3d 0x161c2d5884b0626)))) (q (q (q (w 0x1c8e3e082c28e3f 0x1952393c0c50855 0x20c2394c0cf01aa 0x1bda3b1c26f0a8e) (w 0xdcc2ec47b186e2 0x24162208445082a 0x1a2a485c26f066d 0xd22486c3050616)) (q (w 0xd12487c7c50376 0x244621c87910836 0x1f92489c34d086d 0x15ca48ac8c10af2) (w 0x15d42d9491787f6 0x103c3f5491989e2 0xfec1c947eb8822 0xab40b784f29237))) (q (q (w 0x10b421380b90af6 0x247e3e4829c923b 0x248629a85370add 0x248e0b0815f03ad) (w 0x10aa492c2830571 0x120c21349278172 0x24ae04081449253 0x10ca496c1a70a15)) (q (w 0x69415d492f81b2 0x24ce2a2856c9263 0x24d629a85370ad9 0x13ba49bc3dd0ad9) (w 0x14ec2da49398a8e 0x14ec2d9493b8a6a 0x24fe2d385b6927b 0x3fc39642ff85fe)))))))) (q (q (q (q (q (q (q (w 0x40c454494181f2 0xd0419e84268207 0x13d601784f49153 0xb8e171861f0c41) (w 0x187e11c82370579 0x16e249ec5351279 0xd6440349438432 0xbec49f43598a9e)) (q (w 0xecc41e85b2928b 0x13c28549478a9e 0x8ec11b88ae9293 0x252e27084f0915f) (w 0x25361ec83dd0a0d 0xada4a4c04d1291 0x1384277494f862a 0x13d60bc84f492a3))) (q (q (w 0x16d24a9c4e11291 0x160210cc5510432 0x16d2275c5ad09d6 0x1041a24955907a) (w 0x15443fe821892af 0x256601681d88433 0x5c010801d0cad 0x250e10d894292b7)) (q (w 0x255a4aec5cf0b8d 0x404164495782ce 0x25862d185ca92bf 0x258e29a853909dd) (w 0x25961d983b70ed9 0x18924b3c5a50b6d 0x196a4b4c25704be 0x1d140108017003a)))) (q (q (q (w 0xc6e317831a92d7 0x113a317c5830b95 0xf1c1b341038206 0x3444b6c433086a) (w 0xd341c7496f8026 0x25ce0d081da92e3 0x10ca494c40f1251 0x15ca4bac41708b2)) (q (w 0xf942e549778a8e 0x25ee1ef840692f3 0x13121fcc3f9098d 0x150c2e1497d87fa) (w 0x5ac0b382a492ff 0x25fe29f897e9303 0x21024c1c5870551 0x201a48ec91d05ea))) (q (q (w 0x71a403c4910a8e 0x261628f851b049a 0x158a4c3c0d10869 0x107c1a4498984a2) (w 0xe341ec84c49317 0x22bc19b498d87de 0xd442a784ee915f 0xcfc19e838c931f)) (q (w 0x264e4a684c49323 0xada4cac06503d9 0xaea0d5c3190356 0xf4c2834997835a) (w 0x264e4c9899987ae 0x6024cdc2630671 0x155c2844181843e 0x16dc2d185750b96))))) (q (q (q (q (w 0x146c055851c933b 0x267e1f283828157 0x53c2e949a18a22 0x4fc127808e9347) (w 0x17342ce424f8282 0x269e2a3856e934b 0x26a607380ed0ca9 0x24724d5c26f1061)) (q (w 0x151c4aa491d86a6 0x26be4d085c2935b 0x14024d8c45f0f09 0x15446d49b38a8a) (w 0x269623489a491b7 0x26d61628055023d 0x1f4a4dbc3051359 0x3dc22749b9860a))) (q (q (w 0x26f61fd84c49377 0x113a4dfc0770245 0x3b409049c1883e 0x141a4e1c07102aa) (w 0x66a1b7c55906de 0x48a4e2c04109ee 0x13f24e3c11d00a6 0x212c0cd49c991c2)) (q (w 0x22d43b2419b8552 0x21c643884c6916b 0x2c628d80b10a39 0x272e29284e509f1) (w 0x21824e6c19d11f1 0x67416349cf838a 0x149427280b093a3 0x2756292859a93a7)))) (q (q (q (w 0x13844ebc35309e5 0x1f9e3f3842a93b3 0x250e18489430671 0x11ce23784730851) (w 0x276e0b08163056d 0x24524eec4e50b1d 0x8cc18949df860a 0x278e24888a893c3)) (q (w 0x279619e833f071d 0x279e19e833f1075 0x22a24f4c14f1025 0x94c0a249eb893e) (w 0x11943c849ed8b92 0x27c61f6899093df 0xab24f9c4930d1d 0x1e124fac2d7031e))) (q (q (w 0x1c6a4fbc41708b6 0xcfc22149f993ce 0xfb41c649fb8682 0x27fe181829c93fb) (w 0x512500c27b1105 0x116422743e387c6 0x55403d81189407 0x10cc1e38434940b)) (q (w 0x281e1828332878f 0x1662504c3051181 0x120426c4a0b8a4a 0x10e2507c3ed141b) (w 0x17342cc4a11894e 0x113402f844e9427 0x3fc1bd8452942b 0x105c22c8a14942f)))))) (q (q (q (q (q (w 0x286e2c180aa9433 0x1c4c19e8341124d 0x170c4c485c6943b 0x5bc05c86909313) (w 0xa7250fc29b053a 0x249c08d4a218172 0x10ca511c33d0682 0xcda23dc47d08f6)) (q (w 0x161450a4a258296 0x28a64fd8716944f 0x35c375890d0fa9 0x46c51180b90e26) (w 0x1c4c4f5868e9447 0x63c15449eb88ca 0x28b620d84329457 0x46a517c14b0671))) (q (q (w 0x8d42aa4a318172 0x28d627284fc9467 0x28a606e80f11451 0xe3c0ab80651446) (w 0x1bfc4f5833d067e 0x27ae2d4847e8dff 0x1362511c3e10b91 0xc2440e4a3782ae)) (q (w 0x9bc1ff8570903b 0x167616d859c9473 0x285251dc2330aa9 0x14a42cf4a3d883a) (w 0x29061358570947f 0x10fa521c3050b71 0xa6a522c341067e 0xc540a04a47860a)))) (q (q (q (w 0x118416e859e9493 0x5bc2804a4b8a52 0x1f6e06a87da949b 0xcea527c0f10235) (w 0x1132528c07500f2 0x1bfc4fc4a538706 0x295624884268dff 0x1eb252bc0dd0575)) (q (w 0x113a3d6c0d708b6 0xb542cf441d883a 0x1c9e393868e94b3 0x174c3474a5b8dd6) (w 0x3dc44545d38292 0xd043934a5d8dfe 0x6f40f74a5f867a 0x26d607989b494c3))) (q (q (w 0x47a531c19d0a15 0xd044f28065124e 0x56c3394927867a 0x249c3894a658242) (w 0x297637f80f714ba 0x47c20d8079121d 0x243e37f86b1086a 0x56c4c883ff0ce5)) (q (w 0x294409089e70e36 0x249c389890f019e 0x1b4532871a921f 0x1b544f289e700ca) (w 0x297438b888f121e 0x1c5a487c341067e 0xcfc06e80f70886 0xc9416449278682))))) (q (q (q (q (w 0xb2418a833094bb 0x7542858721038a 0xa74150827903a6 0x35419d868f0606) (w 0x55408d80b9019e 0x2794032806d0ce6 0xb4436a8343067e 0x1bfc48782cd0dd6)) (q (w 0x29960a8833883ab 0xd040ea87270e25 0x243c16686eb067a 0x75637f89270dfe) (w 0x17e625a85f901c5 0x117c38b89fb087e 0xe6419f89e70e36 0xe6c00680090682))) (q (q (w 0x17e2393c6ff055e 0xe6c00680090732 0x110c21f86ff055e 0x117c38b8341067e) (w 0x364f381d50e36 0x10ac0ad80b90231 0x18620eac06d0ce6 0x222a1ccc06f0bd6)) (q (w 0xe0a1cdc0f708b6 0x9a40ee45eb80c2 0x222e52f87128bf3 0xaa2487c1bd0589) (w 0x55c08e49fb81ae 0x27ec020870114bf 0xa1c00686b101ae 0xfc08f4a678dfe)))) (q (q (q (w 0xb5443e4a69806e 0x19cc48688a494d7 0x4840a48a6702b6 0x279c4f2871b00ca) (w 0x229423289f8914b 0x46c21784d8914b 0x19cc232815b13e2 0x279c032806d0e36)) (q (w 0x229416886d513ca 0x1bfc493800d0dfe 0xa341288212885f 0x6f40c582c5058e) (w 0x94637f87250d62 0x2e425d85d30231 0x19421584271322 0x1c4c19e834113ca))) (q (q (w 0x1bfc38085d3885e 0x752452c00d0d62 0xcf41a089e500ca 0x1c040eac42f0e26) (w 0x1c6c00686b10dfe 0x29440f748a5914a 0x14741628251051e 0x1c0445286d5037a)) (q (w 0x139437f800d0d62 0x22960ea871a84a3 0x10453081d50da9 0x1bfc0068251006e) (w 0x7542e9871a83ab 0x4720eac6ff124e 0x9a419742518e4e 0x56c3478673026a))))))) (q (q (q (q (q (q (w 0x27cc38d432f8292 0x9441638315065e 0x109c28580b9033a 0xd0419f8a290856) (w 0x1c4c37f8343067a 0x334154432f885e 0x10bc50e45d3831e 0x19cc0ab82508ce7)) (q (w 0x3437f86b10e02 0x7ba128c9e70e36 0xcfc01b804114c6 0xcbc36a800d0686) (w 0x4820eac1d50e42 0x754128432f8292 0x6bc1ff839883ab 0x141c28589910ab6))) (q (q (w 0x73c293872113ca 0xd0c0048003067e 0xe0ea86ff055e 0x1b544f38a291149) (w 0x1ffc37f40038006 0xc1b4803f105a 0xd0452d800d085e 0xe2178713067a)) (q (w 0xb34375842f1115 0x1ffa001c0030dfe 0x1962004c2cb031e 0x262a006c0cd01a6) (w 0x756229844f06fa 0xaec18b80a10fd9 0x110a128c2b70356 0x11bc1ce433f881a)))) (q (q (q (w 0x118c2cc4369877a 0x10be02081988733 0x141c285823f035d 0x1c06272871c8ce7) (w 0x1c8605f80c70bc5 0x2da393c4911081 0x4b2068c41b01a2 0x1abc14e42ef85de)) (q (w 0xbbe177813e8d5f 0x13023f6c30d0b6d 0xc42eb4387870e 0xa74150827b04fe) (w 0x117c22945d7884a 0x154c27f482d81ee 0x1c0629387009117 0x182c07089310305))) (q (q (w 0x229631286210bbe 0x158a493c21f0b71 0xa6a4c8c25307d2 0x110a493c30d124e) (w 0x279607082bb00a2 0x149436283710a15 0x262a4f3c16502c2 0x3c43c289c3118a)) (q (w 0x57418e498b88c2 0x103446b46c98d92 0x248e135892293e3 0x119c46e49f38d46) (w 0xb2c07786c893f3 0x334069864e8d93 0xb140dd86c9143b 0x27cc165828701de))))) (q (q (q (q (w 0x28a62c682a88d93 0x472528c0dd0f19 0x294403a8157143a 0x155c2e44a1d81ba) (w 0x296e1fd857094a3 0x1ad4295876f0d81 0x57c23089f70b3e 0x1dbe16d89230d46)) (q (w 0x1152531c3c906c9 0x29b62e58a678b0a 0x13c2537c2db10e5 0x17342cd4a718a8e) (w 0x29d616d89a494e7 0x29c60b2815f14e1 0x1dbc35c89e70d82 0x2e41a689c893cf))) (q (q (w 0x12442068429084e 0x1af44f3876f0d72 0x1b040c782d914ea 0x21f435a476f94e2) (w 0x27cc4f382d90ede 0xff424c84c68edf 0x281433486851393 0x29c6248878293cf)) (q (w 0x29de05c80d70d6a 0x2814334815113cd 0x1aac15d80dd05ae 0x27cc0b181610d92) (w 0xb5c502466994ee 0x1ad428b868493cf 0x193a53bc0b901ae 0xb5c08c807900ea)))) (q (q (q (w 0x1b041c086848c9f 0xb5c327828b0ba6 0x3740ab89230d46 0x58c0b0840d0576) (w 0x19a435e86c90d56 0x287415d464f94ee 0x1aac0b1816105ae 0x193c35a84650d92)) (q (w 0x193e4f986690d7a 0xc542ab836b14d9 0x276c284850b01ba 0x58c0b086c50576) (w 0x1ae436486ab02ca 0xf5425b46698c9e 0x103c19484c3098e 0x25742d185810b6e))) (q (q (w 0x17fc35a86530922 0x276c18a80e513ee 0x58c0b086bd0576 0x1dbc0b2800b000e) (w 0x193c35c86c90d56 0x1a8c03281d8800f 0x231406982d70236 0x5840ab80f103aa)) (q (w 0x117c334815f02ba 0x1e003864f0d72 0x13ec27e83c90fe1 0x5761f288548017) (w 0xdac44741618a3a 0x103e23485a082cb 0x1a1225bc2d30b3d 0x2e441545ff8606)))))) (q (q (q (q (q (w 0x1c2ff86a68c9f 0x1c353815f0536 0x1041b2400782c6 0x58e032839282bf) (w 0x18ea2ffc3430c81 0xd0c31e463b8686 0x138e1a184e28c7b 0x280a320c3cf1465)) (q (w 0x35c0064653882e 0xda629a8368801b 0x21f22e9c2d70ba5 0x126c1ac466985b6) (w 0x1a1606b891086b3 0x174a10cc2170431 0x106c4b745d38516 0x1a9e1da89468d47))) (q (q (w 0xe72355c49b12c9 0xa7a35ac483091e 0x103441046b982fe 0x1b06169859a8d7b) (w 0x1422362c1a70575 0x13dc1b346c99006 0xdc428344f78082 0x244a401c4e10edf)) (q (w 0x20ae21f838d0816 0x10a2447c75712b5 0x6ec0f749118af6 0x4406d491380ea) (w 0x192425a40db8032 0x15ec4c749238c56 0x256e0968146928f 0x259606f82830575)))) (q (q (q (w 0x25be24d8829084d 0x1c2e885ed0191 0x1e4c1ea839093b7 0x85c0c249f386da) (w 0x26fe06989be9407 0x287607580cd0239 0x172a519c5bb0b1d 0x1ff44604a778ac2)) (q (w 0x39c33147fd8a8e 0x14fc4364a7981da 0x1244260486d8a46 0x37c07089da94f7) (w 0x8dc11f857094fb 0x2a0618485b694ff 0xae415b804d01c9 0x174030845281cb))) (q (q (w 0x14c02b84529507 0x10142018016950b 0x2a262c48436950f 0x1742359c0070d65) (w 0x1c00745d1800e 0x175600385d4801f 0x178a3f5c0070fd5 0x1c2ec45e3800e)) (q (w 0x177e00385de8bb3 0x189a312c0070c49 0x1c3104627800e 0x177600385dc8c43) (w 0x7fa30ec0070c39 0x1c48241ff800e 0x17f600385fc920b 0x25a2171c00705c5))))) (q (q (q (q (w 0x1c1284969800e 0x175e00385d684a3 0x1c82357c0070d5d 0x1c4524721800e) (w 0x119c22d8746800f 0x17f41a884ee914b 0x2a36230872e9517 0x2a3e2ef86190361)) (q (w 0x2a32548c5df0c49 0xb12546c591114a 0x1ec0f44a938eee 0x2a5e390839c952b) (w 0x183a54cc5d10bcd 0x6ba54dc1830bbe 0x198a0d7c6210c2a 0x1d3c0108017003a))) (q (q (w 0x2a7e2f1839c953b 0xccc19c831712d1 0xfbc1b6838c9543 0x107c07d844e9547) (w 0x20ce0b4883281f7 0x2a9605a847d0259 0x2a9e07a8a850235 0x191631486450945)) (q (w 0x2aa60ea838308a5 0xa6c14e802d1535 0x2aae0ca85009537 0x1e7a556c36d087d) (w 0x7fc18d479f8baa 0x2abe0be829a8637 0x18fa558c0a113b5 0x2032559c4b1095e)))) (q (q (q (w 0x20361638723036a 0x2ad624f80c510cd 0x2ade06982cd11d9 0x1c8c28a85531555) (w 0x172a28ac361058a 0xf0c26c4ab98f82 0xd3c54f4abb879a 0x2afe0de8522957b)) (q (w 0xe9427c815f09f5 0x21520afc5410a7a 0x17743194ac180ae 0x1474030851a9587) (w 0x2e428b869e958b 0x4840548122958f 0x2b2e0d388049593 0x294a456c16f1159))) (q (q (w 0x17f2566ca19082e 0x69c0ed4acf8a9a 0x2b4e06a812295a3 0x13e256ac3710719) (w 0x81c217c4fb085e 0x1ce256bc5410a7a 0x110256cc0dd067e 0x34c3184adb81be)) (q (w 0x16c4ad4add819a 0x256a56fc01900be 0x2b8600c805d00b2 0x71a571c0cf0239) (w 0x3dc0904ae580ba 0x14fc2a1885295cf 0x2bae3cf844295d3 0x210a3d9c7b30b95))))))))) (q (q (q (q (q (q (q (q (w 0xc2c34f4aed86d6 0x172c18a8aef8662 0x954578c53f0a86 0x2bd618a85ca95e7) (w 0x113a57bc53f0a86 0x14fc55f4af98f8a 0x3bc1634abf8a82 0xc642fe4afb85a2)) (q (w 0x14fc2a185ca95fb 0x2c0657b833095ff 0x2c0e10e822109e1 0xcc2582c07b0d01) (w 0x17342e14b07860a 0x189a584c53f0a86 0x17da585c2f70602 0xdc445a45f78baa))) (q (q (w 0xddc07088d0916b 0x22d60d388b4961b 0x2c3e29585470ead 0x16ca588c60b0c41) (w 0x2b62589c5a50912 0x2b66091811908ca 0x1e7a58ac0f108a5 0x189c32f4b17817e)) (q (w 0x117c1b887448cbf 0x2c6e0b7829a9633 0x252a58ec55b0bf9 0x2b5c3ab854702ee) (w 0xa9a56bc6e50df6 0x210c3ab4b1f81ae 0x1d140af83fb06e2 0x14fc058875d10e6)))) (q (q (q (w 0x57e43e87390a82 0x57c16e82db15ad 0x150429f80b10eba 0x57c2e6874e82bf) (w 0xfec260415f92fe 0x14a41d5898890e7 0x109a56bc54302be 0xd4c2774b21881a)) (q (w 0x54458281229647 0x1bec06b84c70292 0x2c161fd85b9060a 0x1ce458284990d3d) (w 0x138437284ef06a6 0x12ac2184b058eae 0x201e1a98806964b 0x17345878b050e9d))) (q (q (w 0x164c29585290eba 0x2b5e0af86e515ae 0x23e2582c57f0ec9 0x9ac4bb4b0f834e) (w 0x1eca593c3fb15ae 0x2b5c135853f0a86 0x164c09d81208f67 0x1944bf85cb0136)) (q (w 0x2bcc29f85431036 0xeac25c83a5080e 0x1a044c5874506e2 0x1ecc0a486cd02a2) (w 0x2c9c3ab85250eba 0x2c243a7413b82be 0x23140ea413b8276 0x1ece0ab80f1074b))))) (q (q (q (q (w 0x1bec4c5c26b160d 0xc5416e82db0dca 0x165429f85430b8a 0xe0a09dc15f0276) (w 0x9ac198415f80b6 0x2bce1a9842a95af 0x2472584c4850981 0x604277491d8922)) (q (w 0x9f414d418189e6 0x254e4a985de89df 0x2c9e01680a11521 0x2ca60bc835b09e5) (w 0x2cae31081a50bb1 0x16ca596c26b0ae5 0x16d2597c5a508de 0x2152598c5a705fa))) (q (q (w 0xd4c49c4b3380be 0x994198493989c2 0x49c1734b358612 0xb9e12d85fc824f) (w 0x184a55fcabf0eb9 0xc541994b378c3a 0x2cde59b81b09673 0x23dc56e80090ead)) (q (w 0x1762004c19d0376 0x75c0ed80e10052 0x2b7615e88f792ca 0x1ce24b7c40d12dd) (w 0x18c2563c0d7158e 0x2cee09088c5150a 0x2afa59ec0370245 0x206255fc36b1632)))) (q (q (q (w 0x2066372819d00ca 0x1d7259fc4d512fd 0x206455f890f0012 0xa1c16682c50232) (w 0x1d7415f886c8013 0x3cc46b85cb10aa 0x2b1c59f800901ba 0x1b3429f8543040e)) (q (w 0x10ec2a083ab0422 0x262328739081a 0xafe372826b15e1 0x18c42e987630ead) (w 0x1d403d80790d02 0x21b40ce82bc8c63 0xdac58c875d15ee 0x18c408c8ad901ba))) (q (q (w 0x2b1c0ab82bf05ae 0x1b3410380090e1e 0x1d5a004c5410422 0x23e40ec838f115a) (w 0x148c3ae81a706e2 0x14f41d5853f1582 0x2064032843b0a82 0x46c37282f10e1e)) (q (w 0x148a103c157158e 0x15041d5853f1666 0x69c57a82bc8423 0x14fc2a182110eba) (w 0x81c57280dd0876 0xbc4387820d0dca 0x48a103c74f0012 0x55c10382d70c62)))))) (q (q (q (q (q (w 0x263a78009158e 0x2437d88f10d3d 0x1d3c2328739081a 0x1b941358b00840f) (w 0x85c5078572841b 0x2302108c21f124e 0x84454d86210b4e 0x176414d87250a66)) (q (w 0x201415c8237009a 0xb40ab87250662 0xc143ea827b0536 0x14fc2a18af50423) (w 0x8340e7869f0176 0x2ba438783050faa 0x81c00486fb0e9e 0x1b941358aee8013))) (q (q (w 0x1e1420f8b3b05ae 0xc5422f80f102ae 0x242c340420795fe 0xb4459d814902b6) (w 0x262c37280f701f6 0xc5422f82070df6 0x2fc108420d95fe 0x262c106870f0faa)) (q (w 0xc5410386fb060a 0x117c4fb873915fe 0x263a780090e8a 0x131a103c1a712c9) (w 0x173c4bf420d829e 0xafe24888208423 0x8421d5c4af0bf9 0x26004813b0972)))) (q (q (q (w 0x17f209dc49507f1 0x3842ec4211862e 0x14ce18b862087f3 0x142229ec1ad1619) (w 0x47a29fc23d0482 0x74414d454181aa 0x74613d8331100a 0x396072800f0bf5)) (q (w 0x203a2a1c06512e1 0x1762318c8830afe 0xf542b84681818e 0x13c558469f87ba) (w 0x10343b5843f0d9b 0x5e40ee46e58006 0x4bc1984179804e 0xc2c0ef412f866e))) (q (q (w 0x110a37dc5a303bf 0x11c19f470f87b2 0x6a60d4837703b6 0x2bca1bbc4710b01) (w 0x12244b34725881a 0x77411b81b28e73 0x1440ec474583b2 0x1d5e1438a5c8e9f)) (q (w 0x6ca3aec5a70b69 0x280c0c281db03ea 0xeec21341b38e8a 0x184c30781b29033) (w 0x76a456c5d50bbe 0x218a4b3c1d91406 0xa124b8c5350a76 0x5f415042858bbe))))) (q (q (q (q (w 0x18540d9497f8602 0x283e314863f0c0e 0x2afe2c082b312cd 0x18f4303861b0365) (w 0xbc43834ac789c6 0x16042388a0e95b3 0x283e45680a5158e 0x18f43078471157d)) (q (w 0x37c2f185df073a 0xdb41c48371141e 0x13c1dc8003081a 0x17862f080e288e3) (w 0x10fc3b5835508e1 0xbec3ae4471881a 0x2afe13581dc941f 0x2b961aa836d153d))) (q (q (w 0x103421484710855 0x9ac49044718e4a 0x2a7a238c47115d3 0x122e061848b093a) (w 0x77224ec02712b1 0x25a24acc027005a 0x1c403145e18bc2 0x1d5c3464aef8102)) (q (w 0x9c01681d9033a 0x1d5e3b580dd0dca 0xc3ab80c30f3d 0x103421f804f0142) (w 0x14e42c047578ed6 0x9ac4ac4af18a76 0x15b257fc6e515ef 0xa82580c3d307b6)))) (q (q (q (w 0x2c5a586c1710602 0xd4c4564b17818e 0xc3cf48ad805e 0x1d12599c04f1633) (w 0x2c5a59dc38906e2 0x18a58bc003009e 0x5d43cf4b3f8102 0x7725a0c04f0006)) (q (w 0x9f4599802b0bc2 0x10ac0278b41053e 0xa7e3b5840d087e 0xdb41b8862d0bfd) (w 0xee42d785810bc3 0xa7c13f88109667 0x18fa14fc47115d2 0x13ba5a0c49b0912))) (q (q (w 0xe2445644ef85fa 0x2c5c14f48ad86e2 0x2c5e3b5840d087e 0x1d5c37c848b15fd) (w 0x10341b688ad084e 0x28458c47578006 0xa7c05087569687 0x1dac206843f009e)) (q (w 0x17fc1bb429f962e 0x10ac0bb83b915ca 0x9ec57887a50852 0x18821bbc371081a) (w 0x9423abc1d7033e 0x5d43d24b17834e 0x177c1bb4b45818e 0x25a43ab4377968a))))))) (q (q (q (q (q (q (w 0x9ec14d830105ee 0x16e440c839c8eaf 0x1d5c14c87391682 0x178c206827b15e2) (w 0xddc5a285df0bb2 0xdde1b680df01c2 0xcc417283190c41 0x54c2ff82690b02)) (q (w 0xc140b88aa1162e 0x9ec57880030eae 0xeec2dc42e58c0a 0xdde00183768bff) (w 0xacc2138af10915 0xace0ee81d70712 0xd4c41089630915 0x259c15a83308eaf))) (q (q (w 0x7e424584270712 0x183c1598185043a 0xdb413580030bbe 0x10fc1bb84710dca) (w 0xa7c3b580df01c2 0xdb43ab41f9881a 0x37c07086e5081a 0x10fc1bb84710006)) (q (w 0x7e414f876b081a 0x7e40618afe83f3 0x1dac21f837708e2 0x109a0fcc40d053e) (w 0x103421f8491070e 0x10fc01786cc843b 0xc206876b084e 0xace0238390853f)))) (q (q (q (w 0xdde1a7837315c9 0xe1e0a283e90b95 0x762238c04b0e9d 0x11c4221804d008e) (w 0x122e1ec8aea88e3 0x110a053c0df014d 0xd3c21346cd81be 0x1d3e34f839c8dcb)) (q (w 0x2c3435985e304ae 0xa7413f82a102ea 0x19c4b489728eaf 0x290240cc62d0bfa) (w 0x20644b9c3d507ba 0x24ec13e87571033 0x1d5e1828b0d053a 0x18f428681d30721))) (q (q (w 0x11cc24d87569543 0x1d5e20680030852 0x184c3cf8b3b0885 0x103414b84710baa) (w 0x2bae00180bf018e 0x11c42ec848b1681 0xc05f80c7081a 0xa5457584271276)) (q (w 0xa563ab840d052e 0x1ce42dc83bb0e9d 0x2bc4182894512d2 0x11d42c04297881a) (w 0x1c842ef82968917 0xa5405f80c70006 0x20623a7c757084a 0x251439c85b90776))))) (q (q (q (q (w 0x11c40b882991033 0xa5457884250e9e 0xc0fc8757081a 0xf6407184428533) (w 0x1c84007839d0bf6 0x2fc0638003081a 0xdcc033838e801f 0x11bc24889228e9f)) (q (w 0x2bc400189730936 0xa5414c8427081a 0x2a8214ac40d03f2 0x37c1ea83dd0bc6) (w 0x2ccc2c084431246 0xa74248849b0b5e 0x10a421587a508e6 0x9ec4f28af1168a))) (q (q (w 0x12441724299881a 0x2fc2ec85df11e2 0x103413d89e50532 0x109a172cb450006) (w 0x1c842ef82e5052e 0x7e40018299017e 0x103413d89e5168a 0x8e44024297852a)) (q (w 0x177c312819f1016 0xa6c05f82fd061a 0x279414b81770f4a 0xa5413d8b4515e2) (w 0x6ca14ac003081a 0x6ce22188d70712 0x110a14bc6170e89 0xa661ec83d50566)))) (q (q (q (w 0x19c4b3804d0885 0x18b4307837305cb 0x6ca30bc0010532 0x6ce050860f0c32) (w 0x10343cf88ad0885 0x6cc3abc02f0006 0xbc1a786170c5a 0x11c20d9c003081a)) (q (w 0x28c14287ff02de 0xc0fe8af1059a 0x37c49241fd8172 0x1e7e4b98922850b) (w 0x694221804b12cd 0x22b630485d501c2 0x155c2be894f0b91 0x24960d388b70a16))) (q (q (w 0x13fc28084e50a61 0x25ce1ea838c92cf 0x4d609a81310665 0x1fe2109c0090425) (w 0x2418e47f98012 0x1fbe00487ee863b 0x1f02111c0090445 0x2448447c18012)) (q (w 0x1da600487689213 0x5a391c0090e45 0x2400e40178012 0x860048020803b) (w 0x2ae2543c009150d 0x244194aa18012 0x2036004880c9067 0x131a004c0090a29)))))) (q (q (q (q (q (w 0x178c0a7839d0766 0x1456017800313b6 0x2ae62f8860d0309 0x188a0c2c21f0309) (w 0x1834271858105c2 0x2cbc39c81850c0e 0x109449e81b308ea 0xa642388005005e)) (q (w 0x138e20681f9052a 0x110c2c08389158d 0x10343ab80a10146 0x6cc23a802f052a) (w 0x188e271829503f2 0x7f637c81fd0e19 0x138c3118b430e1d 0xa5401781fd03f2))) (q (q (w 0xf6417244e3881a 0x17b42f886290c1a 0x1400080c903fa 0x28406442e58006) (w 0xc1ce85f511ae 0x18345014623805e 0x276c2f884710352 0xc14a840d0192)) (q (w 0x17c656c86f28353 0x1a32306c0170cc9 0xa540d9470f85e2 0x24f40fc84af0962) (w 0x6ce2068a550922 0xc2c28a89431031 0xc14a80bd029e 0x24f40fc84af0962)))) (q (q (q (w 0x20662068a550922 0x1452103c2070351 0x69614282bd034a 0xc240ee81850b71) (w 0x17f430589690712 0x12bc2588ab30c5a 0xca42dc4389928a 0xe241d983bb098e)) (q (w 0x29f422181a50632 0x24f401781b31032 0x12c4257849114aa 0xc14a81f9081a) (w 0xeec30b8756834b 0x7f421387390b72 0x2f4061849f0616 0xc14a81f9081a))) (q (q (w 0x11c455c80c88367 0x28446b41fd800a 0xbc0d984e30352 0x248a0d4c40d084e) (w 0x2ac41c4c44307b2 0x6940018295081a 0x2bdc24d81f908de 0x6a4237849b05ca)) (q (w 0x6cc14a81f9081a 0x9e416688008353 0x1be4578870d1276 0x2e414a840d0352) (w 0x4bc15a81d68353 0x110c3038969030a 0x27941ec85d10bbe 0x16e43248579096a))))) (q (q (q (q (w 0xc2c45687390b6e 0x2f4061849f05fe 0xc14a81f9081a 0x12d20d9c1a9034a) (w 0x1884326863b0916 0x28c4b2819f03fe 0x110c1ec81fd13b6 0x248a0fec00314fa)) (q (w 0xc2439c85b90776 0x81c4a281a503fa 0xbc53e844307b2 0xc0d98295084e) (w 0x7f60fc840d0352 0xa542068a7d0711 0x6cc0d481a50006 0x7f424d81f908de))) (q (q (w 0x127c34e41a595ee 0x6960d281a9927a 0x7e423980030f3d 0x694214849b14e2) (w 0x69428b869d081a 0x6ce18c8624834b 0x7f60ed80470885 0x7fe48c88b30b71)) (q (w 0x1d12103c6bd0349 0x9c0168b2909c2 0xafa172c0c90002 0x138e0d2848b881a) (w 0x7f228ac0a10711 0x17744b483d90342 0x276c2f685f30c52 0x6920d0c0030192)))) (q (q (q (w 0x11bc28a41fd86a6 0x17bc30a82e48a2b 0x9c14b85fa85cb 0xc23889db01c6) (w 0x54c171833281c7 0x76c4aa826909d6 0x13402381fb05f6 0xb40b989db0342)) (q (w 0xf74221878f01c6 0xb943028b4107b2 0x10340fe842b0a2a 0x6941ac8003052a) (w 0x7e4103846f09c6 0x6a40d2840d0702 0x103406f838881c7 0x69407183590006))) (q (q (w 0x6a60fc846f0922 0xd64001892303f1 0x49c30e41fb834a 0xccc0a986030c02) (w 0x7ec1ec8443056a 0x5e424e825704d2 0x13cc238857d13b6 0x11bc2488003052a)) (q (w 0x10ac0d4849f03f2 0x16b4071840d03fa 0x81c2d881a50aa2 0x13ac14081a0824f) (w 0xa542a88127005a 0x127c0fc846f06b2 0x7f421582070352 0x38e0d280e3081a)))))))) (q (q (q (q (q (q (q (w 0x13d417d83090341 0x7f421580e312aa 0x81c237849f0352 0xd6414a81f9081a) (w 0xd4c4b140e3834a 0x2902071c1a501c6 0x151c0ff41278aae 0x68613d89e482f3)) (q (w 0x25ca0d2c3d5126d 0x68439041a987b2 0x8400e860c83f3 0x5ac0b382a883f7) (w 0x7fe4938a9a83fb 0xab447082f50ce9 0xc944064207831e 0x171a14bc0ef052b))) (q (q (w 0xb963ce82e38b0e 0x12d21acc0ef064a 0x1952238c395072e 0x84a271c0170042) (w 0xbbc0a244eb864e 0x7e2045c0ed0116 0x38430f41f9881a 0xc6414283370bb2)) (q (w 0x25144a1862489e7 0x1b4c279c4f309eb 0x16b64a486728a2b 0x259418c86230361) (w 0x18540648005050a 0x12bc2588ab30bde 0x60a2f7c14f005e 0xa6c493860b09da)))) (q (q (q (w 0x16dc1dd85791566 0x17ee36883050b72 0x13d419c82390665 0x1ba4300c30509eb) (w 0x109c01788a909e6 0x1bda306c783081a 0x24340ce81bd133a 0x185e07783250f36)) (q (w 0x2acc316860d0c02 0x12bc25883b3097e 0x22a43c1802f0bf6 0x12fe071840d084e) (w 0x19c403d846b0245 0x17ba235c0b90846 0xe7423581f983f2 0x12c425c85910876))) (q (q (w 0x103421388a9095e 0x1ba2235c1510292 0xca43bd46019486 0x29f4311c96f0b72) (w 0x109c1dd802f1152 0x17bc28a463b881a 0x12bc2588ab30c5a 0x29f43bd4515805e)) (q (w 0x131c2dc814f0652 0x14541d983bb12de 0xa4c16b82cd0f6e 0x1034213802f1152) (w 0x14562c885ce8767 0x53c387464d8972 0x17bc40946739026 0x109c45480e30ce6))))) (q (q (q (q (w 0x17be1498783081a 0x188a103c2070e11 0x188e20684270776 0x1034213834f0bdd) (w 0x19ce2bc829a8bdf 0x151c2a685b70306 0x7e43748601060a 0xbc23585fa83f3)) (q (w 0x11ae20684271152 0xeec3008a430c75 0x12fc263814f08d6 0x103421387830bde) (w 0x11ae326835901c6 0xece3c180e30765 0x18b430581f90c19 0x12c40718ab3073a))) (q (q (w 0x109c01788a9095e 0xd3c1d98783081a 0x7e6235840d084e 0x17bc2fd82d108d5) (w 0x109c454802f03f2 0x7e6071840d0f06 0x27ca103c353040d 0x179c27a814b00de)) (q (w 0x38418585d10bbe 0x81c36943b394fa 0xd343c180b901c6 0x27ca103c40d084e) (w 0xeca235c11900ca 0x38c1ec84430142 0x109c01782930767 0xaf225fc783081a)))) (q (q (q (w 0x17b402885dd0632 0x18f2064c0c913b6 0xc6427485050c4e 0x28c14289650b02) (w 0xc2c53e84430192 0x11d459787391502 0x81c25f80a39246 0xa4c37f81f9128a)) (q (w 0x1e0c2068427005e 0x81e14489e08193 0x188c325864309e5 0x16e41858a7d096a) (w 0xeec1cb8395005e 0x1b921cac40d084e 0xeca064c0c9081a 0x1e0c2068427005e))) (q (q (w 0x38c3db80a38146 0xbc14986ff03f2 0x3243c1840d084e 0x1034213834f128a) (w 0xe5e2938a348193 0x140428385270e15 0x248c38483d907ba 0x15d414d816f09da)) (q (w 0x15142db87390af2 0x1b4c3748601060a 0xd3437f81f901c6 0xece20680c9084e) (w 0x249c14d84ed1535 0x68413d8a43060a 0x10342138429017e 0x7e407183b30146)))))) (q (q (q (q (q (w 0x10a4213802f0dfe 0xe52051c945081a 0x28c1dd86011486 0x109c21486ff03f2) (w 0xcc2051c40d0192 0x32614d8a9b042e 0xe5617b83010c49 0x28a1d9c30b0d11)) (q (w 0x19cc2db447585e2 0x3c14c8922897f 0x290c18283bb0e72 0x22a415786d1001f) (w 0x1e0c206842708ea 0xa6607181f90146 0xa6416884750c2d 0x109c454800f0146))) (q (q (w 0xabc0fc840d0f06 0x38c344400f8146 0x3841b984428147 0xa664f4868c83f3) (w 0x27b223ac9910289 0x235c3a944e9864e 0x13d61938a7689e7 0x235a282c6310d19)) (q (w 0x9bc03745e781c2 0x17be071869f13e6 0x1a5a274c4e91211 0x55433345fb82ae) (w 0x183603d81228c03 0x1a3230bc491001d 0x248a311c00f093e 0x3c318c46f0936)))) (q (q (q (w 0x17ba31dc6170dfe 0x1ef41aa85d50bd2 0x1a2416b846b0172 0xcfc06e80e101be) (w 0x18ec1ec85fb01c6 0x127c31186ff0c2e 0xbec199446b801e 0xe5e0c783968bdf)) (q (w 0x1e741ec80dd067d 0xa1c237868f1246 0x3c24f849b059a 0x1a2a19fc46b0c2e) (w 0xcfe19f800f093e 0x1a5a235c0f30f5d 0x3c2488617893e 0x158c1d4895a8c47))) (q (q (w 0x60a31ec9910c77 0x10940d4464b8c0e 0x10ac15985d68c9b 0xf641ea84430c9a) (w 0x12e4237840d1246 0x3c24d86230006 0x8a007c33f060a 0xace00b8021003a)) (q (w 0x10aa10ec00f0439 0x1694572433f95ca 0xc2c2dc85b70776 0x10a421380a1053e) (w 0x103421f804f0006 0xdc434d429f8ed6 0x1a243468287121e 0x37407187b7093e))))) (q (q (q (q (w 0x28e24f80a28baf 0x1e433e85d30cd5 0x230c466807500f6 0xc2128ab1005a) (w 0x464032849f009e 0xc206833f01ba 0x37c244849b009e 0x2e419f46238bae)) (q (w 0xc20680a30c46 0x37c244849b009e 0x28e24f85d70bf6 0x38c05182d70d11) (w 0x127c3b5840d087e 0xa7c24f868b053e 0xdda051c00f043a 0x103414e842b04fe))) (q (q (w 0xc04557421d8e72 0xcfe147890e853f 0xdb41bb8b41084d 0x56c3334377881a) (w 0x31c2ec83768baf 0xc1439c821d017e 0x138a027c04f0006 0x13c21f421d803a)) (q (w 0x3c20680a30ed6 0x13e143890e801f 0x28e18c825b066d 0x2594142823d0361) (w 0x138e18a814486ef 0x188e03a80ed0231 0xcf619e83551579 0x7ba326c3b50719)))) (q (q (q (w 0x46233ac1bf0a4e 0x1b9605c80c50bf6 0x1d6a3a2c21f0535 0x14dc0ce81bd0a12) (w 0x2c8c3aa47578a72 0x1dbc3ad87010ed7 0x1b8c29c85370a6a 0x1d52380c0e3001e)) (q (w 0x1dbc3ad8353072e 0x3c37185390a6e 0x28aa3bdc34d01c6 0x258c21587550172) (w 0x14ec2c082790ef6 0x103407186e30a72 0x1be416b800f0df2 0x1dee00780e30dc6))) (q (q (w 0x9e438081650589 0x160413d870d0eae 0x1dec29c840d0a76 0x1eec00780e30dc6) (w 0x14ec2c0827b01c6 0x3c3bd8539081a 0x38e0778a5e801f 0x59c35488350d9d)) (q (w 0x5860b0851e82cb 0x14ac53947018a52 0x1dee295859e8eaf 0x1e7e28086410085) (w 0xa3c2e587750c75 0x81450281bd0b0e 0x3bc57d82c30f7e 0x594192829708d6))))))) (q (q (q (q (q (q (w 0x1da2235c00f0172 0x145c350463b8e32 0x163a38cc46b001e 0x3cc38f834b0692) (w 0x20d40c6828701d2 0x8a0b2c00f02ca 0x2a406985178a2e 0x59638c846b02ca)) (q (w 0x80c10783131301 0x59607981648ed3 0x34c16281bb0a2d 0xa1c42787d9019a) (w 0x596235871902ca 0x1bcc28bc4910851 0x1bf420688bd0eae 0x5960b2846b001e))) (q (q (w 0x1bf2235c5290b35 0x3c0b282d30596 0x39c076872c82cb 0x100c20286ec8e33) (w 0x1ef624f86bc8f5f 0x1e0a3dfc00f0d42 0x124c41047d98172 0x93412381e89003)) (q (w 0xc9c39685cb00f2 0x127c350480d8c46 0x149c0e64819801e 0x1e411281e903e6) (w 0xa24396880d0626 0x63c154871f0c46 0x188e0ab87d90ba6 0x13fc406c34d1081)))) (q (q (q (w 0x238414483130466 0x213e17a818f0552 0x27d2311c6230eb1 0x20643ac86230fb2) (w 0xab2311c00f0ea2 0x124446c818f109e 0x1d640b28623081a 0x1972311c00f0f7e)) (q (w 0x269431147bf81ce 0xe061c086968fb3 0x178a40cc40d057e 0x1d9e3b3839d0a7a) (w 0x15523ecc7d91031 0x206627e84fb0792 0x2384154820709f5 0x81e0c7852b13ea))) (q (q (w 0x127c4d289e90e91 0x13ea103c2070d32 0x211434b484f94c6 0x269428b88a9881a) (w 0x1f6420682070172 0x55c09142078c46 0x13ec01f8a628a2f 0x152c567462389fa)) (q (w 0x1bd44a886f68fb3 0x39c33248ad904a 0x14a42e685a09167 0x1bcc2348547115a) (w 0xafc37a800f0dfa 0xafe10386f5081a 0x1e4a2d0c4911641 0x37c07085d91566))))) (q (q (q (q (w 0x1e4e37b87b113e2 0x274c4e585571265 0xd341a783550f26 0x269437983fb0b42) (w 0xafc0b286e90dfe 0x59600782070dfa 0x1e5a103ca7f151d 0x5960078165039e)) (q (w 0xafe2b983d70add 0x84a2d0c3650fdd 0xd4c4aa47938512 0x22f618288ad8a8e) (w 0x26ca499c0b915e5 0x26443fa4963869a 0x2bec0a282c3037a 0x1fd619280ef02ae))) (q (q (w 0x25be0a289910b95 0xaea3fac2d10fe9 0x220c3504973833a 0x1c440b2800f04f6) (w 0x1c023fac7f5001e 0xc448f49b3837a 0x1fd62e687f493b7 0x1c9a3dfc0ed0f7d)) (q (w 0xd3439349ed86a6 0x280e3fa85ce93e7 0x27b2515c8bd0e91 0x28d60b289ed860a) (w 0x2fc221837303fd 0x28d4384827b10ce 0x3742488003039e 0x29562068165060a)))) (q (q (q (w 0x5943fa80ef1456 0xb1c2df877694bf 0x592487c1bd121e 0x100433e4a639456) (w 0x28d443380b9140a 0x124416e8165060a 0x280c3fa8a5f14c6 0x29c6458834694bf)) (q (w 0x2bf2539c529121d 0x1943724a77862e 0xf2403c87f094fb 0x13f427d83450fe3) (w 0x1e74489858b051e 0x14ac3e882950316 0x280c52f80ef05a6 0xc7c0b24295855e))) (q (q (w 0x1fd614a87f50e0e 0x7bc489c2430399 0x27c43304a8183e6 0x3b40738a810322) (w 0xe843f74aaf81ba 0x64407680e712ae 0x1f0c55784e50016 0x14ac16e859f0216)) (q (w 0x2e14a8a0314be 0x2e4502886f0ce1 0xb741fd84910f06 0x1f0e200867e8f07) (w 0x73c4f880e103fd 0xc1443380bf04f6 0x28143e1849102ca 0x59418288670172)))))) (q (q (q (q (q (w 0x28e433341ff8922 0x274c2ab82dd140a 0x203c43380b903fe 0xc14273840d0f06) (w 0xb7424886ff02ca 0x280c14a87f50016 0xb441ac400b94be 0x1a823c1c00b052b)) (q (w 0x3c206816511e2 0x1fd607e89b28f87 0x1f0c407c2dd1349 0x26ce19281b890df) (w 0x280e51a84e714c5 0x1d240c3c52b030d 0x297e295859a946b 0x29520c3c1870e11))) (q (q (w 0x2c16e81ff14be 0x28d40c386ff0f86 0x61e00587c31406 0x61c0ffc2dd08d5) (w 0x1e0c437800b0f86 0x61e0d68a908017 0x242a0d6c15112f9 0x9c4109446b82a2)) (q (w 0x2c440c1427184e6 0xc5c18c8a908f07 0x21be42a85228f87 0x13720d9c3170365) (w 0x27543a4490b88d2 0x5744c2497d8e96 0x280e12682c682bb 0x147a51ac4930d41)))) (q (q (q (w 0x158428e4a5580ba 0x2742419c2131066 0xc8427549d18f82 0xb5407781208643) (w 0x23f616a88fc89d7 0x274a52fc01102b9 0x9f42fe4127824e 0x2a461358a5a94c7)) (q (w 0x1f04109828d0371 0x274c2ab8a5a8373 0x2ae62ac8b1c955f 0xc94077847510a5) (w 0x2af60b8829a88eb 0x1082563c7d50e21 0x76a05ac0b508fa 0x76a23ec11b00ca))) (q (q (w 0x1c43964acf80ce 0x224129886e95b3 0xa1c55b4089811a 0x13e165804e811b) (w 0x1faa129c0ef0f7d 0x116456642cb8682 0x1fae0018ab08f7f 0xa5a053c283014d)) (q (w 0xb4c539429785a2 0x7f60fe831c94e7 0x22a18ec3430bc1 0x14d43ec408b8032) (w 0x178629b8ab88687 0xdda044c24b0111 0x540044377800a 0x29e20a80a68013))))) (q (q (q (q (w 0x1eca3ecc30f1569 0x14e418e47b388be 0x22e1d4808a863b 0x21fa557c26b155d) (w 0x1ac54f4ab1829e 0xb742074ab787ee 0x2ae62c382c8881f 0x2ade1c68ab7071d)) (q (w 0x2ada2aec65f0ab9 0x3bc0fe465f867a 0x2b361b8881a956f 0xa1c046884b0c75) (w 0x46a31dc6cf059a 0x157c0554ae580ee 0x75a575c4e50a4a 0x47a578c1a704d6))) (q (q (w 0xfb452046d78dae 0x14d429c876a95ef 0x99412d86268ed7 0x2bf61df836495f7) (w 0xb042c5828d1065 0x22ca419c1bd0f82 0x18dc0d948b381da 0xa840bf86ae95ff)) (q (w 0x100c26c46af92fe 0x2c3601e843892ff 0x15ca58bc0870289 0x84a58ec21f042e) (w 0x6245304245848a 0xe561ca86ae94c3 0x2c8e17c83070c49 0x241420989470c7d)))) (q (q (q (w 0x1cc59f49478882 0x2ca613e829c80e7 0xc0415082170671 0x2cee1fd8b2c9667) (w 0x11125a2c3010fa9 0x2d1e07082bb00a2 0xebc00e80210689 0xd725a4c36306be)) (q (w 0x5c40034b4b8c66 0x29cc3604b4d82ee 0x9ec5a64a738a52 0x11025a6c2af0dfe) (w 0x17b40654b4f8826 0x2b6a2e8c0030ba2 0x10542204adb882a 0x13625a8c5d11686))) (q (q (w 0x9bc3364b53950e 0x3a419f4b5584d6 0x354331433f85a2 0x1b40ed4b57819e) (w 0x2d6e040809696b3 0x2d763ea83030d2d 0xa82498c0e11261 0x5de0bb86ad0c9e)) (q (w 0x10c2327c2dd147d 0x3bc3cd46ad8832 0x2d8620c858e96bf 0x2d8e0b5816d075e) (w 0xd2204cc0990cd9 0x15fc46b4b65875e 0x2da6181869a96cf 0x2dae1fa8497098d)))))))))) (q (q (q (q (q (w 0x4f22fcc06d0bf1 0x2b6c2e8413d85d6 0x2dbe2bb876496db 0x1a224c0c9810d51) (w 0x2dce2408b7193d2 0x10da5bac2410635 0x9940d94b7781ae 0xa825bcc3390666)) (q (w 0x4625bdc1330262 0xdd43c74b7d80e2 0xfbc262478f8ab2 0xc1c12f833896ff) (w 0x15140b7896684bf 0x239c2b981dd069a 0x130a473c26d00da 0x7f2243c4af090e))) (q (q (w 0x4c43ea4967859a 0x28c5914b818266 0x251a591c62d16f2 0x2a54335494786da) (w 0x5400d816702d2 0x37c1fc4a95803e 0xc6418b8b3687f3 0xd725c1c7810576)) (q (w 0x2e161c8838d0056 0x2e1e5c286351565 0x17a42ea84150d99 0xe341c8802b00de) (w 0x1b3600183710a7a 0x101c1e183bf09f1 0x2e262be853e8787 0x1b325c5c0fd0591)))) (q (q (q (w 0xfe44cb4b8d8ad2 0xc5c0d986210bbe 0xfdc1ae838e932f 0x1f7c15a850c971f) (w 0x2e4620989228fbf 0x2e2a4a3c9470889 0x2842e84b8b838a 0x2bd657a83309727)) (q (w 0x13fa419c2d11065 0x199a5cac19706c6 0x7725cbc14f02a2 0xbdc14d4b9980d6) (w 0x2a3c309817f0c3a 0xae4070829f0362 0x5fe13d8805050a 0x93428c83e50ac5))) (q (q (w 0x17242c28ab908aa 0x2ba437141b18b8e 0x24d2027c75b009e 0x16fc2cd43e587f6) (w 0x29622cdc777058e 0x404027477788c2 0x1d0c38689710df2 0x143e0ce850e809f)) (q (w 0x14dc1b5844b15f2 0x12442db444b8a72 0x1eee57487ba926b 0x117c416844b089d) (w 0xdac287444b81ee 0x14e429b845315f2 0x124449e450f81ee 0x1d34287845b0e6e))))) (q (q (q (w 0x1c3402787bb0896 0x544446404f8e86 0x143e20584548897 0x14e629c85370a0d) (w 0x16d23ddc7e90851 0xc2c55847e98686 0x223616d82dd0da2 0x1a2c44685cd0de5)) (q (w 0x67c595488d85b6 0x2232595c2b7151f 0x12342e84b9b9316 0xc2ec863f1682) (w 0x2e762e686969683 0xb745cd85cd0db9 0x2e7e50986dc9737 0x2e8613d8b4d0535))) (q (w 0x30439889f70e7a 0xc5c18c80c50176 0xc14509829d0e9a 0x2e7c5ce888d04f6) (w 0xb742cb85951736 0x1737 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,1182075622925584638699248678375628351238979588),(4,4685803656946319460251749147918469),(5,92915846799445),(6,99515802632276),(7,8120885333),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,80273342496796),(39,7181353014),(57,7305671852795540676743),(68,1040455773099253903),(69,13892845703),(70,125906363785349),(76,515036255277526834930159779856),(81,3691372576),(83,391843405895991315),(85,1121527164670107874),(88,9187550532977523703905),(89,100067639189659),(90,117661972979867),(91,7748447747163028619411),(100,2028404387190916764624879892971526),(104,959366236768223379),(109,116560313360519),(113,1013428675763691668),(114,212945636320753039272520499204),(125,118761685704851),(129,74961370777936232245657720),(147,9187519006121870884905),(151,34088081924117),(154,51131451678741),(157,53331481591825),(158,7010614031154278482062),(174,591805464999363113123472277638),(175,126457663250575),(176,8560329705974331129990),(177,9194569796),(178,761166616981053492),(187,66498890031566697129222185),(188,828761847171424348),(191,17614340000019892293831591029203386408),(192,88255311515560969450618884),(193,10773348923201055662084),(194,10773389486384832880644),(195,17614360195764928077432756408097587204),(204,810742502202318980),(205,68915560935102388437680260),(208,391858251249393671),(210,7248535631),(212,6375989316),(213,56628540227631),(214,6510329873),(215,262460819745340580137078677510),(216,1153039714859016342),(217,1819512527802261548),(220,1121496924207546530),(227,819750800968704134),(228,1035927981531660455),(229,1035923583082487942),(230,1035927981531652230),(232,279256165937225769),(234,8523368657781697724548),(239,8187977757),(252,47834259185671),(253,981897982156111924),(254,828762948898046100),(255,140754200354985),(259,252563948965760251819355848708),(262,53332488618013),(264,2150158270771006118244576951386156),(265,102266259734690),(268,6778396717),(270,981897982156013608),(273,105015844151461),(278,8560320698774472663204),(290,860289795288826018),(295,7600779218981177393286),(296,17614360195764021198591594200123359236),(297,10134519862),(303,24741763350557),(312,837766848812695697),(322,47832917008403),(328,837769598330101906),(330,17181368489),(331,100616858050722),(332,100062068441142),(335,55528894382125),(345,119860593524764),(351,7248404528),(357,32039670540121858879045636),(369,17181425843),(370,1153025970561015958),(371,262470492037476332793191866412),(374,972895731307806868),(375,8043640691637190017166),(376,1499317),(377,124258908332187),(383,6174498845),(397,3910993502292410744876),(398,3689794720588882346055),(399,1008859098793828405),(400,12819202210),(407,972878684649226273),(413,80273342496835),(414,32039855016569794759639046),(415,127005875314835),(417,4021795574920528740398),(418,887298196832829572),(419,896305396087570564),(420,950348591616016516),(421,124804368744580),(428,17181376695),(430,11953940565911115702276),(434,116561924366468),(435,125358017388676),(436,15053034108739421585474),(439,6913015887),(443,10847144930335655264275),(447,126458200178887),(448,1008861848311341138),(449,126457663250566),(450,126458200121478),(451,1126013719048093846),(452,2150173131189928879590152545517590),(458,1000287592003346619396503273478),(459,1040457421158785193),(460,1153058409375604949),(461,14430150839),(462,15053020595190753755202),(464,923326993851793540),(466,69823436044559763192938646),(467,932334193106534532),(469,17614238573116594006839822205619388460),(470,986377388634980484),(471,119860593524899),(473,11274788904),(481,8560320698775747829966),(483,972894631594926228),(497,941366134325903510),(498,876641),(508,14647106643980540108804),(512,6510313489),(519,1153058409375604905),(526,120411020517526),(528,981902380739747986),(535,71335183677961894102401192),(549,53330340814865),(565,6510067729),(568,192420978090061),(569,52232909922324),(570,137454390010016),(573,986407079945396372),(574,65287897892914873678241830),(579,436899197472735261),(581,55531847475285),(590,22542538678277),(603,1121523865061089449),(607,50581561843748),(625,87970997715007),(628,1153016073479782550),(629,1121515066753286280),(631,3959857188),(633,8486529149602854748182),(634,16779108527),(635,128106796458149),(642,819708464200073269),(647,118210788769875),(650,17248813177),(651,1013428675763404936),(665,14610298722576773791788),(668,7181492294),(670,56630687752199),(671,56631426015279),(672,7969952807728293412997),(673,13221568582),(682,15906472108),(686,33551602663459632861003820),(689,131407076245678),(717,616564265784881550394473627798),(718,140754200232117),(720,8560320698774942482564),(726,88859848212345678522023959),(744,3099179116718851145732),(745,125906229469331),(746,1769950938648330244),(747,123705862881296),(748,1787965337157812228),(749,8188035125),(750,1751958533056086060),(751,1823994134176776196),(752,33551491928950896100589612),(753,1842008532686258180),(754,47834460495901),(755,463918595878346759),(757,126457663250599),(759,4161232928),(760,123151745204276),(761,3318037),(762,3350805),(763,3173137230899041058820),(764,2751758353),(765,10805313564),(766,262470492037476332793191841836),(767,50582702825532),(768,10804756496),(772,3219749),(773,3252517),(774,7969822195093433647249),(776,3350821),(778,3252519),(779,123151745523797),(781,3350823),(782,1769972931565568044),(783,30239858483222),(784,1783483730447679532),(785,8560320698774942154901),(786,1819512527466643500),(787,1842030525603495980),(788,14352044320389790793794),(789,14499618272979467206722),(790,14942340130748496445506),(791,15973769406),(792,32040076422542922959405122),(794,3252549),(795,3318085),(797,9150616485492067303544),(798,72241804080034195042386066),(799,14610298737421724516418),(800,1941645),(801,3318111),(802,2150173130585465956269840052797468),(805,14315123785353289572356),(806,51132458647620),(807,136904701575337),(808,80273342496875),(809,136903627808918),(810,756685010740740136),(811,1026900988382969956),(812,954843394345042004),(813,963850593599782998),(814,819735405523927094),(815,2150158272886700107562519682498566),(816,1035908187637710950),(817,1008886589873487968),(818,810728206269186100),(820,136904768659637),(821,657604719426961424),(825,67623992074276),(826,69823915520285844989608071),(832,119989023840511190087385094),(834,66498890031610684440100996),(840,69218973125751846554730556),(847,6375989296),(849,1026939476591943827),(851,6778658893),(853,5704917069),(854,990912329042010308),(855,262473816140686350512724017158),(857,2150098844208105591415721020260358),(858,123314344747336099095494722),(860,454892702778163205),(862,55531511930965),(864,1153058409375260841),(866,463901001544704022),(868,495452588020785190),(870,3800421136335905292304),(875,564565946697609663854914224276),(882,55616122338037386487177237),(886,1117012568181407864),(893,16845021213),(895,1491011),(896,75264155684703894810968198),(903,12147146780),(906,29140279623709),(908,136349576364152),(910,8560329705973257527465),(911,138001058799764),(912,15089819494550180372486),(913,6789226075725002719382),(914,55531176370196),(915,53332018757692),(916,959359089606967336),(918,1116972980930379896),(924,6107603004),(930,490925348289396781),(935,47833319546887),(939,1121522216397635753),(942,7248248891),(945,827409),(946,56631157776466),(947,144296839352540226358780054595468219531268),(948,12349513891),(949,15301697621),(950,59379802611780),(951,60480052543575),(952,463909248217432086),(953,56631157776406),(954,131401304367238),(955,136904768676023),(956,17181819091),(957,1121522215793655977),(958,51682885394454),(959,1130524467246309524),(960,34088551882774),(961,262473513614020486333089488900),(962,14497276114),(963,1026943866785931346),(964,116558367064148),(965,119859049816219),(966,1013428675763421320),(967,56631627538511),(968,990910679573217461),(969,815249950523097250),(970,32040039506532928642973762),(971,101712879058984),(972,1013428673481703560),(973,101167352037526),(974,101167352135830),(975,70126147029229947958919301),(976,101712878960668),(977,81919253839900),(978,30240126828564),(979,819737051435286580),(980,1116974629257904180),(981,959370087072440467),(982,120960709206197),(983,9150598490336890331256),(984,1035926876180766772),(985,1040455223410622626),(986,963872030854643752),(987,101708449873960),(988,101708449775644),(989,414377898989232148),(990,55531176370205),(991,1121522765482598606),(992,105015642783906),(993,262463237929061735117369688068),(994,950360688727212182),(995,828762947891413043),(996,46733808001044),(997,140752589619408),(998,60480052420678),(999,10134519894),(1000,101166009729078),(1001,6778748988),(1002,32989040254996),(1003,10805018672),(1004,5704687645),(1005,1031443076219551877),(1006,71335183664443397564563540),(1007,4058747614811174461495),(1008,136901613240372),(1009,4697759752),(1010,454896551270432809),(1011,486444290798026772),(1012,36875558263496516393451566),(1013,1918587497101152796676),(1014,67076383744045),(1015,1044961022799610052),(1016,8744801634366122172549),(1017,959382182505381981),(1018,75264155684703895750516887),(1019,138000387637410),(1020,8560320698775009591429),(1021,32989040255012),(1022,6778486820),(1023,828762948898160788),(1024,454916894383292445),(1025,60480052568151),(1026,34088551882790),(1027,6778789973),(1028,1126024165750956215),(1029,454892702644117542),(1030,108308070047804),(1031,16711950505),(1032,3557179412),(1033,6510313504),(1034,15973703870),(1035,3557163040),(1036,1044961022799347876),(1037,6510133256),(1038,999469),(1039,8187715629),(1040,55531511914578),(1041,136904768757941),(1042,1026919676791791668),(1043,1026920776303419446),(1044,67076383940677),(1045,66498779058364432614293574),(1046,123709488152759),(1047,1121499673590669445),(1048,7248150545),(1049,8560329682332012585122),(1050,1121496924677243028),(1051,53332488224785),(1052,67623992074260),(1053,6510133316),(1054,67627213692996),(1055,6174695484),(1056,50583239688252),(1057,55531042111558),(1058,46734747344916),(1059,1153058408905744568),(1060,120411020517574),(1061,828761849185280148),(1062,6510256157),(1063,70126147164364328347664516),(1064,436895898602676292),(1065,16779165879),(1066,117661570228358),(1067,30240126844950),(1068,972894631594008597),(1069,1044962122512515238),(1070,8560320698775009263749),(1071,47833453846550),(1072,1121523316177813670),(1073,8188166197),(1074,6174507059),(1075,50581561843732),(1076,8449599696438547349637),(1077,1949883),(1078,69823804902881143901438114),(1079,71939609680763667063554182),(1080,6198542904664877498400),(1081,6510329948),(1082,828762947488743560),(1083,7674566190327676371077),(1084,7674732831760427630725),(1085,1548463),(1086,136904768659640),(1087,4026867744),(1088,788221754749403278),(1089,46732801359901),(1090,8188108892),(1091,6510329885),(1092,136904768659625),(1093,8449626711987856973988),(1094,141303955791924),(1095,1026940575633997924),(1096,9194709062),(1097,794653),(1098,113260906021007),(1099,34088887255057),(1100,6510256160),(1101,100065222246449),(1102,98962556485665),(1103,14227873876),(1104,67626274054214),(1105,116554742792225),(1106,119311306784854),(1107,8043636202331884937358),(1108,1008859098928291860),(1109,15905554492),(1110,6778691644),(1111,463926291117498400),(1112,896317493198864519),(1113,98966181019700),(1114,463922444504588329),(1115,495452588557656105),(1116,7969822201691711471749),(1117,67627347927110),(1118,6778691637),(1119,118209849516195),(1120,8188108860),(1121,6778552356),(1122,972878685320429701),(1123,990910679573217413),(1124,972894630654935133),(1125,1121523316177961144),(1126,4563542024),(1127,4563738641),(1128,463918595072901142),(1129,123709488275606),(1130,846777897162416149),(1131,56630687973398),(1132,1116974629257912402),(1133,1044962122310688903),(1134,972894631594852533),(1135,1022420481855627428),(1136,1022418282630906004),(1137,118211795779765),(1138,130303671771268),(1139,9150616477238951223313),(1140,8523224525002509566087),(1141,60480052453414),(1142,8449437547608159715461),(1143,140754266480703),(1144,46734747541533),(1145,16778772591),(1146,77681785940487371027021960),(1147,982950687764386498554651525143),(1148,56631627538470),(1149,7969952822021810364549),(1150,1121515066753286292),(1151,12214313014),(1152,15435874365),(1153,17181917247),(1154,14647138180723541983236),(1155,1130533264211607716),(1156,140749166706850),(1157,1153058408905703584),(1158,1474621),(1159,77682044239922806981468310),(1160,54432000286740),(1161,1035927981732978822),(1162,55529364168745),(1163,7248551984),(1164,59380406648868),(1165,6510116872),(1166,828761844017274965),(1167,382843355748802580),(1168,876592),(1169,32040076422541273222185026),(1170,1152978134153748521),(1171,50581092057133),(1172,53332421550148),(1173,855771900198133895),(1174,463924642386993193),(1175,8117540287063797440645),(1176,391843407506776071),(1177,81920394960978),(1178,67076719550524),(1179,59380003897423),(1180,6913040469),(1181,876604),(1182,876636),(1183,6174507067),(1184,1117010915222388856),(1185,6174384160),(1186,753723),(1187,32040260885476760617140228),(1188,56631425687559),(1189,59380540940324),(1190,56631426277455),(1191,105007051849766),(1192,59380540940356),(1193,122407539720160235898421252),(1194,59380406452284),(1195,108312969494662),(1196,26391030702085),(1197,8043636202331213807758),(1198,137455598305470),(1199,968378385771675814),(1200,15973466235),(1201,1044961018638082117),(1202,47832447107091),(1203,100617461874836),(1204,1819512527466668073),(1205,981902380337037398),(1206,8412688192243149996164),(1207,1126026363431813270),(1208,876597),(1209,91812912316438),(1210,1121517267924459668),(1211,6778650672),(1212,137452846637246),(1213,123159329734855),(1214,77380439942792452984569952),(1215,8302025743848468381841),(1216,103366442377268),(1217,1130504673687797908),(1218,70126220951332925597876358),(1219,7969952822025031950483),(1220,140754267455694),(1221,4161183785),(1222,53331616104480),(1223,6778798157),(1224,16040902799),(1225,463924644199129120),(1226,8560081976655523119113),(1227,144296839149656701945826493130459018575876),(1228,56631426162767),(1229,32988368994321),(1230,855740560223731750),(1231,131407076188294),(1232,131407277514886),(1233,53332622876701),(1234,16711950520),(1235,7382802480),(1236,92369111253032),(1237,884753),(1238,6778552380),(1239,1153058959198314630),(1240,15101255890),(1241,16711606450),(1242,7969822202791223001223),(1243,6778552373),(1244,6778748981),(1245,118761685926071),(1246,6510329888),(1247,7969822201690503389317),(1248,118761685434515),(1249,118759605018759),(1250,1049447026616762533),(1251,972878685320413319),(1252,53328461668369),(1253,1121526065091354820),(1254,91816133959767),(1255,9187519006128649724039),(1256,6789226072425796648999),(1257,1121527164602982497),(1258,1153058409308528824),(1259,55531914567716),(1260,56631627522084),(1261,3136216737647807332357),(1262,1126026915805282482),(1263,6778429481),(1264,15906349242),(1265,6510256195),(1266,391858251249369095),(1267,815244451354149009),(1268,6510313501),(1269,120960977617050),(1270,55531847458869),(1271,1013430876733325493),(1272,56630687997974),(1273,108308405592124),(1274,1031427680908943508),(1275,1761493),(1276,1121513419298078901),(1277,959367887847833764),(1278,14026326084),(1279,29140413816852),(1280,46732935602205),(1281,8818399452329718177942),(1282,828755250236260497),(1283,4161183776),(1284,8188108853),(1285,1153058409308528856),(1286,1013428677374115933),(1287,884795),(1288,8302007727800557535380),(1289,136904768757976),(1290,118761685926023),(1291,118761685901447),(1292,136903627808903),(1293,1130540411641463015),(1294,7969961814929628725395),(1295,69218973125751839574630450),(1296,81917643235378),(1297,140751515803838),(1298,34088081924113),(1299,138003206561927),(1300,950360688592978068),(1301,1026943866785931317),(1302,990910679572709523),(1303,32988570296337),(1304,972865490509692949),(1305,1157556511042060466),(1306,1116958684795871317),(1307,123709823844560),(1308,901137),(1309,15906472125),(1310,120411020517511),(1311,1121523315305283753),(1312,7382630441),(1313,7248511029),(1314,6308945987),(1315,3557179428),(1316,87971266215999),(1317,136904701567145),(1318,1062977070777794597),(1319,972895727750643848),(1320,17181425775),(1321,8486475169637500305542),(1322,8560329705973257265287),(1323,83016819294246),(1324,136904768684215),(1325,7382769712),(1326,100617260679318),(1327,591805464999363113123472277637),(1328,574474000483725265364055031941),(1329,2150158270771006118239079124811820),(1330,53330340872209),(1331,138003139313814),(1332,972885833756622981),(1333,136904768659639),(1334,1071974922103275670),(1335,136904768676021),(1336,60150848751903525773131908),(1337,1121523313090568342),(1338,16711950517),(1339,262470492037476332793527459884),(1340,123155436830816),(1341,53332622876752),(1342,55616122157887351930658825),(1343,5369094183),(1344,574473698252265855907775185030),(1345,118761685573767),(1346,118761685328007),(1347,1013429776952729733),(1348,1022438075987951764),(1349,17946728128607861300258957993254961196),(1350,136903760986196),(1351,2150098843603716459575852614696964),(1352,7382769705),(1353,71939646596753318401589398),(1354,828759099802148880),(1355,2150158272886700134584118252052486),(1356,1193490186344906756),(1357,2028404386586195586886435954900998),(1358,1008926177124515936),(1359,262470492037476332790507159556),(1360,1126030761008660642),(1361,53332153065540),(1362,14161494171),(1363,972895727750643847),(1364,65289927286972264288927876),(1365,8707908163811694452869),(1366,51682885648463),(1367,1121523316176986153),(1368,53330340814877),(1369,119687567288493311217205314),(1370,46733271146525),(1371,101167352160404),(1372,1130507972356915350),(1373,1067476821242126496),(1374,270245118056177705),(1375,2751758344),(1376,117661570228361),(1377,1463728156904374316),(1378,1071984270166999175),(1379,9150404781666843664404),(1380,972878685320405128),(1381,463904850171043881),(1382,56631359102984),(1383,26391030841351),(1384,463901001410486280),(1385,7969952807728964501637),(1386,56630687957060),(1387,4161241129),(1388,9150242665829321703544),(1389,51682885427219),(1390,982950687764418027600803602470),(1391,981894132925939847),(1392,981889184855023751),(1393,7969952807728964616339),(1394,7969714098256210960517),(1395,7969961814929762943112),(1396,876585),(1397,136904701681871),(1398,109408185655376),(1399,891803995751981191),(1400,56628540153892),(1401,55531042127892),(1402,137454925873200),(1403,14026653737),(1404,7969961814929762992278),(1405,224857241894961),(1406,116562259910788),(1407,1463728157239992364),(1408,7248404551),(1409,55531914371117),(1410,56631157776435),(1411,4161183792),(1412,53332622925904),(1413,1842030525804879918),(1414,8117540287062857785477),(1415,463926292795285545),(1416,1319612968828518444),(1417,7248502869),(1418,14497276102),(1419,932349587208978577),(1420,243207025469734916),(1421,90713736257586),(1422,5369077797),(1423,959370087072440498),(1424,50583374045252),(1425,262470492037476332792990400541),(1426,67707889651730002742968516),(1427,2150098843603384418180325745795078),(1428,32989308690452),(1429,17613609736706072651362042559250710532),(1430,7248412713),(1431,7248535643),(1432,7248240693),(1433,29140078297108),(1434,507949),(1435,262474118076930293647676858374),(1436,12818284576),(1437,7248551977),(1438,7969880750134926672005),(1439,7305658333200229924999),(1440,262471398731841019023376564228),(1441,243207025671061508),(1442,30240126902292),(1443,423386197420032007),(1444,1031444175731146949),(1445,14315123807345938309124),(1446,17614035657403322253988199937570127876),(1447,51683154124822),(1448,232759024621524324023240015876),(1449,68010194902618800041107589),(1450,11275468849),(1451,1008923424519667808),(1452,26391030841361),(1453,7674566190327542120583),(1454,1008859096780546068),(1455,12349530278),(1456,1126024166355148978),(1457,1126017018657079459),(1458,65894242622850078675615876),(1459,56630687719446),(1460,126450682798133),(1461,53331481591837),(1462,232759024621528827622867386372),(1463,67626878091351),(1464,92365487046696),(1465,121507309953064),(1466,4095654600562530762796),(1467,990909030104334517),(1468,1819512527600934944),(1469,418863904819781661),(1470,6789122477538799657095),(1471,53332622827552),(1472,418865005472260125),(1473,2150187974379776882291625731211270),(1474,11953940565911384195142),(1475,17614299425299583302709274226899599426),(1476,56629077106735),(1477,1040435979809603719),(1478,33551491915428551205388304),(1479,97926681115946608679256068),(1480,262472306053444602186170990658),(1481,3099179117818564100100),(1482,8707894651364685815941),(1483,9664471073),(1484,26391030824965),(1485,1157562005847801911),(1488,17614035662355989179312936250324959236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752600,get4 s2752600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13625cec4a509b1 0x173438343e387c6 0x10fa5cdc2d51736 0x26664cc83d50af6) (w 0x6ec06d82870589 0x14ac3e98732973f 0x1e343988499096e 0x3437786930606)) (q (w 0x3bc169811f173e 0xb140f184b68f1b 0x1e403a8659051e 0x78e16980ef0f1a) (w 0x71a3c6c4990fa5 0x2e7e28e851b00c2 0xb22215c3550855 0xd4c4a8406180c2))) (q (q (w 0x2e962c4844c9747 0x2e9e1ef801d0705 0x2ea62af83790a35 0x2af25d5c1b30661) (w 0x2db45a84abd861a 0x2db6094831296a3 0x11325d6c4850739 0x11325d7c3470692)) (q (w 0x17242c285991342 0x173419883150b8e 0x27dc32c4bb188ba 0x239e1ff88e69767) (w 0xbd418587a3054d 0xa1c4d94bb58526 0x2ee629284fc976f 0x1ccc5db89df0ddd)))) (q (q (q (w 0x14a436c82d51196 0x19625ddc2d50b3e 0x20cc079810b14c2 0x1adc2948a73067e) (w 0x1cca19fcbbb05aa 0x2edc37789df024e 0x1cc419f86d907f6 0xd0a093cbbb08d2)) (q (w 0x19da19fc5a70b4a 0x194036812102aa 0x1e1439783711036 0x26cc4d2858d0e62) (w 0x1cd416a81e30db2 0x23cc52d4127824e 0x8a43ee41e384d6 0xc140f986930f1a))) (q (q (w 0x164c32c80790312 0x1b6414a82970376 0x161c2c5828f03c6 0xb5435b89b3064a) (w 0x11a43988bb70dde 0x3bc16a879b024e 0x6264c785fc824f 0x78e0b681690a45)) (q (w 0x7ac540807b04ed 0x5a40b3801b0406 0x9542b742098412 0x9de2a38a39152a) (w 0x118413b877b0d85 0x269452d86be84ef 0x5413b865504d6 0x47a13bc01f0036))))) (q (q (q (q (w 0x76c00a80650f9e 0x19840d3829d0172 0x277c13586c31196 0x9ec00d8015003e) (w 0x245c35f4295860a 0x151c182801b1762 0x9541378a94852f 0x82429586c28fbb)) (q (w 0x1a943ee8503052e 0x22fc32e843b052a 0x7c23087690cca 0x147214bc01b002a) (w 0x1a9414b86c70a52 0x199413b8557052a 0x5a445f87690cba 0x54230843b02da))) (q (q (w 0x206213bc01f0036 0x80c4ef86c30a4a 0x1b1c14ac16d02ce 0xb6c33282dd0caa) (w 0x7c00a801b04ee 0x170c4d08452852f 0x16543e787850b0a 0x6c00a84610876)) (q (w 0xd9427e86c29033 0x114c1c1839f13be 0x6c00a89f701e2 0x2064230816d02ce) (w 0x195433282970a06 0x7c13b82dd05b6 0x1da213bc01b002a 0x25343b2429785b6)))) (q (q (q (w 0x206618287fa8ed3 0x1b3c14b8acb0cc9 0x20ce00d8015003e 0x23ce1b88a510a19) (w 0xd0c3b384950b65 0x1d9440d84af00d6 0x15642ba857b0d7e 0x2594286850b0b9a)) (q (w 0xc6418b837111e6 0x1ac40d38833062a 0x1b3c13b86bb0d96 0x206e2a389168ecf) (w 0x206c35f85cd0b91 0x2c1c18a88030aae 0x1f74104852b0cae 0xabc3b386a505ba))) (q (q (w 0xa5c33282770d76 0x5400d801f0a06 0x26cc32e42098d9e 0x6c367816b0412) (w 0x1c02104c01f002a 0x1d9e0b681690036 0x1b1c3b382950ca9 0x9dc14b86650412)) (q (w 0x6c00a801f0d9e 0x9de16688be8413 0xa5613d88830d0d 0x296c248832b098d) (w 0x2a944d8429787f6 0x5540a082970d7e 0x27dc35b8a390cd6 0x5400f83150f9e)))))) (q (q (q (q (q (w 0x155c21d820f0036 0xa5e0b4816d0a3a 0xd3435283970d85 0x2104354826b1042) (w 0xc2c3ec8331107e 0x5400f84810046 0x140436146878036 0x101457e88430aaa)) (q (w 0x56c34384d907da 0xdac0b3820308be 0x28e4335851f052e 0x5b428e85570d6e) (w 0x6c00a801f02d2 0xe344b186c28a03 0x59c1fd88070ada 0x147c1b585010d7e))) (q (q (w 0x5b428e85570d6e 0x2d241b3450182d2 0x1e4446e83c7094a 0xae413d86a9001a) (w 0x234c1cd80dd0cba 0x108c00d8015003e 0x1a921b3c45b082e 0x29041c88255132a)) (q (w 0x5a40b383fb14b6 0x19ac1b386be8cd7 0xde42ab82970a02 0x5a428f851d06d6) (w 0x58214bc6c702da 0xa5c0b681690036 0x1e8c15542978d8e 0xbd4182830b0d52)))) (q (q (q (w 0xd0a1b3c16702d6 0x214c32e82b7046e 0x16942e583150662 0x16dc2dc85790b46) (w 0x6c00f86b1128a 0x11bc21f4501802a 0xee4326466b8826 0x195c10c82e68c9b)) (q (w 0x7c4b486a50a4e 0x1ac4316801b002a 0x15ac5c242198d96 0x8643ae856b8a8e) (w 0x18d400783670662 0x19ac358864d0c7e 0x5b4363852306d6 0x297235bc6cb02d2))) (q (q (w 0x7c18b865d01de 0x5a400d801502d6 0x111425e89228d9f 0x83c00f895b01ba) (w 0xf441d486cb0d62 0xc5436782190672 0x1404335864d0d6e 0x5a4291836b07ce)) (q (w 0x3c1b386c702da 0x1aec437829707a2 0x6c363816d02d2 0x7c00a8bb28a03) (w 0x26c42e746b78036 0xc542e585c90b0a 0xaaa367c5010b22 0xc144c086a9022a))))) (q (q (q (q (w 0x168c22785b705ea 0x1d9e0b3816b0b0a 0x12443b385cf0b85 0x140435b85910972) (w 0x210c27f86c28b87 0x1a1c26c83ed15fa 0x55c20e83af1576 0x59c2e186bf08be)) (q (w 0x1b3c211836b02da 0xde435b843b0f9e 0x5428086c703c6 0xebe20284d883c7) (w 0x54280c7cf08a5 0x1b0a2e1c45f0876 0x15b435285470a4e 0x1afc1fd86879482))) (q (q (w 0x6c4d085570b86 0x170e363829703c6 0x2d241af85a916c5 0x9ac2b7854509fe) (w 0x5400f85270caa 0x1b3e0b681670036 0x15bc3ae85a50431 0x1b3c32b85471182)) (q (w 0x157c34383f707e2 0x155c00d8015003e 0x1aec007865906ce 0x7c14b81e30b86) (w 0x78e363801b002a 0x7c00a85010cb5 0x12042dc42198036 0x59c27d42978872)))) (q (q (q (w 0xfe42d6450182da 0x17f431f861902e6 0x235c21f83dd0c5a 0x13c41ab85770b4a) (w 0x151c4a885b50eba 0x200c47c898f047e 0xdc436586b109c2 0x15522e1c00f06ce)) (q (w 0x140427e861986be 0x59c10185c30d86 0x6c007865902da 0x248a280c015003e) (w 0x18a43198b8507f6 0x19343b7843f07ba 0x16e42ba85770b4a 0xdc436586b10b6a))) (q (q (w 0x119451b45c3801e 0x10fc24084bb0d7e 0x141c2ba857b0b6e 0x13fc1a6838d07da) (w 0x59c1b385c30a8a 0x3c32c86c302da 0xdc400a801f0036 0x13fc1a6838d0aca)) (q (w 0x59c36185c30a8a 0x3c1b3837102da 0x14b20b6c20903c6 0x1644280816d09ce) (w 0x5b610481e30a06 0xa5e1a684ed052d 0x5400f86b70cb5 0x80c18943678036))))))) (q (q (q (q (q (q (w 0xdac10c4501841e 0xaaa10cc5750a16 0x1aa40b3816b0a02 0xc2c10c85b682cf) (w 0x78c1b38023093e 0x45400d8015003e 0x78c0d385011302 0x7c00d80150cba)) (q (w 0xb5c1898980822b 0x83c10181150d4a 0x8240b681670d52 0x5b432d86a904ee) (w 0x45600d801f002a 0x5ac0b480f714b9 0x7c00d80150cb6 0x197414a836682cf))) (q (q (w 0x7c00d801502ce 0x2fc06380e4802b 0x5408a401b84f6 0xfa4536401582da) (w 0x1a0200fc14507ce 0x104421440e5817e 0x93c1f3813e822b 0xc3c011416788a6)) (q (w 0x5ae1ef838282d3 0x13fa0b6c83f0851 0x1db20f1c5451692 0x284a101c34f0a96) (w 0xf0426d42098a4a 0x8662d48988841f 0xd941e583bf0139 0x127c41f8844849f)))) (q (q (q (w 0xa5622f8b1484ef 0x541a4834708a9 0x16da1b3c43b0f9e 0x126c10143e98902) (w 0x126e05c88c88407 0x207c186817d0ce5 0x5944fc86588a03 0xd141a482930ca2)) (q (w 0xe841d3836712d6 0x27e20b2c015075a 0x170e00a8349068a 0x15142a389cb111d) (w 0x124453a8a9c8c67 0xd1431985b30d03 0xe841d385c30cb2 0xd4c41e8015075a))) (q (q (w 0x18cc4c285250cae 0x5941a383450696 0x541d383a1075a 0x59617885c30cb2) (w 0xe842e186810cb1 0x18ce00a83ad074e 0x38406f833d084d 0x1d9425884af11ae)) (q (w 0x10343288a75153a 0x198431982f10cba 0x170c32c896b02ca 0xe841d383ad06ce) (w 0x37c32f4165802a 0x16942ed45c381c2 0x22da2edc1650cca 0xd9c4b583710ab2))))) (q (q (q (q (w 0x541d083a7075a 0x19442ed85c28c67 0x25ac31983710676 0xeb41d383a106ce) (w 0x19443198631002a 0xdc4206843f0676 0xe841d3836712d6 0x19522edc015075a)) (q (w 0x19442ed86318016 0xe841d3836712d6 0x13fa2edc015075a 0x2692319c1990aaa) (w 0x176c32e865f85aa 0xeb41d083a7153a 0x2ae442945db802a 0x19742b181cb064a))) (q (q (w 0x195431985c30402 0x19441a587ef0a56 0x3740b283450676 0x12bc25883710a06) (w 0xd9c4b5840d0eca 0x541d683a1074e 0x24e432b45c38bb6 0x277c31845c38b86)) (q (w 0xe9c1b3896b0ca2 0x176e00a83ad0742 0x1fba318c1650cca 0x1984318888f0a4a) (w 0xe9c1a2834b0b86 0x170e00a83ad0742 0x1fbc29288d70cc1 0x25ac20683450696)))) (q (q (q (w 0xeb41d083a706ce 0x195a2e1c5c3002a 0x59433285c30bb6 0xd241a28b248b87) (w 0xeb41d085c30cb2 0x19644078467002a 0x292456b45db8b86 0x10d44d28105021e)) (q (w 0x223c3198205025a 0x1954011830f122a 0x5942ed83a70cca 0x118c1d6834b0742) (w 0xd141a485c30cb2 0x119c5924023802a 0x19640118349068a 0x541d683a10b86))) (q (q (w 0x104c597843e8047 0x43e24682b2820b 0x119446e81690cc9 0xfec25784c082cb) (w 0x16dc0b28a9d0b87 0xd241a285a5021e 0xd9c4b5800f0cb2 0x541d683a1074e)) (q (w 0x75a087c0230e5a 0x19541a1825914fe 0x19842c0852705c2 0x2e141b8843d063a) (w 0x1fbc27f863502de 0x15142a584b11566 0x16dc2d984c1111e 0xcec328834b110a)))))) (q (q (q (q (q (w 0xd9c4b5800f068a 0x541d683a1074e 0xfec08780230e5a 0x43c24c82b2821f) (w 0x541d683a1074e 0x2a742328430821f 0x3c32c8349021e 0xd9c4b580230e5a)) (q (w 0xd141d683a1074e 0x5a42db4165802a 0x237433281650902 0xd140878a9d08ca) (w 0x25ac00786590692 0xeb41d083a706ce 0x43e011872d002a 0x151c4478b1b09fd))) (q (q (w 0xd141a585b90a8a 0xe841d3810f0af2 0x5961828015075a 0x35c21b84650955) (w 0xd140b2866511ba 0x1cb400786590692 0xe9c1b3896b0046 0x59600a83ad0742)) (q (w 0x1cb400786590fe6 0xe9c1b3896b0046 0xd141a483ad0742 0x2ddc3328a21002a) (w 0x15e40b284810b5e 0x1cb40078659021e 0xd241b3896b0046 0xeb41a283a70742)))) (q (q (q (w 0x55c0454023802a 0x5962bb8442821f 0x20820b4c5a916c1 0x60a12cc5b30aee) (w 0x9f414d829d018e 0x34c32d42b385ee 0x3cc32d42e1819a 0x1c432d431d81d2)) (q (w 0x1e432d433b80ee 0x14fc457434380ea 0x13dc21a434b89c2 0xe861568367878e) (w 0x215a21ec8650fc9 0x10458644f7834e 0x35401a88f50b03 0x98e13181b28b5f))) (q (q (w 0x11322edca551309 0x86c19c463186f2 0x106c4c3421b8442 0xc442a685b88443) (w 0x5360a689c88623 0x1940e98a570235 0x19461858a2e8c67 0x2cf232bc4e51771)) (q (w 0x1966463843509a2 0xd14057836713f5 0x2374268811d138e 0x134421c43458866) (w 0x212c4fd89c7138a 0xd142c6841b0692 0x16bc5148658868b 0x3ac2284345868a))))) (q (q (q (q (w 0xe7c1d484aa8b5f 0x198624c820c8cb3 0x19ba340c35f1421 0x288c2018315144a) (w 0x136c25384a503f6 0x119c0ab826b0f96 0x16443cb868b111a 0x1bd448687d28d0f)) (q (w 0x101420181fa8d63 0x8661d482188d6f 0x1f2c26d83c1095a 0x282c4d281570d0e) (w 0x11a4509468788d2 0x187430181528d87 0x1a1e2e686868d8f 0x2612365c15b0245))) (q (q (w 0x120435846cf90aa 0x9bc32846878d0e 0x1cb6337868b0d63 0x1a1c23484db02b6) (w 0x3d407586648d0f 0x1a1e2e686868ebb 0x75407f80f9175d 0x1d9e34386f281f3)) (q (w 0x64427d87f109f9 0xbce05a82f28f23 0x177a3cbc281151d 0x9842b947dd8062) (w 0x1a2c4868a2e84c3 0x1fce054844e8fe3 0x11e40ea80af0b1d 0x139420b87f30866)))) (q (q (q (w 0x105c50a40af8026 0x11e43ed866488f3 0x11e620b86a9015e 0x19941be875d08a1) (w 0xf3427f803d019e 0x7ec5a483c70862 0x18c4272841708f2 0xe0a23cc45b082e)) (q (w 0x1bba1c1c849147a 0x117c23286f1001e 0xe4429087b08c63 0xf7c03e81e703c2) (w 0xfb435b81fb07c2 0x129403280190026 0x47408d84330782 0x106c00981571166))) (q (q (w 0x1bf400786ef019e 0x227426341e18d0e 0xaea0f3c48107da 0x10462bf8411151e) (w 0x1bbc00789b10de1 0xf040fd84a508ee 0x13b447386f48a43 0x1b40ee88cd0ae6)) (q (w 0x9b62c886d104da 0x169c12e82670311 0x22142b985750b4a 0x149c28d41898a8e) (w 0x1bac0c486f509ca 0xf841e883ed0df2 0x9b4201866f07be 0xfb429084030cde)))))))) (q (q (q (q (q (q (q (w 0x196420341898902 0x10720c4c3c10312 0x36c553425d81e2 0x624252884902d6) (w 0x1de422640db899e 0x7ec5d383e104cf 0x6241e084cd01b6 0x62620b844c81b7)) (q (w 0x101c4bd83a90952 0x12a206dc3c101b6 0x132420383a908b6 0x1cb206dc3c101b6) (w 0x1bcc252826d8d6e 0x1bc400786ef03ce 0x1d9c37e40db81b6 0xf7c13340db81b6))) (q (q (w 0x11640c4426787c2 0x36e0f380da8313 0x1bc20f3c3a90f7d 0xf061b587b11092) (w 0xf7e1d183a9080d 0x79c37887b10719 0x1ab41a6850307da 0x79e1ef80db08c6)) (q (w 0xfb423283c10719 0xf0628186ef069a 0x36c1e086310861 0x1bbc0f386fd0832) (w 0x79e1d183a9080e 0x10e41a6890d12a9 0x285405683ad01aa 0x151c203845711a6)))) (q (q (q (w 0x1aa423c86f508fe 0x10641d183a901b6 0x2a6403740ad8b52 0xdac1c683910056) (w 0x9ac05381bf00e6 0x2e419886e905be 0x51408d8315064a 0x1c407689c30102)) (q (w 0x1644375846502b6 0x1144868091024a 0x16a420c847f07da 0xea4204840701b6) (w 0x1ce05686f10746 0x11940f088c70759 0xea4354840700e6 0x1bdc05686f10746))) (q (q (w 0x36c377841903ce 0x3c14a86f080e7 0x19bc0ad8ae48123 0x243db826b0fe2) (w 0x1074554858d03f6 0x1aa415780f71376 0x261be83790c62 0x3e408d807905bd)) (q (w 0x240ab80f10f66 0x109c41285910d52 0x18c441f88450172 0x1bc4185849f0122) (w 0x17842834009801e 0x25142db85750b4a 0xdac00486f70622 0x109c1a786eb0122))))) (q (q (q (q (w 0x2624f830b107e 0x127c00489e90de5 0x2461a788508013 0x1142053c07116b5) (w 0x35447d40ad86fa 0x194c054834681b7 0x2b2054c1891432 0x129c0fd40ad81fe)) (q (w 0x231c054897481ff 0x3fa054c41708b2 0xf2c1b240ff894a 0x151c3f3403b8076) (w 0xf4c4cc412586a6 0xba411282448313 0x20742bc8abc837f 0x79e4bc885483c3))) (q (q (w 0xaaa0fdc30b0d25 0x9160c984fb0466 0x13fa174c00f0e61 0x222a1a3c19706c2) (w 0x5a400e437d8326 0x3cc47441698abe 0xf0614382cd075b 0xf061e0808d0045)) (q (w 0xf0416680e903f9 0xf7c06683c087bf 0xf7e5a484f88783 0x1cbc37888830d29) (w 0x14942cd88b0884f 0x71602f81c505aa 0xf2e1e783cb1395 0xf3e06780d5074d)))) (q (q (q (w 0x115e25284a70439 0x1942111c28d0445 0x55c5ce445984d2 0x8e41db85fc88f3) (w 0x251419c83330b72 0x3b45be447f9286 0xa9c14580228953 0x13aa264c2ad032e)) (q (w 0x1bb2266c15708d2 0xc72267c4a5094e 0x56458b431d81ee 0x148620f85ae89db) (w 0x2412274c01509d1 0x3f4495459b948a 0x10ae063842a81fb 0x6a2d7ca45128d))) (q (q (w 0xd04208401b8006 0x104649e847e8683 0x293223fc1cf11cd 0x109452184bf0a8a) (w 0x8a212c305069a 0x63c4274631802e 0x16da1cbc4e5072e 0x1372237c5a508de)) (q (w 0x15c5544651841e 0x117c0ab88c50242 0x294a329c0f1052a 0x19962c2839f144e) (w 0x1372337cb8f0721 0x56c30644dd84ce 0x1aa618a8a228c1b 0x1dc2356c5870f39)))))) (q (q (q (q (q (w 0x79c43646b7834e 0x1b460d5899683cf 0x171a374c0dd13e1 0xb3c2cf45a98b52) (w 0x12bc24b8b22859f 0xfec4de84c70962 0x163445c4497829e 0x12944f746f581b6)) (q (w 0x33453844a58832 0x12a237cc28701a6 0x3ac4e0475d82aa 0xb2a3b3c45f01d7) (w 0xd4c2168af3077a 0x152c2f0876e8597 0x16dc2dc85750b4a 0x96c2af8af4877b))) (q (q (w 0xef42d1833f0dee 0xc4417f85b70b72 0x120407f83d10dd6 0x26004868a81ff) (w 0x68e2ad81a30a11 0x26ba1dec85f0571 0xc2c3c646eb8b2a 0xfec330868a8def)) (q (w 0x1a1e34386f38de6 0x26123b8c57d1259 0x163a3bccac111b6 0x2022059c0b50166) (w 0x3f23c6c2130fee 0x14642e540fd82b6 0x104426347b188aa 0x1efe24c830b0823)))) (q (q (q (w 0x13e427f81910a61 0x1f9e18c85dc8fb7 0x776015803103b9 0x1302130c54d04c1) (w 0x143a1f9c3f30962 0x143e4218af306d6 0x1ca3f8c23511c9 0x1a1c37e86f1001e)) (q (w 0x1362039c6f304da 0x1a2c486815901fe 0x1bcc378800f0dde 0x1cb434386fd00e6) (w 0x15dc20987e880e7 0x119403940ff86da 0x1bf4378800f0dde 0x1bba039c6f30d0e))) (q (q (w 0x1bf403989f70012 0x55c52740098d0e 0x57e1f3815e80e7 0x2541e2808b080d) (w 0x22e04080710136 0x20a2136c30f0fa9 0x1ec16f43e78772 0x14ca209c11b023a)) (q (w 0x17cc06582850632 0xb40c1860f0c16 0x17ce5a38b508a67 0x22305c3fb14f5) (w 0x41c37a46878e3e 0xa0c3cb41078216 0xa1c16689fa8217 0x1bbe07380228d17))))) (q (q (q (q (w 0x1bc60cd80cd0045 0x61a379c2490399 0x9ec3c082bb047a 0x6063078180830f) (w 0x183e34a800f0d25 0x14e02a8053058d 0x1bd63a0800f0e69 0x1a4a10fc21f0541)) (q (w 0x1c1a37ec4910932 0x186427d471f88d2 0x186629284e50cae 0x1862396c2dd1195) (w 0x1f6434646198332 0x82454887068f2f 0x82639685570da6 0x139410480b11735))) (q (q (w 0x8264658a0b0a4a 0x65c217471f8e3e 0x1fbc2aa836509f6 0x8040e18855073e) (w 0x13945cf851d0a36 0x10be16e89d48387 0x272a396c3050e4d 0x2418289f31156)) (q (w 0x1e4438f8491072e 0x1394104842f0b2e 0xe5a217c7030a4a 0x119c21743978a4a) (w 0x2abc36942098412 0x13e2104c71f0412 0x149452c442f93e6 0x7160e289ce8b2f)))) (q (q (q (w 0x3a44ea85bf0585 0x149427280b105aa 0x2c60e28023051e 0x165a0e2c7f514e5) (w 0x119c210471f88c2 0xd844e585530f1a 0xe7c42a851f0382 0x5427285250022)) (q (w 0x2c4009871f0746 0xf8420341c18b2e 0xd3439681268a3f 0x240e087ef0ff2) (w 0x2c429284e50782 0xd8400b40b18412 0x1c7e38f82088383 0x1682396c57910c5))) (q (q (w 0x179434b478d802e 0x29ac093873d0fd3 0xf04004852508d2 0x824058871f0b2e) (w 0x1c7422481c48163 0x243c2df82c10b16 0x1b0425b81bd05a6 0x3bc54941c58a52)) (q (w 0x14a416981bd038a 0x1c0c0058704838b 0x14a4386888908c2 0x147a0e2c64f038a) (w 0x277c3694209878a 0x1f840588709038a 0x11264ef800885a7 0x12de058848b0e11))))))) (q (q (q (q (q (q (w 0x147e05884490e11 0x271c32e828b0335 0x127c33885d7137e 0x147c4138821119e) (w 0x2c4384840d0172 0xb4c25b870708d2 0x1c220cdc1c50da6 0x66e0cd80b10e4a)) (q (w 0x66c38280150f65 0x2bb422844b785a6 0x1a32228c3fb01e2 0x1c1c228840b1002) (w 0x66c3828461096e 0x1a320cdc0b10e12 0x1c1c05887090dee 0x243d383448817))) (q (q (w 0x118c423859f13be 0xb4c0cd87030816 0x5405887090da6 0xb4e32f819b838a) (w 0xa721a2c3090c4d 0x277c34c440b8e5a 0x5dc240843c88a3 0x1bc40698ab682ef)) (q (w 0xb540cd443d875a 0x147e3308698896f 0x165e05883fb13be 0x1b7c2ebc6f70d11) (w 0x165e0e280b10b2e 0x165c00482870879 0x66c0e280b1096e 0x20d40b787fc887b)))) (q (q (q (w 0x1bc441780d305ea 0x11241438749075a 0x7140cd86dd0e92 0xb5421e82d30162) (w 0xc140bb40b18336 0x66e13589a682ef 0x20420e2c6ab0bf9 0x11bc3df42d384f6)) (q (w 0x10f62578b4e875b 0x172a25bc2db0011 0x17ba2cbc55f1436 0x1bbc08e45ef862e) (w 0x13943c883968c9f 0x5fc29943978a52 0x1bfc132832b04b6 0x152c173465d855e))) (q (q (w 0xb9e13285b9128a 0x186c2fa83770195 0x12542a585b88c37 0x53c30d46ab860a) (w 0x1aac316839d16f2 0xabc37f84b1095e 0x9ec14e829b005a 0x8dc0bf461b860a)) (q (w 0x38401685de82ff 0xa6c14e829f0366 0x1bfc40282bb12ca 0x1ccc070c27b055e) (w 0x225211bc737060a 0x2cc0a3814102aa 0x2bac2df85bb0f12 0x8dc27289d30f22))))) (q (q (q (q (w 0x118414982af033a 0x7fc2e68731151a 0x14a416e88890162 0x16c0598146846f) (w 0x1c042df85bb0f12 0x13944e9879110c2 0x173439880b1055e 0x16e294888908c2)) (q (w 0xa744de865d0ae5 0xc1413d861b0536 0x1ccc37b854707f6 0x140c546823700b6) (w 0x1cdc0588293039e 0x22240ff85cd0e62 0xb7451f852905ba 0x2ce37b869280b7))) (q (q (w 0x14a400488230e62 0xb741cb805b0e66 0x14a4444805b0012 0x1cf43a6800b00b7) (w 0x14a42e6840e828f 0x24f40054147828e 0x2e0a3805b0922 0x2c4004827b084d)) (q (w 0x1bdc34a41ff8846 0xb7421183970e7e 0x51c02d800b03fe 0xadc026801a8017) (w 0x2a00dc27b0572 0xc642ae400b9496 0xae408582bc80b7 0x242a085c2af0dfe)))) (q (q (q (w 0x17220a3c469041e 0x277c44741ff8abe 0x240ab8147043a 0x16a450581ff0b3a) (w 0x7fe18a84690b9a 0x282c2ce84490e91 0x28e433d420f8dba 0x155c1e183cb16b6)) (q (w 0x2bac3c687790d9e 0x1d2427285250386 0xabc47885fb13be 0x1cf4398840d0162) (w 0xe044be42378dba 0x103411b800905b6 0x1184233873d0e62 0xc5428185a9041e))) (q (q (w 0x1e1a107c00b03fe 0x218211bc73d081a 0xa241c0cadf15c2 0x16841d184211466) (w 0x70c36780190022 0x2c4157823709ca 0x1a5a0e1c7310b2e 0x70c004823791e2)) (q (w 0x119c39e8731081a 0x83c18a84610b26 0x232a0e1c00b03fe 0xc1448a87491736) (w 0xa2c37843978dba 0x1ac433d43cb8cc6 0x1d22207c5fb02aa 0x270c1e544278ec6)))))) (q (q (q (q (q (w 0x103c213867b137e 0xe5c00482db1196 0x2c0ff820f0386 0x7fe56b86dc8387) (w 0x7fc107c30b0d2d 0x28c20ffc00b0386 0x2c0c545439780ca 0x75406986d68797)) (q (w 0x220c34c440f8b1a 0xc140e844278e66 0x96c0268b268893 0x201415c829b053a) (w 0xabc37f8331166a 0x28242d3830504f6 0x2450586e30dbe 0x2c423485cd0b3a))) (q (q (w 0x17342ce80091316 0x7fc234800b0386 0x7fe10282908387 0x151c4aa82970ff9) (w 0x29e0aa80a6852f 0x1a62294c15d13a5 0x149429445939126 0x2c05882af09ca)) (q (w 0x29c0e185930386 0x91c1138274814f 0x57446d80810136 0xabc272852513a6) (w 0x5540e1800b0162 0x29e0e180a70b26 0x19a430c81ff02d1 0x2c4157865706ca)))) (q (q (q (w 0x274c29284e50016 0x220b4c0190386 0x5bc05881931032 0xb6c43e85a083ff) (w 0x2c0b481ff0332 0x28ca0b4c52509ca 0x21f421085610f26 0x2c0cc82db13aa)) (q (w 0x274c29284e5002a 0xe020ccc3a30386 0xf7c21089dd0b82 0x8142a981930522) (w 0x139405882af0332 0x640e189d30a4a 0x195a0ccc3a3073e 0x5740b48199045a))) (q (q (w 0x139400580b1055e 0x297c0e189d30a4a 0xabc272852513a6 0x5760e1800b0162) (w 0x57433e83fd0a3d 0x70a053c1c3014e 0x2e820aec3ed0a3e 0x1f0a0b4c1f703ea)) (q (w 0xabc37f81d11262 0x574053419984f6 0x274c1f083c282bb 0x29c0ae84e50a4a) (w 0x193a053c1c30972 0x5760aa89c3137e 0x29c2a38b3b0385 0x29c0e1800b0bae))))) (q (q (q (q (w 0x7d600a80f8814f 0x11420fbc0a708c2 0x1a2401f803d0cae 0x52400580770236) (w 0x29c23081c3029e 0x29c07881f7172e 0xe9201ec0090386 0xf423080f105b6)) (q (w 0xf60a480a7002a 0xb6c465840f0f09 0x3c423080150016 0xc5419a403f814e) (w 0x14440aa85cb16aa 0xc14005859f118a 0x114c3c285850012 0x70e05380f108c2))) (q (q (w 0xc140aa8b550671 0x1dc510811a83ff 0x16fc0ff81450eea 0x3c400585950156) (w 0x4418280b104f6 0x29c23087850b12 0x2c37585988017 0x161400880090386)) (q (w 0x3c423084530f0a 0xf401f81f7014e 0x21419381428017 0x5e00b8b64807b) (w 0x24bc06c85811451 0x29e1858694807f 0x26c04b822700fd 0x8400e86308157)))) (q (q (q (w 0x2e942ed84528043 0x230c17a88d48163 0x4961a988ad024a 0x5a0e1c4af1611) (w 0x18a45a54017803a 0xc343a285b4803b 0x7fe16c800883ef 0x15bc2b983b50bc1)) (q (w 0x8b618b87e6844f 0x2213ac7c70539 0x11a42ce868911e2 0x8a455542d9881a) (w 0xcd6005821885b7 0xe062a3854b1709 0x176454d854f0c7d 0x169405d80c113ca))) (q (q (w 0x16dc3ea85b90aee 0xe9613d830f124e 0xe942db83d31141 0x3c36d43c3861e) (w 0x11bc25a43d38db2 0xc14339886287bf 0xfec330868887c3 0x103e3ec868887fb)) (q (w 0x219a28fc4b116fd 0x5545724525860a 0xe0e1d483828a53 0x26d2145c28b0011) (w 0x298c14e455385aa 0xccc19c82391666 0x160619285a88473 0xce443182170ce5))))))))) (q (q (q (q (q (q (q (q (w 0xa4210dc3010436 0xa9400442918526 0xaa61548008854b 0x22153c2a70011) (w 0xaac00440d781ae 0xab615680088557 0x22066c0cd0011 0x36400440d381a6)) (q (w 0xb5e16b800881b3 0x220c6c18d0011 0xa1c00442cd859a 0xa8e1518008850f) (w 0x22144c2890011 0x64c004418f831e 0x65e0cb80088327 0x2216fc29305bd))) (q (q (w 0xbc400441fd83fa 0xc0646e800885e3 0x222c9c8e30011 0x23b400445959096) (w 0x166646f80088b2f 0x222cec8e10011 0x1a8c00445bb8d0a 0x175e4fa80088b83)) (q (w 0x22006c00d0011 0x34400440b7816e 0x176e3ff800881a3 0x222f0c7ad0011) (w 0x279c00445d38ba6 0x186e33480088c33 0x22318ca1d0011 0x234004464f937e)))) (q (q (q (w 0x195e48e8008811b 0x220bcc1790011 0x18ec004465d8e1e 0x19a65ca80088c77) (w 0x22339cbb50011 0x2c7c004468594de 0xe861d080088d47 0x22110c2210011)) (q (w 0xd1c00446ab8f56 0xdf61be8008868f 0x22122c2450011 0xf0400444c98992) (w 0x129625280088783 0x22360c9830011 0x1be400446cf9452 0x1a2e34580088daf))) (q (q (w 0x22167c2cf0011 0x259c00442e185c2 0xa4e14984128dd7 0x22083c1070011) (w 0xfc004415d82ba 0x260928008807f 0x4961ad87c90d71 0xd6e39d800b0e69)) (q (w 0xa82209c45f0705 0xda235cc0c713b6 0x173c2e443699616 0xe9624c83a48de3) (w 0xe9425883c30981 0x1bfc24c85b70a76 0x163a1d2c30f055e 0x17f21e1c5ab0512))))) (q (q (q (q (w 0x2cb412083d70d4e 0x13fa1ebc5470336 0x16341518437079a 0xbec1a242a386be) (w 0x2a3c56785de868b 0x15345888184879b 0x35443441858a8e 0x36006811c8b1f)) (q (w 0x193a353c0f70dd5 0x1924259464f82b6 0x183c35044b38c56 0xea425684da8c57) (w 0x3c422a44db873e 0x1bae568870488ab 0x1bac23482d501c5 0x194005874104d2))) (q (q (w 0x1e419d86790db6 0x4e009873d0066 0xce30687630cf1 0x1cbc3bd89390e7d) (w 0x1d0416e846901aa 0x11a416e85170016 0xaec06e87988c1b 0x12dc28b46eb84f6)) (q (w 0x69c375451788d2 0x11a400587410e0a 0x133428b860d0db6 0x1f5426687048a2f) (w 0xb8434a80b90606 0x12e400980110a2e 0x1cfc4ef86da8027 0xcc05c840a8a2f)))) (q (q (q (w 0xb7423483050a8e 0xce3a3873f0a2e 0xcc28bc4b71349 0x1f6439740338e8e) (w 0x18364d284b70d2a 0x100c1e7807d0235 0x1f2c0a3896b021e 0xcd430687cf02ae)) (q (w 0x173423480130d76 0xb743ab40138e8e 0x4e3a380330026 0x25b2019c54704b1) (w 0x8b4325460d8836 0x31c00d87fb0c97 0x1be63e7811c8dd7 0x1c9a18ec08d0639))) (q (q (w 0x12442928305084a 0xfec3308694884b 0x1c12009c0130e7a 0x1b6c13c82870d8a) (w 0x1c3e0b782a88e03 0x16e42d385470f05 0x1a5238ec5b7124e 0x19e2136c0b904da)) (q (w 0x65c32d875d0bf2 0x35c15686ab02de 0x1cf422586788bf3 0x35c08e815702aa) (w 0xc4a38fc5f905ea 0x196c20d80b705d6 0x112c33c81550952 0x1f3c38f84650e7a)))))) (q (q (q (q (q (w 0xbd406b822b032e 0x299439e40b78bf2 0x20dc39e422b88ca 0x10cc0a481570902) (w 0x19e4134822b023a 0x8ae3e7865b0eba 0xa2c11589e10cd1 0x167436782a90512)) (q (w 0x35c2fc82f5016e 0xa8c51d8668816f 0x8ae0c7859d0552 0x55c39e814d0d29) (w 0x1f3c50281190cf2 0x175c2e983430456 0x2de06b80b70db6 0x1f3a0a6c28b054d))) (q (q (w 0x24ac33c422b832e 0xcc40a4814b062a 0x241c4c442a38672 0x93c26984030fe2) (w 0x270c04d80950116 0x7a433c805902aa 0x19d4151825504de 0x34c17086950f9e)) (q (w 0xd0c0c780a7016e 0x295c30c42a38ba6 0x9bc0f48679033a 0x1c142e9834304aa) (w 0xa8c15482790bb6 0x25cc0f442a7831e 0x52c34a427184e2 0x19e4254c3390897)))) (q (q (q (w 0x29c35d80dd04e2 0x176c38285d30686 0xa8c154828904f2 0x462138c2a7031e) (w 0xa8c15382710fae 0x9c62e98343014e 0x2112151c0110f9d 0xd045478695017a)) (q (w 0xc5418b81e7042a 0x1b6c38b86bb0e86 0x67438087410512 0x9415c82790576) (w 0x1b0406e872f0cb6 0xb8415482790b3a 0x2dc13887050546 0xa8c17082a90516))) (q (q (w 0x1c3a0f3c31d0456 0x19419d81d90516 0x29c43f41d98232 0x722115c2710db6) (w 0x2041bf80631102 0x1fc0c984fe80c7 0x26c12783c50fe2 0x138c198407f812a)) (q (w 0x18c272807f04aa 0x1a540a7873d021e 0x2dc008808100e2 0x5240f38271014e) (w 0xaa40b78abe80c7 0x464032833b0516 0x79c0a482710db6 0x1fc03182e080ff))))) (q (q (q (q (w 0x19e2031c22b055e 0x18e11580630896 0x76203fc2690951 0x1c4170859513a2) (w 0x1fc33c82870d76 0x1b6c0f380630e0a 0x2aa031c0a704e2 0x2b5a05bc39f0806)) (q (w 0x464170808109c6 0x79c03f867900c6 0x55405382710db6 0x9c436d807f0cf2) (w 0x8d40214063814e 0xeb203fc19509fe 0xecc34484c30962 0x5a0cac6db0dba))) (q (q (w 0x18200bc41b0832 0x159445d406180be 0x10fa0e4c5b90b6e 0x12c42ac83750f9a) (w 0x53c36a819483b3 0x12e424c86dd0d12 0x1c404180aa832b 0x1a941e7815b01aa)) (q (w 0x248a041c403073e 0x1b7c2d284410a9e 0x1a442db883f0b72 0x12e436a86e30766) (w 0x3744fb86db07a2 0xe404184390902 0x46c05b809710f2 0xe60ad80830806)))) (q (q (q (w 0xcc42db85a505cd 0x13b424083150766 0xe403b89a912fe 0x56c1e886d50dc6) (w 0x1ac43444039810e 0xe601c80838cda 0xe4c1b68029153d 0x5c218834d071a)) (q (w 0x123413f866d080a 0xa8414e86b10942 0x35c344804510ce 0x1b8c05c83b30e52) (w 0x1161f684570daa 0xefc00bc0170865 0xe422b80450872 0x1362022c9f70db6))) (q (q (w 0x11401c845702b6 0x119434486b10cda 0x1161a2899a8073 0x1b7421d81950d11) (w 0x27dc36d40398072 0xa1406440398072 0x14602881ae812f 0x1a22055c2f71651)) (q (w 0x2de01c86d91346 0x56c1c1897f0439 0x117c0ad83af08be 0x65634486b10cda) (w 0x79e05b86dd0a06 0x1b6400782d90dcd 0x8d62e6822b8072 0x79c36d800f0dce))))))) (q (q (q (q (q (q (w 0xe436c80b70dba 0x136412e8a86816f 0xf4c22f86a501f2 0x1b9c30586dd02b6) (w 0x1b6405b86e10016 0x10ba041c0830072 0x131c2b6832d0a8a 0x124427283fb14b6)) (q (w 0x2de2ab80390db2 0xe436c84250781 0x9764b085b283cf 0x151427c834d1075) (w 0x79c5cf824904ba 0x2dc28d851d06d6 0xe436c849109ca 0x80c0d284b2816f))) (q (q (w 0x20c36a86e31626 0x2dc01c86d90876 0x19404c41a58a8a 0x92c1c6838f07fe) (w 0x147456281c70486 0x3ea04cc51b06d6 0x255c57e809908be 0x13ec1a6803b0082)) (q (w 0x1b7401c81a509f2 0x1062728ac5016e 0x26601c840f0db1 0x13f426c834d13f9) (w 0x19b41b5819702b6 0x117c51c80b101f2 0x1042ab80990782 0x139435280b70dba)))) (q (q (q (w 0x3e44248b528083 0x2c6352845f02b6 0x195403880f5167d 0xdf410983c3083e) (w 0x1a9420383bf068e 0x2bbc32a40b78a8a 0x84c1e1841f088e 0x15b42a284ff0326)) (q (w 0x19b405886dd07f6 0x144c2b085571472 0x1a9407c84e50a22 0x58c12740fb8082) (w 0x9541fd80fb069a 0x19b405886dd14b6 0xe402085111472 0xec04e40fb8aae))) (q (q (w 0x3ec0cb807709fe 0x296c05b854504aa 0x2c436e83fb0ada 0xe42ab8a390cda) (w 0x144428985610abe 0x21c201dc4e50082 0x1b741fd803b0292 0x144451c866d0162)) (q (w 0xe436c80410aae 0x34c03b8a4e8077 0xff436e845f01f2 0x1bc2020c6a502aa) (w 0x2c25c846b062a 0xde41a384088163 0xa540ab80f909b2 0x151405886dd08be))))) (q (q (q (q (w 0x19b45aa83ff0ae6 0x1394352803b0082 0xec50086888077 0xee36980390db2) (w 0xee01d80990781 0x113426b8665174d 0x123c3ca40418b0a 0x1b543718b710906)) (q (w 0xe436c843b0106 0x1edc3f582b88133 0x2e408c83050652 0xd5403280490b6e) (w 0x3c42be85751222 0x143428381a90722 0x12442638149029e 0x2641ee83d907de))) (q (q (w 0x1b8404180390db2 0x65436e40498076 0xf4c01dc03b0092 0x8d436d40498072) (w 0x12437383fd0dba 0x137436d403b8076 0x51c10c822b043a 0x55c00584690b9a)) (q (w 0x1a24185816c8093 0xec24080390db2 0x13fc0cb83488107 0xd342c48aa70a8a) (w 0x21043c281570b72 0x2e422f83b30ece 0x120435287d90106 0x3c36d86890076)))) (q (q (q (w 0xe436c80490dce 0x20e0af81448093 0x136402804d0f01 0x149413d89270dd5) (w 0x96c34f4099860a 0x177431483ef0982 0x12fc04881830c0e 0x24d42bb85a50b4e)) (q (w 0x1494063830509ce 0x2c62bc89268123 0x24618289350122 0x12436e8b730075) (w 0x31418187ba8077 0x6a40d6806e8093 0x3942ea863f0bd2 0xcb42b8406f817e))) (q (q (w 0xb2c48f83db131a 0x24a403783fb071a 0xfec1c6804b0a92 0x2de063812480df) (w 0x1f4a062c49f1081 0x127c01d86df0766 0xe634480390db2 0xabc37f83cd0c49)) (q (w 0x140508b828077 0x105446b400584f6 0xabc37f86d1056a 0x17440a58b8c81cb) (w 0x3941998331050a 0xea07dc53d1006 0x22a092c319062e 0xe8c204408b82aa)))))) (q (q (q (q (q (w 0x21642db41478752 0x656248870282c7 0x140c0058a3506b5 0x1c0c0078704834b) (w 0x79e35886768353 0x1c1210cc00f0e79 0x2c5a10ec063059a 0x7cc01c422b82aa)) (q (w 0x63e0c7803883e7 0x8d6066828b0551 0x26220a6c0cd0299 0x3e650b80f9144e) (w 0x271c09180350045 0x123425089228493 0x15d42bd85b7087e 0xdc445b850b0ab2))) (q (q (w 0x1d401c424f834e 0x3ae23080ea80eb 0x23f4275805316ad 0x1f52029c4670e0e) (w 0x7bc01c416382c6 0x9761c581da83df 0x2e4a0bfc17f1009 0x1e040268271805a)) (q (w 0xa9e00587408547 0x19da165c3630d21 0xb6633c8683001e 0x184439083950565) (w 0x2c0435a862d0bfa 0x123c48d838d0096 0x9942b6823b0906 0xcd211dc3fb0ae6)))) (q (q (q (w 0x42408342658b9a 0x5660ac897e820f 0x1b5a159c00b1311 0x14dc2ae42e1859a) (w 0xbde005895c85cf 0x16a18ec3050ce5 0x2c378405b8a6e 0xcee182840a866b)) (q (w 0x1ea20c2c5350309 0x5d45a6434191b2 0xd1e2a5856a8687 0x1c8a1bac0030bed) (w 0xe21bec2af0fa2 0x9cc01c42dd85ba 0xdfe295803884e7 0xe21cac5270071))) (q (q (w 0x1e401c407b80f6 0x6360c6803880f3 0xe2168c2d10071 0x6dc01c41b5836a) (w 0x6f60de8038836f 0xe20c5c18b0071 0x79401c41918322 0x6ee0dd803883cb)) (q (w 0xe216bc2d70071 0x7ac01c41ff83fe 0x7a60f4803883d7 0xe20f8c1f10071) (w 0x73c0e3403983da 0x72e0e781ca838f 0x14ba0f6c1cf0a61 0x73c03e43a3839e))))) (q (q (q (q (w 0x73e0e782de80fb 0x167a16fc18f09f9 0xeb623083a985ba 0xebe14382cd0d45) (w 0x131c1ea846f0821 0x4ae09581408767 0x20b21dfc1bb0045 0xf0617b85cb0a32)) (q (w 0xc9e19385610669 0x5142c2815f08a9 0x2040e5433592de 0xf363678436878b) (w 0x4841e7c0f30045 0xdc446843d39592 0xfbe54484fe87ab 0x13bc14e802d0305))) (q (q (w 0x182430e82fd04fa 0x101e4d6874887fb 0x3ce07980e90045 0xc02204c0ed0ddd) (w 0x3c4274440f8b1a 0x104613583390292 0xdfc1918a830395 0xb543bb82c50586)) (q (w 0xeb220ac00b01ee 0x16341d043ad86fe 0x14a18ec2f5063a 0x21fc38382d50292) (w 0x154c01140538606 0x14a1d0c58d0836 0x1d4434b8707064a 0x30405d819880a7)))) (q (q (q (w 0x1cf40ccc7d5157a 0x1a5c181874d13ee 0xbda029c05304f6 0x253c2e5441f862a) (w 0x22dc49685570afa 0xdfc1d4442f834e 0x2e441c80d68753 0xa5a218c2971182)) (q (w 0x1e42a0443781ae 0x1f5405c8296888f 0x13940c8885c8897 0xd8c1764455872a) (w 0x36c115807c85db 0x20e041845281b7 0x1a5a115cb570245 0xd8c2c9445793fe))) (q (q (w 0x4840e780d288d7 0x2e422b44838236 0x123e069859688af 0x8aa1e9cad307a5) (w 0x2962115c9c302aa 0x63415644a986fe 0xe841b344b381a6 0xb3e16780d70d16)) (q (w 0x1704145818f0551 0x234167436785ae 0xa3c4e682c4859f 0x1d403c866301d2) (w 0xe86005874b05ba 0x103406e8933023d 0xb74005874b13e2 0x134e25487490742)))))))) (q (q (q (q (q (q (w 0xc5411588970cf5 0x6ec34b82c70606 0x4845ab80d70292 0x1d241d082dd023e) (w 0x3bc26987310952 0xe8618282968457 0x21f41d0831d086d 0x2d5a18ec42305ba)) (q (w 0x8a18ec31d01da 0x47c4b680750836 0x2d7438343a1888e 0xc741d0422b8456) (w 0xea418ec2dd0e92 0x186a115c22b0172 0x8ac06b831d06fe 0xc761bf859e8457))) (q (q (w 0xc741d0c0090e91 0x8dc115873105ba 0x8ae1158731081a 0x8de0f9891303dd) (w 0x1cc400586e90e95 0x7c218ec22b08ce 0x88e16382c50446 0x1e743cd828f077d)) (q (w 0xb7c1e485a0858b 0xcc3a4837f09f6 0x162c1488697093e 0x6600c82050e62) (w 0xa94019c6e505a5 0xb741bf81f3044a 0x81447c8748840b 0x6740e680750032)))) (q (q (q (w 0x119c398800b0e96 0x1c1c100831d0456 0x1ec3f1867a8033 0x2c3a5837100ca) (w 0x1d243b1867a840b 0x7bc0f4837f04e6 0xb741628019040a 0x6d40dc4019863a)) (q (w 0xa94088813c8373 0x16410982890552 0x8d43314111836e 0xc8410280330222) (w 0xb7435f81b90e0e 0xc7411584670e62 0xdfc1d040198032 0x8d4011807503de))) (q (q (w 0x8ac233873105ba 0x1fa439840198032 0x6600c822b08ce 0x62c019c9d90e91) (w 0x1c1c16387c10223 0x5bc005874b0d7e 0x6de1da89228317 0x1d2c40c818f0065)) (q (w 0x8ac23387310016 0x6e2102c01902de 0x814383818b0222 0x1d2c35f801902de) (w 0x119c39882dd0016 0xca00cc31d0456 0x2c3a5816f0322 0x6411584670e62))))) (q (q (q (q (w 0xd341ff8ad48067 0x7cc13982db0cf6 0x446005874b06fe 0xdfc08881b903dd) (w 0x1d2c35f89390e92 0x119c39882dd0016 0xcc00c80790456 0xdfc49c87488223)) (q (w 0x1e40198111046e 0x119c39880190022 0xb74005874b0456 0x2c1d18a6a8033) (w 0x1cc430b86bc8067 0xce27380190066 0x1d2c0198b0f0e0d 0x14a019c0190016))) (q (q (w 0x2072029c0190b22 0x1b440d3850b0aea 0x37c0d38371056e 0x1ac0ed41118d8a) (w 0x62c3b881108317 0x1c6c1b881a704d6 0x2c3a580190e9a 0x1a5a088c5f10033)) (q (w 0x44639881110fb2 0x4442338053059d 0xcc3a480190e0e 0xce5b386c48033) (w 0x643a883af05d1 0xb5c03d811880a7 0x187c12b867b01ba 0xccc19881490296)))) (q (q (q (w 0xc6434b830b0223 0x1cc2029c0530e0e 0x62e05c80d71152 0x4420dcc2af0be1) (w 0x1a5c0dc87070632 0x14e0c5805305ea 0xa140d5817f0191 0x9ec0e8804d0662)) (q (w 0x1e408c41118632 0x9e414784570046 0x3bc163879d0376 0x205c1988149062a) (w 0x5fe18282d104b6 0x173c2b7858103c5 0x2c5c475874b09ca 0x1cc40b7806d0cf6))) (q (q (w 0x202c3a4800f03ae 0x8f412080ef03b6 0x205c1988149062a 0x444383817f04ae) (w 0x1d3438d8053060a 0x1e92029c0190ea2 0x1102017c031005e 0x1e6a0bfc44307b2)) (q (w 0xf543a541b981ba 0x8a0ddc19d037a 0x1d403c81e5046a 0x39615880e483a3) (w 0x1a5a0ebc2f70e95 0x4c40a941e38262 0x180c1ae874f0d66 0x1c6c313861d0c72)))))) (q (q (q (q (q (w 0x21fc0f080530e9a 0x1d24007847f060a 0x79600c87510a96 0x3bc58b8b4907dd) (w 0x9f438384570b02 0x173c2a281e5062e 0xc54182887f0292 0x1cc423f867b1316)) (q (w 0x1d2400c8751001e 0x816240817502de 0xfdc2d281310c89 0x2cb42da833b057e) (w 0x9ac3a6871b040a 0x1d44182887f001e 0x1a7c55642058032 0x20fc52185b7067e))) (q (q (w 0x25640f2422b860a 0x8141f084ef0542 0x14c38d826b0456 0xc6c58341e5860a) (w 0xf842a684ef1032 0x6f41ca885a840b 0xd1c3b7836b0e96 0x159c00c8751001e)) (q (w 0x15343138639040a 0xf8427787070afa 0x14c3a68819148e 0x159c2ba85b4840b) (w 0x6ec1b888eb0b5a 0x7a41ca819d0e96 0x95438382d103e6 0x6ee137867b00f6)))) (q (q (q (w 0x181c116804d012d 0x9ec169802d0306 0x85c1fe86130376 0xc14029874d0e36) (w 0x1d240f2820502de 0xb40f1871c812f 0x14c3a6827b05a6 0x1d240f28205060a)) (q (w 0xb920c1c097102e 0x60c38382d101de 0x79404b8b07062a 0x73204bc0190b9e) (w 0x74433d81e90eba 0x1a5c27d86b1072a 0x176c10082250466 0x63c16b82ad0b3a))) (q (q (w 0x7a40e881ea8307 0x84c2e28247049a 0x16741e181830642 0x63c16b86cf0d82) (w 0x62c00c85cf0d7e 0x13220ddc749012e 0x73633d875d0626 0xbac53c80d10045)) (q (w 0x1d7414484c9091e 0x11fc33d818b039a 0x6ec04b800f0e62 0x7363a480190ea2) (w 0x1a5c185824f03ad 0x6ec3a6871b0b56 0xaaa0ebc6bf0642 0x13a20f1c1970626))))) (q (q (q (q (w 0x11fc33d81550b9e 0x5563a480190376 0x29e41b1840f03c5 0x62c0eb8155021a) (w 0x1d4404b800f0e62 0x5560e687490032 0xbd418a82e30555 0x736135887f066e)) (q (w 0x75e18582fb0d8d 0x161c0eb89030661 0x85413580530e9a 0x1c1c0aa8193039a) (w 0x6ec3a4847f05e2 0x642e780970316 0x2d2453c8b1683c7 0x13942d484ff0cd2))) (q (q (w 0x1a5c18a824f0e96 0xaac17a82330662 0x64c0e6814903c6 0x19ec178870702aa) (w 0x9ac007873108fe 0x1d2404b818b0376 0x1d442e7874d0e36 0x5cc1eb40978032)) (q (w 0x12041e682d715ae 0x16e42d2816f069a 0x1c6c46087fd080e 0x151c50784e70e9a) (w 0x25443ee894a82ab 0x15bc15f82e70a7a 0xca41968625050a 0x5ce2a38a0f0612)))) (q (q (q (w 0x3c398818b02a9 0x55600c8751012e 0x38428080fb166d 0x27940aa89df0d5e) (w 0x101c2bc85770062 0x1d3438d88c10ffa 0x283c00784e700a6 0x643a880970a8e)) (q (w 0x66c47783368063 0xaac16b858704d6 0xfe42d740fb855a 0xee42518b2f06ae) (w 0x3ec0b788c31232 0x5cc0c586210c8e 0xc141858309068a 0x1d3438d803105ea))) (w 0x283c00785cf00a6 0x643a880970a8e 0x7dc5f10063 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,262474117966281354402810994707),(3,1182075622925584638699248678375628351238979588),(4,101161848447028),(5,2040039),(6,65288783381667513293766708),(7,8120885333),(9,14362280022),(10,163),(11,8117540287063529193620),(12,136904230830167),(13,3173222820734921252885),(14,2150183033198864486649485104529412),(15,968387732090126486),(16,14631420108),(17,9798992004),(23,37936842579973),(24,123151745474615),(25,463918594066292758),(28,8560081975006121230376),(29,2150079035656135283372299070357508),(30,96218006110353),(31,8117540287062052216884),(32,633901168695811223512527077591),(34,15089914059146702094353),(36,50583239565341),(38,34088551882759),(39,7181353014),(40,262464748901864310168371920935),(41,123151745474607),(45,33551454981412405790564396),(48,896320791733747847),(49,1031441974760751156),(55,148380726297236876233970102147412075290628),(57,1013428677843779720),(58,9195020328),(60,9195003944),(61,9731907624),(62,648593671881523241),(63,69219341984059481622904965),(65,8486475169636157751446),(68,1040455773099253903),(69,123157114658951),(70,125906363392052),(72,567008578106006681775973507112),(75,123152013983831),(76,262473514868579249871428952104),(81,3691372576),(83,14362001469),(84,1121517267924459682),(85,3959857172),(86,1040450275608510599),(87,571997517233665424539738456211),(88,67626139557933),(89,116555011334228),(90,117661972979867),(91,55531041890309),(98,46733808074781),(100,2028404387190916764624879892971526),(102,10000425012),(104,959351393092788276),(105,10000310324),(107,14295408692),(108,117107988668468),(109,4381527900321739721150662498631721),(112,32040260853936719080628262),(113,1013428675763691668),(114,262474421378372920821372215300),(117,16711868563),(121,12282159236),(124,9445705861467175182468),(125,123151745474612),(126,1013414382045110407),(127,26297199055926281789456430),(129,74961370777936232245657720),(130,59379735519302),(131,959349742952816692),(133,32038821863774984626946052),(135,15101190279),(136,32039744250527063038402607),(138,50583239294995),(146,262462330939517593770287841284),(147,136903426236500),(149,986392782737424531),(151,34088081924117),(154,51131451678741),(157,53331481591825),(158,7010614031154278482062),(163,14698553488),(166,103366442246196),(172,1013430876934627473),(174,972878684515082292),(175,15436669071),(176,8560329705974331129990),(177,65289853517988371687202869),(178,67625804152854),(179,65289927079802283383455878),(180,2150150837689829395889308769075204),(181,126457864577158),(182,50583239622676),(187,972894624278814761),(188,828743702075375668),(191,47834259382294),(192,122105234464770586342391812),(193,69219268093486647969480744),(194,4021651445437459374084),(195,17614360195764928077464281604348329988),(196,56630687965263),(198,90718635196456),(199,125905154768936),(200,125905155432488),(201,125905692565556),(202,954863183070994486),(203,125905155432500),(204,262469584678934252428229681181),(205,7382802473),(208,391858251249393671),(209,56631425884201),(210,1040448070208987229),(212,963886880704634934),(213,56628540227631),(214,6510329873),(215,262460819745340580137078677510),(216,1153039714859016342),(217,1819512527802261548),(218,100617059360808),(219,262472306053471627632427253826),(220,101167352037399),(222,127005875298344),(223,105016045478050),(224,1031444175261311109),(225,53332421566544),(226,2150158272886810824055760099852332),(227,819750800901324841),(228,463921344590430268),(229,1035923583015108649),(231,1116994424627699753),(232,1049439877441421352),(234,8523368657781697724548),(235,32040076269394694353723408),(236,56631359103055),(238,37936372719621),(239,8187977757),(240,3557138473),(243,116557896908829),(244,6789194543930004275240),(246,136355080093737),(247,8560118003803140194344),(248,8560118009300832550952),(249,8560118009300698333224),(250,127008090284164),(251,67073766473773),(252,47834259185671),(253,14227767357),(254,828762946817654836),(255,136901613223976),(257,696397),(259,252563948965760251819355848708),(260,131406673617037),(262,53332488618013),(263,15033172029),(264,2150158270771006118244576951386156),(265,102266259734690),(268,1008923972396122197),(269,3557138464),(270,1031441968183820340),(271,490925348289355796),(272,972894630654926900),(273,574459795568374739730846253096),(275,267426181756996974043675885612),(278,1751958533391704108),(282,101166076813364),(283,574473698252265853157117050920),(284,2150158270771006118242927549612052),(285,2190762709802591509300405367906344),(290,70126147164345635039248436),(292,7969822192894410391698),(296,17614360195764021198591594200123359236),(297,10134519862),(300,59380406648917),(302,364830605701357606),(303,24741763350557),(304,5369077801),(305,14905446627756126642193),(306,16711950555),(307,1153040266292764879),(310,963852239645368373),(312,3099219652964123844614),(313,97318390079528),(314,55617339958283925274927124),(315,46733270949908),(322,47832917008403),(323,12282388532),(324,12550823988),(325,12013690932),(329,614083548195143307569361199157),(330,15101255878),(331,972894627433324604),(332,100062068441142),(335,55528894382125),(337,25389729855899471700000789),(339,136903559790678),(340,828760198978109492),(341,846774597487591476),(342,846777896022474804),(345,140754267611342),(351,7248404528),(357,69218973125734253294821436),(358,12416639028),(360,12416639016),(361,3691421716),(363,12415565864),(364,1117010369560313872),(366,16711622696),(368,896316942033526836),(371,4095636594410358423596),(374,8449581681490282053765),(375,8043640691637190017166),(376,1499188),(377,1017931177758515355),(383,6174498845),(384,972894631594852404),(392,6174384157),(397,3910993502292410744876),(399,1008859098793828405),(400,12819202210),(403,15503982767),(407,972878684649226273),(410,1035946124547195030),(413,7248191508),(414,32039855016569794759639046),(415,554002682785316910),(416,1116974629257887796),(417,2150150837085366486082543937691666),(420,950348591616016516),(421,56631627210784),(428,17181376695),(429,116556286443604),(430,11953940565911115702276),(434,116561924366468),(435,7969952787936882098216),(436,2211045118801780238390740793073710),(439,6913015887),(442,387322213545590788),(443,10847144930335655264275),(446,828762948696899734),(447,136904835899432),(448,1459226208289554502),(449,126458535805143),(450,126458200121478),(451,1126013719048093846),(452,2150173131189928879590152545517590),(458,128108608659496),(459,972865490508750857),(460,1153058409375604949),(461,14430150839),(462,15053020595190753755202),(465,128108541542441),(466,3579060193707361107997),(467,932334193106534532),(468,136904567357480),(469,17614238573116594006839822205619388460),(470,136904567349288),(473,3579096242846217764896),(478,391851654649405462),(480,9224412486578950561959),(481,124258908332084),(482,8486285992060509085737),(483,972894631594926228),(485,17946728128607861300258957993456386094),(487,100615448576132),(489,7969952807730508202120),(495,1576312652513787964),(497,68010194893606654997430422),(498,876641),(499,8187912261),(500,14832058428),(505,53332488675407),(508,14647106643980540108804),(512,6510313489),(516,1237124),(517,59377654865940),(520,1153039713650049065),(521,126458938482903),(522,9187509991783710253234),(526,120411020517526),(527,137454457454655),(528,981902380739747986),(530,1044961014141591605),(531,1026937269984337970),(533,46734747541509),(535,1125956536389525545),(536,118761550815292),(542,53332421566486),(548,34088551882793),(549,7969952762092520398901),(552,125347882672156),(554,1040457422299242536),(556,2751701009),(565,1031442526463107124),(567,6376087612),(568,192420978090061),(569,52232909922324),(570,137454390010016),(572,1013430327178862800),(573,986407079945396372),(574,65287897892914873678241830),(575,136354810109969),(577,614083548195143307568555794473),(579,436899197472735261),(581,55531847475285),(587,3911146640623465324573),(589,972894630654484501),(590,22542538678277),(594,123709756710964),(601,846777893941313576),(603,16711622708),(607,50581561843748),(614,136904298651784),(615,9150598491986426708088),(621,9445746394416933363872),(625,87970997715007),(628,140749032390806),(630,1013423728363749521),(633,8486529149602854748182),(634,16779108527),(635,463901001746030614),(640,6778429485),(642,819708464200073269),(647,7932775547170254880788),(650,17248813177),(651,16711950388),(655,53332153065504),(656,118761685827731),(658,6174449684),(660,972859992817410181),(665,17614299400537456790225941803330404373),(668,7181492294),(670,56630687752199),(671,56631426015279),(673,13221568582),(682,15906472108),(689,131407076245678),(711,1031445275444158597),(713,118211795779636),(714,828760199582089268),(716,1022420481855488052),(717,1787980734951243780),(718,1022418281489924148),(733,66498890031600237200572468),(736,1026939476591665204),(737,53332488708183),(746,1769950938648330244),(748,1787965337157812228),(751,1823994134176776196),(752,120960709206068),(753,1842008532686258180),(754,47834460495901),(755,463918595878346759),(757,126457663250599),(759,3959873568),(761,232759024621528839717965176836),(762,3350805),(765,10805313564),(766,262470492037476332793191841836),(767,50582702825532),(768,10804756496),(774,8412688192238989238404),(775,117661972242460),(778,3252519),(779,123151745523797),(784,1783483730447679532),(785,8560320698774942154901),(787,1842030525603495980),(789,136353804877852),(790,14942340130748496445506),(791,15973769406),(792,7969961814928219332660),(793,534838459464552835211485028361),(794,3252549),(795,3318085),(797,9150616485489852481588),(798,72241804080034195042386066),(799,14610298737421724516418),(800,1941645),(801,3318111),(805,262473513798528459466831339524),(806,6241755206),(807,8302007711853611884596),(808,1153045214162165920),(809,1013428127484280994),(811,828717863283630132),(812,15034196175),(814,3624304668),(815,16711950519),(816,6510215197),(820,8707894651364685422644),(821,51133398310982),(823,11953940565910712549380),(832,8449622214436684669076),(834,136904768675892),(835,138001058529332),(837,117110270623796),(840,69218973125751846554730556),(847,6375989296),(849,959370087072415796),(851,118209782120500),(852,140751515803711),(853,959370087072161844),(854,138001058816150),(856,237585),(859,463909248217456662),(860,46733271146501),(862,55531511930965),(865,16712007905),(866,463901001544704022),(868,495452588020785190),(869,8302007711853813309576),(870,3800421136335905292304),(871,950360687451996212),(886,1117012568181407864),(889,1035932929870848134),(890,1035945576267456614),(891,6778789917),(892,7969822190144825884758),(893,16845021213),(894,14227873885),(895,1491011),(906,29140279623709),(908,136349576364152),(910,2150163217090148449205513728860164),(924,6107603004),(935,47833319546887),(945,827409),(946,56631157776466),(947,15101255827),(948,463924643528065103),(949,15301697621),(950,59379802611780),(953,56631157776406),(958,51682885394454),(959,1130524467246309524),(960,34088551882774),(962,14497276114),(965,119859049816219),(967,56631627538511),(970,32040039506532928642973762),(971,100061262823477),(972,1013428673481703560),(973,101167352037526),(975,70126147029229947958919301),(976,101712878960668),(977,81919253839900),(978,30240126828564),(983,9150598490336890331256),(984,75566387090065758589608086),(985,1040455223410622626),(986,963872030854643752),(987,101708449873960),(988,101708449775644),(990,55531176370205),(993,262463237929061735117369688068),(994,950360688727212182),(997,140752589619408),(999,10134519894),(1002,32989040254996),(1004,5704687645),(1005,74962108715263623284949125),(1007,4058747614811174461495),(1008,136901613240372),(1010,454896551270432809),(1013,1918587497101152796676),(1014,67076383744045),(1015,1044961022799610052),(1021,32989040255012),(1022,6778486820),(1025,60480052568151),(1027,6778789973),(1030,108308070047804),(1033,6510313504),(1034,15973703870),(1035,3557163040),(1036,3691421732),(1038,999469),(1040,55531511914578),(1043,1026920776303419446),(1045,66498779058364432614293574),(1046,123709488152759),(1048,7248150545),(1053,6510133316),(1055,6174695484),(1057,55531042111558),(1062,6510256157),(1065,16779165879),(1066,117661570228358),(1067,30240126844950),(1069,1044962122512515238),(1073,8188166197),(1075,50581561843732),(1077,1949883),(1081,6510329948),(1082,828762947488743560),(1083,7674566190327676371077),(1085,1548463),(1086,136904768659640),(1087,4026867744),(1091,6510329885),(1096,9194709062),(1097,794653),(1098,113260906021007),(1100,6510256160),(1101,100065222246449),(1103,14227873876),(1105,116554742792225),(1106,119311306784854),(1107,8043636202331884937358),(1114,463922444504588329),(1118,6778691637),(1120,8188108860),(1122,972878685320429701),(1123,990910679573217413),(1126,4563542024),(1127,4563738641),(1131,56630687973398),(1133,1044962122310688903),(1141,60480052453414),(1147,982950687764386498554651525143),(1148,56631627538470),(1151,12214313014),(1152,15435874365),(1156,140749166706850),(1157,1153058408905703584),(1165,6510116872),(1168,876592),(1169,32040076422541273222185026),(1170,1152978134153748521),(1171,50581092057133),(1172,53332421550148),(1173,855771900198133895),(1174,463924642386993193),(1176,391843407506776071),(1178,67076719550524),(1179,59380003897423),(1180,6913040469),(1181,876604),(1182,876636),(1183,6174507067),(1184,1117010915222388856),(1185,6174384160),(1186,753723),(1188,56631425687559),(1193,122407539720160235898421252),(1194,59380406452284),(1196,26391030702085),(1199,968378385771675814),(1205,981902380337037398),(1206,8412688192243149996164),(1207,1126026363431813270),(1208,876597),(1211,6778650672),(1221,4161183785),(1224,16040902799),(1225,463924644199129120),(1230,855740560223731750),(1231,131407076188294),(1234,16711950520),(1237,884753),(1240,15101255890),(1241,16711606450),(1243,6778552373),(1244,6778748981),(1245,118761685926071),(1249,118759605018759),(1251,972878685320413319),(1259,55531914567716),(1262,1126026915805282482),(1263,6778429481),(1265,6510256195),(1268,6510313501),(1269,120960977617050),(1270,55531847458869),(1275,1761493),(1279,29140413816852),(1280,46732935602205),(1281,8818399452329718177942),(1283,4161183776),(1286,1013428677374115933),(1287,884795),(1290,118761685926023),(1292,136903627808903),(1295,69218973125751839574630450),(1299,138003206561927),(1301,1026943866785931317),(1302,990910679572709523),(1305,1157556511042060466),(1308,901137),(1309,15906472125),(1310,120411020517511),(1312,7382630441),(1313,7248511029),(1315,3557179428),(1319,972895727750643848),(1320,17181425775),(1321,8486475169637500305542),(1325,7382769712),(1331,138003139313814),(1332,972885833756622981),(1339,262470492037476332793527459884),(1342,55616122157887351930658825),(1346,118761685328007),(1350,136903760986196),(1351,2150098843603716459575852614696964),(1355,2150158272886700134584118252052486),(1357,2028404386586195586886435954900998),(1360,1126030761008660642),(1361,53332153065540),(1362,14161494171),(1363,972895727750643847),(1368,53330340814877),(1369,119687567288493311217205314),(1370,46733271146525),(1372,1130507972356915350),(1374,29140413947945),(1377,1463728156904374316),(1379,9150404781666843664404),(1381,463904850171043881),(1382,56631359102984),(1383,26391030841351),(1384,463901001410486280),(1386,56630687957060),(1387,4161241129),(1388,9150242665829321703544),(1389,51682885427219),(1390,982950687764418027600803602470),(1393,7969952807728964616339),(1395,7969961814929762943112),(1396,876585),(1400,56628540153892),(1403,14026653737),(1404,7969961814929762992278),(1405,224857241894961),(1407,1463728157239992364),(1410,56631157776435),(1411,4161183792),(1415,463926292795285545),(1417,7248502869),(1418,14497276102),(1419,932349587208978577),(1420,243207025469734916),(1422,5369077797),(1424,50583374045252),(1425,262470492037476332792990400541),(1429,17613609736706072651362042559250710532),(1430,7248412713),(1432,7248240693),(1434,507949),(1435,262474118076930293647676858374),(1436,12818284576),(1440,262471398731841019023376564228),(1441,243207025671061508),(1442,30240126902292),(1444,1031444175731146949),(1452,26391030841361),(1455,12349530278),(1460,126450682798133),(1461,53331481591837),(1462,103915392819347),(1463,67626878091351),(1466,4095654600562530762796),(1469,418863904819781661),(1472,418865005472260125),(1474,11953940565911384195142),(1475,17614299425299583302709274226899599426),(1476,56629077106735),(1477,1040435979809603719),(1480,262472306053444602186170990658),(1483,9664471073),(1484,26391030824965),(1489,59380540940373),(1492,1044962122311327951),(1493,14905446626106859192364),(1494,123314344747336098625716290)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752600 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5fc3a581bd0371 0x15dc2d285fd0f1e 0x218c28082d10772 0x3ec4ef89b71486) (w 0x283c029874d0e36 0xc438380970a8e 0x14e11181ee8063 0x25e2a8817d09e1)) (q (w 0x2b4207dc1a70d91 0x1a9a0aac06d04d2 0x2854529417385c2 0x6e604283c48317) (w 0x95404d82090129 0x2562ab89910ae2 0x26e38381950531 0x6ee03a80790045))) (q (q (w 0x736114822f03e5 0x3a607480cd03f9 0x1c220f1c32512dd 0x1c0c0ca88070122) (w 0x7961688358832b 0xc28a8195832a 0x1c1a027c43b009e 0x13e28a804f03ca)) (q (w 0x12444f680910e7d 0xc0ca4091801e 0xc439e419592e2 0x1454027819503cb) (w 0x13c178809a809f 0xc9408081b0809f 0x65657d839c8137 0x10ec4f684910131)))) (q (q (q (w 0x1c720f5c3e50133 0xb4c0d5802d0dfa 0x7ac39a8819060a 0x7ae02783e504f6) (w 0x13c0f5831f0e61 0xabc37f809083d7 0xda419c409187ca 0x9bc0d689ab0802)) (q (w 0x6ac1fd86cd02a2 0x24439a872f03b2 0x9ec15786ff07ca 0x24602781eb03ca) (w 0x7a40f8818f0a59 0x6b404586f2835b 0x1ec04a82730b92 0x52407884e9172e))) (q (q (w 0xb5c2c883fb098e 0xc2c13b408b8922 0x16442e7808a812b 0xa40c0408b855e) (w 0xdbc494891b0c5a 0x2e8c1a989d70a92 0x1d04031873f09c2 0xb5c15786ff0116)) (q (w 0x24444f800f07ca 0x1bec34b404f809e 0x25434b408b8b8e 0x22c19081830172) (w 0x1cc42e780090e92 0x164404882d7009e 0x168c49a404f802a 0x22e18a83290b8e))))) (q (q (q (q (w 0x1614513899f0899 0x61a048c5c70b92 0xc5c0d9864b12a6 0x2064182821b0666) (w 0x60e1688ae68303 0x2e40a483d10471 0x1f1408f81210bd6 0x80c41680f71362)) (q (w 0x1ce4001868d0f72 0x1d9c0dd845f060a 0x52452741eb8fb2 0x2fc05c80030302) (w 0x6ec0f5869b05a6 0x1ae43ec876708be 0x3bc3564181860a 0x183a0f5c2d108ea))) (q (q (w 0x25c40c081f18fb2 0xb5c0314181809e 0x43c0b584d880c7 0x12e42fd82950ca6) (w 0x62a0b5c01508be 0x5b41cf80b90d9e 0x63c0b58481095a 0xb5c209845f0d32)) (q (w 0x47403c87ce82db 0x9dc0ab80b90246 0xb5c22f800f02da 0x3e4268812082db) (w 0x5ac01180f500ea 0x5b417a830b0966 0xb5c22f80151272 0x24040b640f58ece)))) (q (q (q (w 0x60416b800901ea 0x156410840f5809e 0x28e4198854d0482 0x1cfa07cc26f1356) (w 0x3d437a893900c6 0xb0a07ac181001e 0x60c2c681491672 0x117c16880f71362)) (q (w 0x1f5405c807282d7 0x117c0dd816b0e06 0xc0c34940738ece 0x32039c07302d7) (w 0x55c078865306f6 0x5422f82d7052a 0x3602780f500e6 0x2d020b6c15703d5))) (q (q (w 0x1b340c4892315b6 0x1c74335864d01f2 0x1f543fd8111005a 0x5b4381827b0a7a) (w 0xdc438987370972 0x3e618287350e5e 0x26ac1c0854d15fd 0x248c5b7416d87fe)) (q (w 0x7242b2866b0b6a 0x15640b686cd07ee 0xdc438987370fbe 0x6b40ce88ea8303) (w 0x19dc366807b0ad2 0x604198825504de 0x1644178870305ae 0x13c07c87350972)))))) (q (q (q (q (q (w 0x60607a800d0e5e 0x151c2ad81050795 0xdc4401878f09c2 0xb5c3d182ac820b) (w 0xbd40828733031e 0x3e40c0830b05f6 0x1c4c39a800d0e5e 0x3602780f50e6e)) (q (w 0x1e92027c6510041 0xbc48d8029004e 0x27b42128708804f 0x3d62e7809a805f) (w 0x3e610d84bd124d 0xc6a082c54f1485 0x606055829d1712 0x1694220817f0969))) (q (q (w 0x14cc07c85f282ff 0xb4c40c802d04f6 0x540b9882c81f3 0xafc0e2857282e7) (w 0x53c24341839626 0x1bc11d82588313 0x209c05b891b00df 0x1bfc38687070e12)) (q (w 0x2fc3e1801a816f 0x210c287891b0096 0xa7c21d802706a6 0xe543b580988037) (w 0xe4a04cc3951456 0x9c1fd835300de 0xe5404c80b680df 0x2de28287068133)))) (q (q (q (w 0x26600680990849 0x109c1fd827b0035 0x2643b580f104f6 0x2dc18f80b70dfe) (w 0x341ca84248037 0x3c037873e8133 0x6a437f80990ed6 0x2d7a00dc01b03ca)) (q (w 0x6c037c1bd05a2 0x70427e401b801a 0x7d40c880f1083a 0x13454d409988be) (w 0x2ea404c801a809b 0x26600684e5072a 0x1a620c5c8bd0e11 0x2640c58a01117a))) (q (q (w 0x136325804c8133 0x2640d48a010c1d 0x62e0dd81208133 0x117c07b82d115f1) (w 0x26400681bd0353 0xb44029401b8036 0x216c0b088db00be 0x6b60de84e5072a)) (q (w 0x22f439f41c5801a 0x3c04c801b038a 0x9c1fd82068037 0x6ea013c2af0dfe) (w 0xab204cc12301ce 0x13f431183c91476 0x13941ca818f09f6 0x15141a6876c838b))))) (q (q (q (q (w 0x13940c784fb09fa 0x7ae42686988393 0x7aa0e4c3950391 0x340e482d70cae) (w 0x7220f5c4910036 0x7ac00d800d0c2e 0x1d2416b80088407 0x7ae0f5801b0406)) (q (w 0x80e0de83250581 0xaec18a80dd0f61 0x161c2c6819d056e 0xdc155803904f2) (w 0x1554114823306ca 0x13ec27e86230792 0x342728395031e 0x5416b87b28073))) (q (q (w 0x7ae0f5801b001a 0x340e4849f0c1d 0x1ed400441c98036 0x7ac0e4873f0036) (w 0x8b42f6401b801e 0x1401680cb0546 0x7ae44f87308393 0x1bc00642058036)) (q (w 0x3e40be81c8840f 0x18541bb85d882fb 0x20640be82d28413 0x17c029417d874a) (w 0xe5442d816100ae 0x21d2029c1bd09ca 0x19dc05c815b00f6 0x1ccc2a387630676)))) (q (q (q (w 0x81416881a900a6 0x14e00681bd0036 0x15e102801b00e5 0x2cc42bb81a1166d) (w 0x151c28088c101c2 0x86c325405f860a 0x164431581351702 0x444169802d0e3a)) (q (w 0x1c4c3978737060a 0x44402f827b148e 0x1c4c39b8503060a 0x1c0c00680570e5e) (w 0x192a029c01b00a6 0x15e13d8a4700be 0xb5c22f864f03e9 0xe439987630cee))) (q (q (w 0x14c10282070e06 0x28ea01cc01b001a 0x24dc21f405f8792 0x82431f836d07e2) (w 0x16941a8835703f2 0x151c46089550aee 0xb5c0fd81c50e66 0x1c4c39b800d0a06)) (q (w 0x1c0c01c872f00a6 0x2a8200dc01b040e 0xe610083231406 0x173c0f6809b005d) (w 0x14fc18d402f8b22 0x169c007898b0e82 0x16dc0b8853b0aea 0xbc2488305097e))))))) (q (q (q (q (q (q (w 0x26c10c402f8036 0x16442e7802f0e0e 0xdac53385c6805f 0x13dc492831501ba) (w 0x22c43f40539596 0x16442e783051316 0x29f456840738036 0x13dc13582d301ba)) (q (w 0xabc0e780730e96 0xbe00d8591005e 0x51455c81b91129 0x7e08081e3003e) (w 0x114c2c2836b085d 0xc9400f4073889e 0xb2412681ca803f 0x262a030c0610b96))) (q (q (w 0x1634030809b862a 0x20b44d880f70b0a 0x38600d802f0f2e 0x37403984d50669) (w 0x2b2c27b8053062a 0x14e00d802f01c2 0x38627b80dd00e5 0x18418a8b6915ad)) (q (w 0x26c407b85850b1a 0x280434d4101905a 0x6c02981010e16 0x92c0e5402f805e) (w 0xbe01781f080a7 0x262c2e783150361 0x6c05b80f70b22 0x2fc0638124816f)))) (q (q (q (w 0x9ec1698abd1316 0x6c05b826b15d2 0x31e1e0895e816f 0x31a080c1cf0f65) (w 0x26c42c2858d064a 0xbc00a85910202 0xbe0f8801b016e 0x25ba05bc14f0cb9)) (q (w 0x21fc56b8149062a 0x15fc1aa8b2a824b 0x4cc214842d022a 0x2b5c09782f9060e) (w 0x6140c1411584d6 0x2b442ad8029025f 0x2cd413580fb15e2 0x53c346890101f7))) (q (q (w 0x278c248893d128a 0x2264178808b15ae 0x6c01785910b9e 0x5860a7868c8267) (w 0x76c15e80470fd5 0x1e540cf8473093a 0x13041ee82e70a96 0xc2488a41165a)) (q (w 0x22c59a83fb04d6 0x24f421d814f128a 0x16442e780b70922 0x4cc281801b005e) (w 0xbec097408b9132 0x9ac43f80a30612 0x2b5c17d80fa8147 0x26742448226816f))))) (q (q (q (q (w 0xc642088185042a 0x2dc18a8329062e 0x2bc456880290146 0x9ac1788707034e) (w 0x1d3438d85910b9e 0x2de2c880f48147 0x6c01780a30e95 0x83c43f40a38116)) (q (w 0x168c20f40f58036 0x3d434b81df022a 0x1c1c051874d0e36 0x22e00d808b016e) (w 0x116401180770ce1 0x9dc05c8aa70236 0x55c07888ff0cba 0x117c0b987670036))) (q (q (w 0x492051c02f0116 0x1cc22789010b0a 0x138a05bc45f01e2 0xbd443d8ad7011e) (w 0xde403b80350556 0x113c22984830b1a 0x4422f81730b22 0x2dc0fa80f101a6)) (q (w 0x22c22f801b0146 0xd60458157005e 0xea045c5990c45 0x9dc18c80bd0186) (w 0xbfc135830b15ae 0x182051c49f0622 0x18622784530b0a 0x14a205bc0f100e5)))) (q (q (q (w 0xbc438240bd81e2 0xbe01a802f001e 0xbc3a180a30d29 0xbe00d800f006a) (w 0xbc39888a310fd 0xbc4017816b0036 0x18201ac02f0e06 0x16344c58315018e)) (q (w 0x5cc07b89b10b0a 0x6c381803508be 0x7ec5584035805e 0x1cc400d802f0d26) (w 0x40439a4061805e 0x542c8845f01c2 0x6c0178061055e 0x79c34940a3806a))) (q (q (w 0x1cd40fa80d3017a 0x18422f80f100e6 0x6c01780350146 0x1ce5288a5a806b) (w 0x11d455c805900a5 0x1a4a029c0ef028a 0x2944ff40a3805e 0x1d3c5a185d9014b)) (q (w 0x248c31a859b06ba 0x15bc1db83f10c7e 0x11b440a85571482 0x2d0c0528b188187) (w 0x1df42468388814b 0xc144ff88670afe 0x16dc324817e818f 0x2ec09885d5107e)))))) (q (q (q (q (q (w 0x67456780a5018e 0x1e2c01082c90762 0x277c18288170186 0x2e62052c98b062a) (w 0x50427680a502ea 0x28c358867701de 0x205c4c58149062a 0x18425c87130e6e)) (q (w 0x1c0c00d80350e5e 0x1a7c49140a3805e 0x190c56d847108de 0x44418b81b30686) (w 0x2af4182898b1032 0x1c4c39b80a304f6 0xd439780610972 0x6c135801b005e))) (q (q (w 0xf6c02d40a385e2 0x28e40b681550a9a 0x1c0c39b83171356 0x296017801b0146) (w 0xafc2dc81b70881 0x15342bb85a5165a 0x30e1358309103a 0x2d62063c1dd119d)) (q (w 0x1c4c39b80c7151e 0x2cd4198828505f6 0x9ac0518703014a 0xbc00d80350e5e) (w 0x31e15a88f6814b 0xf7a070c92b0045 0x3fc22240f58d3e 0x1a4c18580f50882)))) (q (q (q (w 0x6cc3108643018e 0x1cbc13584b90e6e 0x18400d8713006a 0x28c3818319062e) (w 0xed431f40f5805e 0x2cb415f85b9018e 0x20742a680c30b4a 0x12e439b80f50612)) (q (w 0x184051870304d6 0xbc38980350e5e 0x2b7430240c38036 0xc2c0eb8153033e) (w 0x30c59a83370662 0x9ac0518703014a 0x18425c87130e6e 0x6c01780350e5e))) (q (q (w 0xbe0f082f08037 0x8a01ac04706e9 0x9ec55e406180e2 0x29617e893e8147) (w 0x6a061c2a31031 0xcac03940c793ee 0x30c1694073862a 0x221c24c83b28187)) (q (w 0xb4a07ac14f0616 0x3de40c80f50392 0x8a07dc5f50c71 0x35c1e340ff81aa) (w 0x262a080c41708b6 0x229208aca4116ea 0x40c56341258876 0x10cc05c84170606))))) (q (q (q (q (w 0x1a8420b8125118e 0x120435084930e76 0x4964fb873a8207 0x2a2097c39509f5) (w 0x40c37e8481002a 0x10542c689ba8153 0x104159410388c2 0x173413284d704ce)) (q (w 0x100c20280208083 0x117400580408267 0x1044fb87308083 0x54c020861682a7) (w 0x492020c0a90902 0x10602086a1093e 0x2422054c0150425 0x541a44125802a))) (q (q (w 0x55600a83a682a7 0x2ba0b5c01503a9 0x540df40af802a 0x5ce00a85ba82e3) (w 0x6ea00ac0150071 0x20540964039819e 0x5fe06a82ec825b 0x27dc02080490e75)) (q (w 0x3c419740498d42 0x6ec16e8461098e 0x1d220c1c3fb01d6 0xeb402081831372) (w 0x12416e89a50092 0x55650a81548307 0x20e07881570105 0x1d2c1fd820d0d35)))) (q (q (q (w 0x6160058461016e 0x834300801f0d19 0x2c0c283fb0802 0x277c0818748803f) (w 0x7e0c2801f0e0e 0x7c2e6809b0121 0x12402084610016 0x1194340401f8306)) (q (w 0x17f410a81248083 0x12625c84b1064e 0x222048c4e5025d 0x54a04dc4f50b06) (w 0x3fa081c07100ee 0x1dc56c40cf819e 0x12bc0a78b2281ff 0x1d843958b6b0962))) (q (q (w 0x7c3a38711029e 0x18f44294125910e 0xb0c147828d0b0e 0x1e6c0da81bd064a) (w 0x49455880ef05a2 0xfe408541258606 0x49609286a08217 0xc1450382630671)) (q (w 0x4be25884af0c5a 0x54e4e180cf0245 0x60e0a5826f102d 0x46c0c2c0b905a5) (w 0x163c38c81570e22 0x676092875108ca 0x6740dd81131459 0x44e092875108ca)))))))) (q (q (q (q (q (q (q (w 0x10d432085890fb5 0x11541b181910086 0x1a0a021c11b0e32 0x33c021807b0d62) (w 0x55c08984cf021e 0x1d1c2f2873b08ca 0x4943a8801f0d42 0x10640c284328227)) (q (w 0x11940ab84d90266 0x6842408a428343 0x1d642a386b10d06 0x1a843a385e50e76) (w 0x4943a88711003e 0x1c6457181ba8343 0x11940ab858f033a 0x1c620cec1250ea2))) (q (q (w 0x33c021811d00f2 0x44c0ce84cf021e 0x179439d84650342 0x7c3a386a102ae) (w 0x1a82021c1250ea2 0x67639d81138bca 0x55c071803907a5 0x1d4401cc46505a2)) (q (w 0x1d1c0ce8043024a 0x36c3764043803e 0x46c0a0847b154a 0x6860e7804281b7) (w 0x11940ab81850239 0x1c440d081250ea2 0x67600f8747033a 0x9243ac80370d21)))) (q (q (q (w 0x1c6406a89df0246 0x674181815701ce 0x1d442328043039e 0x2eaa06ac6a1024a) (w 0xb4c05f85df02d2 0x1034215830503f2 0x1cac13580d50e76 0x7c02187470ec2)) (q (w 0x2bdc26c40bf8e22 0x2e2c0a3878a81ab 0x11ec3d741478102 0xf8c0a380cf011e) (w 0x5040a2846509b2 0x36a047c0ef02ae 0x43c1c380cf0b56 0x26c04784cf094e))) (q (q (w 0x3bc1928053028a 0x1194021801f02ae 0x1cec05f81250ea2 0x14e112809c8087) (w 0x7c3a381130085 0x23e23383a88087 0x1ec16e846702a5 0x172c00a863c8137)) (q (w 0x3bc2c3828d051e 0x199a00ac9b3064a 0x125409786010136 0x131434e868f0dfa) (w 0xc1443f83fb1026 0x179c1a78a96813b 0x2c8429284af0962 0x1bf43498873081a))))) (q (q (q (q (w 0x1f5205fc69d0d1e 0x1b1456880dd072e 0x2fc233809b04d6 0x9ec04e8149172e) (w 0x26e182800b0d36 0x1a3416a800b0029 0x7c44986950136 0x5600f81e50086)) (q (w 0x242a04dc2dd1349 0x9ec0cc409d8266 0x56c04e40bf8606 0x1164338409d8b9a) (w 0x248405f8265013a 0x54021809b04d6 0x9d204dc01f0026 0x3bc05c80cf00aa))) (q (q (w 0xc0c16a80e3099a 0x4c2f2812708c6 0x5404d8043003e 0x10c3d089a4803f) (w 0x11a426d804e80ab 0x13e13285cd02ae 0x15600f80550029 0x1f2c01086a91315)) (q (w 0x173413280b90082 0x154228868d05a6 0x10c00a8463003e 0x13c02180150cbe) (w 0x1cd200ac043002a 0x1fa00fc74b0916 0x12ec5c340438382 0xae421e8a76809f)))) (q (q (q (w 0x26e306802280ab 0x12c013803510ad 0x9e05d891b1076 0xd6055849b0149) (w 0x2e12025c4850b85 0x144284409d86da 0x2c1c12d85670a0e 0x1c22028c57d0302)) (q (w 0x151c0b7870b0122 0xc1419d82a10a8a 0x110c5c88444817f 0x76c567838b1686) (w 0xc6c1f883f7047a 0x262c0f08003022a 0x1d0206dc26b12b2 0x31c38240e3818e))) (q (q (w 0x496063873c8227 0x102a093c0c70e85 0x2d02097c30d043e 0x19342ba85770ed2) (w 0x37c49381f702f6 0x9ec29e8b450ff6 0x13a0a3c30d06e2 0x1dcc46b883f0c9a)) (q (w 0x54e00a800f06e2 0xa74027c04f1609 0x54007837110ce 0x2a6c02784be82d3) (w 0x54007837104e2 0xc0a981690142 0x12542ff838c82f7 0x5940fb418187ea)))))) (q (q (q (q (q (w 0x51e1b8827b028e 0x1a520ccc0c70e7d 0x12545d6419d818e 0x2c605887ec8343) (w 0x2ac09780510539 0x1464b883050676 0x172c2d183e90efd 0xa5c05c833a825f)) (q (w 0x520d3c3050a8e 0x11940d341a9818e 0x5400d873f0363 0x1320dac1a903ca) (w 0x2442aa8215000a 0x1a043fd816f005a 0xc18287d50172 0x13613d846509ce))) (q (q (w 0x1d0400d81ad0e0a 0x31c0da80150e86 0x6d600a8125002a 0x1c220dbc46508f1) (w 0xe400d41a7834e 0x15c06441b9802a 0xe3458e8373000a 0x10e426c834d07da)) (q (w 0x2e4016871d0902 0x112c16981110ff6 0x9ec2328003060a 0x55c00a801b12e2) (w 0x6e40d381b50062 0x6d4018801b08ca 0x226c19c4005802a 0x19c202bc14902b6)))) (q (q (q (w 0x46c1498065119a 0x15c12980150b22 0x2e434087ef069a 0x13941ca8305017e) (w 0xc40d6846508aa 0x15e0da843b000a 0x1402b89710099 0x5400d81b50062)) (q (w 0xc401c86f4809b 0x540da843b009a 0x52c4a1800680af 0x58c34d84810b4e) (w 0x19fc04f841b0866 0x102408d82930376 0xb405c836302ae 0x206408882d3143e))) (q (q (w 0x139c02b870b04f6 0xc2c88305000a 0x13437a84650eb6 0x6d4018843b002a) (w 0x1e07a868c800b 0x140c002804d8006 0x5f4002405780de 0x108c281897100df)) (q (w 0x8542aa40bf80ae 0x2c7401381c88193 0xb427e834d07f6 0x9ec14d829d02de) (w 0x542818005024e 0x672013c39509ca 0x15c21180270606 0x3da013c015017e))))) (q (q (q (q (w 0x9ec14f80050006 0x140c2118057024e 0x2fc0138199002a 0x9c414e4027802a) (w 0xb42f940578536 0x2fe13d829d0536 0x9e00a80270035 0x189c31681a10209)) (q (w 0xc5c0d984b1095e 0xa7c18280c3017e 0x9ec00181ab01f2 0x108c4b8806f074a) (w 0x30e1fd86cc80df 0x1c7407281350a65 0x51c29e82510896 0x9ec0d584230006))) (q (q (w 0x2064169802d060a 0x7944b88465000a 0x3d40ce406f80de 0x1bc07bc00301cb) (w 0x1ac433c40f9802a 0x5415785910526 0x2e0419c410582ae 0xc5c0c38927042e)) (q (w 0x2ec08280dd0f02 0xb4c3fd802d0d2a 0x1cf4232826d060a 0x1d0c13d800301f2) (w 0x54013806f01c6 0x1be0c882ca805b 0x1407cc0f50d35 0x2302002c0270006)))) (q (q (q (w 0x6ba082c37102ca 0x4144a4805704fa 0x25c40188f9047e 0x3d4182842309c2) (w 0x3ec06540978006 0x28400080470cde 0x15c02780b08003 0x6040b4800102f6)) (q (w 0x25c001837102a6 0xc07a83050846 0x6016800512e2 0x2e4149806f04a5) (w 0x164435880510ce2 0x55c2328305002a 0xe40d887090d1a 0xb4002800103ca))) (q (q (w 0x1600a80f70003 0x1c1400280390e79 0x9c0068001005a 0x600a80c7002a) (w 0xe4a002c0f70029 0x74c52183b70776 0x12c442b81a100aa 0xc5c05f82710c4e)) (q (w 0xb4c52380f50632 0x28c0018449060a 0x14000827b1262 0x1ca006c9710846) (w 0x9e4c5887f0b9e 0x1be2006c00d0099 0x1cfc50f815706c6 0x6a4136830502ee))))))) (q (q (q (q (q (q (w 0xb613d84650002 0x8c01b86910d31 0x2ec2fd89c70246 0x1fec0b78343013e) (w 0x6140bb8319062e 0x4224830505a6 0xb40d481e508ca 0x42c88971039e)) (q (w 0x6a400681e5002a 0x48c03b8408805b 0x56c4e180cf0526 0xb434681830ce2) (w 0x73c00681e508ca 0x5400081a90b22 0xd7c0ac8016801b 0x29401a80b90902))) (q (q (w 0x6a00bc4650156 0x1a52006c015001a 0x1a044b5402d8352 0xde0c1802c806b) (w 0xfb406781b70069 0x5c276811501fa 0xabc01780ef064a 0x19e42328743001a)) (q (w 0x44ef873f006e 0x1600281a903ca 0xc3c0028ab50e5d 0x792002c1a9005a) (w 0x40d48591004e 0x219a013c305002a 0x45406d83ed141a 0x114423f8667002e)))) (q (q (q (w 0x11940f0887f0292 0x25c418280270972 0x400682af0b22 0x1d3a00bc015000a) (w 0x9f42f187e506ba 0x17f431a80c10176 0x95c1ce863f0472 0x1c545b5825f0a3e)) (q (w 0x624181814f12e2 0x5c000800f0006 0x5400281a903ca 0x219c05280da804f) (w 0x9c25c800d055e 0x14000830f1276 0x2b3c2ec4005802e 0x9fc1f8823d0c7e))) (q (q (w 0x2ac4ff81150636 0x12845bd813102ea 0x9ac43f8005091a 0x3415780031316) (w 0x5c187893b03c2 0x600a801b0002 0x116c06b836702a9 0x16000846b082e)) (q (w 0x2b41bc85210045 0x11ac4a0844e801b 0x28f40114015882e 0x116c23582350042) (w 0x18a002c2d7000a 0x63c00240178002 0x1600081010002 0x1d40f4805d023d))))) (q (q (q (q (w 0xc4c1b182250046 0xaa411a83010512 0xb5c23282ad0d9e 0x9e000818f01ae) (w 0x2d22016c59909f5 0x2b401180af001a 0x11ac2c9845b082e 0x17c27e400d8002)) (q (w 0x40c783950122 0xe44034801c805f 0x76456a86cd0302 0xfec15786ff06e2) (w 0x139c49d804b01f2 0x18c15786ff0846 0x1401381e505ea 0x63c2ce82ad005e))) (q (q (w 0xd600082d701ae 0xabc01bc6ff01c9 0x20740d1803a8073 0x15e42be82810506) (w 0x2b4401481570c66 0xa6135812715e2 0xcfa01dc6b10339 0x2b5c2db85b90632)) (q (w 0x13640538481008f 0x55c01d86790266 0xf4401480e3001a 0x119425286810042) (w 0xabc37f8039024a 0x42a006c00101ae 0x18fc316806b0366 0xabc37f8aa31236)))) (q (q (q (w 0xdb4240882a8053 0x77400e84b107e6 0x984596854b0052 0x139c13583fb0096) (w 0x35c15786ff0846 0x401a800d07ca 0xee1b1879e8073 0x46a027c8a709d9)) (q (w 0x137c06e87ef0a86 0x7b40ab892d0d6e 0x11a028c50306e2 0x19fc0ac84811202) (w 0xf4415786ff08fe 0x3740cf847c808f 0x2b5c19b83bd03ae 0xc40ab826b166a))) (q (q (w 0x15418a804e80ab 0x4cc04383eb06d6 0x4ba027c03102ae 0x199c1858ad7062a) (w 0x157c23f886b009e 0x845748051008e 0x129406b84650d02 0xd400680390062)) (q (w 0xa2c4ee400d8002 0x4fc01185bd154a 0x21c06b8529162e 0x86000855f10d6) (w 0x400988a50029 0xfec33086a0802b 0x11e21d81e50073 0x1c6408481970075)))))) (q (q (q (q (q (w 0x1f2c1f585bf09da 0x1a0c3d7815d010e 0x140c0f683850d62 0x1bb408786a108ca) (w 0x425280d70082 0x19a432088768077 0x21c3e580210e32 0x139435886830f5e)) (q (w 0x1a84087803b0ebe 0x129402081570dda 0x5421d804708ca 0x406b8035001a) (w 0xe0417d8ac2801b 0x5b4198855b0a9a 0xffc1378a391356 0x2e1c2ba83e6802b))) (q (q (w 0xdc445a8ad5125a 0x861fd82af0dfe 0x16c2a586370139 0x9845208b2d0366) (w 0xac00e4035862e 0xdc41c88ad50302 0x1c2c1fd81d90096 0x79417a870d005e)) (q (w 0x9c34582ad0b3a 0x108c27380d70f6e 0x5c0018001031e 0x410e4005800a) (w 0x5c1cd8112802f 0x1c0f24017801a 0x5c006843b0006 0xdc44ee870a800f)))) (q (q (q (w 0x16dc1a685a3071e 0x120420d828b0442 0x1c403b81730046 0xb2a013c00100ca) (w 0x9c08d8253032e 0x23fc22c867102b6 0x35c00384650d1a 0x400b800d000a)) (q (w 0xdf407483ce800b 0x1a2c04682cd0326 0x14003c001050e 0x1c4406b863a800b) (w 0x160008005001a 0x8a006c0010d09 0x140bf80eb1432 0x16442118a8d0026))) (q (q (w 0x23c0024017800a 0x12dc448811e804f 0x374000837101ae 0x9c00280170066) (w 0x428b8004804f 0x5c21d802703ca 0xfec330869a804f 0x9c25b89a50032)) (q (w 0x400b80050016 0x134013c00508ce 0x48c08382528057 0xac0f28157023a) (w 0x10ec3f080d708ce 0x40028027002e 0x416b4005800e 0x8c03c8236800f))))) (q (q (q (q (w 0x9e002801a802f 0xe2015c01b0e8d 0x734016402f804e 0x40c781f3044a) (w 0x19c06f833c805b 0xcc59084b1095e 0x1244206876515a2 0x10604582ac8077)) (q (w 0x102023c005113d 0x11a020c001000a 0xdfc020404d9132 0x106000818f03fe) (w 0x16402e813d0151 0xb40f781710486 0x8d400b807503e6 0x2c0c7837f0082))) (q (q (w 0x401784b70292 0x40c542807c802f 0x3c43c28121118a 0x12dc0a4846101d6) (w 0x1a7401d402d8002 0x9ac01680130d36 0xbc2c8800b002e 0x5e023804d029e)) (q (w 0x5e00b81610099 0xaa2016c01b0e75 0x4155402f8002 0x11e00082ac8083) (w 0x34a026c0010199 0x406c404f8002 0x15e000828a80a3 0xa2202cc001050d)))) (q (q (q (w 0x40c9405d8002 0x18e000819680bf 0xbc2033c00103f9 0x42c940698002) (w 0x1be000859480d7 0x1a1a038c0010681 0x42e040738002 0x22e00080d080fb)) (q (w 0x18c2046c0010bc1 0x432b408f8002 0x25e00081788123 0x1aaa04ec0010d45) (w 0x4122409f8002 0x28e00080d68143 0x41a052c0010d9d 0x425240ab8002))) (q (q (w 0x2be0008516815b 0xfa058c001096d 0x4004403f8002 0x2ee00083c28013) (w 0x63205fc0010299 0x411a40c18002 0x33600081d08197 0x712067c0010965)) (q (w 0x408040d18002 0x34e1bf86c28003 0x34206bc1250ea1 0x1d1a068c005000e) (w 0x57c17740d9854e 0x2c5404180f102ae 0x20e3b3845f0706 0x1d1c00b80d701a2))))))))) (q (q (q (q (q (q (w 0x1c408c40db804e 0x1ec003844301ba 0x18ac0ab86b105b2 0x10ec068875f06e2) (w 0x36c0078751081a 0x1c60028017005a 0x5c1d680d303c9 0xc406b407180e2)) (q (w 0x34e02780bc81a3 0x5c06885030105 0x1041758aa481b7 0x55c05e858d02ce) (w 0x13c031878501e2 0x36c3af81f50022 0x5c068845f004e 0x2b42008c0050056))) (q (q (w 0xc2c56b402780da 0x4a405080a88057 0xd84064406d80ae 0xfe427e84fb0c42) (w 0x9637f802500c6 0x94011804d00d9 0x264404080850c5e 0x37416c8141028a)) (q (w 0x140c019802703da 0xc6418a815704d6 0x1d84315802b062e 0x10ec038802d001e) (w 0x1400b80d10022 0x15c51987ca804b 0x14a408d80230126 0x14a013c08102ae)))) (q (q (q (w 0x10409981170462 0x55c02b812b0196 0x14e406807e8083 0x9c02080ff0046) (w 0x2a40e3805f0a46 0xbcc044808110aa 0x5040a284ed016a 0x139418a830b093e)) (q (w 0x943af86b105b2 0x10ec31581570056 0x5c0688011001e 0x9e0388005005a) (w 0x50c17980530151 0x11dc06a4041800a 0x1405480bb0842 0x2154291855700a6))) (q (q (w 0x10ec0e38041010e 0x14e272831500e2 0x82c2b0812d0079 0x2a44f58042807b) (w 0x2942e3805d0996 0x21c0868073005e 0xf402080530272 0x3b4073806300ee)) (q (w 0xc2c24f80270812 0x1ac416c84e5062a 0x55c01580250ebe 0x44007843b0c56) (w 0x14016801701a2 0x1024070402580e2 0xb64012804f009a 0x55c01583150d62))))) (q (q (q (q (w 0x344008843b0c56 0x460028071002e 0x2c3a58461016d 0x2bc00b80710022) (w 0x2bc0f240258022 0x460128011002e 0x1400d80af0e21 0x1a400b80110e0e)) (q (w 0x3c4534896c800b 0x105c051806b08b6 0x3040174011800a 0x1c008401780a2) (w 0x8c06080468023 0x32012c09f0146 0x25b2013c00b0746 0x1a4384402b8b1a))) (q (q (w 0x26408e402f800a 0x3c4047818a807b 0x10622f800702ae 0xf2021c94102d5) (w 0xf60ab84650146 0x8c0378b6d0115 0x9600b80250146 0x271c08e80ab0135)) (q (w 0x119405181570246 0x28c3cc4047800a 0x1c01e404d88ca 0x260038008809f) (w 0xfec1b880150d99 0x1d5400380470e92 0x1d640cc801b0846 0x560028709000a)))) (q (q (q (w 0x1c04e80cf0055 0xf400d402b800a 0xde0038037024a 0x404683830955) (w 0x2440164001914a 0x5428184b90002 0x11e01b8747000e 0x11c020c04101ad)) (q (w 0x17f201bc0370e8e 0x11624281a1008a 0x11426189430755 0x17bc1a589930276) (w 0x14e4061815109c2 0x13c068404586e2 0xb437f8045008f 0x11600a8037001e))) (q (q (w 0x3d4028c03d01a1 0x1bfc02280070d1a 0x3e01b800f005a 0x3c35086f7008d) (w 0x1ef40164045802a 0xdc00a86a1008a 0x3cc033400f801e 0xb4402c80170146)) (q (w 0x3e034800e802b 0x1c01e80e501a1 0x111200bc01b0dfe 0x15c012403786da) (w 0x1e403a84090046 0x12401b4025800e 0x46412d819501ba 0x283c3008977092a)))))) (q (q (q (q (q (w 0x1d8c1fd804b012e 0x1a7401285cf0a8e 0x3c25c869b0d32 0x28c00380170dfe) (w 0x1c02880050036 0x13c00d40178036 0x5c37f80f501a2 0x460088746802f)) (q (w 0x4435081a513d1 0x10400b800f0ebe 0x125a008c0170e8e 0x1a8437f87110ec2) (w 0x1b2a008c0170022 0x1d8c341402580f6 0x1c0518465004a 0x5c00887510eb2))) (q (q (w 0x243ac4007800a 0x3c00b800706b6 0x5400d4007800a 0x80c3af4009800e) (w 0x1c02c82d10012 0x119c08f4007801e 0x3e05987328013 0x4c00080118e62)) (q (w 0xb744d285910016 0x22000c005000e 0x6400780098146 0x1c16e89a50002) (w 0x19642b14001800a 0x1cc43d803f0b96 0x48c0518409026e 0x2c05184670056)))) (q (q (q (w 0x2400382dd134a 0x1a62004c00705ba 0x24e4007c005012a 0x201c3a540158172) (w 0x47c05c800f002a 0x1644005801308c2 0x400382dd134a 0x2acc1fc88d6801f)) (q (w 0x1d945908355069e 0x1bfc3aa87090ea6 0x20840028491081a 0x3c00c840d0922) (w 0xb744d2800b0002 0x26940084001800e 0x14004800705ba 0x3e07880008013))) (q (q (w 0x794206848b09e5 0x374004800f0026 0x26942c8800b0002 0x6002800705ba) (w 0x2600287fd0e65 0x242458acd0ea5 0x4c0f282f502de 0x3443e80bf0196)) (q (w 0x1e403a80cd0046 0x2c4d2800100ca 0x1400382dd0b22 0xe8c43e400180d2) (w 0x182003c00b0162 0x26232804d0a52 0xe62006c0af0059 0x1400585cd0746))))) (q (q (q (q (w 0x6643ac400f8002 0x27dc3a34011800a 0x9ac4bb8010802b 0x5e00080d107f6) (w 0x7742d883f30039 0x152c01a802915ae 0x25dc2b987090042 0x9ac0e18ae904c2)) (q (w 0x5c002800107f6 0xba001c0d10006 0x41fd826b12ee 0x1c0688003055e) (w 0xe0f580050002 0x28c23280a7052d 0xb40088015018e 0xfc419f40078006))) (q (q (w 0x120401a85b70b72 0x4cc06e84d90066 0xcc433e83190012 0x55c34c830b0d62) (w 0x28c056846500fa 0x1bfc13587550e12 0x40038003005a 0x67c12e4009800a)) (q (w 0xc2402d82e700aa 0x12e40518465052e 0x66c5748a0f1062 0x9ac2a382bf0ae6) (w 0x10c2008c001161e 0x24008846511fe 0x1a40168003000e 0xc007800c800f)))) (q (q (q (w 0x1e2118003800e 0xe2004c30b0189 0x6c3a880070036 0x34c021400d800e) (w 0x1ac4341845f0106 0x1c00d86a1001a 0x34004862a801b 0xc00d875906a6)) (q (w 0x9c004c005000e 0xea006c0050002 0xc00083e504d6 0x435e802e8003) (w 0x164400980310922 0x60018009001a 0x406c801f0ea5 0x2400685910016))) (w 0x22000c005000e 0x1015e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h12 h28 h32 h36 h44 h52 h56 h58 h59 h62 h64 h76 h78 h79 h100 h111 h120 h122 h123 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752600 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1060 85),(R u56 Z2031 56),Z3443⟩,⟨(R u79 Z331 79),(R u57 Z1248 57),Z2329,Z3913⟩,⟨(R u79 Z557 79),(R u32 Z1511 32),(R Z2593 u122 122),Z4052⟩,⟨Z904,(R Z1813 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z904⟩⟩,⟨⟨(R u65 Z32 65),(R u21 Z1085 21),Z2112,Z3521⟩,⟨(R u1 Z408 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u62 Z2349 62),(R Z3958 u78 78)⟩,⟨(R u76 Z616 76),(R u127 (R u79 Z1595 79) 127),(R Z2645 u123 123),Z4089⟩,⟨Z942,(R u101 Z1890 101),(R Z3104 u122 122),Z942⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1144 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3668⟩,⟨Z476,(R Z1389 u123 123),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4001⟩,⟨(R (R u79 Z773 79) u111 111),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2745 85) 101),Z4126⟩,⟨Z980,(R u101 Z1933 101),(R u127 Z3252 127),Z980⟩⟩,⟨⟨(R u65 Z130 65),(R u56 Z1195 56),(R u76 Z2259 76),Z3854⟩,⟨Z532,(R u21 Z1452 21),(R u57 Z2490 57),Z4027⟩,⟨(R u21 (R u1 Z842 1) 21),Z1757,(R u127 Z2850 127),Z4156⟩,⟨Z1023,(R u101 Z1987 101),Z3326,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u85 Z1065 85),(R (R Z2060 u100 100) u120 120),Z3489⟩,⟨(R u79 Z343 79),(R u121 Z1268 121),(R u62 Z2335 62),(R Z3943 u78 78)⟩,⟨(R u76 Z599 76),(R u62 (R u32 Z1515 32) 62),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4057⟩,⟨Z921,(R u36 Z1822 36),(R u121 Z2942 121),Z921⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1106 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3557⟩,⟨(R u65 Z434 65),(R Z1338 u122 122),(R Z2376 u126 126),Z3984⟩,⟨(R u79 Z656 79),(R u32 Z1609 32),Z2682,Z4094⟩,⟨Z946,(R u101 Z1895 101),(R u127 (R u121 Z3143 121) 127),Z946⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1166 85),Z2205,Z3752⟩,⟨(R Z480 u12 12),(R Z1393 u123 123),Z2472,Z4006⟩,⟨Z777,(R u101 (R u65 Z1703 65) 101),(R u56 Z2765 56),Z4133⟩,⟨Z984,(R u101 Z1937 101),(R u127 (R (R Z3262 u111 111) u123 123) 127),Z984⟩⟩,⟨⟨(R u36 Z154 36),(R u32 Z1199 32),(R u76 Z2268 76),Z3898⟩,⟨(R u76 Z541 76),(R u85 Z1475 85),Z2547,Z4034⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1762 u100 100),(R u56 Z2869 56),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1036,(R u101 Z2000 101),Z3352,Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1073 85),(R u57 Z2074 57),Z3496⟩,⟨Z353,Z1282,(R u62 Z2341 62),(R Z3948 u78 78)⟩,⟨(R u76 Z604 76),(R u62 Z1520 62),Z2626,Z4062⟩,⟨Z925,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3052,Z925⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1110 85),(R Z2164 u122 122),Z3613⟩,⟨(R u65 Z447 65),Z1352,Z2387,Z3991⟩,⟨Z684,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2698 u100 100) u120 120),Z4115⟩,⟨Z959,Z1905,(R u62 Z3178 62),Z959⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1170 85),(R Z2220 u123 123),Z3756⟩,⟨Z495,(R u76 Z1428 76),Z2477,Z4017⟩,⟨(R u32 Z797 32),(R u36 Z1724 36),(R u62 Z2771 62),Z4138⟩,⟨Z990,Z1958,Z3317,Z990⟩⟩,⟨⟨(R u76 Z172 76),Z1214,(R u37 Z2284 37),Z3902⟩,⟨(R u79 (R u76 Z545 76) 79),(R u85 Z1490 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4040⟩,⟨Z894,(R u36 Z1773 36),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z894⟩,⟨Z1040,(R u56 (R u36 Z2017 36) 56),Z3417,Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1078 21),(R u121 Z2096 121),Z3505⟩,⟨Z402,Z1305,(R u62 Z2345 62),(R Z3953 u78 78)⟩,⟨(R u76 Z612 76),(R u32 Z1558 32),Z2639,Z4084⟩,⟨Z930,(R u37 Z1878 37),(R (R Z3099 u122 122) u123 123),Z930⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1131 21),(R Z2169 u122 122),Z3641⟩,⟨Z459,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2435,Z3997⟩,⟨(R u79 Z761 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2719 21) 37),Z4119⟩,⟨Z969,(R u37 Z1910 37),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z969⟩⟩,⟨⟨(R u65 Z126 65),(R u56 Z1189 56),Z2252,Z3773⟩,⟨Z505,Z1435,(R Z2483 u111 111),Z4023⟩,⟨(R u79 Z812 79),Z1729,(R u56 Z2812 56),Z4145⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1969 37),Z3321,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u76 Z181 76),Z1235,(R u101 Z2310 101),Z3908⟩,⟨(R u79 Z551 79),(R u32 Z1503 32),(R Z2588 u122 122),Z4044⟩,⟨Z899,Z1808,(R u57 Z2925 57),Z899⟩,⟨(R u21 Z1048 21),Z2026,Z3425,(R u21 Z1048 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1061 85),Z2046,Z3470⟩,⟨Z333,(R u57 Z1251 57),Z2330,Z3915⟩,⟨Z558,(R u32 Z1512 32),Z2594,Z4054⟩,⟨Z906,(R Z1814 u100 100),(R u121 Z2939 121),Z906⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1103 85),Z2117,Z3522⟩,⟨(R u1 Z414 1),Z1319,Z2351,Z3981⟩,⟨(R u76 Z617 76),(R u127 Z1597 127),(R Z2646 u123 123),Z4090⟩,⟨Z943,(R u101 Z1891 101),Z3105,Z943⟩⟩,⟨⟨Z87,(R u85 Z1156 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3670⟩,⟨Z477,(R Z1390 u123 123),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4002⟩,⟨(R (R u79 Z774 79) u111 111),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2746 85) 101),Z4127⟩,⟨Z981,(R u101 Z1934 101),(R u127 (R (R Z3258 u111 111) u123 123) 127),Z981⟩⟩,⟨⟨Z139,(R u32 Z1196 32),Z2261,Z3866⟩,⟨(R (R Z533 u12 12) u15 15),(R u21 Z1458 21),Z2511,Z4028⟩,⟨(R u21 (R u1 Z847 1) 21),Z1758,(R Z2855 u120 120),Z4157⟩,⟨Z1025,(R u101 Z1988 101),Z3327,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u85 Z1066 85),Z2064,Z3491⟩,⟨(R u79 Z344 79),(R u121 Z1271 121),Z2336,(R Z3944 u78 78)⟩,⟨(R u76 Z600 76),(R u62 (R u32 Z1516 32) 62),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4058⟩,⟨Z922,(R u36 Z1825 36),(R u121 Z2943 121),Z922⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1107 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3559⟩,⟨(R u65 Z441 65),(R Z1339 u122 122),(R (R Z2379 u78 78) u126 126),Z3985⟩,⟨(R u79 Z657 79),(R u32 Z1614 32),Z2688,Z4097⟩,⟨Z954,(R u101 Z1896 101),(R u127 (R u121 Z3144 121) 127),Z954⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1167 85),Z2211,Z3753⟩,⟨(R Z481 u12 12),Z1422,Z2473,Z4007⟩,⟨(R u32 Z791 32),(R u101 (R u65 Z1704 65) 101),(R u62 (R u56 Z2767 56) 62),Z4134⟩,⟨Z985,(R u101 Z1938 101),(R u127 (R (R Z3263 u111 111) u123 123) 127),Z985⟩⟩,⟨⟨(R u36 Z157 36),(R u56 (R u32 Z1200 32) 56),(R Z2270 u100 100),Z3899⟩,⟨(R u76 Z542 76),(R u85 Z1481 85),Z2548,Z4036⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,(R u56 Z2875 56),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1037,(R Z2009 u111 111),Z3357,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 (R Z1075 u69 69) 85),(R u57 Z2076 57),Z3500⟩,⟨Z386,Z1288,Z2342,(R Z3950 u78 78)⟩,⟨(R u76 Z605 76),(R (R (R Z1550 u78 78) u96 96) u126 126),Z2627,Z4081⟩,⟨Z927,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3095,Z927⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1111 85),(R Z2166 u122 122),Z3632⟩,⟨(R u65 Z449 65),Z1355,(R Z2403 u63 63),Z3992⟩,⟨Z687,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2700,Z4116⟩,⟨Z962,(R u37 Z1906 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z962⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1171 85),(R (R Z2221 u111 111) u123 123),Z3757⟩,⟨(R u76 Z499 76),Z1429,Z2478,Z4018⟩,⟨(R (R Z799 u12 12) u15 15),(R u36 Z1726 36),Z2798,Z4141⟩,⟨Z992,(R u37 Z1959 37),Z3318,Z992⟩⟩,⟨⟨Z173,Z1220,(R u37 Z2287 37),Z3904⟩,⟨(R u76 Z546 76),(R u85 Z1493 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4041⟩,⟨Z896,(R u36 Z1774 36),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z896⟩,⟨Z1041,(R u56 Z2019 56),Z3418,Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1080 21),(R u121 Z2100 121),Z3506⟩,⟨Z404,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u62 Z2346 62),(R Z3954 u78 78)⟩,⟨(R u76 Z613 76),(R (R Z1579 u15 15) u63 63),(R Z2641 u123 123),Z4085⟩,⟨Z932,(R u37 Z1882 37),(R (R Z3100 u122 122) u123 123),Z932⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1133 21),Z2170,Z3661⟩,⟨Z465,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2437,Z3998⟩,⟨(R u79 Z767 79),Z1659,(R u37 (R u21 Z2720 21) 37),Z4121⟩,⟨Z970,(R u37 Z1911 37),(R u127 Z3239 127),Z970⟩⟩,⟨⟨(R u65 Z127 65),(R u56 (R u32 Z1191 32) 56),(R u76 Z2253 76),Z3774⟩,⟨(R Z510 u78 78),(R u76 Z1436 76),(R Z2484 u111 111),Z4024⟩,⟨(R u76 Z821 76),Z1732,(R u56 Z2813 56),Z4148⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1970 37),Z3322,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u76 Z184 76),(R u57 Z1239 57),(R u101 Z2311 101),Z3909⟩,⟨Z554,(R u62 (R u32 Z1504 32) 62),(R Z2589 u122 122),Z4045⟩,⟨Z900,Z1809,(R u57 Z2926 57),Z900⟩,⟨(R u21 Z1050 21),(R u56 (R u36 Z2028 36) 56),Z3427,(R u21 Z1050 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1062 85),Z2052,Z3471⟩,⟨(R u79 Z334 79),Z1256,(R u62 Z2332 62),(R Z3941 u78 78)⟩,⟨(R u76 Z594 76),(R u62 (R u32 Z1513 32) 62),Z2610,Z4055⟩,⟨Z908,(R Z1815 u100 100),(R u121 Z2940 121),Z908⟩⟩,⟨⟨Z35,(R u85 Z1104 85),Z2135,Z3524⟩,⟨(R u1 Z420 1),(R Z1336 u122 122),Z2356,Z3982⟩,⟨Z618,(R u127 (R u79 Z1598 79) 127),Z2675,Z4092⟩,⟨Z944,(R u101 Z1892 101),(R u62 (R u57 Z3111 57) 62),Z944⟩⟩,⟨⟨Z88,(R u85 Z1157 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3742⟩,⟨Z478,(R Z1391 u123 123),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4003⟩,⟨(R (R u79 Z775 79) u111 111),(R u101 (R u65 Z1692 65) 101),Z2753,Z4128⟩,⟨Z982,(R u101 Z1935 101),(R u127 (R Z3259 u123 123) 127),Z982⟩⟩,⟨⟨Z141,(R u56 (R u32 Z1197 32) 56),(R u76 Z2262 76),Z3868⟩,⟨(R (R Z534 u12 12) u15 15),(R u21 Z1462 21),(R u121 Z2516 121),Z4029⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1760 u100 100),(R u56 Z2862 56),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1031,(R u101 Z1996 101),Z3328,Z1031⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u85 Z1068 85),(R u57 Z2067 57),Z3493⟩,⟨(R u79 Z346 79),(R u121 Z1274 121),(R u62 Z2339 62),(R Z3945 u78 78)⟩,⟨(R u76 Z601 76),(R u62 Z1518 62),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4059⟩,⟨Z923,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u121 Z2944 121),Z923⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1108 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3560⟩,⟨(R u65 Z443 65),(R Z1340 u122 122),(R (R Z2380 u78 78) u126 126),Z3986⟩,⟨(R (R Z669 u69 69) u78 78),(R u32 Z1620 32),(R (R Z2694 u100 100) u120 120),Z4098⟩,⟨Z956,(R u101 Z1898 101),(R u62 Z3166 62),Z956⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1168 85),(R (R Z2217 u111 111) u123 123),Z3754⟩,⟨(R u76 Z488 76),(R u76 Z1423 76),Z2475,Z4008⟩,⟨Z792,Z1712,(R u62 (R u56 Z2768 56) 62),Z4135⟩,⟨Z988,(R u101 Z1939 101),(R u127 Z3296 127),Z988⟩⟩,⟨⟨(R u36 Z160 36),(R u56 Z1201 56),Z2276,Z3900⟩,⟨(R u79 (R u76 Z543 76) 79),(R u85 Z1482 85),Z2560,Z4037⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1770 36),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1038,Z2011,Z3412,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1076,(R u57 Z2080 57),Z3501⟩,⟨Z400,Z1294,(R u62 Z2343 62),(R Z3951 u78 78)⟩,⟨(R u76 Z607 76),Z1553,Z2630,Z4082⟩,⟨Z928,(R u37 Z1873 37),Z3096,Z928⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1112 85),(R Z2167 u122 122),Z3635⟩,⟨(R u65 Z450 65),Z1358,(R (R Z2406 u15 15) u63 63),Z3995⟩,⟨Z690,(R (R (R u32 Z1630 32) u64 64) u160 160),(R u37 (R u21 Z2710 21) 37),Z4117⟩,⟨Z967,(R u37 Z1907 37),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z967⟩⟩,⟨⟨(R u65 Z117 65),Z1182,(R (R Z2222 u111 111) u123 123),Z3765⟩,⟨(R u76 Z500 76),(R u76 Z1430 76),Z2480,Z4020⟩,⟨(R u79 (R u76 Z808 76) 79),(R u36 Z1727 36),(R (R Z2803 u120 120) u126 126),Z4142⟩,⟨Z1001,(R u37 Z1960 37),Z3319,Z1001⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z1230 u96 96) u120 120),(R u37 Z2290 37),Z3905⟩,⟨(R u76 Z547 76),Z1500,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4042⟩,⟨Z897,Z1782,(R u57 Z2923 57),Z897⟩,⟨(R u21 Z1044 21),(R u36 Z2022 36),Z3420,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1081 21),(R u121 Z2102 121),Z3517⟩,⟨Z405,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2347,(R Z3955 u78 78)⟩,⟨(R u76 Z614 76),(R u79 Z1591 79),(R Z2642 u123 123),Z4086⟩,⟨Z936,(R u37 (R Z1888 u5 5) 37),(R (R Z3101 u122 122) u123 123),Z936⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1140 21),Z2181,Z3663⟩,⟨Z466,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2439,Z3999⟩,⟨(R u79 Z771 79),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2736 85) 101),Z4124⟩,⟨Z971,(R u37 Z1913 37),(R u127 Z3241 127),Z971⟩⟩,⟨⟨(R u65 Z128 65),(R u56 Z1192 56),Z2255,Z3823⟩,⟨Z512,(R u76 Z1440 76),(R Z2486 u111 111),Z4025⟩,⟨Z830,Z1737,(R Z2832 u63 63),Z4149⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1972 37),Z3323,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R Z190 u100 100),(R u57 Z1242 57),(R u101 Z2320 101),Z3910⟩,⟨(R u79 Z555 79),(R u62 Z1507 62),(R Z2591 u122 122),Z4047⟩,⟨Z901,Z1811,(R u57 Z2927 57),Z901⟩,⟨(R u21 Z1057 21),(R u36 Z2029 36),Z3428,(R u21 Z1057 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1064 85),(R (R Z2058 u100 100) u120 120),Z3488⟩,⟨(R u79 Z335 79),(R u121 Z1265 121),Z2333,(R Z3942 u78 78)⟩,⟨(R u76 Z596 76),(R u32 Z1514 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4056⟩,⟨Z920,(R u36 Z1819 36),(R u121 Z2941 121),Z920⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1105 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3525⟩,⟨(R Z429 u137 137),(R Z1337 u122 122),Z2366,Z3983⟩,⟨(R (R Z640 u5 5) u15 15),(R u127 (R u79 Z1599 79) 127),Z2677,Z4093⟩,⟨Z945,(R u101 Z1894 101),(R u62 (R u57 Z3112 57) 62),Z945⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1159 85),Z2200,Z3749⟩,⟨Z479,(R Z1392 u123 123),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4004⟩,⟨(R (R u79 Z776 79) u111 111),(R u101 (R u65 Z1698 65) 101),(R u62 (R u56 Z2764 56) 62),Z4130⟩,⟨Z983,(R u101 Z1936 101),(R u127 (R (R Z3260 u111 111) u123 123) 127),Z983⟩⟩,⟨⟨(R u36 Z151 36),(R u56 Z1198 56),(R u76 Z2265 76),(R Z3896 u78 78)⟩,⟨(R u79 (R u76 Z539 76) 79),(R Z1470 u157 157),Z2541,Z4031⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1761 u100 100),(R u56 Z2863 56),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1035,(R u101 Z1997 101),Z3351,Z1035⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1069 85),(R u57 Z2070 57),Z3495⟩,⟨(R Z349 u69 69),(R u121 Z1277 121),Z2340,(R Z3947 u78 78)⟩,⟨(R u76 Z603 76),(R u62 Z1519 62),(R (R Z2620 u59 59) u179 179),Z4060⟩,⟨Z924,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R (R u121 Z2945 121) u122 122) u123 123),Z924⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1109 85),Z2161,Z3610⟩,⟨(R u65 Z446 65),Z1341,Z2383,Z3990⟩,⟨Z683,(R (R u32 (R Z1627 u28 28) 32) u160 160),(R (R Z2696 u100 100) u120 120),Z4114⟩,⟨Z957,(R u101 (R Z1904 u69 69) 101),(R u62 Z3168 62),Z957⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1169 85),(R (R Z2219 u111 111) u123 123),Z3755⟩,⟨(R u76 Z489 76),Z1424,Z2476,Z4012⟩,⟨(R u32 Z793 32),(R u36 Z1723 36),(R u62 Z2770 62),Z4136⟩,⟨Z989,(R u101 Z1941 101),(R (R (R Z3316 u96 96) u120 120) u126 126),Z989⟩⟩,⟨⟨(R Z162 u12 12),(R u56 (R u32 Z1202 32) 56),(R u37 Z2278 37),Z3901⟩,⟨(R u79 (R u76 Z544 76) 79),(R u85 Z1487 85),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4039⟩,⟨Z883,(R u36 Z1771 36),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z883⟩,⟨Z1039,(R u36 Z2016 36),Z3415,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1077 21),(R u121 Z2093 121),Z3503⟩,⟨Z401,Z1296,Z2344,(R Z3952 u78 78)⟩,⟨(R u76 Z611 76),(R u32 Z1554 32),Z2636,Z4083⟩,⟨Z929,(R u37 Z1875 37),Z3097,Z929⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1130 21),(R Z2168 u122 122),Z3639⟩,⟨Z455,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2408 u15 15) u63 63),Z3996⟩,⟨(R u79 Z756 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2716 21) 37),Z4118⟩,⟨Z968,(R u37 Z1908 37),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z968⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1187 32),Z2250,Z3769⟩,⟨(R u76 Z501 76),(R u76 Z1434 76),(R Z2482 u111 111),Z4021⟩,⟨(R u79 (R u76 Z810 76) 79),(R u36 Z1728 36),Z2806,Z4143⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1961 37),Z3320,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z1232 u96 96) u120 120),(R u101 Z2307 101),Z3907⟩,⟨(R u76 Z548 76),(R u32 Z1501 32),Z2583,Z4043⟩,⟨Z898,Z1785,(R u57 Z2924 57),Z898⟩,⟨(R u21 Z1046 21),(R u56 (R u36 Z2023 36) 56),Z3424,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1083 21),(R u121 Z2106 121),Z3519⟩,⟨Z406,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u62 Z2348 62),(R Z3956 u78 78)⟩,⟨(R u76 Z615 76),(R u127 Z1592 127),(R Z2644 u123 123),Z4088⟩,⟨Z941,(R u101 Z1889 101),(R (R Z3102 u122 122) u123 123),Z941⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1142 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3665⟩,⟨Z469,Z1384,Z2444,Z4000⟩,⟨(R (R u79 Z772 79) u111 111),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101),Z4125⟩,⟨Z972,(R u101 Z1932 101),(R u127 Z3246 127),Z972⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1193 32),(R u76 Z2256 76),Z3825⟩,⟨Z528,(R Z1442 u96 96),Z2488,Z4026⟩,⟨(R u21 (R u1 Z836 1) 21),Z1755,(R u127 Z2849 127),Z4151⟩,⟨Z1020,(R u101 Z1985 101),Z3325,Z1020⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u57 Z1245 57),(R Z2325 u111 111),Z3911⟩,⟨(R u79 Z556 79),(R u62 Z1510 62),(R Z2592 u122 122),Z4051⟩,⟨Z903,(R Z1812 u100 100),(R u57 Z2928 57),Z903⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u56 (R u36 Z2030 36) 56),Z3430,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
