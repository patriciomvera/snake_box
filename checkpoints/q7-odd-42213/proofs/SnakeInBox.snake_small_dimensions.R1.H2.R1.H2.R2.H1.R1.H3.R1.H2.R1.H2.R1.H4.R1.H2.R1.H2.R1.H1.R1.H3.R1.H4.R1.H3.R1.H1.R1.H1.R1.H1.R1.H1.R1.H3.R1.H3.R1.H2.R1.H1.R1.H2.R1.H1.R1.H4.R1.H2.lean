import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2733144 : Store4 := (node (node (node (node (node (lf 57349) (lf 1450033) (lf 139103322218715) (lf 3391797)) (node (lf 95118293082253) (lf 12550824091) (lf 1603340847750594596) (lf 3539301)) (node (lf 981886983818403986) (lf 180325276237892) (lf 1941681) (lf 10469859356)) (node (lf 88859811084653856798556166) (lf 123709085573265) (lf 1153061708313116862) (lf 15033983072))) (node (node (lf 4630585349) (lf 3959857203) (lf 1826911) (lf 3547567)) (node (lf 10035389090457605750796) (lf 8523341883) (lf 1892581) (lf 3359091)) (node (lf 14966841499) (lf 1794243) (lf 1859763) (lf 15033720928)) (node (lf 1333088032240467976) (lf 14430134419) (lf 3227907) (lf 125359358771296))) (node (node (lf 2617434119) (lf 101167217918100) (lf 15101321431) (lf 3359055)) (node (lf 99516339626131) (lf 1614019) (lf 1925347) (lf 3506557)) (node (lf 319523) (lf 13758931085) (lf 8523833403) (lf 13087604776)) (node (lf 1925307) (lf 1540278906820018198) (lf 3375385) (lf 138553901154406))) (node (node (lf 2751537157) (lf 855784546461073558) (lf 193520556818512) (lf 3342685)) (node (lf 10256777044238822162438) (lf 6912925767) (lf 69826438291503) (lf 123154966773776)) (node (lf 125906229469349) (lf 16040730831) (lf 140754468946140) (lf 12080472116)) (node (lf 7449485359) (lf 1794139) (lf 3408169) (lf 7449485359)))) (node (node (node (lf 1106053) (lf 3288670225) (lf 139103053766813) (lf 3424567)) (node (lf 918828892453707908) (lf 483357) (lf 130307497435301) (lf 3457383)) (node (lf 121506572230797) (lf 180325276221448) (lf 1153052362329948336) (lf 139648446742556)) (node (lf 127005875314855) (lf 14027432081) (lf 141304359002337) (lf 1925315))) (node (node (lf 11074084997) (lf 92484965266054652776169490) (lf 69825498701911) (lf 3375433)) (node (lf 7674566190327676371080) (lf 69823216705591) (lf 2040037) (lf 3408249)) (node (lf 999887088542466190) (lf 5436448837) (lf 3080313) (lf 15436374118)) (node (lf 11342766217) (lf 14832672917) (lf 3326211) (lf 136354475212896))) (node (node (lf 11208351879) (lf 1499191) (lf 140202699612375) (lf 3227987)) (node (lf 10537312389) (lf 1613893) (lf 68726792429613) (lf 3408255)) (node (lf 1368227) (lf 5436465223) (lf 17114816731) (lf 126455112319016)) (node (lf 7315267629) (lf 118211661586583) (lf 3490073) (lf 16912449643))) (node (node (lf 139273) (lf 136901614280873) (lf 9445746397716005191888) (lf 3342687)) (node (lf 12282159239) (lf 12027736550504854511622) (lf 17114718439) (lf 136349106503696)) (node (lf 125906229436549) (lf 16040845519) (lf 69827243663423) (lf 139650057355316)) (node (lf 4228243471) (lf 6376087635) (lf 3522857) (lf 4228243471)))) (node (node (node (lf 1204359) (lf 11879702673) (lf 139103322218701) (lf 3277117)) (node (lf 11745239183) (lf 1024053) (lf 1612349146651181126) (lf 3244397)) (node (lf 990879889489084556) (lf 1486246157188972620) (lf 811091) (lf 12080930868)) (node (lf 127005875298439) (lf 6107619411) (lf 17249050873) (lf 123159664394326))) (node (node (lf 11074183301) (lf 12550856883) (lf 12913153249393756520526) (lf 3490121)) (node (lf 7674638256168252833928) (lf 140200551866551) (lf 136354878750888) (lf 3506553)) (node (lf 999903581216882830) (lf 6241755205) (lf 3080313) (lf 16643981347)) (node (lf 6789194545579406164104) (lf 120960373522580) (lf 3482023) (lf 15301697636))) (node (node (lf 13356032135) (lf 1396149973036711958) (lf 14967038159) (lf 3473751)) (node (lf 1237015) (lf 1459221259950268420) (lf 15906676941) (lf 3539327)) (node (lf 55528357437477) (lf 6375989319) (lf 68727732019293) (lf 138549740404776)) (node (lf 11879686309) (lf 972895731106496662) (lf 3227941) (lf 138555109113976))) (node (node (lf 92918464454789) (lf 136351858458792) (lf 9445746397715736690848) (lf 3473761)) (node (lf 2293782) (lf 127008023044231) (lf 17114718383) (lf 92369446043676)) (node (lf 30239724216359) (lf 1712209) (lf 1720444884831944766) (lf 125356540198966)) (node (lf 12819243183) (lf 68725987057755) (lf 3260715) (lf 12819243183)))) (node (node (node (lf 1597587) (lf 11879653521) (lf 14832738461) (lf 3408193)) (node (lf 13892968591) (lf 8388976669) (lf 15504007367) (lf 3244399)) (node (lf 12819112087) (lf 1925325) (lf 2056419) (lf 1597603)) (node (lf 1384489) (lf 1761491) (lf 1157564759124410592) (lf 15772336214))) (node (node (lf 1105927) (lf 3557187621) (lf 140202833862875) (lf 3244363)) (node (lf 5570224147) (lf 17114325175) (lf 876643) (lf 3391869)) (node (lf 123705863938193) (lf 14832771277) (lf 2056315) (lf 17046683683)) (node (lf 1925293) (lf 52232641470487) (lf 3293455) (lf 139653278580836))) (node (node (lf 2751537159) (lf 855785096552530086) (lf 1843297) (lf 3195229)) (node (lf 5838659591) (lf 1026932878448541828) (lf 139104127590573) (lf 98965710602256)) (node (lf 88253503491431971867082756) (lf 7449731087) (lf 141304224768221) (lf 117659824472116)) (node (lf 1062946280693858444) (lf 16711885015) (lf 3227943) (lf 1062946280693858444))) (node (node (lf 1155085) (lf 1007675) (lf 8634112179769926238370) (lf 3375461)) (node (lf 10537361555) (lf 5436399685) (lf 1958125) (lf 117658213859356)) (node (lf 56627600613383) (lf 53331750395921) (lf 140204578693311) (lf 136351656640566)) (node (lf 16040452263) (lf 68725987057693) (lf 3178801) (lf 16040452263))))) (node (node (node (node (lf 155653) (lf 3288719401) (lf 123709890977949) (lf 3473717)) (node (lf 112710479126669) (lf 16845856923) (lf 1603336999258325028) (lf 3359079)) (node (lf 1286173) (lf 1477224662940811272) (lf 2105553) (lf 15771861020)) (node (lf 100617059377319) (lf 14027448465) (lf 1148555359906676926) (lf 15302418532))) (node (node (lf 4630814725) (lf 3557187603) (lf 53332690034775) (lf 3178821)) (node (lf 10035389090457605734408) (lf 4228309039) (lf 2040039) (lf 3391859)) (node (lf 14966841495) (lf 1925339) (lf 1728691) (lf 15301640227)) (node (lf 1333091880732508168) (lf 14832836805) (lf 3252619) (lf 126458870415456))) (node (node (lf 4764917767) (lf 828761849185206420) (lf 140202833862863) (lf 3178833)) (node (lf 10537312403) (lf 1630403) (lf 2056427) (lf 3539325)) (node (lf 417827) (lf 15906611405) (lf 17114833147) (lf 117659019165736)) (node (lf 1053944579064430754) (lf 1540282755446259734) (lf 3408153) (lf 139653412798566))) (node (node (lf 73733) (lf 101717107974313) (lf 193520556802128) (lf 3211615)) (node (lf 12282159251) (lf 5839052807) (lf 69826438094895) (lf 125353990062096)) (node (lf 125905424130181) (lf 14966972615) (lf 139105000063196) (lf 15772057652)) (node (lf 4228243495) (lf 6376104027) (lf 3424553) (lf 4228243495)))) (node (node (node (lf 1204357) (lf 11215841098488869093392) (lf 15101305037) (lf 3473719)) (node (lf 1216014783430647814) (lf 1024059) (lf 1062975421309026468) (lf 3506535)) (node (lf 720662262378037388) (lf 647245) (lf 1007715) (lf 11274616867)) (node (lf 127004935774343) (lf 15101206673) (lf 17249067257) (lf 16644595832))) (node (node (lf 13221568645) (lf 12282405043) (lf 69825498701903) (lf 3408201)) (node (lf 7674638247921714299016) (lf 69823216672815) (lf 1876137) (lf 3424633)) (node (lf 999903581619568790) (lf 6241787981) (lf 3080313) (lf 1925155)) (node (lf 12416524453) (lf 120960776290500) (lf 3350935) (lf 138553498501216))) (node (node (lf 13355835527) (lf 30239992635415) (lf 14967070935) (lf 3342675)) (node (lf 12147990677) (lf 6778626117) (lf 13429720636300764741676) (lf 3441023)) (node (lf 1466531) (lf 6376005711) (lf 17114816699) (lf 11275165736)) (node (lf 368677) (lf 122609976533143) (lf 3522841) (lf 16913358972))) (node (node (lf 2751602697) (lf 101717040857256) (lf 8302034753247350751392) (lf 3375457)) (node (lf 14429642887) (lf 127008023109831) (lf 16040911055) (lf 138548129792016)) (node (lf 8412490009117514285188) (lf 14966972559) (lf 69826438225983) (lf 13087719478)) (node (lf 7449600047) (lf 14967087323) (lf 3162411) (lf 7449600047)))) (node (node (node (lf 1335431) (lf 97318390276241) (lf 123709890863261) (lf 3277119)) (node (lf 13892722831) (lf 368669) (lf 1612349146651181094) (lf 3309933)) (node (lf 990878240020267148) (lf 1695949) (lf 811059) (lf 12214255651)) (node (lf 8486322024707362447522) (lf 5839151123) (lf 141304224751841) (lf 125358687682646))) (node (node (lf 13221666949) (lf 12282388627) (lf 12913288357932669026382) (lf 3539273)) (node (lf 1204243) (lf 17114325179) (lf 1925227) (lf 3539321)) (node (lf 10805813393) (lf 7315497029) (lf 17249018041) (lf 16644333688)) (node (lf 10994736881380318609442) (lf 120960776175764) (lf 3514795) (lf 15772450916))) (node (node (lf 7305658333200028598407) (lf 1396146124410372118) (lf 17114587351) (lf 3490135)) (node (lf 3691175955) (lf 15369609413) (lf 16980484301) (lf 85771570872336)) (node (lf 55528894308389) (lf 7449731143) (lf 8389615725) (lf 139649252048936)) (node (lf 11611185293) (lf 999917878962077846) (lf 3309861) (lf 139654620758136))) (node (node (lf 92368171745412) (lf 1531963) (lf 9445746396616225063072) (lf 3490145)) (node (lf 18790662152) (lf 1035945575865442498) (lf 16040714415) (lf 98966515908636)) (node (lf 56628003282983) (lf 6510223439) (lf 1720444884026638398) (lf 126456051843126)) (node (lf 11879702671) (lf 53332555816989) (lf 3309867) (lf 11879702671)))) (node (node (node (lf 873787397950718084) (lf 797232803100295312) (lf 16980353181) (lf 3440961)) (node (lf 1187857) (lf 11658900732827557789724) (lf 16040911047) (lf 3285391)) (node (lf 14966595727) (lf 1695939) (lf 2056403) (lf 14362001443)) (node (lf 26940786663461) (lf 1794259) (lf 3162371) (lf 136353804124246))) (node (node (lf 1543577607) (lf 169328347856932) (lf 15101321435) (lf 3260747)) (node (lf 10134659219) (lf 17114325167) (lf 1007723) (lf 3416479)) (node (lf 123156108116112) (lf 15906513101) (lf 8523849851) (lf 17046986878)) (node (lf 1532079) (lf 52232641372183) (lf 3440913) (lf 15435915366))) (node (node (lf 73735) (lf 855785096552530070) (lf 53332690051153) (lf 3244381)) (node (lf 5838921751) (lf 1630279) (lf 130307497500845) (lf 100065222246416)) (node (lf 88255274378863047984037892) (lf 100949364644900102929432590) (lf 139105067180253) (lf 123157382692916)) (node (lf 1433647) (lf 136904298930391) (lf 3309863) (lf 1433647))) (node (node (lf 42333143965709) (lf 4228341811) (lf 1876069) (lf 3391845)) (node (lf 12550643867) (lf 4765294601) (lf 2105583) (lf 123155772080156)) (node (lf 56628540203047) (lf 6510223377) (lf 1153061709118554334) (lf 138550679928886)) (node (lf 16040583343) (lf 12839366271999406604316) (lf 3211569) (lf 16040583343))))) (node (node (node (node (lf 155655) (lf 3288719377) (lf 16980353243) (lf 3522869)) (node (lf 95118293049477) (lf 1126004372998078618) (lf 1603340847750348836) (lf 3408231)) (node (lf 1279072873654468620) (lf 180324605132808) (lf 2105521) (lf 136349911810076)) (node (lf 96218610196615) (lf 15101206733) (lf 141304359002361) (lf 15436636262))) (node (node (lf 9592613182895642705925) (lf 3959873587) (lf 69825498701915) (lf 3227973)) (node (lf 97316510998665) (lf 8523341879) (lf 1892521) (lf 3252619)) (node (lf 14966841487) (lf 1053962173398220994) (lf 137454121795762) (lf 15302156388)) (node (lf 1333091880732491784) (lf 14832836757) (lf 3260675) (lf 15033262176))) (node (node (lf 11208302727) (lf 99517749035156) (lf 15101321423) (lf 3293521)) (node (lf 12147925139) (lf 1728707) (lf 1941613) (lf 3359103)) (node (lf 811043) (lf 8707854109071898083468) (lf 16980599003) (lf 123156577386536)) (node (lf 1417261) (lf 119311441748119) (lf 3424537) (lf 16643981419))) (node (node (lf 2751537157) (lf 136901614297269) (lf 123710025212065) (lf 3244383)) (node (lf 14429642899) (lf 56630687948871) (lf 13503516619794991923246) (lf 126453501706256)) (node (lf 99517413499013) (lf 16040714439) (lf 140754468831452) (lf 136351522422836)) (node (lf 3154436111) (lf 6241869907) (lf 3457321) (lf 3154436111)))) (node (node (node (lf 1335429) (lf 97318524493969) (lf 16980386013) (lf 3506487)) (node (lf 9731956871) (lf 434221) (lf 1892455) (lf 3539303)) (node (lf 8117288054694580748428) (lf 745549) (lf 1007699) (lf 11275624488)) (node (lf 100617059360903) (lf 1008921229322190992) (lf 141304358969569) (lf 16913031292))) (node (node (lf 11074117765) (lf 12550840499) (lf 69825364451415) (lf 3424585)) (node (lf 7674638256168252850316) (lf 11732696719070832541742) (lf 16711983273) (lf 3449251)) (node (lf 999903581619568782) (lf 7315529805) (lf 3080313) (lf 1335403)) (node (lf 12416589993) (lf 120960776290452) (lf 3449251) (lf 139653010145376))) (node (node (lf 11208417415) (lf 34638307581975) (lf 17114587355) (lf 3359063)) (node (lf 12147925125) (lf 5167947781) (lf 13429788191944845393964) (lf 3473791)) (node (lf 1859747) (lf 7449747535) (lf 16846119099) (lf 15771959336)) (node (lf 7315234853) (lf 999917878962176198) (lf 3522845) (lf 17046683755))) (node (node (lf 335881) (lf 136351858475188) (lf 9445746397716005191840) (lf 3408225)) (node (lf 14429905047) (lf 118211393151111) (lf 16040911023) (lf 139647641436176)) (node (lf 8412526037914533249156) (lf 16040714383) (lf 1720444884832075870) (lf 117659958689846)) (node (lf 91277957943850287122137102) (lf 9224371956933029675162) (lf 3195179) (lf 91277957943850287122137102)))) (node (node (node (lf 1597575) (lf 11879686313) (lf 139103322218653) (lf 3350935)) (node (lf 11745222791) (lf 1024045) (lf 1612345298024710182) (lf 3342701)) (node (lf 990879889489035404) (lf 1679555) (lf 679987) (lf 12215148598)) (node (lf 8486285992611741450374) (lf 6107586579) (lf 17249050849) (lf 126458199326806))) (node (node (lf 13221798021) (lf 12550824083) (lf 12913288357382577635406) (lf 3162443)) (node (lf 1812127763) (lf 12819292335) (lf 893035) (lf 3187075)) (node (lf 15100813469) (lf 7315628109) (lf 16711884985) (lf 16912449571)) (node (lf 1433773) (lf 1761367) (lf 3547567) (lf 136354743648356))) (node (node (lf 1122313) (lf 1396149973036613654) (lf 17114587343) (lf 3539287)) (node (lf 5838659603) (lf 13758931077) (lf 16980484269) (lf 10939924496)) (node (lf 55528088969221) (lf 5302181903) (lf 8389501021) (lf 100067638165556)) (node (lf 15906218149) (lf 999917328870719638) (lf 3326245) (lf 139654889193596))) (node (node (lf 92368641532038) (lf 516155) (lf 6913040483) (lf 3514795)) (node (lf 18790662152) (lf 963883583311200390) (lf 140203773452463) (lf 100066027552796)) (node (lf 30239321546759) (lf 6510223437) (lf 141304358985919) (lf 12214689846)) (node (lf 12819226791) (lf 68725987057741) (lf 3326251) (lf 12819226791)))) (node (node (node (lf 1089541) (lf 1466419) (lf 139103053652125) (lf 3506497)) (node (lf 44533509398537) (lf 1564735) (lf 16040911015) (lf 3342703)) (node (lf 14966841505) (lf 1794255) (lf 2056371) (lf 14362632278)) (node (lf 26940786647049) (lf 1728659) (lf 3187075) (lf 138552827412566))) (node (node (lf 2617319431) (lf 101716973625493) (lf 123710025162959) (lf 3293515)) (node (lf 10403094675) (lf 1144019321196298414) (lf 1941739) (lf 3441021)) (node (lf 1335331) (lf 14832738501) (lf 8389615707) (lf 98967321215016)) (node (lf 1925295) (lf 1540282755446358086) (lf 3522833) (lf 15772467302))) (node (node (lf 2751537159) (lf 828762948696850582) (lf 1585320401457348688) (lf 3277149)) (node (lf 47832446984211) (lf 5839118407) (lf 1957999) (lf 13087408144)) (node (lf 99517413531813) (lf 14027448519) (lf 1153060609606910172) (lf 125356405981236)) (node (lf 3288719399) (lf 16711950553) (lf 3326247) (lf 3288719399))) (node (node (lf 86321394720901) (lf 12819325083) (lf 55531981545509) (lf 3457381)) (node (lf 14698127515) (lf 5436399625) (lf 2105581) (lf 125354795368476)) (node (lf 56628540137479) (lf 12396644407632502292496) (lf 1153061709118554302) (lf 139650191573046)) (node (lf 16040452239) (lf 12839492372788972978204) (lf 3326257) (lf 16040452239))))) (node (node (node (node (lf 1161947396767268868) (lf 3288703017) (lf 14832853149) (lf 3359031)) (node (lf 112710479093893) (lf 483381) (lf 15369543845) (lf 3424615)) (node (lf 88521223397525) (lf 180325276237832) (lf 1712305) (lf 138548935098396)) (node (lf 100616656707719) (lf 123709085556881) (lf 17249067261) (lf 1597547))) (node (node (lf 9463472261) (lf 3691405331) (lf 53332690001999) (lf 3227975)) (node (lf 6493974569610265067656) (lf 8523341871) (lf 16711999657) (lf 3375481)) (node (lf 855771900466610318) (lf 1679437) (lf 2039929) (lf 15435874339)) (node (lf 11879653543) (lf 14564237461) (lf 3293443) (lf 15772418144))) (node (node (lf 13355786375) (lf 101167217803412) (lf 17114603743) (lf 3162451)) (node (lf 99516339626117) (lf 1859779) (lf 68726792429645) (lf 3383707)) (node (lf 1351843) (lf 1695823) (lf 16980598971) (lf 125355600674856)) (node (lf 401453) (lf 119311441649815) (lf 3473689) (lf 16644923512))) (node (node (lf 2751602697) (lf 136901614297257) (lf 141302345490593) (lf 3318163)) (node (lf 118209782145171) (lf 56630687883271) (lf 13503584176538449985582) (lf 15771762704)) (node (lf 125906229502117) (lf 13893165199) (lf 2089087) (lf 138550545711156)) (node (lf 7449468967) (lf 8255152219) (lf 3506473) (lf 7449468967)))) (node (node (node (lf 1597573) (lf 11879702697) (lf 15101304989) (lf 3522871)) (node (lf 96216999387271) (lf 434205) (lf 61029808136231) (lf 3178861)) (node (lf 990879889489084564) (lf 745551) (lf 1007667) (lf 12080021539)) (node (lf 127005875364007) (lf 1728595) (lf 17249067233) (lf 17047249022))) (node (node (lf 13221601413) (lf 12148170899) (lf 69825364418639) (lf 3457353)) (node (lf 7674638256168252850312) (lf 12819325111) (lf 2039977) (lf 3473785)) (node (lf 999903581619536014) (lf 5436448781) (lf 3080313) (lf 1925283)) (node (lf 12416524425) (lf 118761350267028) (lf 3457285) (lf 126459138850916))) (node (node (lf 13355901063) (lf 1396149973036711974) (lf 140202699579599) (lf 3424599)) (node (lf 810733704834072708) (lf 6778560517) (lf 16980484325) (lf 3506559)) (node (lf 1351717) (lf 5436465167) (lf 2072701) (lf 136350717116456)) (node (lf 892973) (lf 999917878962176150) (lf 3178789) (lf 17047576702))) (node (node (lf 92918464454791) (lf 136351858475176) (lf 9445746397716005126304) (lf 3440993)) (node (lf 118209782145159) (lf 127007486173319) (lf 17114718415) (lf 10940022812)) (node (lf 1368103) (lf 8781650092566125265038) (lf 1720444884832075838) (lf 123157516910646)) (node (lf 11879702695) (lf 1810525) (lf 3244331) (lf 11879702695)))) (node (node (node (lf 1335443) (lf 11879686289) (lf 16980353229) (lf 3375425)) (node (lf 13892706439) (lf 1024029) (lf 1612349146650951718) (lf 3211631)) (node (lf 14966595739) (lf 1794253) (lf 1666398938913718322) (lf 1597475)) (node (lf 8486322021408760414342) (lf 1522266157846519826) (lf 17249018081) (lf 14362173526))) (node (node (lf 7231862348606289805445) (lf 1482805) (lf 123710025195735) (lf 3195211)) (node (lf 3422740499) (lf 140200551833775) (lf 909419) (lf 3219847)) (node (lf 15100813457) (lf 14027432133) (lf 140754200232120) (lf 16912769148)) (node (lf 1532077) (lf 52232641470535) (lf 3383707) (lf 138553766936676))) (node (node (lf 1140924423) (lf 105015777091735) (lf 9371954918371161194702) (lf 3178845)) (node (lf 3691175943) (lf 15369543813) (lf 15906480301) (lf 92368640737296)) (node (lf 55528894275589) (lf 7449862223) (lf 1711436586065690716) (lf 13087703092)) (node (lf 15906218125) (lf 15101272279) (lf 3211559) (lf 15906218125))) (node (node (lf 92368641532036) (lf 483379) (lf 15504023779) (lf 3539297)) (node (lf 2293768) (lf 1035941177349128326) (lf 140203773255855) (lf 13087506460)) (node (lf 56628540153895) (lf 5436448785) (lf 141304358756543) (lf 15772074038)) (node (lf 11745419407) (lf 53332555702301) (lf 3457327) (lf 11745419407)))) (node (node (node (lf 2483101701) (lf 3691421747) (lf 9298167940976811278492) (lf 3522881)) (node (lf 10035244958226898321416) (lf 4228341815) (lf 1071983720075411622) (lf 3482023)) (node (lf 12819062935) (lf 1925327) (lf 1859795) (lf 15033172003)) (node (lf 1333091880732508196) (lf 14698602707) (lf 3195139) (lf 139652339056726))) (node (node (lf 4764803079) (lf 101167217918116) (lf 140202833862871) (lf 3342667)) (node (lf 7748434236364146507923) (lf 21475344432) (lf 1958123) (lf 3473789)) (node (lf 303139) (lf 15906480325) (lf 8523833435) (lf 100066832859176)) (node (lf 1532067) (lf 1540282755446358038) (lf 3277079) (lf 136354877866086))) (node (node (lf 1140924421) (lf 855785096552431766) (lf 193520556818524) (lf 3293533)) (node (lf 47832446984199) (lf 6912860231) (lf 69826438291535) (lf 117657408552976)) (node (lf 99517145063557) (lf 14966989007) (lf 140754468946156) (lf 126455917625396)) (node (lf 4228259887) (lf 136354476007638) (lf 3375401) (lf 4228259887))) (node (node (lf 112709673787525) (lf 16845889723) (lf 1603340847750594628) (lf 3506533)) (node (lf 12550627475) (lf 5436383241) (lf 1941713) (lf 126454307012636)) (node (lf 88858040197222780681601030) (lf 15101206735) (lf 1153061709118423230) (lf 14362894422)) (node (lf 8781505959783715618958) (lf 15101305051) (lf 3227955) (lf 8781505959783715618958))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19ba3ebc2e10779 0x1f6e2e287d98d5a 0x59412347dd88be 0x8ac12d47df818e) (w 0x31c0af82468fc3 0x1f9629d85708fc7 0x19ea3f3c50d0ae1 0x19341e1467b8d76)) (q (w 0x3d43f4c5c10b6e 0x1fb622783cc8fd7 0x94a3f7c6c70c99 0x1a2430684950a26) (w 0x194432985b10b66 0x1fc617081770786 0x17043f9c6c70c0d 0x87c07882510feb))) (q (q (w 0x1ae635d86b88fef 0x1fe622f85570cda 0x1a3fdc4c707ea 0x3c23fec05900c2) (w 0x146c2bd47ff81b6 0x133c01982d89003 0x15142ae83ab075a 0x1fbc2e048038736)) (q (w 0x15c42878250900b 0x16cc365860d100f 0x202632786530b5a 0x202e222843b0649) (w 0xeb2406c515077d 0x20462ae880f8a36 0x1572409c21f04a1 0x1b1c36248158a86)))) (q (q (q (w 0x8cc1188100902f 0x206e23a84909033 0x14b436286c70d4d 0x207e35b8636903b) (w 0x19aa410c5430ac1 0x209636288238d8e 0x1a8428b482788c2 0x1a7c32846a18b6e)) (q (w 0xae412f48298d12 0x20b615c825a9057 0x19ca411c8230c99 0x11041e7482f8cea) (w 0x20ce286856c9063 0x150c2af4835877a 0x20e61528570906f 0x208241dc6c70c2d))) (q (q (w 0x1fcc30b483d8b12 0x93a41fc2bf049e 0x8ea0f2c1e903ca 0x133c2b24841843e) (w 0x14b42d986b09087 0x199c31e48458ce6 0x211e0d983110be6 0x212625f84f10385)) (q (w 0x212e062822f0481 0xd561aa83591069 0xd660d985ab0be9 0x17d630086bb0d51) (w 0x213642088358a5a 0xef2427c3990759 0x144c24148518fce 0x215614e82be90a7))))) (q (q (q (q (w 0x180242bc41b0759 0x1e2c00d48598d76 0x134c2b2478b8e66 0x6a42ec41d10b7) (w 0x32c120485f81f2 0x218e0c1825e90c3 0x1b12158c2b10385 0x119c2b0483b9076)) (q (w 0x2196262856488cf 0x186c433c6ad0d55 0x1a0a434c2bf0a56 0x21b633c886b8d8e) (w 0x972437c53f0ae1 0x104423448718a46 0x17ce2f981b290e7 0xefa43ac40d1079))) (q (q (w 0x181c12948778fce 0x1ab435e48798b6e 0x21ee152824e8d7b 0x21f62f186ad0c35) (w 0x1394188881f0d2d 0x2142440c2a710ff 0x16b42d986cb0ca6 0x10a412786090c1a)) (q (w 0x1ab432745b3854a 0x20e41de86cb0c9f 0x10a42d9850f0a2a 0x18b6356862c8b67) (w 0x220e18388518cde 0x150c2bd488588c2 0x1b2c3568608910f 0x22262b8824f0c13)))) (q (q (q (w 0x1c2f786a50b41 0x223635685e29117 0x4bc09881331031 0x8ac121488f84b6) (w 0x224e21483bc9123 0xfb241fc2a5107d 0xafa44ac0fd0812 0x144c1274897854a)) (q (w 0x226e10f824e9133 0x15c244ec1530905 0x9f415e489f904a 0x16a213ec12f0252) (w 0x8bc05f45a98b56 0x228611582408b57 0x1834329c6750ca5 0x229611881c29147))) (q (q (w 0x19342db866b08bd 0x155a453c3bd0c9b 0xa9444d48a98a76 0x22b62a581c29157) (w 0xf0c451c8a304a5 0x1c22457c0db043e 0x19d431848b1852e 0x22d62e180f69167)) (q (w 0x3dc2e5c5b50b95 0x16b42e280f6916f 0x1b418345ad8c36 0x22ee06880f49173) (w 0x22f62d185a1000d 0x3da3eec7dd01ed 0x1b445a48bf80da 0x230e07d812a9183)))))) (q (q (q (q (q (w 0x1a72462c06d0609 0x34407848c786b2 0x232e19985569193 0x5240c788a504b5) (w 0x2336115823e914b 0x14922f1c7d90bc5 0x70c452823104fe 0x17a213fc18f0292)) (q (w 0x16d430745e98b6a 0x16d62da86048c1f 0x2332302c88b0365 0x99444847d982ce) (w 0x224642884629117 0x11fa2f7c5ef0365 0x18e418848cf8a16 0x162c2c887d48c73))) (q (q (w 0x16c42e380f691a3 0xfb2469c62f0b63 0x152422683ed81fa 0x235e02a80f691ab) (w 0x180630086bb0b85 0x178246cc1330161 0xc412048db8cf6 0xa6014807291bb)) (q (w 0x171c317c69f0c5d 0x21ec287883891bf 0x19ac2db86070d8a 0x87412245b788c2) (w 0x1b1613288cc8c0f 0xa12470c61b057d 0x1a436b428581f6 0x1f6c23148e380da)))) (q (q (q (w 0x1f82473c0f711cb 0x143c2b848e984ca 0x3d2476c87b11d7 0x1a3fac2550fea) (w 0x6822cdc59d0b36 0xb6c462459d80da 0x23c646988c491df 0x1792479c5c101e9)) (q (w 0x23de2e388f58d3e 0x160a451c8a30781 0x16d411d48f98572 0x22b626188ac91f7) (w 0x23f609f81430475 0x23fe2a4844d0b05 0x1c480c0d701e9 0x16862d185a10ffa))) (q (q (w 0x17122d1c2ff08c1 0x1ff630d85c58d5a 0x241615f890381e2 0xbd2483c5430af9) (w 0xa8446342f58586 0x15b42b881eb09ca 0x3dc300823a918f 0x242603180f68c03)) (q (w 0x242e04081330229 0x3d2486c2970de1 0x994450490f80da 0x244e2e080f69223) (w 0x1dea48ac1530341 0x3e408749178522 0x246e04080ac9233 0x454087807d10bd))))) (q (q (q (q (w 0x1faa1d1c3a70746 0x208c230485f80da 0x237c07a491d8786 0x247e10b80ac91bf) (w 0x1bb2490c45b0601 0x1b448a49238266 0x1d0c2148752924b 0xe741198524924f)) (q (w 0x24ae07c80be9253 0xacc2c1492d8186 0x24c645b8676925f 0x24ce03684210fb9) (w 0x1bcc49ac2970ecd 0x24e636385de926f 0xf3a49dc0fd021d 0xa04292493d8732))) (q (q (w 0x19cc23142818506 0x198a141c67506f6 0x19ce21a8311103e 0x20e240fc54b125d) (w 0x111c2bd492f8a76 0x16c62d885e4927f 0x12022f2c399075d 0x68a4a0c23b0a26)) (q (w 0x1444248494380da 0xf7429b49458782 0x25261ed8536928f 0x1b2a4a5c091015d) (w 0x10f41e6494d8d5a 0x8ac46e86c4929f 0xe7c21b83cc91bb 0x254e223857e92a3)))) (q (q (q (w 0x6dc116816b047d 0x13c028825c92ab 0x25660e9811492af 0x256e26f84e1108d) (w 0x6524aec5110929 0x148c438825b03ea 0x258626e849692bf 0x157a4b1c6750cfd)) (q (w 0x25343434965898a 0x1d5c3b1880a929b 0x1a2634f86889017 0x11c24b3c37f08e1) (w 0x10f423849698882 0x24e4341496b86fe 0x24e616d849e8d07 0x34412e496d89ba))) (q (q (w 0x1a7c33e496f82de 0x25c604881fe8cfb 0xf02355c6bd0d55 0x1fbc35346bd92ba) (w 0x25ce17085290786 0x1f924bac2db0929 0xf5c49e4977903a 0x25ee164848292f3)) (q (w 0xc1a4bec4cf0abd 0x1a318c6750c62 0x10fc1e945a98b52 0x2606048812e92ff) (w 0xac24c1c08d015d 0x7e412c42b1856e 0x7e62a182b70afa 0x8ac3f081f504b9))))))) (q (q (q (q (q (q (w 0x261641d8572856f 0x261e2a382b70385 0xf3a4c4c4750925 0xa7412f498b887e) (w 0x188430f498d82de 0x263e15887e08c3f 0x12524c8c02d0229 0x2656170899388ea)) (q (w 0x9624b1c9630b91 0x1ab43434997809a 0x1ab620683ac8d0f 0x1bd24ccc53b0add) (w 0x26763bd899b852e 0x16042bf84f11159 0x1f0414b86fe933f 0x268e14e857e9343))) (q (q (w 0x22b40e182b30afd 0xb40e9816a934b 0x5240cb402d828e 0x64e0a48192832f) (w 0xbda179c2c305e5 0xb1c23c42f78586 0xb6616082d8858f 0x5aa0cac1490329)) (q (w 0x51c0b6416b828e 0x11e625a84cc82db 0x5fa265c4b50995 0x5040c0417f8282) (w 0x8a60a182288303 0x139a0acc13f02b1 0x12dc27244cd896e 0x56e09f815a89cb)))) (q (q (q (w 0x251a273c26511b9 0x6fc4aa48dd8b26 0x200e1908802837f 0x256a1aac42f06a9) (w 0xb041d14955896e 0x169e2d380068747 0x1a2cfc59f000d 0x16bc01240078b4a)) (q (w 0x16962f581b2804b 0x6ca2d7c5ed0365 0x17dc0f641b38be2 0x8a62ff822883db) (w 0xc422f5c6350621 0x18ec18845ed8c6e 0x17de31e83108be3 0xd6a188c63f0621))) (q (q (w 0x19241cb435b8c82 0x18d632583968bff 0x145a1cbc647072d 0x1b1c1ad45178d46) (w 0x145e35d851686b7 0x7b2012c69f0049 0x19d42e441ed8d3e 0x173631085cc8b93)) (q (w 0x16922dec6210b79 0x1ad42f545a58d6a 0xe5e35a83968bd7 0x167a310c6b70cb1) (w 0x1adc2d7459f8d6e 0x17b635b85ec8b5f 0x17622e8c6a50ba1 0x1a9431245d98d4a))))) (q (q (q (q (w 0x189e35286268c4b 0x17fa114c6a50451 0x1a6c00345ff8d4a 0x6ce34d81b2800f) (w 0x16e22f8c69b0be1 0x199c32245b98cce 0x18ee333865e8c6f 0x17da2d3c6670b4d)) (q (w 0x18542ea45f78cce 0x177630a85dc8bab 0x6a2fec6150bf9 0xc6c00d46158f12) (w 0xb16162801a8637 0x6a160c2c10035 0x1e1c00d463d8e2e 0xb0e161801a8c7f))) (q (q (w 0x6a18ac3150035 0x1d0400d43218642 0x19163c1801a8c83 0x6a323c78d0035) (w 0x1dfc00d46498f1e 0x19663b5801a8c97 0x6a32fc7850035 0x1d5c00d46678f02)) (q (w 0x1a6e36e801a8ceb 0xc9200dc6f70035 0x1c6419240198032 0x3e00783248d3f) (w 0x1a7a00ac0150649 0x1cbc30a43258e5e 0xb1e0a682c68c2b 0x18fa31ec13d0c79)))) (q (q (q (w 0x1c34320463f8e5a 0x191639286448c83 0x1922323c7370c8d 0x1c7432546498e76) (w 0x196638a86588c97 0x199a32fc7290cbd 0x1c4433a46678e42 0x1a6e36a869a8ceb)) (q (w 0x97a00dc6ef0035 0xc5c401469f914a 0xe8e09983a28d47 0x2502352c5130475) (w 0x3c16246b582a6 0xe7440084ef002a 0x5400c878a8d6f 0x94235dc7c7001e))) (q (q (w 0x902363c6d10c1e 0xac412d46d58a3a 0x72419988468dbb 0x1bde2408483096a) (w 0x22f238bc2e10ebd 0xefc1e1839305c6 0x1cbe0af82428e33 0x1d0614882970de5)) (q (w 0x110c3abc37f08d1 0x1dfe20d85648ed7 0xec23c0c3ef08bd 0xc411f47838592) (w 0x6fe0df822d0f0b 0x155a3c3c02d0229 0x19ec35c84810a16 0x1e3644883088f13)))))) (q (q (q (q (q (w 0x18123c7c3d90a6d 0x15fa401c17302f2 0x7540b548918a86 0x147411f82410062) (w 0x902452c5650ac2 0x22f20dfc22d037e 0x1094437494181a6 0x15a62b4851690df)) (q (w 0xf424adc51d0ac5 0x16fc07049a78a36 0x8b41424007800e 0x3d412681a281c3) (w 0x55411286048b7f 0x2252302c1a1049e 0x22562a2844b073e 0x2fe1d080e5017d))) (q (q (w 0x30606080f9045e 0x16fe2f485cb0b7d 0x16a24d4c0d301e1 0x3dc4d5c06100b2) (w 0x209422f49a99352 0x8940698250935b 0x5d40b883590b52 0x6940d1815502a2)) (q (w 0x26c61138250935f 0x26ac4d749b381a6 0x23d435749ab9366 0x109422f49af8a62) (w 0x26de2298890936b 0x68c125847d0a2d 0x1aea23ec0f5034a 0x241c44883690892)))) (q (q (q (w 0x26ee28a82509373 0x15824dec06d0b7d 0x6cc30849bf8a8e 0xfcc4da429b8536) (w 0x2261a080888c23 0xf324dac03505b1 0xcfc4da49c188a6 0x27160bb84949387)) (q (w 0x26aa4e3c9ab0621 0xeb24e4c60f0bd2 0x273620d89cb8196 0x20dc4dc83430ac1) (w 0x112c35d43438a86 0x1b342b649b988a2 0x273e03e80b08d9b 0x19224e8c50f049d))) (q (q (w 0x274e3e7800f002a 0x27560468081014d 0x25024ebc4810e45 0x3bc324494181ae) (w 0x201e40b880693b3 0x276e33b866b0c1e 0xb624eec16503b1 0x4541d88341005e)) (q (w 0x12ec2ab49df8196 0x278e14b870493c3 0x279607280eb0f15 0x279e0ef81e10add) (w 0x27a60ef81e10ae5 0x91c122822b04dd 0x27b615c889093d7 0x3b41e849ef8b0e))))) (q (q (q (q (w 0x17ac347847893e3 0x12d40e4832d13e7 0x27ce25a89f293eb 0x279a4fbc14f0341) (w 0x27460ef81dd13a2 0x11e2321c5eb0c85 0xad44b849f98392 0x27ee2c3888692e3)) (q (w 0x1acc4fec5cb117d 0x12e424049ff8a62 0x280e2c388909403 0x17ba502c9ef0ee9) (w 0x125213dc27b0452 0x17f41884a078a26 0x77c0ee82548bfb 0x278625a89e09413))) (q (q (w 0x682505c4750a2d 0x28360368141027e 0x131c19488cf0aad 0x283e0a789ea919f) (w 0x2622021c0430929 0x3da508c1e103ba 0x19f43574a1380c2 0x11d42978481142b)) (q (w 0xd441ab8490942f 0x6760ce80f69433 0x1aca021c0410085 0x14bc07a8a1b8b96) (w 0x287e23a847e943b 0x1582510c3730c71 0x1a52511c2450a3a 0x289625a89f906b2)))) (q (q (q (w 0x289e25d84b70ad9 0x28a615085410ae1 0x14c2515c33508fd 0x196c1fe4a1b9436) (w 0x28b62e5890e8cb7 0xec2517c4750085 0x28b43594a318732 0xd342b64a2d8a62)) (q (w 0x2802519c42b08c2 0x32c3c14a01896a 0xdcc1834a358732 0x28e601a82c0946f) (w 0x277a51dc37b0611 0x28fe1cc8a3d8266 0x28fa480c0591201 0x543224a418836))) (q (q (w 0x160a521c00f0032 0x1840d24a4589d2 0x17240784a4782aa 0x292e06686469493) (w 0x29362e388f50345 0x293e07b88f70349 0x692528c8b30d61 0x32c1d849af935e)) (q (w 0x1e1c4f54a538732 0x295614e85708f0f 0x98251cc1471471 0x22dc3594a5781da) (w 0x10ac2b84a598a62 0x12d425c847e94b7 0x297e2a0856e94bb 0x29861d7833d083d)))))))) (q (q (q (q (q (q (q (w 0x1aba531c4ef110d 0x20da532c52f0d12 0x6fc0e14a6789aa 0x29a610b8211037f) (w 0xe0c09481090159 0x3ac046801508a2 0x24c1c180ac94d7 0x13ac175836e94db)) (q (w 0x29be22880930706 0x132a538c5871041 0x1392539c5f70d26 0x1f6c07a4a758d3a) (w 0x80c10385f294ef 0xa54153884694f3 0xa9c15f4a7b857e 0x29fe2c38a6694fb))) (q (q (w 0x6400780150c95 0x4cc3744a818f32 0x2a0e469830906f6 0x294c16481990f0e) (w 0xfe438280cb00da 0x2a164ff879b07de 0x214623088510611 0x118c4fec9fd0ced)) (q (w 0xab630982ac950f 0x1f426b821713b9 0x3ec3c586bb0386 0x4ac04680910126) (w 0xae409983e1025e 0x1ccc33980c101da 0x1f4c3cd87c70f8a 0x1de4543834b0842)))) (q (q (q (w 0xdd41bd86e913c6 0x117a26bc9ff150e 0x135e26b861393fa 0x1e34165828b108d) (w 0x1b41ba84250856 0x1cc41018207108e 0x1094215828b0f8a 0xafc43e81a293bb)) (q (w 0xdd42d68a7a90fb 0x10944ee806d150e 0xa2c3e287310856 0x1ed454284d70c26) (w 0x234c18444d793fe 0x294c164806d13bb 0xfbc1fc845b0e0a 0xb401480b093fb))) (q (q (w 0x1e1c4f5841914d6 0x21f2014c1330196 0xa23c3c1710546 0x19cc534c3e114d2) (w 0xdec37482970e0a 0x2a1c1b8834b06ea 0x1f1c3e2873313fa 0x135c124826f0f36)) (q (w 0x17ca4fec9ff0332 0xa2c53c8787052a 0x1b442883730bee 0x1c140658a310592) (w 0xfbc1fc83f507e2 0x22f253dc7c50e62 0x1b407a80d31426 0x1cc410182070bde))))) (q (q (q (q (w 0x19dc2e589010f8a 0x2a1653d845f0516 0x187c54289bd057d 0x27f453d845f0cee) (w 0x26f626b89ff0f36 0x18cc1458a791391 0x116c2fb83110612 0xfc41fa82a50856)) (q (w 0x22dc36849fd80da 0xb2403689fd1072 0xfe438280cb1462 0x14ec3e2873107de) (w 0x554030802493fb 0x118c45e8329065e 0x172c41789b31202 0x1b0c35f86c10c1e))) (q (q (w 0x17bc42384c70aae 0xc42012c203040e 0x22342ab89ab098e 0x186430d87f30d72) (w 0x109401282bf0c2e 0xa2c152853b0856 0x944d68838804b 0x135c4de853b13fa)) (q (w 0x1e6c3da87c50e62 0xac42bf402593fe 0xcbe2a1858714ce 0xb6c26bc39907a9) (w 0x116c45b8633060e 0x118a30cc42100da 0xa2438246bf9106 0xdd4360c8471482)))) (q (q (q (w 0xe641ea82db0d7e 0x80c03687c50e62 0x1b0e10486e9040e 0xa8415382930be5) (w 0x1c14441c5ad057e 0xdd437485f71482 0x18643618a8706f6 0x1f4c215842501da)) (q (w 0x1cc43998421065e 0x943e887c70f8a 0x27fc3cd877900da 0x299c1588342865f) (w 0x1f443e387330b0e 0x195c14483fc8687 0x1c1230cc5eb108e 0x24061f986c39482))) (q (q (w 0x26b619583730c32 0x26b44dec93108c1 0x1ba43e887c50e62 0x1b410182070412) (w 0x195c44183fc935b 0x220e03685eb0bee 0x1f443e287311202 0xcac1bd83730dd2)) (q (w 0x26b445b867708c2 0xd0e1a187d300da 0x1f724d6ca29108d 0x1e6c3bc832f0686) (w 0xcbe4ff806d004a 0x134c28483390ab9 0x112422781f10d76 0x6fc27888870afa)))))) (q (q (q (q (q (w 0x1ccc2a1858714ce 0x211a0dfc7d10f8e 0x1ba436183f70512 0x1cc41048203040e) (w 0xcc444141f18f8a 0x7c445b86330612 0x1f443e2873108b6 0x7c6212842b00da)) (q (w 0x172c31c89b30b41 0x19dc16782cb0c1e 0xd0e03684630f1a 0x80c10386c10dd1) (w 0x16863e287310412 0x186c3f9888d1355 0xc442d082bf0c2e 0x10940f8834306ea))) (q (q (w 0x1f443e287310856 0x26a20f8c2a50f6a 0x26b418886d10b96 0x1ba448082070406) (w 0x1f443e287310412 0xd0e0cc81bf0fa6 0x21bc3f9888d138d 0xafc36886170c36)) (q (w 0xcac1b98343116e 0x1ed43e28731137a 0x1f4c0f882a500da 0x664124826f037e) (w 0x6fc3e981f10fba 0x1b4197824904de 0x27fc012879b0332 0x6fe40b8572804b)))) (q (q (q (w 0x1aea0f8c985057d 0x158a197c41d0812 0x1fcc40343438a8e 0x168615f8617083b) (w 0xc22360c6830345 0xdec361c5c70c5e 0xb3c182480781ea 0x120c46d81a09107)) (q (w 0x68245bc47502ee 0xcf416c48db82ee 0x314480c3ad075e 0x4cc054400b8016) (w 0xc740498383083e 0x26a62a3855e930b 0x26924d5c34b08bd 0x299c448888703f6))) (q (q (w 0x258e4b180f683f7 0x99446684e702d5 0x16b62d682be938f 0x23d40d0814f0d89) (w 0x9740b780f70b8e 0x6824fec22b04ca 0x157a520c0f711ee 0x27f2533c1c309aa)) (q (w 0xb2418249fd81da 0x171c066862f075e 0x3ac16d80f50586 0x2c1e783cd01a2) (w 0x1c5453dc39907b2 0x2a16012806d13fa 0x27de47a89f71115 0x1f761d583ef0fb9))))) (q (q (q (q (w 0x2672543c00f05b1 0x26d2544c3af0196 0x26d61d68245067a 0x2a1c065833d0759) (w 0x2a263bb8a89133a 0xeb41d7833d150d 0x5420b885a9517 0x164454580cd0cb2)) (q (w 0x2c22584511512 0x27f43bb839907b2 0x27f60368025150a 0x9540bb872914f5) (w 0xbdc2778581053a 0x3ac1e6858b0946 0x34407a85c10fe6 0x2a161cc83d9079e))) (q (q (w 0x1bda544c73b14f5 0x8940b8819b1466 0xafc0a1850f0a26 0xa94128825510de) (w 0x1fcc2e1867b1512 0x19bc30d85c1102e 0xf3c06880f50b8a 0x29ea0cdc39907b2)) (q (w 0x66e542819b0e4a 0x93c53dc60f0d19 0x149426e821d1312 0x25d41ea4a858af6) (w 0x10ac21285f69513 0x27240ce81a0951b 0x1e1a0cec5cb0bd2 0x109431c47878406)))) (q (q (q (w 0x29e423e49c98856 0x145411285cb0bd2 0x21bc44486d10d92 0x16dc1b986390a7e) (w 0xb2c4a085a71392 0x1fd406b80d3059e 0xdd44ee447d854a 0x22dc17449dd88fa)) (q (w 0x6740aa8633060a 0x272418886271282 0x35c215842513ba 0x67623e82a50fea) (w 0x19ec24181510c09 0x1b24289860f0bd2 0x18162b888890da2 0x14fc41f81c7108d))) (q (q (w 0xdd4302850f0a82 0x11f40ce85b706e6 0xa943fa80d301ae 0x66c012419d8f0e) (w 0x10d20cdc9fd00da 0x644e9443587c6 0x6fc335447d8f9e 0xe641ec87dc837f)) (q (w 0x181616484210b6f 0xf4431782db0609 0xc5407b80eb0b8e 0x11445458a87019a) (w 0x114c39d87cf0896 0xe641ec85b70016 0x23c23c3c421054a 0xe641ec83d105b6))))))) (q (q (q (q (q (q (w 0x20fe40b88ec8fbb 0x23b61cc83d90759 0x1e1c3fa80d10fb9 0x1e1a302c0250c0a) (w 0x1e1e21085b70592 0x114432480cd1515 0x2c3ee80eb0896 0x16dc164839907b2)) (q (w 0x1f7622987cf0842 0x289c22f82070c31 0x19c415f886f0fca 0x18a4317861f102e) (w 0x1b442b946198c66 0x3d42e584e511e3 0xf4431380d10d32 0x2312174c2db05d2))) (q (q (w 0xdcc1ba82e90c32 0xf642db82c910a2 0x1f7421080250732 0x1e1c0a0817102ea) (w 0xba6012860502ee 0xba22dbc62f11dd 0x66e0cd89fd00da 0x11d40bb86c10929)) (q (w 0x1816076882c85d3 0x3d230cc585106d 0x118a313c1a311ee 0xfe422f437986f2) (w 0x130c2bd87ce8f0f 0x52c0a3823e8fbb 0x1f7625f87dc91df 0x34447bc2db07a9)))) (q (q (q (w 0x32c066801a93a7 0x42a4fec0eb13bb 0xb0a547c245005a 0x3144ee4a91818a) (w 0x1076152841c93bb 0xb1a470c5c511c1 0xa942d042c78982 0x2a4e0bb887c8b43)) (q (w 0xb123c2c7850481 0x172c3464a958742 0x117c412856c952f 0x2a6629d856c904b) (w 0x45254dc06d1379 0x268c5424a9d8106 0x2a161f886729347 0x2a7e26984171029))) (q (q (w 0x192c2e380cd13ed 0x3a4071816f01ea 0xae4416825901a2 0x66c036822b04ca) (w 0x148c4d149f7804a 0x2b2550c2410a3a 0x91a551c2110122 0x2a9616488b7029e)) (q (w 0x2a9e27882bb0af9 0x2a941d885230481 0x11542268a810832 0x5dc29a80cb1542) (w 0x26d2550c4a30f2a 0x268e4d183af0a3a 0x53c1d982c9116d 0xe6c35b82450832))))) (q (q (q (q (w 0x32c0bb89a30a46 0x22dc0a782448d6f 0x106429183b30592 0x11542268a811516) (w 0x1c743cc80cb0d6e 0xa5c37c8aa10f26 0x1b43ce89f70eda 0x128c3ca82c70b16)) (q (w 0x1ade0cd8793004a 0xacc30c84f90af9 0x1adc2a18aa714ce 0x66c2c5871d0f32) (w 0x218437c46b7804a 0x1db41158265052e 0x22924d1c0250336 0x164429b8911074a))) (q (q (w 0x1db413289a30f3a 0x268e0cd80250332 0x1e544d181770339 0x1e5c38d80250946) (w 0x1adc3cf879300da 0x23405340258336 0x157c0ea86c48337 0x6762c28543138e)) (q (w 0x75601685230489 0x28ea1d4c3a90489 0xd4423046b780d2 0x98c3b849a38602) (w 0x17540ac49b58e8e 0x72c23f8311059e 0x155c3c4850b0a7a 0x268a4fbc6b90cf6)))) (q (q (q (w 0x283c24249a386e6 0x32c52982c90aaa 0x19ec1f783f90de2 0x28ee3a785310d52) (w 0xa2550c2ff01ed 0x1b5c3a68a3f080e 0x20bc231802506f6 0x1d3c2988a3b0d62)) (q (w 0x94131890d004a 0x145c1f486728053 0x11d42b3821d0aa6 0x27dc4ce80cb048a) (w 0x118c22f837306ea 0x20bc3548775046e 0x11fa2a9c5310d62 0x1bd452982c90aaa))) (q (q (w 0x19ec2a983ef07f2 0x14c43b986a908ea 0x1cfc3bc84a50356 0x166428185050052) (w 0xa601289b508b2 0x117a2a9c34b0ce5 0x21142314a3f908a 0x23403e865e954b)) (q (w 0x4cc06080af0162 0x2aae37289a11553 0x3ac04681010261 0x32c4ee80c50da6) (w 0x1494122854b0aea 0xfa428b8297043a 0x159c33983e10a7a 0x1084231834b0732)))))) (q (q (q (q (q (w 0x1aa435c89e108be 0x2aac23a85758a62 0x19ec23186b9119e 0x118c1bd85310d52) (w 0x1c1406582449557 0xfa428b8297043a 0x11d43e285530a7a 0x106404986ba8aa7)) (q (w 0x1c1409989df015e 0x19cc556c3e1052e 0x1f141bd83750dd2 0x118c22f834b1556) (w 0xb1c22c85990ace 0x284415f4aab8732 0x211a558c2a3155f 0x27dc37484c9155a))) (q (q (w 0x8dc467837b06e6 0x1cc44f0867b004a 0x11fa556c6b90516 0x3c2559c2cb098e) (w 0x27842f78ab59282 0xa5403186b90516 0x3d41678940956f 0x2ae62f78ab70612)) (q (w 0xa2c5588aad052a 0x278429887310f7e 0x1ae4435862d10ce 0x19ac337861f0b96) (w 0xe6455586770cda 0x14140d784a50356 0xa4124826f0a06 0xa545588ab88357)))) (q (q (q (w 0x187c2e5886b0c5a 0x118c33b866b0cde 0x2adc07b4aab8516 0x2ab6435861f1562) (w 0xbf407a80d109ad 0xb6c1e64ab785b6 0x282448489409573 0x1a442d282a310d2)) (q (w 0x155c0e784cb0d1e 0xdd41b986730a7a 0x20bc145846308be 0x1ac430785cb0d72) (w 0x1c8c29686b30d52 0x159c0d587b50f62 0x6ae01484590b32 0x1a4637f8aa90dc9))) (q (q (w 0x172c2aa8aa108fd 0x1c02391c5310d66 0x1a4255dca5d146a 0x6be28281af094a) (w 0x6ba348c33f05b1 0x6be1bd837107f2 0x19ec0d784750e45 0x6bc3398460835f)) (q (w 0x2aec1f883f50ace 0x20bc1f783f90cf6 0x1bfa0d7c5310d62 0x11d450c4abd94a6) (w 0xb242528abd157f 0x6bc1b989a308c2 0x1ac443588b3105e 0xfbc1fc85310d4e))))) (q (q (q (q (w 0x2af651e86e8835f 0x145a560c4a50f7d 0x56400185ff0c0e 0x53c11b86390ba2) (w 0x181e50c84608007 0x18a4317886b0ce2 0xdcc338c2df0602 0x120c2a884c90006)) (q (w 0xb24560847508fe 0x6bc3828a530196 0xfe41f780251576 0xe33d83f107ea) (w 0xfbc1fc8a3d0e09 0x1adc37481ab0732 0x14c43828a530592 0x1664001862b0d52))) (q (q (w 0xa4124826f08b2 0xe0d583f907de 0xdec014ca3d0dc5 0x11844d18672835f) (w 0x1ac4459882f035e 0xe64529852d0592 0xc3da87b10dfa 0xfbc1fc83f507e2)) (q (w 0x11642cc85670356 0x20bc4d584628007 0x93a0d5c52d0d62 0x94a0d7c2a302f6) (w 0x169c4a0855182fa 0x1242315c5f30bde 0x181c4d5c34d0692 0x19cc53486d68c0f)))) (q (q (q (w 0x117c1b8837506f6 0x159c51d81ab08c6 0x20bc3a6874b0e1a 0xc3a3852d0d62) (w 0x943a784590b32 0x197a51dc025121a 0x8640608aa900de 0x2a842414a3d8dca)) (q (w 0x87411f8a69829e 0x1f8c51e84750a2e 0x2784339853d07d2 0x233c35985cb06e2) (w 0x14b4354867b0d72 0x20bc22f846306f6 0x1332550c52d0d62 0x12945504ac38d2e))) (q (q (w 0x260a0d5c1ab0ace 0x4cc3f1864500de 0xdec06086e30432 0x1ac4417846306e2) (w 0x21820d5c1ab0a5a 0x28d44d149838456 0x11d43f18a3c9543 0x19ec1bd84a50e46)) (q (w 0x6ac1b8852d0d52 0x118455086728fc7 0x40c2b38abb0fc6 0x19ec1f883f507de) (w 0x1ac441788b30d52 0xa23f1c1ab0a5a 0x14c435888b30d6e 0x1f8c52982c90732))))))))) (q (q (q (q (q (q (q (q (w 0x2b2014c1ab07de 0x1e2c013c0af004e 0x106435d8a6b0126 0xf844ef81330f8e) (w 0x159c33980c10266 0xdcc1ba83710f8a 0x6ae1cc837b0dd2 0x19dc3368aad0cd5)) (q (w 0x1ed439881ab08be 0x120c17c84908357 0x154c34b814f099a 0x1324558845f0b5e) (w 0x21ac30d866f0516 0x17042e2867b13ee 0x1efc23a81ab0b86 0x1cc42b38237094a))) (q (q (w 0x1ed44c187790f8a 0x8641b98375004a 0x2b020d5c37b0dd2 0x6ac231866d1556) (w 0x260c3bc87c50e62 0xdec55e41ab8f6a 0x198c21a455387de 0x172c55a44358bda)) (q (w 0x1184428867700c6 0xfc41fa8639086a 0x12943df84750ce2 0x1f1439885670aa6) (w 0x294c16483990f6a 0x6ac4c1877907de 0x29a42ba40298052 0xb1c4d0847506f6)))) (q (q (q (w 0x211423184a5119e 0x1ae435985cb0cf6 0x1bf20d5c52d0d52 0x6ae0d58435852e) (w 0x1c8c25284750dfd 0x14c4354867b07f2 0xbc455f86fe8aa7 0x3144fe89dd07aa)) (q (w 0x19cc4d182c90762 0x20bc2a984610842 0x1a9c358886b1166 0x1c0437e83990a62) (w 0xfbc1fc83f507e2 0xa44f185670356 0x11642cc80031476 0xa603480f68007))) (q (q (w 0x5620d5c4490799 0x13742494553839a 0x126c1b282f68aeb 0x19c61bd84608937) (w 0x14da391c5930a6d 0x119423347e38b1a 0x119e2ca855c88cb 0xefa422c2e11109)) (q (w 0x208c1df49838a1a 0x164429b482388be 0x27f643883d093ef 0x28ee1e882db1109) (w 0xf441e7836305ed 0x5aa534c3a1147b 0x2c2535c035090e 0xe6c1d84aa18102))))) (q (q (q (q (w 0x2ab64ae87d69557 0xf42558c6a70a51 0x3143204ab58732 0x265c4744abb819a) (w 0xdc428449978456 0x1340ca4abd898a 0x227e44f845e957f 0x1c6406a80d90b51)) (q (w 0xd6a38cc6390622 0x20a424a435586aa 0x2b0616483aa86b7 0x2512562c3d7109d) (w 0x15924a2c7ef10d6 0x25342b74ac7881a 0x2b2e0778ab49593 0x1202566c0e904b9))) (q (q (w 0xe444114acf88ea 0x15ba568c3f10846 0x93a569c53b103a 0xf0256ac1410286) (w 0x28542944ad781b6 0x14b43f986a695b3 0xeb256ec25115b7 0x28e256fc3ab0066)) (q (w 0xec41238241045e 0x10a4152880895c3 0x2b96278858095c7 0x11ba573c13708d5) (w 0x2bae2ca8ae98716 0x15ea576c099025d 0x29441824aef89d2 0x110c2c04af18a5a)))) (q (q (q (w 0x28542414af389de 0x12241d84a158a5e 0x2bb62228aec95eb 0x160257bc4470b01) (w 0x158a57cc4ef08aa 0x29942484afb8836 0x150c15d895295fb 0x201407849538b26)) (q (w 0xf3c1b183d0900b 0x2c061ec83ce95ff 0x2242581c3db1061 0x17840d24b058b0a) (w 0xeb419e83ae960f 0x298653083ac9613 0x180e301867d0905 0x23124a6c94d0921))) (q (q (w 0x15ba585c68b1166 0x22344a14b0d854a 0x1b02587c2bf0c36 0x4dc23846c180da) (w 0xf3402783ce9623 0x2c5617683d29627 0xf645894b1781d6 0x11c1e84b198732)) (q (w 0x2c7607583d49637 0x11b258fc04d07a1 0xa941284b21826a 0x10842344b23843e) (w 0x2c9e2228468964b 0xb62594c0db04a5 0x3d2595c4cf09a6 0x5dc2d94b2d80d2)))))) (q (q (q (q (q (w 0x2b762878adc8b67 0x4ba597c2ed07a9 0x1ac42964097812e 0x2cce21f84689663) (w 0x26a259ac39d0759 0x146c2ae49a9899e 0xcee19b833b0756 0x2c4259bc0db1645)) (q (w 0xe7c5894b39888e 0x23c630788f09677 0x2c259ec8270ae5 0x7ea59fc3890106) (w 0x66425841fb8b0e 0x2d0e17b83cc9683 0xf3a5a2c29d04c1 0xae41304b47873e))) (q (q (w 0x9825a5c5231693 0x16544214b4d90aa 0x133c2c3855c969f 0x79c2664b518a86) (w 0x2d561f78a3e96a7 0x6925abc05105ed 0x10341d54b598412 0x10342c4881496b7)) (q (w 0x2d760c4825c902b 0x298a5afc43f0af5 0x18dc2ed4a638886 0x22b415980e08c6f) (w 0x85c10881c301c3 0xf3c1788a9496c3 0xf8c1884a9587a6 0xaac4234b63866a)))) (q (q (q (w 0x164442142a98552 0x12540f3817e96cb 0xd0c0e14b678922 0xe7406285aa8687) (w 0x2da615889068b57 0x1fcc06d880d04a1 0xe7c0d54b6b8fde 0x136e26d848a8357)) (q (w 0x2db6152842910ed 0x25225b7ca1b01e1 0x2dc638f89498b2e 0xb844ca88290785) (w 0x1c2c0368a409053 0x290609f8141095e 0x16b2402c805077d 0x1cba2d6c0670412))) (q (q (w 0x98c450472f819a 0x18f40c38acc96e7 0x8ac1318b73018a 0x1acc2f48a0c8c7b) (w 0x18f4506c70b0a56 0x283231eca410e62 0x1cc431e80cd16e6 0x3445b7463d9482)) (q (w 0x60c15a825e941b 0x25ee4bd83b0959b 0x3da419c833077d 0x2b6c43d4b7580ce) (w 0x10fc4484b778e72 0x21ec56a8739053a 0x1cc25bcc1430282 0x5042c9858916ee))))) (q (q (q (q (w 0x2dde31e87130286 0x2de412980db0e35 0x2ddc56d81430282 0x275a5bcc63d0e26) (w 0x269430c84c509b2 0x21ec39c844712a6 0x514395813d0286 0x19ec5bc873116ee)) (q (w 0x6842ef87f30bc2 0x1c4c09f814100da 0x9a446e413d8c7a 0x2de4398813d0e16) (w 0x182c47a859c827b 0x50c0a080db04a6 0x1c4c257870b027e 0x12a4012472b8c7a))) (q (q (w 0x1c2c09e871f12a7 0x9ba09ec72b095e 0xa744db49d78332 0x13a448349b795aa) (w 0x50c0a0887a96ef 0x36c4db871a96f3 0x50443d82530e72 0x18f43898adb0286)) (q (w 0x161c09ec13d0e62 0x14c42c88730936f 0x21ec09e87f30d4e 0x18f438981430282) (w 0xc0209ec9b70e72 0xb6c4bf49b78666 0x21ec24a80d10e72 0x5043f9886b04a6)))) (q (q (q (w 0x16725bdc1450286 0x128c3938b7b0bbe 0x1c4c09f814107b6 0x4fe134870b0c7a) (w 0x4fc38f83b512a5 0xf5209fc2690e16 0x1c2a2cec5830a36 0xed425784a9004a)) (q (w 0x2ca209fc13f16e2 0x1c6a385c1430282 0x15b209fc13f0e56 0x1c2a395c53b0852) (w 0x1c4c09f873115b6 0x124c393470b8c7a 0x163c2c084dd09d2 0x1c6c22981450282))) (q (q (w 0x12840014b298e16 0x4f439a84e90b02 0x1c7c385871b08a6 0x1ce456a829d1652) (w 0x1c4c09f860f16f2 0x1acc353886b0c7a 0x5140a08574827b 0x160c28d8a888aeb)) (q (w 0x1c6c22981450aea 0x34456a829d0e16 0x1ce40a1814104a6 0x18f4389860f16f2) (w 0x50635986a710d6 0x14b40a0813d0e4d 0x118a09ec13f0e62 0x3441ea413f86f6))))))) (q (q (q (q (q (q (w 0x1c3c41a88fc8283 0x17d411d413d827a 0x4f439841438a5a 0x10a417088ae827b) (w 0x36c524860c828b 0x836106894a8aeb 0xff22fac42908bd 0x1434449463d8656)) (q (w 0xa12385ca330692 0x2b6c44d42318462 0x1c3e26a8564850b 0x265a09eca410279) (w 0xe64580471384ca 0x1c7e2c38b768e37 0xcea393c58f0ed5 0x12d45b1433b8672))) (q (q (w 0x1a8e20286a28e63 0x261239ac01114d1 0x2403b47398626 0xe74005407580ea) (w 0x1de19588ce8017 0x2bd23b5c4751139 0x15842b28a230a36 0xec241ac0cb0836)) (q (w 0x288c2b2851b1386 0x227620d80cb0ac2 0x120a457c21f11f5 0x684457868105f6) (w 0x22be23a8177092a 0x221a467c1570475 0x163c57448fd8b12 0x15142048560930b)))) (q (q (q (w 0x270e1638524932f 0x14da511c33f0ac9 0x3541e04a4184ca 0x29a61708a498726) (w 0xc1c24082011579 0x23d4317867d034a 0x180e301823a8cfb 0x9de13a8277049d)) (q (w 0x7840ef88990925 0xd424382d883bf 0x2a2617084909133 0xe3c3c14abd88ea) (w 0x1a9c3f783bd0602 0x3ca3c1c6b11166 0x1ecc5214ad581b6 0x2b6e2a185249487))) (q (q (w 0xefa574c03d02fd 0x198c2194af581aa 0xb841e04b018bda 0x265453d82529653) (w 0x2a460668a9096c7 0x2dc606e822704a5 0x221a5bbc37b1549 0x10fc1ea4b798b0a)) (q (w 0xe14209846e96f7 0x2dfe1eb8b5a96fb 0x2e0629f842d0ad9 0x211a56ecadd0add) (w 0x2e0e09e842d085e 0xec25c2c58913d9 0xcac22f451f8a3e 0x4f44634b8788c2))))) (q (q (q (q (w 0x255609e8954918f 0x1bda401c13d1005 0x4f42cd46f7827a 0x167e09e859e8b37) (w 0x22f22d4c13d0b51 0x4f42d348bd827a 0x17ce09e85f28b4f 0x17ba1acc13d06b1)) (q (w 0x4f42d245ef827a 0x16be09e85ae8b4b 0x1a0d9c13d0365 0x4f44d64007827a) (w 0x211e09e8846935b 0x29e213dc13d04f5 0x4f414d4a79827a 0x289609e8a248537))) (q (q (w 0x18aa4a0c13d1281 0x4f438c462b827a 0x4f609e82a88e33 0x1902154c373108d) (w 0x17c432e4b898186 0x17ca32ec63d0be3 0x22f434c4b8b8b4e 0x224c1a982e309ca)) (q (w 0x54c3a14b8d8fae 0x17640bf4b8f8f26 0xf6c3914b918bde 0x3c00a86668e47) (w 0xc425c9c7a70032 0x39c1e74b958b52 0x45c08a43a18742 0xcf451141138226)))) (q (q (q (w 0x288e28e855c822f 0xfea0ebc1d70229 0xf4a1fdc5eb0cae 0xab22f5ca9505ee) (w 0x98c46641b38366 0x109c2118638855b 0x2e5e0f084e48caf 0xec2397c2630e5d)) (q (w 0x5bc49c4b99819a 0x87c06d82509273 0x12f4261855e9737 0x2e7e0a981a4973b) (w 0x1f2a5d0c2f11639 0x5dc44d4ba3973a 0x2c641cc8b42974b 0x2ea62898a88974f))) (q (q (w 0x96a5d5c1770345 0x149255fc259157e 0x13042618bad8732 0x1c0a5d8c22b175f) (w 0x14925d9c7cb15f6 0x2ed626084c3071e 0x9f6027804b04f9 0x9f409881330201)) (q (w 0xc8c008804f0096 0x7060de81c1057a 0x2f601980bd0585 0x9f621480db0b41) (w 0xaf62148ae30785 0x943b18153135d 0x2c42191c7b30402 0x1b419187a70882)))))) (q (q (q (q (q (w 0x141c282821b0e9a 0x6e425187c70942 0xc8a2d0c3b5037a 0x16841eb87a700da) (w 0x128c3e384a10e9a 0x3545ca4323876a 0xd2c16587cf085a 0x13c5a483bd0782)) (q (w 0x2ed445c88c50072 0x1d8c16d82f50456 0x6940b78153093e 0x12fc0368a470346) (w 0x80426084b3063e 0x1fbc35985e90e9a 0x14bc35888b30d4e 0x12843d983230f32))) (q (q (w 0x2e8a191c4a30f8e 0x15ec0e045a18522 0xb6c17a83bd0842 0x1e6418f84bf0986) (w 0x5c402988470722 0x185403b837302de 0x29403e845d049e 0x1e643d3821d07de)) (q (w 0x2a3c2d5810f0216 0x4840928453088e 0xa740918421023a 0x12fc261857d0af6) (w 0x19ec307821b0966 0x1a9c3f786a90d72 0xa2c14a86b1105e 0x1f2c14b87030196)))) (q (q (q (w 0x1acc2d08763173a 0x1f1c19187770a56 0x141425087b30946 0x1de3a681bd0372) (w 0x187c03b88970f9d 0xc8c3bb852b0d66 0x129410084a30f8e 0x1a9c307883e80ef)) (q (w 0x26ec56b40a58d66 0x1acc30780db023b 0x2dfa090c6a70fde 0xe6456f41238732) (w 0x80444b4125881a 0x706359861f02e3 0x130c14782911765 0x8ac12c4323897a))) (q (q (w 0x18561dd82548b57 0x1ffa41fc0d11651 0x26ee35989af8b96 0x73c2404a478a52) (w 0x130c5af4a8f8396 0xa443b14b5f897e 0x130c2c6893e96ff 0x3b412f493f897e)) (q (w 0xa1c1468358972b 0xc8e1918762973b 0x1f9c3eb4ba38456 0x200a5d9c7ef102e) (w 0x293a110c2210446 0xa945874bb782a6 0x21125dcc77702ee 0x281c43d48458852))))) (q (q (q (q (w 0x21ac359860f02ee 0xa54423487b8d4e 0x17ba5ddc28b140f 0x27fc3a64bbd89c2) (w 0x2f060688260977f 0x1e62556c2e11559 0x1af25e1caad08a6 0x2f0a35ec2e701be)) (q (w 0x1ef4210877702ee 0xae443587ef00ee 0xa7410082bf0c2e 0x12fc261857d0af6) (w 0x12fc261857c9787 0x14c4359861f10aa 0x12bc3e348558402 0x14145e1874d10aa))) (q (q (w 0xb2c26f871890ab 0x120c55e8391059e 0x194433d886b077a 0x69433e85e10bbe) (w 0x9943b1806d02a6 0x1f3c10084b3097e 0x11d4282874d10aa 0x1ef417084a90f66)) (q (w 0x1b4174467d80ee 0x2f0e03b87bd0402 0x1ddc33e84211621 0x86c3a685351786) (w 0x12a43d985070a0a 0x1ef40de81b905c2 0x86e282894700ee 0x16cc3bb8ba304b9)))) (q (q (q (w 0x1ef442a87cf05c2 0x34442f450780ee 0x1f3c17084290a0e 0x1e9c03b87bd10aa) (w 0x1ddc33e874d0436 0x86c3d384290b66 0x1f3c03b87bd05c2 0xc8a10dc74d10aa)) (q (w 0x1e64282878f04ca 0x1ef41008bb90436 0x21543e7874d00ee 0x2e543bb421b895e) (w 0x1f3a191c29d054a 0x1f1c29888550382 0x8ac5d641c18436 0x25f43e582910ec6))) (q (q (w 0x1dc26084c30962 0x86c28281c10eee 0x130611582708383 0x7040d68323057d) (w 0x1f3c10086b30c3e 0x86c3e3852b10aa 0x1a9c3f78b28835b 0x20fc5a641c18a62)) (q (w 0x1dc3de8201176a 0x1a9c3f786b30c3e 0x1f1c0d687990a62 0x48429643238436) (w 0x1e643e387bd05c2 0xa9403b81ad0436 0x21543e783230eee 0x29430786148647)))))))) (q (q (q (q (q (q (q (w 0x5dc15286b310f6 0x141e2d08762814b 0x14c405287770456 0x1dc3de874d0a0a) (w 0x21543e7821b0f8e 0x29619181ad0f32 0x2acc3bb8b83125d 0x1d8c3e5822b0516)) (q (w 0x13842d08a8f0abe 0x12ac3d98475157a 0x12f425984c30a0a 0x6b43cc80770f7a) (w 0x1aa433d80a50646 0x14c4353881710d6 0x21543e7821b0f8e 0x64c0288aca814b))) (q (q (w 0x14458f4193832a 0x1fbc4358aac835b 0x69e0d380a48437 0x17a40d389430e99) (w 0x5bc10085310d66 0xd6434e4323814a 0x185617087988b43 0x26520c9c3d90325)) (q (w 0x1ecc0c987990d82 0x5bc3de82010952 0x2940de81a70e9a 0x1de19187c700ee) (w 0x2b8c40686c70ae5 0x29621480db054a 0x2d9c0c9c5a70bb5 0x20342478888834f)))) (q (q (q (w 0x2942148ae3057a 0x2a220dec0db054a 0x193c34387d70a22 0xc8e214872b0d96) (w 0x1f5a33ec4af0e99 0x183c329824f0a2a 0x5dc4ca868d0d16 0xa7421082b90eee)) (q (w 0x12fc261857d0af6 0x1e6425487b30cfa 0x22e2127c4a30f7a 0x118433e866f0c5a) (w 0xdc412787cf0852 0x1dc25e84bf0a12 0x128c3de879905c2 0x93c4a387a6849f))) (q (q (w 0x271c3b1424f8f1e 0x19f40cc81b90522 0x93c2c887cb0952 0x19f417085b30eee) (w 0x165c3d384a30f7a 0x6e6127858b0f9e 0x1e9c33e802516fd 0x93c2c887cb0b2e)) (q (w 0x1b1a0dcc1b90952 0x36c4978809101a 0x24fc3d3424f854a 0x1a1e3438a888cfb) (w 0x221417080250a0d 0x1ef425487dd0842 0x12f428483710946 0x12fc0dc853300ee))))) (q (q (q (q (w 0x19f4257874d00da 0x108451d467d8f9e 0x9ac0768ba70732 0xc7c4228799004a) (w 0x12fc28483710a6a 0x1dc25e81b90a66 0x128c3de84a900da 0x1a3633e84af0e9a)) (q (w 0x141a360c2a51525 0x824360877704ca 0x1a343d3838b0dce 0x14243a687bd00da) (w 0x12f425f84af0946 0x19f40dc853300ee 0x141e02582f68373 0x1a45af8615060d))) (q (q (w 0xc7c18c86e7071a 0xf5c1e9431986e2 0x34406d87990882 0x18e41f8845c863f) (w 0x3ca1c6c4b31392 0x185618482cf1282 0x11fa33ec29d10dd 0xbec2a9c4830aa6)) (q (w 0xe342e8861500c6 0x22cc35985cb05be 0x11d455986b1105e 0x1f1c29486a90cf6) (w 0x137c2b6438d8372 0xc3cc46158856 0x1d32001c54f0372 0x108c22f468d917e)))) (q (q (q (w 0x133434b85ed07e2 0xc4ca8abd03ce 0x1ecc23a8ab30c0e 0x16642b384b30956) (w 0x1aa433d854f08b2 0x1ac441786a710d6 0x1d8c0dc87c70a5a 0x1acc2e582910d1a)) (q (w 0xe0dc87c70a5a 0x2efa2ccc2db1171 0x1f1c00187bd094a 0xf5c23540038372) (w 0x2ec43bb446b8882 0xc1c16d831f0d1b 0x71c5c5431f81ea 0x2b4c43489b309c2))) (q (q (w 0xa2c30784b3054a 0x6e43e3852d0d66 0x18c02d868d0d83 0x22cc35985cb063e) (w 0x6e43e3852d0d62 0x175c5b3431f8ec6 0x18c02d859f0d82 0x1e641708a69060e)) (q (w 0x1a9c43587ef063e 0x1f1c29686b11166 0xc7e23a81990372 0x2d9a235c40f08d5) (w 0xbf4360837d0c6e 0x2acc031806900b6 0x11d44d586a90cf6 0x1f1c29686a710d6)))))) (q (q (q (q (q (w 0x1acc2e580f70372 0x1ecc0dc87c70a5a 0xe4421683bc8c6f 0x18dc18f468d85c2) (w 0x12ac3de87b30522 0x163c3e78199094a 0x29643e346378f4e 0x1d34360c06d0372)) (q (w 0x54410381a48d8f 0xdf6321837c840f 0xe00186370d8d 0xe7411980e31259) (w 0x1f3c148831e8c6f 0x22cc1b8838b0632 0x6e43e385310d62 0x12ac3d984a50f7a))) (q (q (w 0x1dc28486c10e9a 0xc0218cc4bd097e 0x294c3bb82c9071a 0x10a43b187991762) (w 0xfbc23088b30522 0x20bc23183f90e06 0x6e43e385310d62 0x1e9c23084210fba)) (q (w 0x12ac3de87b30632 0x1ac43a6882f094a 0x14241b885310d82 0x1dc25e84bf0006) (w 0x118a001c1b90f8e 0xc661ba83090662 0x3444a088f716cd 0x16c1cc8b6f0bb2)))) (q (q (q (w 0x12cc4e480f700c6 0x108423a81b90f8e 0x118a18fc4290f32 0xe361ba82cb1456) (w 0x1f5c10e8baf0f31 0x1fbc1f383e50d42 0x2504078464388be 0x18c02d82fd16ce)) (q (w 0x17dc31c85db01ee 0xe3418f84610c86 0x172c25984750c0e 0x21ac354867b0d66) (w 0x14c4358882f0d4e 0x1eca18fc1b90f8e 0x167c2fd44b38956 0x190e105806300b6))) (q (q (w 0x12cc18f84a50f79 0x1e9c2c387cf0332 0x1e6218fc7cb0b2a 0xc1c16482e10246) (w 0xe2c37380690612 0xfbc2ae44b386e2 0x20bc25987a708c6 0x1ef429786b11166)) (q (w 0xc7c28484a506e2 0x130c00187cb0d8e 0x1f1c03b84bd097e 0xa8452f40038372) (w 0x6e60f3835880ef 0x3dc030c0610b4d 0x12ce0368308863f 0x155a25ec59907a9))))) (q (q (q (q (w 0x16a225fc53d07c6 0xc02261c0d501b2 0x16bc2eb453d8596 0x25e2360c1810b33) (w 0xa842f946c781da 0x5bc24b46e7854e 0x1d3628584928e07 0x118a154c3f10551)) (q (w 0x211c3b1c3f506ea 0xde61fa83788eef 0x1af23ccc0df1179 0x7ac24946bd82fa) (w 0x53c0d847a783c6 0x36407941b182de 0xa4c373405980b2 0x1ef62238b848f67))) (q (q (w 0x130c2d482e70781 0x1f2e1f386a08f8f 0xef43e7c3531531 0x111c4c247dd885e) (w 0xae42c78580901b 0x21162748447107f 0x2b7442ac48f04a9 0x1d54416876890bf)) (q (w 0x29e43d9886890f7 0x13d415d89069113 0x23de13c86a089eb 0x96a483c003130d) (w 0x14a496c53914aa 0xa443e4493f811a 0x1e8420a86fc930b 0x271e0f4808a930f)))) (q (q (q (w 0x5dc5d2856b092d 0xb8c02e83049457 0x26c606e89b080bb 0x28ee3d884a10f75) (w 0x1a7a0e1c0030385 0xc13f469f8006 0xac600182b084ff 0x263a4d2c0031349)) (q (w 0xc36e498f8006 0x3e001800e8dbb 0x6200ac0030029 0xc0fd40198006) (w 0x29560018a6683f7 0x2a1a52fc0031515 0xc5b44a678006 0x2a1e0018b6094f3))) (q (q (w 0x23da001c0030685 0x27843e44343844a 0x2a2e007867491ef 0x17ca547c0e904bd) (w 0x6432c4a938546 0x643234aad801e 0x6400a865e9623 0x545454b1f801e)) (q (w 0x90a5a6c0191517 0x10ca5afc14b028e 0x1902185c30b061a 0x2692186c00f0032) (w 0xaec5724aa7954e 0x2d8615d81c295cb 0x147411688490b05 0x2da60218b669093))))))) (q (q (q (q (q (q (w 0x2c4201bc07d006d 0x17ca588c00f002a 0x19125bfc287051a 0xb8c1e04b8581c6) (w 0x11d424140df81be 0x2e8e26e8580972b 0x2c02532ca651311 0x8540e14bad87c6)) (q (w 0x3ec0e14baf841e 0x45408780811763 0x2ee60b082ac976b 0x2efe15a82af0385) (w 0x14a5e1c47516cd 0x6a0c2c185012a 0x2f160078019002a 0x2ab2186c0150619))) (q (q (w 0x8ac5ae4aad802a 0x2f1e0f1818096bb 0x2a3a4d8cb711362 0x3a43334a8f830e) (w 0xcac1804b7181c6 0xab40ae8bbe9793 0x2f3619583089797 0x16545e7c37f08dd)) (q (w 0x2efc46181c297a3 0x8ec0e5815a9187 0x62424987ba82b7 0x8ee25c84b702de) (w 0x2f4e07480e30f15 0x2082042c0850215 0x1a4374410b8b0a 0x38607081c297ab)))) (q (q (q (w 0x211a1adc35b15ad 0x111435d4bd782f6 0x2f6e2228bd097b3 0x27525eec44d0d75) (w 0xa9c3f249d580de 0x8b40ae81c297bf 0x169a5f0c241048e 0x27525f1c6670072)) (q (w 0x104c00c42138426 0xfbc53844138806 0x238647080f493ab 0x3d227bc4f70b05) (w 0x105459046c38d86 0x10e422186ba97cb 0x2f7622a8bdc97cf 0x100e20184131515))) (q (q (w 0x183c3448ba904a1 0x104e59486550ca2 0x104a328c421154d 0x2c145bc829d09ba) (w 0x1a1e34386ca8827 0xb0a545cac91311 0xdfc35d495792ae 0x2ea615a82609593)) (q (w 0x2c825f4c38508e5 0x3f40864b21888e 0x2fae04980ae821b 0x1f4a5f6c5a70dcd) (w 0xbd424f4bef8b0e 0xa7e14f8a9297e3 0x108421489ed0fa5 0x2fce1bd83069527))))) (q (q (q (q (w 0x2ab622684551559 0xef25fac86b115d 0x1fcc3f7886b1456 0x178e2f181a49457) (w 0x2fde25184a90f5d 0x1a0433c85e917e9 0x2fd623a81530902 0x150c2be83691121)) (q (w 0x219643286b486d3 0x22ba448c3eb0d75 0x54c30588f50d12 0x22be26a81c28c17) (w 0x252a5fcc2b30385 0x182c5d2494b8422 0x22442bf4ba5854a 0x134c53c82b109de))) (q (q (w 0x1ccc41b856109aa 0x2fee2c388918a86 0x13e626a84f914f1 0x15c42b682a112a9) (w 0x2d861598b6097fb 0x4ba2d9c2e10b65 0x4d42394bff977e 0x300e21089ec9803)) (q (w 0x293a34fcbbf0d3d 0x169c5bf4c0580ce 0x3026226830c980f 0xda4605c44d163d) (w 0x303e29c8560981b 0x2fc2608c18f1751 0x7f604c809503fa 0x1cba044c02f0111)))) (q (q (q (w 0xf5c092472f8456 0x2d761318b5c824b 0x2032531c58914c5 0x4d4235480d826e) (w 0x7ee22981fa88d7 0x2e9a512c1c91449 0x2d7c5f04ba787b2 0x13e627e84f896bf)) (q (w 0x77a0fec1f703f9 0x147449641df82f6 0x1600289b0925b 0x1a42463ca27118d) (w 0xec42448ae10012 0x90428e85630a46 0x122606582470836 0x84a41ac8351139))) (q (q (w 0x52c42442138266 0xa742108b6a9093 0x16142a1871f15de 0x7e415c8abe913b) (w 0x7e611582650b0a 0x29524d8caad154d 0x1c9415d8aa78566 0x151c4574abf8a86)) (q (w 0x1d7a457c5610aca 0x14741304ae18946 0x2f6621d8bd897c3 0x1d3a5f8cae5115d) (w 0x26044614c13917e 0x29ec24a48c3977e 0x305634a84789303 0x150c27a8aa70e3d)))))) (q (q (q (q (q (w 0x21e42e044f58b0e 0xd6c28988a290f3 0x19c470435b81b6 0x13c419289a491c3) (w 0x10842c2888709de 0x115415d84f689e3 0x4d45ec846e8577 0x138447881ae89ef)) (q (w 0x3a432448f1854a 0x305e38a84f4934b 0x15824dfc9bf0385 0x54c47d4c198a32) (w 0xc641438a2491f7 0x19ec31786770d6a 0x171c2e5820310b2 0x54c07b8a4f0b86))) (q (q (w 0x28cc44046b580da 0x2e1c51387e70ada 0x220628686770da2 0x289607b806d0e79) (w 0x180603681530c01 0x216642c867b10c9 0x103442c85c31825 0x1ed435a87a90b2a)) (q (w 0x153c25187650e9e 0xe4c06a880490cb 0x24ae1ce892a900b 0x2d3a3f4c7e901e1) (w 0x306e3d48c13881a 0xc32432c4a110c9 0x1d9260ec405082e 0xe7442b4c1f8946)))) (q (q (q (w 0x19dc3c048578186 0x1f6e3ed80f09843 0x24b2611c0310765 0x300c3a9492d8852) (w 0x1582601c5f508be 0xfbc4108753125a 0x20bc07880d11806 0x1a9c35885cb102e)) (q (w 0x27fc39f852d0d66 0x300e432852704e2 0xbf438c83911125 0x1bba612c06306e6) (w 0x206409546ef8836 0x117c068842104b6 0x1ac42e5882f01e2 0x12742c148198d66))) (q (q (w 0x4ec447809308fa 0x34422c881904be 0x108435985cb01e2 0x1276358882f08be) (w 0xae440cc28f0ed1 0x1a7c26a8562911f 0x52c0a4825c8d3f 0x30a64ff8864984f)) (q (w 0x17d4378888f0939 0x156420b841b080a 0x14b4358882f07de 0x1a7a24ec52704e2) (w 0x1a7a2acc70d0a3a 0x15644168753125a 0x1c3429686a7102e 0x172c07880d1093a))))) (q (q (q (q (w 0x9c4614852d0d66 0x127643285271806 0x12742acc9ff0e7d 0xa9c434449d90ca) (w 0x223e14786fa8d3f 0x9fa496c40d0836 0x146c28e825d09aa 0x24b460c85610aca)) (q (w 0x9fe29380d104e2 0x24b62ca85870f59 0x9fc4ff85950e89 0x1cf213fc865093a) (w 0x219413f849d93fe 0x1acc2e580f10ab2 0x45213fc8650a5a 0x1c12432c07d0192))) (q (q (w 0xe444404c03851e 0x9fa440c429077e 0x105c35d427f894a 0xa3c37a4c29880a) (w 0x172c3f788809857 0x105c5e248818b82 0x30b620d8bc5880a 0x106c37d85f50e11)) (q (w 0xbbc00a4c2f87de 0xa2414985f285df 0x233c16788529863 0x84241485382ae) (w 0x30d610282be9867 0xa7424f852104b1 0x20cc3f382db09ba 0x1fbc40b83bf0786)))) (q (q (q (w 0x30de523827e9067 0x246261cc0c30ce9 0x1c7c3e949198186 0x2ec40964c3b853a) (w 0x2e6c5918c3a987b 0x36c07885c10fe6 0x9fe61b827f0946 0x9fe13f8c37183d)) (q (w 0x2baa5cdc41b0ac1 0x641604c1f826e 0xb5c1698325002a 0x6416283b0986f) (w 0xc9400a800f14ce 0x16c17187ea94cf 0x21bc1538b8c85c7 0xdcc38c83911702))) (q (q (w 0x3444c647198852 0x2e361948304931b 0xfb2171c0d905c5 0x30ee20d85450736) (w 0x1182564cac909ed 0x22cc41783190e32 0x2f8a61fc429144e 0x1e945bf88651232)) (q (w 0x182443b4be38266 0x10a41528b2315c6 0x1ef63de873a8c13 0x2d32591c45516f1) (w 0x2a25bcc405082e 0x310616c802f0056 0x10b4621c391077d 0x2ed60998bb4988b)))))))))) (q (q (q (q (w 0x2e1c23086111441 0x15cc4b683bc9443 0x234054496d8fce 0x29d61ac8a74988f) (w 0xeaa624c2d916b5 0xbd2625c4050736 0x5240a6849f06c6 0xdec37242f58026)) (q (w 0xe3c288897a989b 0xea61d4848a92f7 0x70c159c2b315f1 0x2f745388ae51852) (w 0x313e3998a9f14fe 0x534192839b0a49 0x13bc5914c518296 0x106c1478bc49647))) (q (q (w 0xeaa5e2c8211646 0x314e2ae8adf0d22 0x96c0b780d11051 0x25945fa482984b2) (w 0x2fd65f0856092cb 0x1a0e4ca86831229 0x1df410f80db16c5 0x1dc40a287b8922b)) (q (w 0xb8406d87e8828b 0x237e46f830696c7 0x228c12985111301 0x108428a84129147) (w 0xb840bb87f11146 0x2d8c38686508827 0x36c53f85430826 0x19462e080f08827)))) (q (q (q (w 0x1fc606d8749113a 0x2276582871f1819 0x874251839b1385 0xa745b5825109e2) (w 0x3d42e087f3113a 0x2a7c2a187f100da 0x25f2278c0db14fe 0x104c27847f18a86)) (q (w 0x1c544d844138fe2 0x29fc2a1848d03f2 0x227660b877283f3 0x1fc420981f9033a) (w 0x145445141f9953e 0x103442c435b86b6 0x10e621c8aee8827 0x265228ac4f50f45))) (q (w 0x21ac28a88a382ee 0x1dbc390852f0d4e 0x1c8453f84ef14f2 0x10145c987450f42) (w 0x14563d48a9f14e2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,9335115471767049961634),(2,93702598165064096694992915),(3,3173083187703512612868),(5,125358822563987),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(18,1026920227353051177),(19,7674638256168252850309),(20,2293777),(22,125355601207437),(27,59243416400319521383055493),(33,1612345298024325127),(44,153937466695687),(46,1477228511097069575),(48,1823980390281453574),(58,11275468937),(59,210015244632123),(66,6383294111765882896517),(68,108313439338637),(75,8191286718314249896071),(82,572017632325853239),(94,7342691439533838475398),(95,968371786755506323),(96,118209647976595),(111,1540278906819895303),(112,9408654724793481052317),(133,140204713124060),(134,8117553768722064375948),(137,1004423673719980172),(139,140754468577477),(142,103374594950228149008785430),(144,1697904892972613687),(145,139103322169540),(146,139103322169477),(158,314468809833471633321831620652),(159,193520556802065),(160,999917328870719511),(161,66524010659876),(162,5152296594995363693246062333960230),(172,10773132750418941878276),(173,93098061459254595981475844),(181,1026915284316102788),(182,1026919682362613892),(184,175933739753527),(191,10846928735012546469894),(192,10847144907794660253702),(194,7305698876042572267655),(201,162179173105668),(202,1035923583082487942),(203,1035927981128999046),(205,6493974569610130817159),(206,77078356174455570743861416),(211,7261357683376656168054850616082436),(213,1148538315999994054),(214,972895731106242695),(215,1396172513025081391),(216,6789194545577391874085),(217,38085074311363111413989420),(220,15089936610131060293671),(222,4686022490508124414007),(223,1589840494832894014),(224,544992185599803414),(225,102266259734690),(234,8412665656650008526989),(235,8744747577974843482260),(239,13209264929289064030255),(242,1396146124410445839),(246,128452426897000134244352014),(248,572017632124321840),(252,77380661434361466122993751),(253,140204712845474),(254,1040455773099253903),(259,1333121018059104264),(262,7674633757517434462344),(265,779215654804922503),(269,1860043277261791270),(272,262474420123940274566078980100),(276,14646976032994075500562),(280,1126004372998119581),(285,1612389283255345259),(295,572025878461734967),(315,170428262178854),(317,262462330902642123870004674578),(318,572010484828921904),(319,139103724535895),(320,124258908332187),(321,235851754471441),(322,544969643463712806),(333,37480611379034499618013212),(335,1819512527802261548),(340,2535563673064669888497507639869484),(342,100617462030500),(344,1148522920622260386),(345,140754602811579),(347,828762948898250902),(349,140204511453359),(350,4685909891719534927894),(352,887298196832829572),(353,896305396087570564),(354,950348591616016516),(355,15436906723),(364,125358017388676),(369,6308945927),(372,31133566412661804285370376),(375,1040451374381850759),(377,126458200178887),(378,1071983719874216099),(379,126457663250566),(389,1576329145255452749),(390,981897982156013608),(392,1837526928123871308),(394,923326993851793540),(396,1585447395251560456),(397,932334193106534532),(399,1824111783464550406),(400,986377388634980484),(401,4686036005155699957847),(402,119860593524899),(407,9335169515514481582200),(413,1153060607324987597),(417,1860040527677186103),(426,68629144009654251201440942259461283910),(428,1842030525603495980),(429,3800421130838347137046),(436,1153061709319626942),(444,1585335794821341201),(446,32040076400018327283007504),(454,13135667103081949831245),(459,1751949738842415122),(464,999917878961954963),(465,8006774226187516518534),(468,71335072983983904251068580),(502,9224371956933029675165),(509,32040076413534073967443996),(513,68010231742057156204273716),(521,126039962567325238314836009),(526,1860056471401062422),(538,125354795573348),(540,9445881521098727366875),(562,1139548159779528865),(563,1139548160517742812),(565,123709488234653),(572,1639378441399271468),(574,1144034165945630846),(580,139100570427549),(589,16040648838),(590,98967321780276),(601,180325276221481),(606,99140108531157698039382057),(607,1711436585126060123),(608,1116994424695840936),(609,224855966539780),(613,1639370194458083372),(614,1648386740299874350),(619,122060220711062),(621,8449626711987856973988),(626,1648378493358686254),(627,136901480063109),(632,5192928284428608768557778402467895),(634,140204712976546),(635,633900261816956547207403905144),(636,1148557009106690210),(643,126457663250575),(650,5192928284428571875100421738201175),(651,1878068121400131634),(655,124809335308436),(670,1477236208484065350),(680,11437445226701466550279),(681,881501563282706316697627066372),(684,100066833408054),(692,126035202667773253900558386),(698,20871569463),(716,1328620168083259436),(717,213856219611140),(718,77077802650529023699435670),(719,216055242866692),(720,1652879341253935148),(721,1585320401457160201),(722,1751958533056086060),(723,222652312633348),(724,224851335888900),(725,855785096552554662),(726,4161085457),(727,1769972931565568044),(728,2433032),(729,4685936918815998140457),(730,3547445),(731,233659576123433),(732,3318031),(734,3547409),(735,15975164124848787365896),(738,3449113),(740,3514649),(741,3547417),(742,3547421),(744,3252517),(746,3350821),(748,3252519),(750,3350823),(753,1589797059492610056),(754,118761685811348),(756,3547433),(757,549710667369995814319500083332),(758,1769972933713313868),(759,1783483730447679532),(760,1571814550109012044),(761,1819512527466643500),(762,1585336894333091927),(763,1824016129241759820),(766,1373656166504710220),(767,1787978535861379090),(768,55528894382121),(769,3726683693039764258852),(770,1148536114828992690),(771,13209454080476299665487),(772,4685909891718528278550),(773,11474338740137988890665),(775,3547447),(776,1585336894333083677),(777,53332622934057),(778,14093884496543895789647),(780,140204713124076),(783,3547457),(784,3219805),(786,3252549),(787,216195324652470280),(789,51509735027116656698627264127892078596),(790,3449161),(791,3481929),(792,235850613440520),(794,1837518131762454546),(795,12282208403),(796,1783483732595425356),(797,3318109),(798,12839492372788973019164),(799,80273342496875),(800,756685010740740136),(801,14811038588914363713847305),(802,1026900988382969956),(803,1134987379439861884),(804,1143994578694602878),(805,963850593599782998),(806,188572754493532),(807,3449175),(808,3375126),(809,3514711),(811,14610298741271156154444),(812,819735405523927094),(813,14610379803865089933340),(814,307041169708493862060008505372),(815,1035908187637710950),(819,1008886589873487968),(824,193520556818449),(825,38085074455495893823635532),(826,810728206269186100),(829,3416421),(830,1720480069539602523),(833,31133566489221897969254408),(835,1724939137335443543),(836,3481959),(838,1540300898462031959),(840,130307430326404),(845,657604719426961424),(847,69827108929583),(848,1860053722890649650),(849,140754468692184),(850,169331434889252),(853,3121529),(854,1139534415280095380),(858,558501885641138217),(859,180326417072145),(860,3416445),(861,1117012568181407864),(862,13209409044479287418887),(863,436899746759098376),(864,262474118076930293647676858374),(865,43985028694024),(866,136901480063140),(867,123709958054071),(870,1909596069181636702),(874,138001058799764),(878,77075810226508334890238102),(883,1819524075560099884),(887,139103053307932),(891,7220787912409933663545093641322532),(897,1612380483202375750),(901,945892588104301574292467490895),(903,140754468700333),(905,1121500773102297223),(907,1035926876180766772),(908,63477573697282991894208362588389130244),(909,136904097587350),(911,140204712976574),(913,1139547610023649464),(915,1148541614803321039),(917,14093884498193632993367),(919,100617462030469),(920,1837528577726980174),(922,1035946675980648595),(924,76170591772475986719899784),(928,12080873597),(934,1612356293946564646),(939,9445746397716005191887),(945,193522435891277),(949,13134545706772720951337),(955,7139717697535322627802981325979692),(959,140754468831389),(960,193528878342238),(961,113949375732655659655233606),(962,101167217918085),(963,1585335794821480477),(964,15385147566807594008612),(965,1116972980930379896),(966,436899746759081992),(967,140754200223928),(972,14647106637931078631428),(979,1612345298024652847),(985,1819524075560099869),(990,1139534413065117822),(995,123625283092460846325055492),(997,15237452008780970213426),(999,14093884498192559104071),(1003,1540287703718486098),(1004,1031425482020004013),(1005,2891798),(1006,115465033918169381509677135),(1007,828761848849604741),(1008,855785096552554646),(1009,1148554809278398648),(1010,1720444885033271358),(1011,1720444882952806462),(1012,51682885550102),(1013,423386198426435592),(1014,9408812373322977894598),(1015,3383639),(1016,140754603188453),(1017,3383607),(1018,279253416017051656),(1019,34088551882774),(1020,4612235516962065334364),(1021,4612235513113774637133),(1022,2629913),(1023,18791194679),(1024,1153061708313116883),(1025,262474420308376188456381071364),(1026,6308945939),(1027,436886548726816776),(1028,12655038443398636167190),(1029,1013432525396541492),(1030,140202833838225),(1031,138003475005588),(1032,9445872506202152960148),(1033,1396149973036736534),(1034,140204713017569),(1035,3383679),(1036,139650057355293),(1037,1612349146651205702),(1038,3137657),(1039,140203706269883),(1040,140754603188444),(1041,3579091739247999860758),(1042,4686022494356415168604),(1043,210562987049040),(1044,470472832268456805746699124823),(1045,1148519072331514006),(1046,1148519072331612310),(1047,3514721),(1048,1013428677844287638),(1049,8377207150223629689048501349703702),(1050,140754468380829),(1051,140754603188460),(1052,1720444884831944759),(1053,3137857),(1054,140204712927452),(1055,1148548761964495031),(1056,169328482099236),(1057,140754468774108),(1058,140203236532407),(1059,32039854985043497118449708),(1060,9408839381174900383916),(1061,12349513875),(1062,66524144902180),(1063,120960776331412),(1064,436900846270709768),(1065,1603450798913003525),(1066,93695846661227923003334678),(1067,139102717714579),(1068,126039962567322489535766569),(1069,140754468700365),(1070,140754468577437),(1071,7748648029807154386458399899836438),(1072,101167217918109),(1073,7010591510958125162646),(1074,990879889489010821),(1075,3449209),(1076,8120680496),(1077,3383655),(1078,2941285),(1079,1720444883154198590),(1080,950360688727212182),(1081,77380587521269540660576461),(1082,17114833121),(1083,115465033918152339079282710),(1084,1265541735216627734),(1085,55617229331862682975256628),(1086,279249567927812104),(1087,33551602663466231273193518),(1088,10367642182659047350294),(1089,1477236207812411397),(1090,436900846270726152),(1091,1153061709319880926),(1092,122106193799066101792186397),(1093,1121496924677243028),(1094,3449129),(1095,123155772080181),(1096,9445881522749135315064),(1097,12618144956902162448454),(1098,139102919516317),(1099,175930383720496),(1100,13691822245),(1101,1396149973036736550),(1102,1148557005415039030),(1103,4686022487209388245054),(1104,101167352160404),(1105,13208332683068834242601),(1106,77380587534779237883355304),(1107,3579091739247999860806),(1108,1711437685778645084),(1109,1396185707164639270),(1110,1148555905367113890),(1111,1153060607593136290),(1112,139648446742653),(1113,3514697),(1114,3407880),(1115,31133566403654604560826376),(1116,180325276237865),(1117,18791718920),(1118,218254266122244),(1119,2293801),(1120,3407913),(1121,549700692145365843807141281937),(1122,180324605132841),(1123,115457101795687044351639596),(1124,2293911),(1125,14020088513049064480837),(1126,101167352160420),(1127,1387164214124494853),(1128,141303955308668),(1129,2695176),(1130,1148538865957093533),(1131,2293897),(1132,7674638254518985392264),(1133,10920936392636995239944),(1134,139104932864184),(1135,43985162911752),(1136,279249567927681041),(1137,11275468809),(1138,154487894016080),(1139,53332488617992),(1140,1121500773102297238),(1141,1720444882952634419),(1142,136903963369620),(1143,12349513891),(1144,4685936917164583174191),(1145,27649032200),(1146,3481897),(1147,208924121587804),(1148,1148555359906676919),(1149,1950114167545806889),(1150,1148557009174143198),(1151,140203706245310),(1152,1026939476390346884),(1153,2629654),(1154,4161142806),(1155,626473526762809314453939830934),(1156,2293765),(1157,990887036314615953),(1158,92369446740008),(1159,18790817814),(1160,136901480063124),(1161,3375112),(1162,628928550730809078143806513190),(1163,138550679355445),(1164,120957017759891),(1165,62870636653085369849487502),(1166,3579091736498750930966),(1167,7674624745369370738828),(1168,12101501013750364815428),(1169,1144002826575265808),(1170,1333121018595975206),(1171,9371909852130196578344),(1172,137454121574547),(1173,801727055402270867),(1174,141304223744096),(1175,1720444885033271351),(1176,2891784),(1177,122602056810537),(1178,138550545121309),(1179,138550545973300),(1180,1071983720074371111),(1181,990912325283455124),(1182,122060287959190),(1183,7305658333200229924999),(1184,218256749289476),(1185,162730942472230),(1186,15237506057473788264470),(1187,140754200305848),(1188,136904298913976),(1189,936844940499099784),(1190,1724939137335443526),(1191,8302007728900404797638),(1192,1013430327178879174),(1193,1121495819527831593),(1194,38387490413869084560539692),(1195,60150848751903525773131908),(1196,8117346605888185802900),(1197,139104060407987),(1198,1612345297018077222),(1199,569516195697485668369336287366),(1200,1612420065150943270),(1201,2924552),(1202,633901773896041289189075361833),(1203,9445746397715736682656),(1204,9445746394417134698656),(1205,9445746394417134690464),(1206,7748727289405614060789395989651518),(1207,828762948695810071),(1208,8781474434586324025489),(1209,544992186069606422),(1210,1612398074918617126),(1211,572025880273731646),(1212,123709958054038),(1213,13135072653769861390372),(1214,140754468946149),(1215,9408852906269715513494),(1217,1540298698834763798),(1218,16912310325),(1219,9335079443514820132892),(1220,1612349146651205670),(1221,9408852906269715611798),(1222,828762940978290711),(1223,77075810226509984157679766),(1224,8117310574342186369157),(1225,1612345298226036774),(1226,1612345298226176038),(1227,140754468692125),(1228,1720444885033402430),(1229,100066028134454),(1230,138550680191030),(1231,9445881505702812680354),(1232,138553901416550),(1233,1585447395251576900),(1234,9371770231199187894398),(1235,1130522268155822230),(1236,140754468774075),(1237,1612345298024800335),(1238,7748194937404919201578057411706924),(1239,29058850871),(1241,170428463505427),(1242,8412548563055132721192),(1243,1477240606530576454),(1244,1117015317564457080),(1245,25300754487),(1246,53332622835720),(1247,9445872497402972569762),(1248,1148536666665402566),(1250,13208332681418425950249),(1251,1216014784571498502),(1252,14610393321811267543116),(1253,990910679371653277),(1254,1139529467074879645),(1255,62870636594536924620849285),(1256,14094708658021262041135),(1257,999917328869679127),(1258,17114832989),(1259,136351858475049),(1260,76774722469722402436710526),(1261,13023973324872827199510),(1262,99515802632220),(1263,8412706204990445977757),(1264,208915598762076),(1265,136349911851128),(1266,1117010915222388856),(1267,1720444884831576111),(1268,1720444882952527919),(1269,1116992224665829524),(1270,1153061709319749815),(1271,140204712902839),(1272,972895731106496695),(1273,4575283472122610548780),(1274,4575283472122811891761),(1275,139104932790456),(1276,1639378441399271473),(1277,140204713033950),(1278,65289927250955564112724118),(1279,991273),(1280,195720251220004),(1281,140204712902846),(1282,1148557008099434550),(1283,37782842978067640652087342),(1284,1396146124343336982),(1285,15385134053259932745778),(1286,1237113),(1287,1116992224665698341),(1288,1612345298225864751),(1289,18790817797),(1290,544991086826258468),(1291,544994935452770340),(1292,1612345298024915023),(1293,2302073),(1294,8120352776),(1295,1603340847884836932),(1296,119696643221691613122904093),(1297,1153060608667254963),(1298,153943708860468),(1299,210015244607582),(1300,210015244501051),(1301,8376949634211168329559221912117289),(1302,8120508438),(1303,1612345298225651719),(1304,120960709066900),(1305,14094897809210108289103),(1306,990910127669485637),(1307,1477234009393643528),(1308,108312969494662),(1309,7181484132),(1310,8486475169637499846790),(1311,66526963810396),(1312,1153058408301519029),(1313,1026940575633997924),(1314,1148555359436914878),(1315,8120885303),(1316,188022327394323),(1317,9297974246605583335548),(1318,1265537886321950728),(1319,26391030824968),(1320,3088713),(1321,990910128676315293),(1322,9445872513896452309154),(1323,968378385771675814),(1324,991240),(1325,14093884496543492988990),(1326,195720251220036),(1327,8412697201091672653972),(1328,76170591758970140002320532),(1329,140204712927439),(1330,544996034964398118),(1331,8412706209390170570900),(1332,188023401275411),(1333,108313439436965),(1334,932341890627543180),(1335,127008023109777),(1336,17114833116),(1337,32947139744651717431099436),(1338,33551602663459632861003820),(1339,23689609224),(1340,77380661434355418943291554),(1341,2941239),(1342,175930383663151),(1343,17114833069),(1344,981902380337037398),(1345,74959341374829862012354568),(1346,2555893127110045134517148888711244),(1347,9408654726442077364369),(1348,1612349146651181143),(1349,38387896273771052065603622),(1350,14942434715138039472204),(1351,855785096552456327),(1352,896315842521899142),(1353,633901773822614611312606175319),(1354,69823657410009289765077124),(1355,2941209),(1356,1720444885033402462),(1357,53332622835753),(1358,8117490718327281189009),(1359,140754603188429),(1360,62870636653085369849487496),(1361,936844940499099788),(1362,66526963794000),(1363,77380661434362016549945506),(1364,4665486585927598045061330173493350),(1365,120960977502356),(1366,1148540514217672758),(1367,13209309965288424849455),(1368,3375225),(1369,1603350193599430733),(1370,118761685827734),(1371,1261129955883491399),(1372,999917878962176071),(1373,815243901531111464),(1374,1612349146651205719),(1375,9445881522747793203300),(1376,120960776290373),(1377,1765480330611507246),(1378,123709823836308),(1379,140754468831457),(1380,633900261816956552704962044024),(1381,972895730301067399),(1382,828762948495548566),(1383,1603340847884836900),(1384,563003285842878486),(1385,572025880273862718),(1386,153937466810376),(1387,1540278906820018231),(1388,2924665),(1389,1148557008368713906),(1390,115457101791187840623108118),(1391,120960776290437),(1392,136901278089268),(1393,12655038445049581330454),(1394,140754602934447),(1395,8302034753247350751377),(1396,10846928735012546469897),(1397,9335065933273747423377),(1398,8301967182757513920662),(1399,1153061709118496990),(1400,66525151657992),(1401,1153061707440578750),(1402,1540282755446358035),(1403,1153061708313141438),(1404,140754602811582),(1405,139105000063133),(1406,544996034964373574),(1407,972895731106570390),(1408,38085074460002242498510924),(1409,1121520016703504534),(1410,1148557009912316094),(1411,1873523836016951304),(1412,118761350340756),(1413,197367035363369),(1414,1720444884832075831),(1415,34088082022438),(1416,1135026966690889852),(1417,999917878962176135),(1418,8191327264457945694343),(1419,999917878962151559),(1420,136904097587335),(1421,7969961829221199323271),(1422,999917328870719623),(1423,1035947774888738918),(1424,9445881507354093748381),(1425,140204713124047),(1426,9445746396616225063007),(1427,9445746396616225063119),(1428,1540287703248683030),(1429,139104127328388),(1430,18790662161),(1431,8191322758109539254407),(1432,3506297),(1433,77380661308244735987212496),(1434,120960775782547),(1435,1396185709312139317),(1436,9445881507353825247377),(1437,999919528296767623),(1438,4685968444013859700798),(1439,7563957791726800871560),(1440,136354878750761),(1441,69521425955105635693084806),(1442,824256599484973119),(1443,999919528296767638),(1444,1148518522240155798),(1445,1148533915738488982),(1446,981897982156111924),(1447,139103590686940),(1448,140204712960220),(1449,1648386740299874343),(1450,121504155836510),(1451,126457663250599),(1452,1333088032106094600),(1453,1139534415280095428),(1454,1040432131384615062),(1455,828761848916811924),(1456,140200551743650),(1457,56631157776439),(1458,139104932896988),(1459,886453927976544622506294968326),(1460,886453927976544622506294968343),(1461,1860038328989499447),(1462,115465033918153988346667030),(1463,991254),(1464,1008906931979452512),(1465,100617462030484),(1466,18790817809),(1467,66526963793937),(1468,1139532215585505332),(1469,9408852905719624155286),(1470,9445746397714998100125),(1471,222108462784558),(1472,1720444884026613847),(1473,314468810017979606455237853228),(1474,8412539539365485903972),(1475,193520556818509),(1476,6198813155830516449320),(1477,32038674249289996760563716),(1478,1477225213166403592),(1479,8412679160296561352741),(1480,262460819745340580137078677510),(1481,1008926177124515936),(1482,1603338098971279396),(1483,1648378493358686257),(1484,990907379897245829),(1485,140754468946077),(1486,224857241853998),(1487,10920927384338698674184),(1488,1040453574143393927),(1489,1153061707239112815),(1490,4685936921012873895977),(1491,1121522765952377038),(1492,824256600089084054),(1493,10920936392637465042952),(1494,38085074460002242699837516),(1495,102266461036706),(1496,783720904035377307),(1497,15237582618667923464254),(1498,8117351107838344331409),(1499,454892702644117512),(1500,125906363785385),(1501,4612163449471147540526),(1502,119688342114800850189107244),(1503,105015642783906),(1504,855784546461073431),(1505,886453927976558133305177079814),(1506,1153061709319970869),(1507,10847144917140509089798),(1508,1477231810236170308),(1509,860288146289795234),(1510,1477231810236153864),(1511,9445746397716005118112),(1512,9335065933273747808416),(1513,1116993323036344440),(1514,136349106503689),(1515,2150190460838878828985154185560103),(1516,1117016417612955768),(1517,1139534415548506272),(1518,1148554259388268664),(1519,1720444885033271343),(1520,1130507972356915350),(1521,4543804492290948150315415152771076),(1522,9445872500154973225117),(1523,9408956494009484279928),(1524,9445746396616225038496),(1525,7674777876553801015432),(1526,38387305766259069710024708),(1527,1157564209099161720),(1528,9445881522747390787746),(1529,1477234008789229576),(1530,77380587498733948122742934),(1531,16710942820),(1532,1148522920018280610),(1533,1148557009844887672),(1534,945824577910272770929064509484),(1535,67102135271651103980306574),(1536,9445746396616225063069),(1537,136349911810101),(1538,26391030824977),(1539,3910948459696651026436),(1540,9408843893572164190248),(1541,9408875428115539132518),(1543,140754468700283),(1544,1040432131183337622),(1545,16980418785),(1546,1837536825003573292),(1547,1148557008704028726),(1548,140754468757724),(1549,1139547060535492704),(1550,1139532215585407016),(1551,1139534415682830481),(1552,237509343453278),(1553,990910678431998085),(1554,6936898553258963083103956265173001),(1555,101167352012950),(1556,1139547059999326328),(1557,100066027552821),(1558,139103053660188),(1559,106394844211610677685182492),(1560,222108462727197),(1561,13134536697922050924549),(1562,175926021578769),(1563,125908712800453),(1564,6641535013599545688116),(1565,139103120875677),(1566,549702807839382182799021940878),(1567,8702099609524424129345904214867972),(1568,68916446482411162749247630),(1569,1540282755714834454),(1570,1540300897656692758),(1571,7674566190327542120583),(1572,76472970819351584364396676),(1573,139102919524548),(1574,1035907085978312785),(1575,1153061709319962744),(1576,137452779569315),(1577,77380587633862830148223186)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733144,get4 s2733144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b824c0c45515c9 0x80410485090706 0x270e4ff87529363 0x30360aa82cf0905) (w 0x21ac1e1896f1329 0x1f5a4b7c2e10fde 0x291c3b74c558722 0x13bc3908a7f14f2)) (q (w 0x101420b8b9298af 0x20442698a6698b3 0x15142b048118d46 0x2af43e14c5b881a) (w 0x2ebc28484a509ba 0x134c1c284670a8e 0x1a9c4358c5b08fa 0x103443a87b90a5e))) (q (q (w 0x4dc01486ec98bb 0x1acc2e5844517a2 0x298e2068a630a5e 0x31262068adf1891) (w 0x5dc1adc0db06b5 0x5dc170835a98bf 0x251414e8ba286b7 0x2e8e06d86a70242)) (q (w 0x2d6a630c0bb019d 0x2b1c2b086910a36 0x146c2324c63819a 0x13fc624846908e6) (w 0x1196563840d09a6 0xdfc59344ff87ba 0x20462068811164f 0x1f5a624c40d18c5)))) (q (q (q (w 0x11a45ad8421071e 0x22e418283710592 0x17042e387ef0c5e 0x2fdc170806d01ee) (w 0x2d6e3a383dd081a 0x28aa631c3250589 0x14bc353886b12ba 0xf0a4aec17705c2)) (q (w 0x1a9c5d187ef0842 0x26045fc4a2b81b6 0x108c62a498195f2 0xe3426686970bda) (w 0x265455e817b0c0e 0x2a9a5d1c4750e96 0x2e8a553c58115ca 0x1aa433d85671146))) (q (q (w 0x20bc353886b0fde 0x302a451c52d0d62 0xacc58f4ba388aa 0x29c4572840514aa) (w 0x2a7c2a187291746 0x13a417a84f48567 0x228c159c2b315de 0x29c217ac543076a)) (q (w 0x2afc57c8a43080a 0x2a9a17aca9f05ea 0x29fc2a18a79155a 0x13d426e8abc89eb) (w 0x27b422a8c5089eb 0x2a7c2a184f50e2a 0x21ac293851505ea 0xed4159852d0d4e))))) (q (q (q (q (w 0xda452142b38a86 0x29fc1ef82b10d46 0xbd415987250ee2 0x149c1da8a9f0a2a) (w 0xbd61468b908567 0x12342584369945e 0x9fc3a445158a4e 0x106c42c48a3846e)) (q (w 0x14b414786a90dfe 0x2a9e0f3884694f3 0x228c11b827f14f1 0x9c412f45158a2a) (w 0x5bc06887e7053a 0x86c4b987d70ee2 0x1fbc11b852712ba 0x1a9c40b87470852))) (q (q (w 0x9fc3d747e78a5a 0x14543d087b90fce 0x30c228ac2b3046e 0x17dc38789bf03b6) (w 0xdcc1f783f30fcf 0x228e230845f170e 0x25761ba83f708c5 0xa8c4dfc203057d)) (q (w 0x2222556cc3114f3 0x231a444c6110bee 0x26b41c8853f0fae 0x2440578055040e) (w 0x4cc45781db0422 0xfbc36c88890de6 0x2e1c1b8837306f6 0x1fbc2f4846108be)))) (q (q (q (w 0x10a451487610e22 0x1a9c40b86b1105e 0x1cf43b4852d0d66 0xdcc1f787e69113) (w 0x18444ae846108be 0x1d4c49386f10fcf 0x20bc1da870d0e96 0x20d44ff852d0d62)) (q (w 0x222615985151112 0x2d6255fc065040d 0x27fc3a24b5980d6 0xc244fa81a49747) (w 0x169c0aa8065090a 0x1762fb82cb00ba 0x1f9a444c8891745 0x1bf429886b1105e))) (q (q (w 0x1d743dc88350852 0x22243d087b10e4a 0xc7a159c2b30a2a 0xa9c4df4515900a) (w 0x22260b78be08fcf 0x1c224dfc2e11189 0x133c41b89f5851e 0x20bc2fa88430836)) (q (w 0x210c1f7852d0d62 0x108c1ba884697f3 0xa24417845f08c6 0x1f3429886b10526) (w 0xd1c0b381c303b6 0x1c2423e87690752 0x20dc28c851d0e76 0xfbc267897d1352)))))) (q (q (q (q (q (w 0x210c20b84050836 0x10a451f483797f2 0xacc42183ef106e 0x1fc63f882b2906f) (w 0x9825fcc2110385 0xa74152876f16e2 0x26c40cf816f057e 0x1acc279861f0bd2)) (q (w 0x5a40b385310386 0x223c3ad83a9029e 0x146428e841b18b2 0x1eb44be89a91086) (w 0x20dc39087450fe2 0x1c420b4c2b3099e 0x309407b42b391de 0x249c5c384610753))) (q (q (w 0x1d2c1da85870ea6 0x1a9c3f786b30b96 0x11640b486b1105e 0x75408a41698a5a) (w 0x17c41fe41d593be 0x1fbc38584608be3 0x289c3e6470b902e 0x5a64ff81688fe3)) (q (w 0x224a41bc37308c1 0x28cc1a486cb0c9e 0x223e03e82d89087 0x13924d4c33508c5) (w 0x188a272c56d03d6 0x2b0418249b18b36 0x2b063eb82e1071e 0xb842888b690785)))) (q (q (q (w 0x188431e4c0b8fae 0x1f5c60583910bae 0x18e2310c86b0fde 0x14341c885d90c2a) (w 0x21ac3f787d71816 0x30c2286c817144e 0x1c7c3dd463d93d2 0x3743cc471f8f9a)) (q (w 0x12dc55e87ba8f33 0x17b40f38ac2984b 0x2b0e6128abd132a 0x30962a1858712f9) (w 0xc1c180802105a1 0x2b0c4ae86f498a3 0x27b43b887731736 0x27b62a1858715de))) (q (q (w 0xcc462886250cad 0x1ac44598aa50602 0x14f45614c658a52 0x22cc353886b05c2) (w 0xb84515453d8d62 0x2fc62c38bf098cf 0xede28883b70921 0x1882634c3a71769)) (q (w 0x5a40cc854f051e 0x117c23086a7148e 0x188629886b1105e 0x1ac441789d508bd) (w 0x55c6194c6b8a62 0x2e1c2864c3381ee 0x14c435386b1105e 0x31ac31087690332))))) (q (q (q (q (w 0xea2310ca4702d2 0x1a9c3f786b30b96 0x1ac44178b8708c2 0x31b63e183a98a62) (w 0x9fc31087bb18d6 0x7c3528b688c43 0x2dbc07b83bb0986 0x21ac35985b50b96)) (q (w 0xeee2ee852f0d4e 0x10845238b5113d9 0x188421184270852 0x1ac441786a710d6) (w 0x1252352c3ef0a62 0xc421dbc3b716a6 0x118c1ba83bb8776 0x291c0b481990d4a))) (q (q (w 0x20bc3108423084e 0x291c50285310d62 0x3192352c6210842 0x109c21482e10a7a) (w 0x1f34298827f0846 0xeec1ba86210852 0x5a40cc86a50f9a 0x108c2138429148e)) (q (w 0x27bc3b443bb8c42 0x108452383bb0eaa 0x1f0a1ddc6210852 0x10a41dd877313de) (w 0x291c13f86210842 0x291c286877c8777 0x1a9c358882f170e 0x5a40cc8c6b0a62)))) (q (q (q (w 0x158427e85628a7b 0x2334477815d120e 0x34429e84fd84c6 0x20bc22f8b6f07de) (w 0xeec0b485310d62 0x309427a87708a7b 0x1a9c4358587153e 0x13d652387150a62)) (q (w 0x23bc0ae88c90db9 0x1886131822b119a 0x14c435985cb09ea 0x269227ac1690776) (w 0x2efc54746a581c6 0x3140ae831b0dbb 0x105c5b988cd08fa 0x1cbc35284fd080a))) (q (q (w 0x13d439d877d04c6 0x291c0b4853d0852 0x291c44e44f58776 0x1dd41d444fd89ea) (w 0xea652384fd0efa 0x13d43b98c170ef9 0xea652383a90852 0x2dbc0688b5d18d9)) (q (w 0x1a9c40b8a710fe2 0x1ac4417845f07de 0x172c31044fd8a62 0x13f229ec5310d66) (w 0x5a41dd83a909ea 0x1f0c3528b5c89fb 0x1cbc27e84290a7a 0x13d41dd81690752))))))) (q (q (q (q (q (q (w 0xea62028b4c82d3 0x2efc4318a8f1709 0xeee131870f115e 0x2b1a27ac26f1149) (w 0x5a45d144fd8b2a 0x18862d38c308a7b 0x10345a785270961 0x4dc237489d8a7a)) (q (w 0x23561cd88d488df 0x25ca477c0e904c1 0x31724d2cabd0ad6 0x26924f6c59514c6) (w 0x27be23a82e116d2 0x3162502c59518b5 0x24b43d6882118ae 0x217c090492d82d2))) (q (q (w 0x1acc30780db054a 0xbd242fc6a7102e 0xa844c4881b05ce 0xda41e14b4f854e) (w 0x1a9c43587ef091e 0x218c0628b5e86d3 0x1cbc5478b710cce 0x2f8c37d486384c6)) (q (w 0xa442986e1051e 0x172c5348abd09c2 0x1aa433d86b30b6a 0x14c4353886b0fde) (w 0x28bc06a8b8a90a7 0x28a443b84e1051a 0x205c43587ef0ae6 0x16d447588cf0d4e)))) (q (q (q (w 0x21de35388170d66 0x218a429c16910a5 0x214a431c7211796 0x218c3ad828f185e) (w 0x24b42b3885f0ede 0x1ac441781690f42 0x319c39d48538a62 0x2274429859513da)) (q (w 0x1ef438a48cf8a62 0x165453188cf18ba 0x2fb238ac89d10a6 0xefe1df8393051a) (w 0xb9c1df80d5180d 0x289c5a78369092a 0x1a9c40b886b0fde 0xa8423a853110be))) (q (q (w 0x15ac55e4369854e 0xefc6198368877f 0x1aa433d86b30b96 0x11d429886a710d6) (w 0x205c513887686d3 0xee45b743bf8d4e 0x1bdc29c82390a2e 0xafc50882870ac2)) (q (w 0x1aa433d86b30c3e 0x11d429886a710d6 0x14c41df842f085a 0x8e61b48595081a) (w 0x26944f78a2f0325 0x18c441419394d2 0x664170819306d3 0x1fbc35888b310d6))))) (q (q (q (q (w 0x1b620c9c5310d4e 0x2ecc2108c1f0052 0xab40a786f68773 0x1b4c36d82bf0512) (w 0x1aa433d86b30c3e 0x10b460f80290a62 0x2ecc27084df0842 0x172c1dc8835157a)) (q (w 0x10342ca886b0d66 0x8e40c984750d4e 0x1c54298885f0332 0x16ba0c9c89d10a6) (w 0x21ac60585d7051a 0x8e629886a70fde 0x251424b80d905e9 0x21ac17082390ad6))) (q (q (w 0x1ec429886a710be 0xeea11cc2a70542 0x290a17ac7250e5e 0x4d45be8a0517b6) (w 0xa3c5d986fd0842 0x1dc417a875d0472 0x165438a885f0326 0x14c43538853081a)) (q (w 0xf0a0c9c89d0332 0x2bd211cc0d905ce 0x29a40d342e78726 0x1b7432441a785c2) (w 0x2514126849685eb 0x218c3b7424d90d6 0x25142b583c28773 0x14c435381210fde)))) (q (q (q (w 0x18c18243bb81b6 0x2c04331859f059a 0xe4425b83570866 0x1af456b89450786) (w 0x29a4170886b01b6 0x12ac0c942cd8fde 0x20f43e14193913a 0x64c0b487a3081a)) (q (w 0x1541c5820c877f 0x22bc01480f30dca 0x165420681350e52 0x134c5028b1e8867) (w 0x10cc0688be108ce 0x22bc5ed8183056a 0x4d420687290b2a 0x2cdc3b9828f0dfe))) (q (q (w 0x1acc2e583bf0c1e 0x22740b487a30a52 0x4dc10641838326 0x3d437280550716) (w 0x1ca42ca88af165a 0x1b7432f420d881a 0x2d7c15680c502ba 0x1dcc3978263159a)) (q (w 0x83439480d101b6 0x1acc2e581830ebe 0x64c3d1889d0a52 0x64e13f818382d2) (w 0x14ac29e89bb0771 0x13d20b4c19302d2 0x165420685270492 0x1582106c19302d2)))))) (q (q (q (q (q (w 0x29ac4f542ad8b2a 0x149c156851b0762 0x5a420685950e1e 0x27fc38643b98326) (w 0x127c17782c2877f 0x159460c854509a6 0x22bc276818f0ac2 0x3341068559077e)) (q (w 0x60c2ca83b9018a 0x64e0b48193081a 0x23ba106c9090b4d 0x12940c142ef8322) (w 0x98c2d541838326 0x304c0b441938312 0x150c4b241698306 0x1efc3b285b30fa6))) (q (q (w 0x5a43d487b50e9e 0x1efc2d98bee8307 0x22421dcc7a90e9e 0xd6c39e43bf82d2) (w 0xd6c3a244338ebe 0x2f140c1449f8f46 0x1d244938b628307 0x24540a244f5876a)) (q (w 0x51612481770b66 0x5143e180db0c11 0x60c0a2c49f09ea 0xee42c281448307) (w 0x51621981690306 0x60e3f7886b034d 0x118402d80630cd6 0x1de20d3c2e1110a)))) (q (q (q (w 0x5145e28169077e 0x82c2d285f88773 0xa342618c14877f 0xeac1648a1f01e2) (w 0x3152219c4751866 0xa3c36585f10c9e 0x14d4414829d0ae2 0x146c28e85390866)) (q (w 0x19e422f83ef0ac2 0xdd428685c10cd6 0x1d4c23a81a706e6 0x1d2c3a3873f124e) (w 0xed42a7874f0e92 0x1ad43b8443382d2 0x13d62a786b4893f 0x9c039818d17e9))) (q (q (w 0xad404882111296 0x143620d8133115e 0x344371828f0dfa 0x22143f5837106f6) (w 0x13d439287b90852 0x153c170806d093e 0x127c35a87ae893f 0x2ca2219c54f0866)) (q (w 0x170433d87ef12f6 0x2dc406480f50b86 0x22bc15a8bf501a2 0x1a0c0b781530e42) (w 0x1b414786fb0836 0x1e8c3d087450ede 0xee60a283b90866 0x16443da86b50e9d))))) (q (q (q (q (w 0x10ce1dc81690a9e 0xee421985910f51 0x2c8c1d443b982d2 0xea62c88a9f1042) (w 0xa84103861112a9 0x2ecc47a8677157a 0x17042e385cb10d6 0x1434379843381ee)) (q (w 0xdd41bd80d10db2 0x10a444287eb06e2 0x1d942c883a90ed2 0x1cf4036871102d2) (w 0x1d743ad87170eaa 0x5160a283b90ebe 0x104c104806b160d 0x16543da86e902a6))) (q (q (w 0x5a427f874e8753 0x104c45a43b98b2a 0x127e036859516b6 0x22bc10084dd12e1) (w 0x1a140b781a5157a 0x104c34183a90bc2 0x1ccc3da877902a6 0xee4036835b093e)) (q (w 0x51420681690b2a 0xee62c984fe8753 0x5140b483a90f7e 0xe145928ac08753) (w 0x171c5a687ef0c5e 0x1b407b8b270b82 0x1cf42c983dd0d46 0x10341d487650ebe)))) (q (q (q (w 0x313a0a2c169028a 0x303438c43a982d2 0x170433d87ef102e 0x1fac06a80f70b86) (w 0x2a4c3e9888506ea 0x1b462f877917f6 0x1f143da874f08ea 0x104e17081690f52)) (q (w 0xaf224fc1f90ea5 0x1e0445242bd81b6 0x994115896f0cd6 0x127c21482bd0e7e) (w 0xaf617087450e8e 0x5bc07a8a971329 0x2efc15b825901a2 0x127e115870f115e))) (q (q (w 0x8ac24f83a50481 0x13d61328a41093f 0x1b40fc877d0e76 0x1bd20fcc2e118be) (w 0x22141ba8c5f0866 0x10ce03682e10852 0x9945208c27093d 0x10a43f580d10866)) (q (w 0x51441a82e103f2 0x13d43b741f980da 0x317c03681f90e42 0x51420982bd05c2) (w 0x22841d288ae83f3 0x10a43f580d1056e 0x994520819d0f72 0x7e43d087250ee2)))))))) (q (q (q (q (q (q (q (w 0x104c15e806d18be 0x2b020fcc2e1028a 0x17042e387ef0c5e 0x1b407b85cb1842) (w 0x1d3c3e9842907be 0xed42c885870f52 0x2db20fcc16903f2 0x1f0c2e08ae3102e)) (q (w 0x1efc06d84f101ea 0xdcc4d642b782d2 0x81c3f38611057b 0x205c47a861d0cee) (w 0x171c2e485cb06ea 0x10a407b89bd0b82 0xadc3b9819d0f86 0x1bfc3d187af0f76))) (q (q (w 0x5a43df806d106a 0x16440fc81450e92 0x6760b481f90f7e 0x36c0de8ae31305) (w 0x312440841bd8852 0x6740a284b107ba 0x11820a2c19d0b2a 0x5120cec06b0bc6)) (q (w 0x303c41c41f984fe 0x10a4451866b102e 0x2ab4437805c856f 0x19ec40b862d01ba) (w 0x19bc4ed861f0bd2 0xd1c33b866d0cd6 0xadc1f78c2908be 0x1ccc3e2854f054a)))) (q (q (q (w 0x10a40b488350e0a 0x13b461488ae80bb 0x3d206ec73309d6 0x145461842b79102) (w 0x19dc30f85cb0fce 0x304445783ef08be 0x1b415b80d101b2 0x10a402e87790456)) (q (w 0x1f1424683a90fa6 0x1c143a787b50e66 0x5140fc8169106a 0x67202ec1690f52) (w 0x26b20cec20906f6 0x9fa0fcc8c70a7e 0x104e0a283a9846e 0x4cc3748a0f0339))) (q (q (w 0x1d3c20d80cb03aa 0x7e2219c42902d2 0x7e630f88170fce 0x19dc33582cb05ba) (w 0x10a42308851110a 0x19dc0fc866a893f 0x12c63f38c3083f3 0x118430882030579)) (q (w 0x20bc0d2820712ba 0x186c30e8817111a 0x17dc25842bd8c2e 0xdcc1ba81f90c22) (w 0x7e61498429093e 0x1fbc40b8155187d 0x10a430b861d057a 0xadc06a81f900da))))) (q (q (q (q (w 0x1234219870500da 0x1d3c3da87c5028a 0x104c3b281690fa6 0x5a43d4805d0b0e) (w 0x1cfa02ec1450946 0x5120fcc753054a 0x14040ff42b78946 0x9bc0fe818f177e)) (q (w 0xed456388a51832 0x9fc457870f01ba 0x5a415b8733028a 0x1742ca805d081a) (w 0x1d2c250802481bb 0x1f2414887610326 0x29720a2c7bb0e3e 0x1c0451d8193946a))) (q (q (w 0x278414b876107de 0x13a447e87c90522 0x1ae43e6843f0f76 0x7f629886a90cf6) (w 0x7f43d282b90289 0x1f143ba87970f9a 0x14aa0a2c7bb0946 0xf1443841fd8d56)) (q (w 0xaf6076877484ff 0x1f644c743c58f2e 0x13642af44138e5a 0x97c1ea82b10aee) (w 0x124c16d816f04fe 0x14b4353886b0922 0x104c3b089850a86 0x1f3425c84b70e5a)))) (q (q (q (w 0x1d2c11d882a84ff 0x285c353815310d6 0x104e3ba84b50a5e 0x8ac12e816f14c9) (w 0x9fc3d884130ec2 0x5143ba84b7078a 0x27f213fc7970f9a 0x124424982db02de)) (q (w 0x12dc29686a710d6 0x1dd413f80ed0972 0x1e3a13fc1450f2e 0x18621e2c7cd0b16) (w 0xf143e2441389f2 0x1a0213fc79704fe 0x2b6c500821d11f6 0x1d2c3d882c702a6))) (q (q (w 0x2614132876104ce 0x9943b083990952 0xf16148876084cf 0x19ec52e82c914a6) (w 0x3d2219c52d0d52 0x59c03682b11782 0x98c06582450e96 0x5bc4c287610456)) (q (w 0x1c0421987b10926 0x21ac47b83ef07f2 0x1aa435385cb0d72 0x1cb43e4852d0d66) (w 0x99c3e284b9096e 0x1e5c3e6848d04fe 0x1ec2219c1450eea 0xbe42c38a1f12fa)))))) (q (q (q (q (q (w 0x150c25a89d5154a 0x12dc24886a90cf6 0x14b4353886b0972 0x123413384330f8a) (w 0x9fc3ba87970f9a 0x3c31f4267828a 0x2d1c2b08411002a 0xbe621f85430742)) (q (w 0xb6c0b78b4b16f5 0x1a9c43584910926 0x12dc1ed87c50a5e 0xe863d287750972) (w 0x23f42c4836505f1 0x1f1217cc97f087e 0x12e425b826515fa 0xb6c17c87c9078a))) (q (q (w 0x1dd43d283a112fe 0xe641eb83cc85f3 0x99c15e82f88743 0x5143e6879704fe) (w 0x99e17b83d4828b 0x9fe25c84b70921 0xb6c13f84a50f75 0x8ec130852307aa)) (q (w 0x12ec2b7829d10d6 0x1fc40768421096e 0x159c29686a7102e 0x8ec4ff874a8477) (w 0x8ee3ba81450f2e 0x1f141cc83d913e1 0x1084076871a84ff 0x12dc4a68a26857b)))) (q (q (q (w 0x128c3dd42f98972 0xb6c15e82f9078b 0x280213fc7c504fe 0x12dc0a9881b10da) (w 0x51411d827e857b 0x1eaa0a2c7750f2e 0x14441de423b8b2e 0x70a17cc9ab0696)) (q (w 0x5ec5454433842e 0x1a452c44938556 0x2b6450f449f8dbe 0x3d44e983068963) (w 0x1acc35885cb1166 0x100460f849e89b3 0x100635183d702d2 0x127e0a5814d0a49))) (q (q (w 0x1c72275c05104c1 0x126416344ed82d2 0xbda24cc3cd0a4a 0x29da278c35d002a) (w 0x101c46a44f580da 0x3bc07382c089f3 0xa541458b828a1b 0x3d404e84608a2b)) (q (w 0x36c5b585c10cd6 0xc443ed83788a6b 0x8141ac8535084e 0x2b4415f82950516) (w 0x14d606d890301b6 0x14f614a828b0bdd 0x12522a2c3f10621 0x28bc07a803d007e))))) (q (q (q (q (w 0xfe0658ac4807b 0xf322acc81d13a1 0x6a2bbc2c3058a 0x16161f783f914a6) (w 0x10022c4c2ff14b1 0xdec44244018876 0x2ca41f48ac28b57 0x19ec3f7886b1566)) (q (w 0x237c2e185c10696 0x11d424687eb01ea 0x2ecc48945b385c2 0x11245a645c3853a) (w 0x5a43ac45e1889e 0x2b3c0e4819e8bc7 0x19ec35985e902a2 0xe6424f41518d52))) (q (q (w 0x7261988bc8833f 0x23f224fc543033d 0xa9456e4609887e 0x26ac16f83008c33) (w 0x51c267848a8cc7 0xdb42ce414d829a 0x1a2a1b6c12f06ce 0xbdc1d0459d8c62)) (q (w 0x1a0e2108ab88c63 0x160428d84ef04cd 0xd7417b42678afe 0xa9452b86588d17) (w 0x4c006814b002e 0x9120a4c29d0292 0x25e2355c71113ba 0xa5c35546b5887e)))) (q (q (q (w 0x51c009814b0522 0x1af61ff846c8d57 0x10dc31846cb886e 0x3b45a44631863a) (w 0xfe207803e8da7 0x270236ec0ed1185 0xeba37bc2c50586 0xf5c1d5471587b2)) (q (w 0xfe44ee83b08e33 0x1634590471d87de 0x1c961ee87e28e3f 0x75e0eb89590915) (w 0x2872245c40f0761 0x2c4a394c06d01b6 0x1e9c557472d886e 0x22641d7472f88ea))) (q (q (w 0x1a9412e47a79612 0x18c02d81828d4b 0x1ef625787d28307 0x1f661ee85970a6d) (w 0x59c02e82970fa9 0x19243848713177e 0x139c120884b0196 0x317c3be822b04ca)) (q (w 0x1e7c1ee873b05c2 0x1f0a3f1c75307b2 0x1faa3f1c7e30946 0xeba3f8c42705ba) (w 0x941cc816714d6 0x1f0a408c7530f3e 0x2086251881d86b6 0x2044132877d0ea6))))))) (q (q (q (q (q (q (w 0x20463b487e3047a 0x20f63a988210fa5 0x1bb402280490155 0x141401685ad0d4a) (w 0x1c4c14e84a90a06 0x8ac2738a410c92 0x1d4c4a9883d0efa 0x1ef4408884b0fc6)) (q (w 0x1e7a016c7d30ed2 0x1df43d383991042 0x1d4c3ec8265047a 0x1ef43f1802d0f5a) (w 0x5b2016c7d30ed2 0x11611b80310952 0x8f601a848702d9 0x8f41d9840f13e9))) (q (q (w 0x1161ee8237008a 0x106c11ec2910fa9 0x308a243c28f0e12 0x2d9411e4503806a) (w 0x8dc243850302da 0x106c5b245038fa6 0xa3c38482910faa 0x16b402e823c8b5b)) (q (w 0x140c1ec879f008a 0xdcc48e40458fa6 0x21e407a405d884e 0x1c52281c05b02fa) (w 0xc438a45ad8732 0x112352c399006a 0xb63e9802d095e 0x11c41ff840b09e1)))) (q (q (q (w 0x1b446d404588da 0x18c05988bc89e3 0x12ac4e1471580b6 0x39c4ec47a7805a) (w 0x1064203800e8f7b 0x2046175894e8fc7 0x28b2410c3b50049 0x5b241ec75301a2)) (q (w 0x11d450a4851804a 0xed442848538f86 0x28c2428c7a70ea6 0xc44108769090e) (w 0x1e9c3a98851006a 0x20861cc8830890f 0x20f424387ad07ae 0x46c0584487805a))) (q (q (w 0x12943e1411b8156 0x1aa433d848308ea 0x1ee4164814f0a5e 0x20f642987b89063) (w 0xb43d38831090d 0x180e23a86029063 0xa443b480cb1161 0x21464188399075e)) (q (w 0x2c52429c40b17d1 0x2dbc210864901a2 0xa3c3b4845f0016 0x11f429786b1105e) (w 0xfbc20d84170e12 0xebc1d587ad0062 0x21443ea81231896 0xb43d388310732))))) (q (q (q (q (w 0x2d9c2ee87308063 0xbfc17d8aa508c2 0x285c01e8a590c0e 0x172c3e1883d08ea) (w 0x20bc353886b0d66 0x11f63dc852f0d62 0x88c14888bd0cb5 0x2d743b488190286)) (q (w 0x664124847d01a2 0x16c16782cb029e 0xbfc2308aa507c6 0x1ee429786b1105e) (w 0x1eb401687a7090e 0x29645b7803107ae 0x1ef45ae43e3805a 0xf8c241465b82be))) (q (q (w 0x196c3b481430a26 0x6640a7824908fa 0x1aa433d83d70f5a 0x121c3dc80310a5e) (w 0x2a920a1c02d0f4e 0x287428b82ff07ce 0x169c11380d3072a 0x89e29786a90bee)) (q (w 0x1a4c2f9828b08f1 0xb2c16781cf044e 0x1cbc50b8607007a 0x12943e1883d08ea) (w 0xf5c3d6814f0f9a 0x21ac35985cb0c3e 0x14bc358882f0d4e 0x1e9c24387b90062)))) (q (q (q (w 0xc60a1877d005a 0x50e02d80d71439 0x1e7c06d8a2d0059 0x15543ea42278062) (w 0xbec50e439582d2 0x1ee44bd84850782 0x1da438481610196 0xfbc1ca8291052e)) (q (w 0x1fbc354867b029e 0x5a43ea852d0d4e 0x1da21cac75301b6 0x1e2414887b902c2) (w 0xbec56a43c1829e 0xf8e35985cb0242 0x169c2eb8a690009 0xa8c14f85af0286))) (q (q (w 0x1acc30782cf07c6 0x2f1a002c6a70fde 0x94c06f82a30b32 0x1234289851104a2) (w 0x1ee43e6883d0906 0x5843dc84c9000a 0x1acc307814f0f9a 0x36c35387ef0cf6)) (q (w 0x1d4c1ca83c10516 0x1f5429686a9044e 0xb4018879f02d2 0x5a43ea82910ed2) (w 0x1601680310f3e 0x98c39d80c505e9 0x5740af876916e6 0x1f543a982910ed2)))))) (q (q (q (q (q (w 0x172c45f879f02d2 0xb4018852d0d66 0x2f02002c0050efa 0xca4168402d82de) (w 0x37e0a986028063 0x11a20b0c437168d 0x30da113c37f0b2e 0x101c1d642f58896)) (q (w 0xde16b8036872b 0x1d921e0c4410bd5 0x19bc43383e38a5a 0x1f9c54685f287cf) (w 0xc4c18e841e88fb 0xd7c19c8b4c883f 0x13d4230448787d6 0xe1c1c08b4c89eb))) (q (q (w 0x155615c87548703 0x9aa2ccc11908e1 0x20bc33f4603895e 0x12a425782b68cb7) (w 0xa2398c767056f 0x1e26319873b8b96 0x1e9e1bd80690612 0x1ef61bd88e50051)) (q (w 0x2a5407580e50aed 0x206600480ce8aef 0x2bfc39a82f714be 0x1cd61cc83d907a2) (w 0x5dc418c0ed0ea9 0x1d7423a82db092a 0x243c2e0886b0ebe 0x1644351873501a2)))) (q (q (q (w 0x1cf41ec84a30952 0x1d9c3988759095e 0xf643c08ade907b 0x1e0639887590732) (w 0x10843c08c611201 0x172c33b883d079a 0x1a8c39a80d1121e 0xe642c884a30952)) (q (w 0x1cc43ac876707b2 0x9aa39ac4af0e7a 0xf643ac478181da 0x16dc2e3483d8e62) (w 0xb2428680f7134e 0x106c1d58adf18a6 0x1c44036826b0732 0x12a439a84af0e7a))) (q (q (w 0x1d6441e89f70b22 0x1252286c7670e62 0x2d322dbc4751616 0x19d2398c37f070a) (w 0x49413580ef01ce 0xf7446e87591042 0x14343ad819901ba 0x1cf2286c47b0ece)) (q (w 0x14362868735895e 0x1434410c4a90eb9 0x2df4201846c8a1b 0x1d04220813512d6) (w 0x3f45a644038a1a 0x6ac59d82f6907b 0x214607286748357 0xc1416d88bb07a5))))) (q (q (q (q (w 0x1acc35885cb1166 0x217e03682c90a62 0x22f2431c0ed07a9 0x2a92433c06300b6) (w 0x21b63ad83ef06e2 0x1fb2438c08d0251 0xffc39848019002 0xffc3ad486d90da)) (q (w 0x155606d855490ef 0x21de3ad88770e61 0xd861b0835d1001 0x1434400c4070e81) (w 0x3da43cc86d0eca 0xe641e6488180be 0x26bc33b488387b2 0x1d641b883ef08c6))) (q (q (w 0x121c5a6835d1106 0x1d9419c887710f2 0x60c183489190da 0x1d743af871708ea) (w 0x28940cc84ad094e 0x19bc2e5862d1122 0x1d6423186770cd6 0x21e45a6835d1106)) (q (w 0xce424383ef06e2 0xce6436876510ee 0x2bba021c0430aa1 0x11445a644878bc2) (w 0x114c3b444a78896 0x13bc22789fa895b 0x139627285708aa3 0xdcc2b683530601)))) (q (q (q (w 0x1cc4234456d8856 0x1b7609986dc8bc3 0x21b6215837308b9 0x19ec0e781cb0909) (w 0x273a242c5290d52 0xce4236487780e2 0xbc41e8447188e2 0x8045d5873c90f3)) (q (w 0x311c056805500de 0xcdc067808d0266 0xeac1d686d90682 0xf4c21084a70ce2) (w 0xe64004801101d6 0x17a44178acb0eaa 0x224629886b30d62 0x226611980e704b9))) (q (q (w 0x221244ec4190e81 0xf441e782db0842 0x12542648bd69147 0x21ac50f8ab30516) (w 0x11d4336866b0cf6 0xba610482e88993 0x1e02452c40d0ac1 0x1e063c7871b095e)) (q (w 0x81c22f83f117f9 0x172c40b88f50cee 0x14ec3fd85c10b8e 0x1cf43ae806d01ee) (w 0x128c25784a90ebe 0x1084201875b0a1a 0x2c6c62344038f02 0x19d41a080eb0266))))))))) (q (q (q (q (q (q (q (q (w 0x23b41d580c305b2 0x1bcc1b883ef15be 0x1e1c230845f0db2 0x108428683990ce2) (w 0x12bc51247818eb6 0x1e04458c6770b96 0x30e23c0c4030b2e 0x23140ac48b58192)) (q (w 0x19ec31685d10906 0x19b4337828b0bde 0x209422f81cf09c2 0x19be23a853b0ff2) (w 0x1d5436c84c9027d 0x19bc21280ed0e72 0x240400e802b005e 0x153c3b08b4d068e))) (q (q (w 0x100c2cb875b0a1a 0xb2458482db0eba 0xe641d683ef075e 0x132418e8ba68993) (w 0x1e0438d88830ebe 0x2b7c20f8ba68993 0x1c6c26488b518c2 0x153c1cc87811632)) (q (w 0x132620185970a1a 0x2c6438d80bb0585 0x22c422f40bb9106 0x2e9c45a841e8cdf) (w 0x153c33784211632 0x100c2cb875b0a1a 0x394161478187de 0x1c444418b190e36)))) (q (q (q (w 0x2c241d782d7094e 0x1e0626483990f02 0xeac05d82d3094d 0x13243c08adf11da) (w 0x21e2264c3990e22 0x1fe61cc878181d6 0x22d437983f90cdd 0x165c3ad850d0ff2)) (q (w 0x100e21084c90806 0x100c58c88b50e81 0x20045a644038a1a 0x129c286888305d6) (w 0x13242018b09075a 0x2d543b244038732 0x2d32264c4210806 0x13243ad843d0816))) (q (q (w 0x3ac42844c987d6 0x2fe07f80be8cdf 0x1cf207fc4c9109d 0x1d9442f84c98956) (w 0x4cc3a047f98806 0x9cc23e845e9003 0x85c10c81c30e7a 0x200462080b103e6)) (q (w 0xb6436c802b005e 0xb2438887610d6e 0x1d7445481cf098e 0x287c24289f283e7) (w 0x18441ba8a6f0ebe 0x106c5bc86f3154a 0x21b436c81f30ece 0xce43fc875d0d6e))))) (q (q (q (q (w 0x19ec359861f07de 0x20bc45986a90d72 0x3fc3ad852b0d62 0xeb416484030eca) (w 0x89455340ff8732 0x4f4569825104aa 0xeba09ec92f084a 0x24da07fc39901fe)) (q (w 0x3fc20783990d5a 0x20c207fc399075a 0x2c2407f413d827a 0x34409e40ff8732) (w 0x205c359860f0ec2 0x10841e785290d4e 0x205c417845f1466 0x14a435386b10532))) (q (q (w 0x1d6c3b386f30a76 0xfbc20584170832 0xc9c20187650732 0x7ac5148a06827b) (w 0x7ce29d85711532 0x22440998047188d 0xe6445a88790ebe 0xa6607f84030eca)) (q (w 0x1cf410c88d70235 0x33c00889ff0bd6 0x22cc35b86d90532 0x14a435986b10b96) (w 0x2b7c16483370682 0xe64388875b0756 0xc4c07f84030eca 0x441e0411b827a)))) (q (q (q (w 0xc4c3888033019e 0x4f407f83ab0206 0x11aa019c3990236 0x172c01486d90702) (w 0xc5c08d85290d66 0x100c3b280330de6 0x3fe5b787648067 0xce01980d10806)) (q (w 0x206208dc40707d9 0x250431c413d8022 0x2dbc068893c8533 0xcc25384030eca) (w 0x6145d881288067 0x4cc075808d0426 0x1c441d18a30830b 0x614109c8b50066))) (q (q (w 0xfbc55241858e22 0x15435b86d9030a 0x1cf418082db0612 0x14c435888b30966) (w 0xf643b283d70eb6 0x268c14c43818066 0x1bcc3088b6f12ba 0xb6c43187550702)) (q (w 0x1d84184830100c6 0x1ac441788b30732 0x1d6c1ec87650a62 0x1d7a184c03307ae) (w 0x25041688bc3094a 0x18c17d85d90c4a 0x118439e803b1392 0x27fc5b7895d01ee)))))) (q (q (q (q (q (w 0x21ac35985cb0ec2 0x14c4358882f0d4e 0xf5c3ad83d90eca 0x432168c3090066) (w 0xd740c2410d880e 0x2d3404980a90672 0x1b640998055021a 0xce616886f300d2)) (q (w 0x42433a82ed0309 0x154049812901f2 0x1b6403e866f0266 0x101c518410980d2) (w 0xb2419c8109169a 0x42616886f30612 0x234176883d0251 0xe9445a818501d6))) (q (q (w 0x1a436c81330212 0xb44379803300aa 0x14c435985cb01ee 0x127401983d90eca) (w 0x42601983d90eca 0x3cc03e80550151 0x3ce09980d10cde 0x9c0c2caa30865)) (q (w 0x3ec176867500fa 0x3cc09483d501f2 0x172c1cc87110126 0xf643b285310d66) (w 0x4a207cc1330066 0x432079c13301e6 0x24445a81c30102 0x46c2a680f3011a)))) (q (q (q (w 0x4cc07c8b4d01fa 0x1acc2e583990e22 0xdc41ec87650a62 0x1d6c084837b0db2) (w 0xbda079c03307ae 0x3e60468093094a 0x30c437389e9057d 0x1e4082845b0526)) (q (w 0x1d5443180f90156 0x86445e8941016a 0x1cf401d805500c6 0x2dbc07b86390bee) (w 0x3cc379861113fe 0x172c30f83990ec2 0x1a9c40b86b30b9a 0x1d9429886b1105e))) (q (q (w 0xdcc1ba837107b2 0x1d6c084837b0db2 0x288205ac03307ae 0x29643b240f39392) (w 0x219c082c03307b2 0xf5c3ad87611392 0x42605a83270066 0x46e01983d907cd)) (q (w 0x1d8408488671442 0xcc1eb875b020a 0x1d8408d80f28213 0xf5c3ad80b5064e) (w 0x4f451842d18066 0xc4c25082d305ee 0x2f0c3ae8935082e 0x129416d81030ebe))))) (q (q (q (q (w 0x34c435875510c6 0x17642988b6f0d4e 0x41402d810905a2 0x1d941cc89ff0e7a) (w 0x42605a803307b2 0x3ec1c481850159 0x1c44075808d0252 0x106410981330106)) (q (w 0x2d605a81090de6 0x2d436c80690209 0x19742fb863c816b 0x205c437886912ee) (w 0x1972082c5310d4e 0x26b42fb82951862 0xa9c29886a7102e 0x129c1938373020a))) (q (q (w 0xf5c3ad80b50842 0x1d8401983d90eca 0x2a8c6348344820b 0x1d9c099808309a6) (w 0x1c4430883f10de6 0x19c436c810507de 0x2d425384210236 0xcc1eb875b06e2)) (q (w 0xcc1eb875b08be 0x118405a811b0842 0x1d6c05a84210236 0x28c2019c03307ae) (w 0xcc25640b585ae 0x4262c38a9e820b 0x46e3b380330ed2 0xf6456f80bb11d9)))) (q (q (q (w 0x163c2f041858732 0xfbc019876907ae 0x12c0554213820a 0x8641ea83890106) (w 0x1cf406880550db2 0x27fc5b78a590052 0x172c1fc86f3116a 0x84c3ad85310d66)) (q (w 0x1d9408d8399062e 0x1c441f78105030a 0x2ac10c873c85a3 0xb6c023804b118a) (w 0x1adc36c8399163a 0x274c182404b820a 0x2cc184c86701ea 0x268c31c804b0cea))) (q (q (w 0xb2416a8341066e 0x22cc41782d11462 0x14c435986b10b96 0x1d84109875b07e2) (w 0x1d9418b83270732 0x1c441f78105030a 0x13e45a6404b8236 0xcc3b4811b85da)) (q (w 0x4141cc8b1d0096 0x864099887685a3 0x2314180873d06e2 0x29b45a6433985b6) (w 0x1cf410c84f90266 0xce41ea80d1121e 0xb6401786b70db2 0x1da41cc8a310592))))))) (q (q (q (q (q (q (w 0x1acc2e5804b0066 0x1d9429886b11166 0x1c441f78105030a 0x1d6c16888b508f6) (w 0x268c184863885a3 0x28c433a82c90166 0xe643b088b5016a 0x20bc45986b30b96)) (q (w 0x6143b285310d62 0xc2638883ef020a 0xc24075811b07a9 0xfd41f882d10eba) (w 0x1d9c02583990eb6 0x1da41f7810514e2 0x121c318411b8066 0x84c2c78b130a92))) (q (q (w 0x1da41cc811b07ae 0x12e082804b0066 0x1d9a08dc0eb165d 0x1da43ad83f914e2) (w 0x12c37983ef0066 0xfbc0c280fe8097 0x262c06881050e22 0xf5c1cc80330ed2)) (q (w 0x95c301404b8096 0x3fe24d85330b02 0x1c6c07f858b0a6d 0x1d941ec88831632) (w 0x120a07fc0330ed2 0x1d7c23a89930362 0x1cf425584a50eba 0x243c02a82ff0363)))) (q (q (q (w 0x1b40d8421381ea 0xb6c2c4830500aa 0x1a9c435867b154a 0x12c28286b11166) (w 0x84a0d8c5310d52 0xf5406880f505fa 0x2a941cc85050362 0x19ec35985cb0096)) (q (w 0x14c4353886b0d52 0xd2417c41b181fe 0x95e214870a8427 0x7e07b801f1099) (w 0x1682168c48d1585 0x1f942728a2903d6 0xbe629d842d1702 0xf0c1de851116d1))) (q (q (w 0xd12184c86b0fde 0x91203fc2d500fe 0x1b45784339818a 0xd260b384da8683) (w 0xe0613084c104bd 0xc5e189831708ad 0xe8e50980591179 0x5c0b4849f0c95)) (q (w 0x206a1d6c013001a 0x11821e0c99316a6 0xaa65c3845f0552 0xf9e1288bc704a5) (w 0x16820bfc17f092d 0x26da1f6cb970ab2 0x1ae40e488a9065a 0x14a435888b30d52))))) (q (q (q (q (w 0x4b607d812c8807 0x2fa216c4410d8d 0xe7c39640bf846a 0xd862278360846b) (w 0xda1b6c45506d9 0x12dc53a40378192 0x11f609988c28867 0x301202ec2dd00b9)) (q (w 0x82447044838412 0xcae195865c890b 0x140a0eac0cb03a9 0x1b40c1448781ae) (w 0x12764f0853c8307 0x10e20f9ca2703e5 0x145221cc58f0a92 0x267a253c4e1096e))) (q (q (w 0xdfc52144ad8562 0x219c07b44c1870a 0x1e441ad87a289b7 0x103c1ee871e8a07) (w 0x14de21f8b128a67 0x2c7a29ec0c31669 0x164c19d86a306fe 0x1e540b487bf07ba)) (q (w 0xf7420a85931802 0xcee3ca81690f7e 0x15362ca8be50882 0xcee2a683d70675) (w 0x2a621a8c3510f9d 0x30f22a6c34d0696 0x2b4551821716c2 0x16860b487508b13)))) (q (q (q (w 0x78e0f181eb092d 0xc618380310609 0x137424a888911f1 0x10ee21d86bc8b9b) (w 0x2c442c083610b31 0x2c6420583ff0936 0x1cdc0c288830e36 0xd8621f858d07b6)) (q (w 0x1dea2c6c0d11605 0x12bc3a84599885a 0x1b45b588f28bc3 0x1f022f5c2a501b6) (w 0x1784301c35b0946 0x1f040bb87f48c63 0x1e741cc858d0946 0x178403682a50c62))) (q (q (w 0xd84301879c8b1b 0xd862f0858d0faa 0x1d9a129c60b04a5 0x1edc0368a41176e) (w 0xd843bd83dd0bc2 0xe2c20784728b1b 0xa3c37587070272 0x29042c687670412)) (q (w 0x1dec1ee85e10476 0xc209cc45906c2 0x12a409c423b9362 0x172c33b82568273) (w 0x82443e43618b82 0x1524226857e88e7 0x86c4c683c2889b 0xb8421487ef1766)))))) (q (q (q (q (q (w 0x9722f0cab10b1b 0x34c5b746038456 0x187c55685a70c17 0x14c435985cb1426) (w 0x296402f820a8c63 0x30c42d285a70bf2 0x187c30788970ab2 0xa2414980d701a6)) (q (w 0x17e2988b6f0d66 0x17a31ec01f180d 0x17e5b780d70c62 0x6042ee869d172d) (w 0x9e413b807714b6 0x296c1f641818536 0x183c29d8ad30516 0x14c435388170d66))) (q (q (w 0x205c0c081c7054a 0x35c31e81c70d4e 0x187c44b855916de 0x172c152860f1366) (w 0x60602f85310d66 0x1d9213bc41b14a5 0x24cc38d427993fe 0xfb6068804b04f2)) (q (w 0x1a7232ec42917bd 0x14441db41b98372 0x1d5429c88f8876f 0x8419987990aae) (w 0xfd41ba83070602 0x1d8434b86990bda 0x1da421184270842 0x21ac4c943338852)))) (q (q (q (w 0x14a425586a70eba 0x20b40b7876504e2 0x160428e8be10b16 0x2b5c3aa82b911f2) (w 0xb8421487690842 0x1d72337cb2901a2 0x125c55e81730992 0x1326170866f09ba)) (q (w 0x1d7441584ab04e1 0x137424b8abd02de 0x2ca4068886b0a4e 0x1fbc1708ad70eaa) (w 0x10a43b485290d4e 0x13343818be08cdf 0x1324337833311f2 0x2ca43aa80d10572))) (q (q (w 0x21ac35486b915ae 0x1a9c3f786b11166 0xed42f187670a52 0x1da4213842105c2) (w 0xdd418343338852 0x1a5c34c85ed10ce 0x109c2118333076e 0x21ac17087610852)) (q (w 0x1fbc53486b11166 0xc22199c5290d4e 0xdd431c85d913fe 0xe4423080db0426) (w 0x20bc19987d70786 0x1a9c35887ef10d6 0xcce17087610a52 0x14a4353881703e5))))) (q (q (q (q (w 0x178c3b3840309be 0xb842488391076a 0x2e3418343b78a22 0x1a5c34c85ed10ce) (w 0x28ac29744c9899a 0x16c2cf85d715d2 0x198c18388b90042 0x1da42c784c9069a)) (q (w 0xe443ad8761076e 0x125424881e70726 0x1d02010c51105c2 0x214c40543b7826a) (w 0x1da445d898a8cdf 0x1ab6019839907ae 0x13742748abd0ebd 0x1b1e16e8a368d7b))) (q (q (w 0x1bce3aa835b15c1 0x472381c429049d 0xeca08ec7f30fde 0x85c5fc470b85aa) (w 0x14341db866e8e3f 0x1432337c3dd0b2e 0xf743378471076e 0x149c07f43b78b2e)) (q (w 0xdec35f40ff820a 0x29a44018994820b 0x17043f7886b0516 0x1d7c14a82cf117e) (w 0x1d8425484a30eba 0x1cd428680ff0eb2 0x10cc13d8a0a88e3 0xa9c06a866d06a6)))) (q (q (q (w 0x208c22f88a70516 0x14ec4128295113e 0x1f744d643538852 0x1fbc40b87e7052a) (w 0x19ae33b866b0c3e 0x1182336c28b108d 0x1f9a337c4291086 0x19b43f2872d9076)) (q (w 0x19ac33785f70dce 0x9243b0835307e2 0xa5421487fb0de6 0x14341db875b0a76) (w 0x1f9c41d865c86a7 0x17bc50988bc8cd7 0x19b41b080590516 0xd4c1c883930cd6))) (q (q (w 0x14ec21487fb052a 0x12bc39e87590ec2 0x14341db875b01fe 0x2f8435e857c86a7) (w 0x5bc068855510d6 0x23142db85b30c52 0x128c3af871700da 0x11c41a987690b16)) (q (w 0x12bc39e87590de6 0x3fe410850d01fe 0xd4e2118391114d 0xe4e06880db10f5) (w 0xc221dbc8d30d8d 0xfc40f944718bae 0x20bc519845f170e 0x14b435386b1102e)))))))) (q (q (q (q (q (q (w 0xf8a286c4290a76 0x3fc13c43e381fe 0x15f6040891e84f3 0x129413cc2790e79) (w 0x1ac441782a88b6f 0x1a9c40b8a290cba 0x243a335c4290a5a 0x1b4356875b07da)) (q (w 0xfb607f87651436 0x2e0a337c08d0ce9 0xa9c38b8403052a 0x1d8403b8a990ade) (w 0x178c3b3853b0eb2 0x205c07f87650066 0x1de2db83e30d4e 0x1f5a253c4a70fc9))) (q (q (w 0x145407f87650042 0x11643b087170806 0x3fc3b285e30ece 0x1d7c27080330eb2) (w 0x22cc03b80218b6e 0x1a9c35887ef10d6 0x14343ac407787c6 0x143601985e30ece)) (q (w 0x1d6a356c0ff0eca 0x1d6203bc6ad00ee 0x20bc22f804b0666 0x3fc3b285310d62) (w 0x4cc07c812e8d7b 0x1d9c1f687410e7a 0xae407688631406 0x1af421080770ed2)))) (q (q (q (w 0x1d64025813f0db2 0x1d7c29886b1105e 0x1d6c07f87650b6e 0x29c42a88b7881f3) (w 0x1d6c19980f887db 0x16dc3af80ff0eca 0x1a440686d881f3 0x1d845d68213060e)) (q (w 0x3e422c80770ed2 0xfbc353886b0fde 0x12c3ac82e10392 0x1d9429886b11166) (w 0xcce2db875f01fe 0xb6c38b83a10eb1 0x7740f084968d7b 0x11d450c83c0892f))) (q (q (w 0x12fc1a58b008d8f 0x1ac445984cb18a2 0xd6434e86c70d2a 0x1a9c435828b052a) (w 0x1aa435c849d0c4a 0xd64334830b0a62 0xa5414584590ec2 0x21a2185c0ff0eca)) (q (w 0x1a9c43581e3092e 0x1d9418581e38a62 0x1d7c43a876701fe 0x3e421086bd0666) (w 0xc2e2db80770ed2 0x2a22199c42d01f1 0x144406885550b9a 0x1d7c17087d712e6))))) (q (q (q (q (w 0x155607f87650b6e 0x1da22e6c5cd0921 0x1d6418580770aaa 0x14b4353886b0fde) (w 0x111c07f87650666 0x1de07c80770ed2 0x1d641c780d10381 0x1dc1cc85b70ebe)) (q (w 0x257a07cc0ff0eca 0xdc3a0430b84e2 0xc40b180690db2 0x9240cc8bc30eba) (w 0x1c5c35888b310d6 0x166c311859f0bae 0x2ca406c8a69003a 0x14b435387ef071e))) (q (q (w 0x178c3b385b70ebe 0xe643ac80ff0eca 0x1c44004830b00ee 0x3e403b85b701fe) (w 0xa742538ad28063 0x26fc12d83930652 0x148c39e82711172 0x3e435888b3102e)) (q (w 0x1fbc1c78b290e2e 0x1d7c3ac852d0d4e 0xe642f187670b6e 0xde07f876500ee) (w 0xa743b4802115a5 0x21ac29182611692 0x1fbc07c86b11166 0x178c3b3852d0d4e)))) (q (q (q (w 0x1dc1cc80ff0eca 0x19d40d480308043 0xe7401b8021030e 0x5bc4b0402180ee) (w 0x1da42108b4911f2 0x1fbc43586ad0fae 0xb840e086a701a2 0x146c2db875f0a52)) (q (w 0xe643ac838f0a46 0x1d94010875b00ee 0xcb42ab402181fe 0x21fa018c3f508ba) (w 0x14343ad403787e2 0x1d5203bc0ff0eca 0x3fc3b28021148e 0x58e55081c281f3))) (q (q (w 0x1d943ad804b147d 0x6a607c875901fe 0x1d6403b83ed0ed1 0x22745a641c181f2) (w 0x2464337430b87c2 0x2d34041807f0b12 0x1dc3b487110616 0x12fc26283e10842)) (q (w 0xc2e0d487410266 0xc2c27781b10a11 0x86433984bf098a 0x1d841ba837b0db2) (w 0x108403b876904f2 0x2a941a5837104da 0x12c0e087670352 0x1d6429886a90d72)))))) (q (w 0x1d94010875b01f2 0x18242f1407781fe 0x3e603b80ff0eca 0x1dc21f86bd1035) (w 0x9e4255875d0ebe 0xf8c353886b09ba 0x353 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,9335115471767049961634),(2,17047003262),(3,3173083187703512612868),(5,125358822563987),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,1261074419808641029),(16,12282396724),(18,1026920227353051177),(19,7674638256168252850309),(20,2293777),(22,855784546460033047),(24,114860939934234693262360653),(25,118209580621876),(27,2535576055185477949893440275316782),(30,13209129821303330324487),(31,123709488013469),(33,108210298300759652438523911),(34,77379738971042150021128352),(37,118209580343348),(44,153937466695687),(46,53332153065494),(47,572023680243523613),(48,1823980390281453574),(58,11275468937),(59,15033860148),(63,8707854109071897665669),(66,6383294111765882896517),(68,108313439338637),(75,8191286718314249896071),(82,572017632325853239),(90,1031445275376517253),(93,9187478466033005797508),(94,7342691439533838475398),(95,118210050556051),(96,118209647976595),(110,139103523110999),(111,3800484180133484576809),(112,9408654724793481052317),(121,119696643221691613122756637),(124,1148557009173774388),(127,16711581748),(130,436899746087575560),(132,17114833101),(133,140204713124060),(134,986376289861664908),(137,1004423673719980172),(139,140754468577477),(141,999917328870793351),(142,15237402456538739040278),(144,1697904892972613687),(145,139103322169540),(146,139103322169477),(150,8191210155471317213326),(156,138555177050236),(158,98966516703367),(159,193520556802065),(160,999917328870719511),(161,8120623111),(162,7181353014),(164,118208439771199),(166,139103590449315),(168,13909308957866978517030),(172,10773132750418941878276),(173,93098061459254595981475844),(176,1013430327178879126),(177,4219201764453317869295736454258824),(180,16979533911),(181,1026915284316102788),(182,1026919682362613892),(184,175933739753527),(191,7261830580099658199337906934710278),(192,38387859362267956112711720),(193,15237474529527617470473),(194,1121518367771648162),(201,107602515481467864975499365),(202,1035923583082487942),(203,1035927981128999046),(205,6493974569610130817159),(206,436900843653201937),(207,16778977443),(211,255045270354460631542750691368),(212,9408915964361079947316),(213,77077507502626044578029774),(214,972895731106242695),(215,1396172513025081391),(217,38085074311363111413989420),(220,13540410107939457957927),(222,572013784035156023),(223,1589840494832894014),(225,102266259734690),(228,180326148710470),(234,8412706189046654959773),(235,567044850418962585529831628948),(239,13209264929289064030255),(241,66527366266927),(242,1396146124410445839),(246,128452426897000134244352014),(248,572017632124321840),(249,115457101809193444918804556),(252,1144014372185038888),(253,140204712845474),(254,3121273),(259,1333121018059104264),(262,222669895254022),(265,13209409044479287631951),(269,1860043277261791270),(272,262474420123940274566078980100),(275,9187491980684071469263),(276,14646976032994075500562),(280,1126004372998119581),(282,1013430327178879111),(284,1540287703718486023),(285,99135606872476204293734404),(286,139654889193525),(294,124825649622825273462874167),(295,572025878461734967),(297,255046175499114172394724704278),(299,15238595941778422685775),(307,633902377621617324592161013894),(315,1139528916379541661),(316,12080971828),(317,262462330902642123870004674578),(318,572010484828921904),(319,968374533722407019),(320,124258908332187),(321,235851754471441),(322,544969643463712806),(332,32039854985043496916934660),(333,37480611379034499618013212),(335,1819512527802261548),(340,871547570499917315161912098860),(342,139104999973084),(344,1148522920622260386),(345,12349366324),(347,16980582487),(349,140204511453359),(350,3948067158065498464297),(352,887298196832829572),(353,896305396087570564),(354,950348591616016516),(355,15436906723),(358,124833692506833000094949431),(360,886403153092134329877170602060),(364,125358017388676),(369,6308945927),(371,188022797295635),(372,31133566412661803815411720),(375,1040435979809603719),(377,126458200178887),(378,1031446924644434117),(379,126457663250566),(380,7748194943147759620655658113286188),(388,1022627332297918447693611843624),(390,981897982156013608),(392,1837526928123871308),(394,923326993851793540),(395,1144037465621446861),(396,1585447395251560456),(397,932334193106534532),(399,1824111783464550406),(400,986377388634980484),(401,4686036005155699957847),(402,119860593524899),(405,37480611536681379645997084),(407,9335169515514481582200),(412,99517749035155),(413,1139537164662710374),(416,66525151658025),(417,1860040527677186103),(420,8449626711987857039533),(424,1720444885033148487),(425,436899747497435206),(426,68629144009654251201440942259461283910),(428,1842030525603495980),(429,56630687752233),(432,1265581320789745743),(436,180326685523973),(438,9408807865323961450646),(444,1585335794821341201),(446,32040076400018327283007504),(448,9150440845105727586454),(454,13135667103081949831245),(458,986407079744086164),(459,1751949738842415122),(464,123709958054086),(465,1788082989532782610),(468,139103723774005),(470,140204712419449),(475,53332153065480),(476,139104932888801),(477,4686017986907825815607),(479,32038674262801896899411984),(480,110629920931005530200719430),(482,16710983782),(499,767611684168060962188527058950),(509,32040076413534073967443996),(512,1153060607929049209),(513,572025880273592390),(521,1148557009911996578),(526,1860056471401062422),(527,1135030266232430748),(534,15101255863),(537,4095636594410358423596),(538,125354795573348),(540,140203236532443),(541,1153045214363582624),(550,140754602909886),(562,1153060608130425048),(563,1139548160517742812),(565,123709488234653),(567,9445746397716005126289),(568,1022656950980499006108392144936),(569,279245719435616264),(572,1639378441399271468),(574,67102135271651103778979985),(577,2751758353),(578,34087612104721),(579,56628540227591),(580,139100570427549),(581,1013425378033901716),(585,38387896273771052065546287),(587,1612345296145489967),(588,75566276441129813936849074),(589,16040648838),(590,1783634368037355566),(591,140204712845475),(598,9445881505702342918306),(600,544994935452770372),(601,180325276221481),(606,99140108531157698039382057),(607,1711436585126060123),(608,1026944424730042468),(609,224855966539780),(612,6652942344439250424300411138981906),(613,1639370194458083372),(614,1648386740299874350),(619,122060220711062),(620,13909844948905871671304),(621,26644512786),(626,115465919361883271307444302),(627,136901480063109),(629,7342659925882862485639),(630,139102583545977),(632,1333122118241820708),(634,436900846270488598),(635,633900261816956547207403905144),(636,17114554525),(638,16980476129),(639,1153060609539735777),(641,8486511197877111808041),(643,126457663250575),(650,38388006936216696827510830),(651,1878068121400131634),(655,124809335308436),(665,140204444491933),(666,37782843009597784906457105),(667,9408852906269715611783),(670,120960775856275),(674,123315045764145496264917068),(678,1720444885033164879),(680,140204712845519),(681,881501563282706316697627066372),(684,11437553349376742924335),(692,126035202667773253900558386),(694,115464517409333669045854276),(698,20871569463),(699,8523395679932774629508),(702,7674624745370176069774),(706,4361203391989789400602839052197981),(710,124828380101258145113579607),(716,1135030815584911414),(718,197367706468360),(720,756672915240050728),(721,1585320401457160201),(722,1751958533056086060),(723,222652312633348),(724,224851335888900),(725,436900845599203336),(726,136903627669652),(727,1769972931565568044),(728,2433032),(729,38085775467805539186163720),(730,3547445),(732,3318031),(734,3547409),(735,15975164124848787365896),(737,7047228249940882546696),(738,3449113),(740,3514649),(741,3547417),(742,7261734054629727131314445433454662),(744,3252517),(746,3350821),(748,3252519),(750,3350823),(752,55617339782627599774916695),(753,1139528365549494324),(754,118761685811348),(756,3547433),(757,572008835561480233),(758,1769972933713313868),(759,1783483730447679532),(760,37480611536681379444654108),(761,1819512527466643500),(762,1585336894333091927),(763,1824016129241759820),(766,1373656166504710220),(767,1787978535861379090),(768,55528894382121),(769,828762948898177174),(770,1148536114828992690),(771,13209454080476299665487),(773,8120623123),(775,3547447),(776,1585336894333083677),(777,53332622934057),(778,14093884496543895789647),(780,14093884495994609393686),(783,3547457),(784,3910916925153410596868),(787,216195324652470280),(789,51509735027116656698627264127892078596),(790,3449161),(791,3481929),(792,4464589477637534228486),(794,1837518131762454546),(795,12282208403),(796,1783483732595425356),(797,3318109),(798,693282995916813767222120038406),(799,80273342496875),(800,756685010740740136),(801,14811038588914363713847305),(802,1026900988382969956),(803,1134987379439861884),(804,1143994578694602878),(805,963850593599782998),(806,188572754493532),(807,3449175),(808,3375126),(809,3514711),(811,14610298741271156154444),(812,819735405523927094),(813,2924897),(814,14093884498192760496175),(815,1035908187637710950),(817,13209345994085242626116),(819,1008886589873487968),(821,38388007003776739223199788),(822,37782842978067640651989036),(824,193520556818449),(825,38085074455495893823635532),(829,3416421),(830,1720480069539602523),(833,972895731105652807),(835,1724939137335443543),(836,3481959),(837,126457864577158),(838,1540300898462031959),(840,130307430326404),(845,657604719426961424),(847,69827108929583),(848,1860053722890649650),(849,140754468692184),(850,136903627415685),(853,1335421),(858,140202833797270),(859,180326417072145),(860,3416445),(861,1117012568181407864),(863,436899746759098376),(864,262474118076930293647676858374),(865,43985028694024),(866,136901480063140),(869,9445746396066469306528),(870,1909596069181636702),(873,1148536114761842854),(874,138001058799764),(878,67103315912816914985099409),(883,1819524075560099884),(887,139103053307932),(891,77076990962235442539315332),(897,572025878663061559),(901,990910679035838597),(903,140754468700333),(905,1121500773102297223),(906,26643423241),(908,1013430876867543236),(909,136904097587350),(910,63475837468670134038831197),(911,102266460979345),(913,1139547610023649464),(914,140204444491960),(915,1148541614803321039),(916,66526292402217),(917,14093884498193632993367),(918,210564999929897),(919,1612464595372122159),(920,1013429776953016372),(924,76170591772475986719899784),(925,3547153),(934,1612356293946564646),(939,9445746397716005191887),(945,193522435891277),(949,13134545706772720951337),(955,7139717697535322627802981325979692),(959,140754468831389),(960,1040450275608510599),(961,113949375732655659655233606),(962,101167217918085),(963,1585335794821480477),(964,2695185),(965,1116972980930379896),(966,436899746759081992),(967,140754200223928),(979,6510116881),(985,1819524075560099869),(990,6510313489),(995,123625283092460846325055492),(997,15237452008780970213426),(1004,16711950520),(1005,2891798),(1007,828761848849604741),(1008,855785096552554646),(1009,121509860581509),(1010,1720444885033271358),(1011,175930383654953),(1012,51682885550102),(1013,423386198426435592),(1014,9408812373322977894598),(1015,3383639),(1016,436896997912526856),(1017,3383607),(1018,279253416017051656),(1019,34088551882774),(1022,2629913),(1023,18791194679),(1026,6308945939),(1027,436886548726816776),(1028,12655038443398636167190),(1030,140202833838225),(1031,138003475005588),(1032,8523409190731657134287),(1033,1396149973036736534),(1034,140204713017569),(1035,3383679),(1037,1612349146651205702),(1038,9371981886633818906665),(1039,140203706269883),(1042,4686022494356415168604),(1043,210562987049040),(1044,470472832268456805746699124823),(1046,1148519072331612310),(1047,3514721),(1049,8377207150223629689048501349703702),(1050,140754468380829),(1051,193520556818511),(1052,1720444884831944759),(1055,1148548761964495031),(1056,169328482099236),(1058,140203236532407),(1059,32039854985043497118449708),(1060,9408839381174900383916),(1061,12349513875),(1065,1153045214162165920),(1066,93695846661227923003334678),(1067,139102717714579),(1068,126039962567322489535766569),(1069,140754468700365),(1070,140754468577437),(1072,101167217918109),(1073,999917328870719671),(1074,990879889489010821),(1075,26642366473),(1076,8120680496),(1077,3383655),(1078,1585336894333091919),(1079,1720444883154198590),(1080,8191075029339883053191),(1081,77380587521269540660576461),(1082,17114833121),(1087,33551602663466231273193518),(1088,18790621189),(1089,136904097587398),(1090,436900846270726152),(1091,1153061709319880926),(1093,1121496924677243028),(1094,3449129),(1095,8412634140247971733645),(1097,12618144956902162448454),(1098,139102919516317),(1099,175930383720496),(1100,968375087236694163),(1101,1396149973036736550),(1103,4686022487209388245054),(1104,101167352160404),(1105,65289927304980062171430920),(1106,140754468946145),(1108,1711437685778645084),(1109,1396185707164639270),(1110,1148555905367113890),(1111,1153060607593136290),(1113,3514697),(1115,31133566403654604560826376),(1118,218254266122244),(1120,3407913),(1124,2293911),(1125,14020088513049064480837),(1126,101167352160420),(1128,141303955308668),(1129,2695176),(1132,7674638254518985392264),(1134,139104932864184),(1135,43985162911752),(1137,11275468809),(1139,53332488617992),(1140,1121500773102297238),(1141,1720444882952634419),(1142,136903963369620),(1143,855784546461073543),(1144,4685936917164583174191),(1146,3481897),(1147,208924121587804),(1148,1148555359906676919),(1151,140203706245310),(1152,1026939476390346884),(1154,4161142806),(1155,626473526762809314453939830934),(1157,990887036314615953),(1158,92369446740008),(1159,18790817814),(1160,136901480063124),(1161,3375112),(1163,138550679355445),(1164,120957017759891),(1165,62870636653085369849487502),(1166,3579091736498750930966),(1168,12101501013750364815428),(1169,1144002826575265808),(1170,1333121018595975206),(1171,9371909852130196578344),(1172,137454121574547),(1173,801727055402270867),(1175,1720444885033271351),(1176,2891784),(1177,122602056810537),(1180,1071983720074371111),(1181,990912325283455124),(1183,7305658333200229924999),(1184,218256749289476),(1185,162730942472230),(1187,140754200305848),(1188,136904298913976),(1189,936844940499099784),(1192,1013430327178879174),(1194,38387490413869084560539692),(1195,60150848751903525773131908),(1197,139104060407987),(1198,193520556679197),(1201,2924552),(1203,9445746397715736682656),(1204,9445746394417134698656),(1205,9445746394417134690464),(1206,7748727289405614060789395989651518),(1207,1022594089789736408351708528727),(1210,1612398074918617126),(1211,572025880273731646),(1212,123709958054038),(1216,1153061706232332450),(1218,16912310325),(1219,9335079443514820132892),(1220,1612349146651205670),(1224,8117310574342186369157),(1225,1612345298226036774),(1226,1612345298226176038),(1227,140754468692125),(1228,1720444885033402430),(1229,100066028134454),(1230,138550680191030),(1232,138553901416550),(1233,1585447395251576900),(1236,1585326998728343629),(1237,1612345298024800335),(1238,7748194937404919201578057411706924),(1239,29058850871),(1241,170428463505427),(1242,8412548563055132721192),(1244,1117015317564457080),(1246,53332622835720),(1247,1477237308465381417),(1250,13208332681418425950249),(1251,1216014784571498502),(1252,14610393321811267543116),(1253,990910679371653277),(1254,1139529467074879645),(1256,14094708658021262041135),(1258,17114832989),(1259,136351858475049),(1261,13023973324872827199510),(1262,99515802632220),(1263,8412706204990445977757),(1265,136349911851128),(1266,1117010915222388856),(1267,1720444884831576111),(1269,1116992224665829524),(1273,4575283472122610548780),(1275,139104932790456),(1276,1639378441399271473),(1279,991273),(1284,1396146124343336982),(1286,1237113),(1289,18790817797),(1292,1612345298024915023),(1295,1603340847884836932),(1296,119696643221691613122904093),(1297,1153060608667254963),(1299,210015244607582),(1300,210015244501051),(1304,120960709066900),(1305,14094897809210108289103),(1308,108312969494662),(1310,8486475169637499846790),(1311,66526963810396),(1312,1153058408301519029),(1314,1148555359436914878),(1315,8120885303),(1316,188022327394323),(1317,9297974246605583335548),(1318,1265537886321950728),(1319,26391030824968),(1320,3088713),(1321,990910128676315293),(1322,9445872513896452309154),(1323,968378385771675814),(1324,991240),(1325,14093884496543492988990),(1327,8412697201091672653972),(1328,76170591758970140002320532),(1331,8412706209390170570900),(1332,188023401275411),(1334,932341890627543180),(1335,127008023109777),(1336,17114833116),(1337,32947139744651717431099436),(1340,175925551816745),(1341,2941239),(1342,175930383663151),(1343,17114833069),(1344,981902380337037398),(1345,74959341374829862012354568),(1346,2555893127110045134517148888711244),(1347,9408654726442077364369),(1348,1612349146651181143),(1350,14942434715138039472204),(1352,896315842521899142),(1357,53332622835753),(1358,8117490718327281189009),(1360,62870636653085369849487496),(1361,936844940499099788),(1362,66526963794000),(1364,4665486585927598045061330173493350),(1365,120960977502356),(1366,14906410421715883859997),(1368,3375225),(1369,1603350193599430733),(1370,118761685827734),(1371,1261129955883491399),(1373,815243901531111464),(1374,1612349146651205719),(1375,1333121018059104261),(1379,140754468831457),(1380,633900261816956552704962044024),(1381,972895730301067399),(1384,563003285842878486),(1385,572025880273862718),(1387,1540278906820018231),(1390,115457101791187840623108118),(1391,120960776290437),(1394,140754602934447),(1395,8302034753247350751377),(1397,9335065933273747423377),(1398,8301967182757513920662),(1399,1153061709118496990),(1401,1153061707440578750),(1403,1153061708313141438),(1404,140754602811582),(1405,139105000063133),(1407,972895731106570390),(1410,1148557009912316094),(1412,118761350340756),(1414,1720444884832075831),(1415,34088082022438),(1417,999917878962176135),(1419,999917878962151559),(1420,136904097587335),(1423,1035947774888738918),(1429,139104127328388),(1430,18790662161),(1432,3506297),(1433,77380661308244735987212496),(1435,1396185709312139317),(1436,9445881507353825247377),(1438,4685968444013859700798),(1439,7563957791726800871560),(1440,136354878750761),(1441,69521425955105635693084806),(1442,824256599484973119),(1444,1148518522240155798),(1448,140204712960220),(1451,126457663250599),(1452,162730472669201),(1454,1040432131384615062),(1456,140200551743650),(1463,991254),(1464,1008906931979452512),(1466,18790817809),(1467,66526963793937),(1470,9445746397714998100125),(1471,222108462784558),(1472,1720444884026613847),(1473,314468810017979606455237853228),(1475,193520556818509),(1476,6198813155830516449320),(1479,8412679160296561352741),(1480,262460819745340580137078677510),(1481,1008926177124515936),(1482,1603338098971279396),(1484,990907379897245829),(1485,140754468946077),(1486,224857241853998),(1487,10920927384338698674184),(1488,1040453574143393927),(1490,4685936921012873895977),(1491,1121522765952377038),(1492,824256600089084054),(1495,102266461036706),(1498,8117351107838344331409),(1500,125906363785385),(1501,4612163449471147540526),(1502,119688342114800850189107244),(1503,105015642783906),(1505,886453927976558133305177079814),(1510,1477231810236153864),(1511,9445746397716005118112),(1512,9335065933273747808416),(1513,1116993323036344440),(1514,136349106503689),(1516,1117016417612955768),(1517,1139534415548506272),(1518,1148554259388268664),(1519,1720444885033271343),(1520,1130507972356915350),(1523,9408956494009484279928),(1525,7674777876553801015432),(1528,1148557008100360354),(1529,1477234008789229576),(1531,16710942820),(1533,1148557009844887672),(1534,945824577910272770929064509484),(1535,67102135271651103980306574),(1537,136349911810101),(1539,3910948459696651026436),(1540,9408843893572164190248),(1542,1603336999258103813),(1549,1139547060535492704),(1550,1139532215585407016),(1554,17114833125),(1557,100066027552821),(1558,139103053660188),(1560,222108462727197),(1562,175926021578769),(1563,125908712800453),(1565,139103120875677),(1569,1540282755714834454),(1570,1540300897656692758),(1573,139102919524548),(1574,1035907085978312785),(1584,810733704968315012),(1585,65894242622850078675615876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733144 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7c03b84590599 0x14b435888b30d4e 0x1d9401087590eaa 0x159c0d481b181fe) (w 0x6c62b381b08353 0x1424262804b0aad 0x1aa45d787310d72 0x14b429c854b0a92)) (q (w 0x1d9c0d8843f0af6 0x1c442c781a901f2 0x9e407f876500ee 0x48430788548097) (w 0x1d9c2968ad30d66 0x1d943ac85e301b6 0xcc010875501fe 0x1d7c0258769054a))) (q (q (w 0x9e425280210eaa 0xce1068c308043 0x2f3a025c3670a0d 0xcc446540778886) (w 0x3fe0628a4a81f3 0x1b2a0d4c0d30c55 0x13a441f41b187ae 0x9b62ca88728383)) (q (w 0xd1213cc4071275 0x18ca185c38909a6 0x1b5401043298b7a 0x87c0bb82528667) (w 0x5ec0ef81ec84a7 0x5ee15581e509c2 0x49a0f2c01f1281 0x7fa095c12b06d6)))) (q (q (q (w 0x1e52047c18d011e 0x5a43c941ed82d2 0xd2e1b98a9a8557 0x1a8a1b5c7e716fd) (w 0x1eaa1c9c59307b6 0xfb614883e38272 0xe8a221c64d0785 0x8dc135445d85ce)) (q (w 0x129e14a835884d7 0x23b2283c7db08bd 0x11441ea450d8836 0x1a0c46f455585d6) (w 0x1b445180d109ea 0x9601280208b13 0x8219cc22f0671 0x108c6214247848e))) (q (q (w 0xe641ec83aa8b27 0x3c3f1870a8b37 0xe561cd83948b3f 0x1bea2dbc00f18c5) (w 0x24343a845bd852e 0x182614b86f88bc7 0x82311c9e7112d 0x542db46258196)) (q (w 0x6fe0df845e8b6f 0x18e2326c4e31679 0x2e4a334c8bd0596 0x87c300466f8896) (w 0x9a613480208ceb 0x9a341c5910ea1 0x4fc0ff86d70232 0x15842af83ef0a02))))) (q (q (q (q (w 0x1c3424c822d14aa 0x1c7c01344998952 0x1b5c4718bf28a03 0x156c0ff88ae8abf) (w 0x1c7c28085090232 0x126c24c85470abe 0xb6c386868b0096 0x1a0c1e383c90946)) (q (w 0x19dc31983cb0a9e 0xf2602780e50c82 0xf2e36b88e3100d 0x65a24ccadf0c81) (w 0x30dc1d54197809a 0x128c02288828937 0x156e307889a808b 0x113c3f68365110d))) (q (q (w 0x1ab638e8020889f 0x8235ec4551811 0x146c1d746c78f0a 0x1904064810c8d97) (w 0x29c1c4808d061a 0x20410b8a6d0162 0x2cc099873f0dba 0x18c43388e31282)) (q (w 0x1c3407b80f100aa 0x27242b389270842 0x18f401046d58e96 0x2dbc244855901ae) (w 0x9bc0fc88971366 0x159c293874b0e7e 0x19040db85008c7b 0x1c3431b81330dba)))) (q (q (q (w 0xafc24b8c30836f 0x18442fb87b3092f 0x187c1a3874b12ba 0x20bc353886b0d66) (w 0x1bc43a485310d62 0xd741b3855f036e 0x218c16d82eb05da 0x114429886b11166)) (q (w 0x11c34541b78732 0x12c040891b014e 0x219448c8640814f 0xb6c1f7855f0266) (w 0x1d3c29886b11166 0x821aec2f10946 0x154a1b3ca91051e 0x142c05a8747051e))) (q (q (w 0x1d4c05984e50c82 0x29c42ea85a90d2e 0x16c22d83110bda 0xc1418089a300c6) (w 0x1d2c1b38a310592 0x1aa433d848d0e1a 0xfbc41786a7102e 0x1ac445982db0392)) (q (w 0xbc4251874f0a62 0x1bc41fc875107e6 0x24841de435d86ba 0x272c1d9838f0592) (w 0x1bc414880210196 0x1d0c1ef85a107f2 0x1fbc22c83ef06ba 0x14c435888b30d4e)))))) (q (q (q (q (q (w 0xd7616d84a30e9e 0xe3e52484db0cad 0x2d416a810d14cd 0x1f8c03e8b990bdb) (w 0xbc406083990c82 0x32c1c7874305d6 0x1fbc35985cb0e96 0x118c1ba845f0d4e)) (q (w 0x157c099882f06ba 0x1d3c29886b11166 0xe3e01082db0946 0x1f8c03e85ed1461) (w 0x1c7c0b145ed8266 0x190403980bf1296 0xbc42f681330e1a 0x168205fc37105d6))) (q (q (w 0x2e220b1c7430522 0x58c17880bf0192 0xb6c459855f071e 0x1ac4417835d08c6) (w 0x2fe251874f0a62 0xb2451c87150609 0x30743a98a311392 0x1d2c2f189eb03f6)) (q (w 0x117c45982db0e1a 0x2fc17882eb06ea 0x1ac4417835d08c6 0xd9c251874f0a62) (w 0x1c34178828f0042 0x16820b1c0bf0de2 0x1bc40b18743052e 0x2fe251874f017e)))) (q (q (q (w 0x17dc339856b092d 0x6d423e416392ba 0x12241e38bb504de 0xe6420d89cd0196) (w 0x2dc5e1815a86bb 0x169c2e785d71282 0x2dfc2d285af0bde 0x78c031805b050e)) (q (w 0x8407b8b6f051a 0x149c386874b06ba 0x16d42e580bf0e92 0x157c353886b0d66) (w 0xb6c29886b11166 0x10842d087430ea2 0x17c5388752816f 0x2a3424b435d8e96))) (q (q (w 0xe0415c829d0ea6 0x2a44028835d0e7e 0xfbc1d58a31078e 0x1c343a582ff08c6) (w 0x187c05f87490a4e 0x257416d86a710d6 0x1d44378828f0042 0x1ac441780b70732)) (q (w 0x16843a185310d66 0x1acc2e580f70592 0x78c0bf40518a62 0x2a3402f81630bb6) (w 0x16c0fd8753084a 0x257402883051346 0x1c343a580b70de2 0x1acc30f80bf0e92))))) (q (q (q (q (w 0x22cc41786a710d6 0x1d4416d85310d62 0x2d5a028c5a10e86 0x7e40688381036e) (w 0x125c5b78753053a 0x1d2c1f985f714e2 0x2fc3a4852705b6 0x1a9c43586b30c3e)) (q (w 0x2e1c2d087430ea2 0x11841b9845f07de 0x14c4358882f00a2 0xa741b1812c816f) (w 0x1c7c04182bf061a 0x225405780a90402 0x15405b86f10266 0x187c05f804b0e1a))) (q (q (w 0xb6c459855f0d66 0xdc42d087430ea2 0x1ac4417805108c2 0x1acc2e580f70a62) (w 0x80405340518a62 0x1d4c14e8b61057e 0x1bc409986d5025e 0x12c38681c907f2)) (q (w 0x1acc2e5861f017e 0x14c435888b30abe 0x344210805105b6 0x2f0c26540a996de) (w 0x17644a084bf0d2a 0xdcc1ba884706b2 0x118c1458295093a 0x1aa435c8b6f0152)))) (q (q (q (w 0x1ac441786a710d6 0x16c03181e30a62 0x2fc3a4805114b2 0x6ca054c74b05b6) (w 0x9cc14a81f3053e 0x2bc100871f057e 0xdcc37885f70266 0x2e1c3c383f106e2)) (q (w 0x154054845f08c2 0x157c02881e314b2 0x187c40b88b3105e 0x14c435986a70d62) (w 0x1d2416d870d0e96 0xc22028c0bf0096 0xfc01040a985c2 0x2de1488624807f))) (q (q (w 0x9b205fc54f0bc6 0x114c5d3412d870a 0x1d420bfc3130946 0x23a40fc41b38522) (w 0x3ac1fc889f053a 0x10840658abb0de2 0xc4c1cc8ba71612 0x5fc3a9853b0946)) (q (w 0x1d440d983d90042 0x15454388d88197 0x36c0de87530fd6 0x8425187490e1a) (w 0x244439f417f8de2 0x1b5c041817f0393 0x1bc41b882e10ce2 0x128c3a4878708c2))))))) (q (q (q (q (q (q (w 0x5fe3a180bf0042 0x5fa0f9c0db0391 0x8405f81f30fb6 0x4cc471417f8e86) (w 0x12a43a381d50b66 0x7cc21485e30832 0x2fc0bf84a30e92 0x32c3a180210ea2)) (q (w 0x5fe1f883528197 0x20da0fcc4db0c71 0xa4406541fb884e 0x2fc3a840cb8ea2) (w 0x4c4083812e84db 0xc7422481aa820f 0x9ce228830c8357 0x1ce41e5429f87d6))) (q (q (w 0x394320802b005e 0x1c6c58c8ba701a2 0x32c22c84a3053e 0x9b447685ad0592) (w 0x8be1178020853f 0x1d2417081f30885 0x1fa2184c0210946 0x1d2401081f305c2)) (q (w 0x1d4414884210946 0xd4e14f874304da 0x1d4c493824f0391 0x2a1c5f541c98e86) (w 0x15447183710266 0xb8438687eb123a 0xb8447188de86bb 0xa7c3a184a30e92)))) (q (q (q (w 0xd74070845b1216 0x13e4423830d03b6 0x840f981c900ba 0x1d2c14882950516) (w 0x32c25187490e1a 0xfbc136829f0e86 0xfe437883f507e2 0xa4418441c98ea2)) (q (w 0xc343a184f9124e 0xd762c58af88613 0x7440e9813314d9 0x147429a82450dae) (w 0x15ec14e8b610e7e 0x13bc2c5835d1222 0x141a0e8c70d0e96 0x840f981d1124e))) (q (q (w 0xd4c06583090366 0x1d44136829f0e86 0x82065c5e30392 0xae422641b389ce) (w 0x74617083ba8393 0x820b2c1650041 0x8fc010415d82ba 0x8fe121802083e7)) (q (w 0x82121c7df0041 0x904010426d8fc2 0x99613280208483 0x33a122c2450041) (w 0x31c01040cf846e 0x3160628020818f 0x82066c0cd0041 0x98c010415f82be))))) (q (q (q (q (w 0x8ae115802084c7 0x82116c22d0041 0x8dc138416782ce 0x5b611b816c84e3) (w 0x82184c8cd0041 0x228401043538d8a 0xd9e445802086c7 0x821c7c9cd0041)) (q (w 0x294c01040c18182 0xf1e4f580208777 0x821f5c9df0041 0x2184010400b8016) (w 0x110e4ee8020884f 0x8224ec7130041 0x26d401044db9552 0x141e543802089cf))) (q (q (w 0x8229ac8350041 0x2e64010455f9522 0x173e48380208af7 0x822ebc8490041) (w 0x38401045d996ba 0x195e5dc802081c3 0x82244c4890041 0x161401041d583aa)) (q (w 0x19ce52080208b0b 0x31820c9c1930041 0x212c0104695846e 0xd261a480208d2f) (w 0x8209ec2370279 0x9dc01042378c06 0xce619c802084ef 0x8207fc0ff0041)))) (q (q (q (w 0xf2401046039396 0x3a4071864a8043 0x152c116852481c7 0xf5c1cc849a845b) (w 0x126e14584a68793 0x186c3f785c508b9 0x2e1c4d6445d8c2e 0xd8440b86770c22)) (q (w 0x1f9c14985c10b96 0x6645a880dc86c3 0x1e1c3e8845f07de 0x172c1b086770fa6) (w 0x20143e2845d0746 0x169c1b484ca86c3 0x16942f984bf0d1e 0x5f4112840312aa))) (q (q (w 0x138412a8251091e 0x22cc35486b915a6 0x1acc30789b30d62 0x14b435388170fca) (w 0x117609a8b7c82fb 0xfa42ff86650861 0x10c640b86a10ae2 0x13f40928b2b0245)) (q (w 0x1eac2cc879c824b 0x12fe440820a894f 0x2402154ca8d0551 0x7ac14244cb873a) (w 0x8bc49541eb83ce 0xe741cd85b6845f 0x13e02784ea850b 0x1af21cdc1030bc5)))))) (q (q (q (q (q (w 0x16843a78b050212 0xe6c3a182b90a9e 0x2cb440686d689d7 0x1d3c29686b30b96) (w 0x10b427544fd81a2 0x1240e0819489d7 0x13f41c0812f03ee 0x4d420784470572)) (q (w 0xf1a0e0c4eb0de2 0x324416827102ca 0x291445686410a3a 0x18dc386818f0322) (w 0x1d0c0b4839b0de2 0x13ae15c83810e9e 0x181c266849b0d39 0x1d2423a89890e5e))) (q (q (w 0x187c2d0874b09d6 0x20bc353886b0d66 0x1d3c3a1852d0d62 0xe040b781c10e8a) (w 0x1682266c5670572 0x86c3a440b7816e 0x108415c838102de 0x114c3a1852d0d4e)) (q (w 0x21c089421b8e9e 0x2dc10d81910c82 0xe6c37886370832 0x114c35e874302d2) (w 0x2de15c83810e9e 0x76c28a85af08e1 0x4d408780fb0386 0x100c3358745081e)))) (q (q (q (w 0x1c343a581d105c2 0x153c2f1852d0d4e 0xf1c0b382950516 0x16841488527017e) (w 0x215409040bf8e8e 0x183c06d82a5161a 0x44e35388170d66 0x1a9c4358abd017d)) (q (w 0x2e4424a40bf8a5a 0x8e41de8511052a 0xa8405f856b05c2 0x21ac3f7874b054e) (w 0x14ec29681130d4e 0x100c28a40bf8b42 0x1f9456982e109c2 0x1a9c40b874b017e))) (q (q (w 0x75205fc5a10a5a 0x1d242d082910942 0x70439f4113817e 0x238c1b88ae68383) (w 0xeac16483050602 0x86e20785e283a3 0xf4c16d81d1081a 0x1ac445983d70732)) (q (w 0x7462208a0d0a62 0x178a11cc58f15e5 0xc060e8874302d2 0x12843a482cd0381) (w 0x22cc35384590ace 0x14b409a81d50d62 0xa442938301081e 0x7060e887430b42))))) (q (q (q (q (w 0x103c0e081130ea5 0x7443a18301026a 0x17d405f80368227 0x1974395874b06a2) (w 0x10a401886a7102e 0x1ac441786a90d72 0x14ec08987450a5a 0x95c43f40378b42)) (q (w 0x1974395874b017e 0x10a401886a7102e 0x1ac441786a90d72 0xe442d0853b0a5a) (w 0x1a9c3f780371126 0xde08987450a5a 0x14b4358882f03f5 0x38205fc1130e8a))) (q (q (w 0x8ac312824502ce 0xe041488747031a 0x18dc05b84cd0c82 0x130c39f801d0572) (w 0xed438680d101b6 0xfc418880f1016f 0x149c3a5845f170e 0x20bc35985cb0b42)) (q (w 0x1bc43a9852d0d62 0x44c3a280370736 0x9120e0c0bf02d2 0x59c122416582ca) (w 0x2dc3b1831082cf 0x2fc0e0842316de 0xdc3a9839b0de2 0x5a42d085270e96)))) (q (q (q (w 0x1d1429686b1105e 0x1f453640378226 0xfc422f40b78a0e 0x112c13940bf884a) (w 0x74620c8a9c8383 0x74c0e181db0935 0x43c08a831101f6 0x20bc05f83ef07ea)) (q (w 0x21a20eac52d0d62 0xcb442382a713ce 0x7544548aa5052a 0x205c417828b017e) (w 0x14ec29686a70d62 0x1b5a0eac70d0e96 0xdc41bd836f0126 0x1d142778051154a))) (q (q (w 0xdc3a181c10226 0x3ac04b4273861a 0xeec0e98a3916c2 0x1d4c13983ef022a) (w 0x149c38683c703aa 0x30431281130e8a 0xdc3a181c10522 0xfaa04bc30d068e)) (q (w 0x25c20c83bb05a6 0xdc3a182910732 0x14c452886b6812f 0x1d141dd82c903ab) (w 0x9ce01b87430226 0x1b5c13983ef16ed 0x1d1414880970266 0x75436b40978226)))))))) (q (q (q (q (q (q (q (w 0x21c20eac1130e8a 0x4cc2f6864101d6 0x3f455582c903aa 0x25c18e84070896) (w 0x189401b87430182 0x7f42a785e30522 0x75620d8a70812f 0x18f20fec0970ea2)) (q (w 0x183c2e581c110c6 0x14b402886b30c3e 0xe6406483b105aa 0x1d4420d81130e8a) (w 0x1d4c01b8743012e 0x85c001427383fa 0xdc40568aa309a6 0x10840e084610106))) (q (q (w 0x1904046805110c6 0x1ac441786370266 0x9cc20d83990e1a 0xdc3a180970ea2) (w 0x2b629681130e8a 0x187c30785cb0c79 0x25c3a8852d0d66 0x13620fec1fd0ea6)) (q (w 0x20bc139c6710842 0x1d0c47183990d62 0x2b436b837b006e 0x14b4089874503fa) (w 0x29c42a88c1c815b 0x25c3a880370e86 0x151c0e281c283fb 0x1d2424b85630dce)))) (q (q (q (w 0x190449f8191031a 0xdcc17e807f0bee 0x11841c484d30166 0x16c21081c1000e) (w 0x2dbc02a806311c6 0x3dc4ae886301da 0x20bc0db8611183a 0x1cfc30f85cb10d6)) (q (w 0x14435986a70d62 0x7f43a9853100be 0x1d0c1cc870d0e96 0x1d1404b8751006e) (w 0xde05686f10226 0x3ac0728c1d0931 0xe6444183d108a2 0x14601b874f07b2))) (q (q (w 0xeac19f85910ac9 0xe6422881c1183a 0x1fe01b874f07b2 0xf2c30f81710155) (w 0xb24017802b0042 0x1d143a980cd0b5a 0x113c320873f04d6 0x3b40cb840d0f1e)) (q (w 0x1a2c068868301ca 0x2c4c1e78ba7030a 0x1c34028804b00fe 0x1d3c1ec83990946) (w 0x612010c54f006e 0xa7c3a2870d0436 0x110401080370e9e 0x1d3c010829f0e8a))))) (q (q (q (q (w 0x1e241814021806e 0xa1417083ab0592 0xdc41c286d711c6 0x89c2368469026e) (w 0x843a184a30e92 0xdc3a7859707ba 0x153c2f1840f0057 0x4e4206802a80a3)) (q (w 0xae01b874f00a2 0x32c3a184a901b9 0x1d1401080370e9e 0x12a43a7402b8056) (w 0x843a180dd006e 0x1084127875280a3 0x843a1873f0056 0xac22380510ea2))) (q (q (w 0x1d3c02880cb0e8a 0xa443394021806e 0x1d141ee87510042 0xdc3a780510196) (w 0x14406587450b2e 0x11ba010c0370e9e 0x71c434402b8716 0x254411a82f6806f)) (q (w 0x279c0ee874c80a3 0x226c020881280ff 0x25e0a78b948083 0x912056c41110b5) (w 0x1882059c14b028e 0x1e2c48280391412 0x8c16483390af6 0x144c240847f029e)))) (q (q (q (w 0x158428d89b304a2 0x32e29a87050f8a 0x15d406589af0d01 0x36c3da87d3054a) (w 0x17c37c40cb82d2 0x32c3cb879b0f3e 0x2b1c43a8535098a 0x32e2ca84af081a)) (q (w 0x16540848be715c9 0x1ba4210802a8227 0x17043298b2d0786 0xa9459b811d0c1a) (w 0x165445781130fa6 0xea43df80db05c2 0xae20684af0e66 0x32c01584af0f35))) (q (q (w 0x10c42a0862a8057 0x20543cf82a51366 0x2e5433184c502ae 0x1aa433d84590962) (w 0x1ac445986a710d6 0x6bc23a8797051a 0x14bc359860f043e 0x1e5c4d98c068227)) (q (w 0xa9443a879e828f 0x6bc08982cf028e 0x11d4359860f0086 0x14bc353886b043e) (w 0x10e01582ab0196 0x7ac58685390559 0xa9445580410d82 0x1be420a88750f3e)))))) (q (q (q (q (q (w 0x205c307828f050e 0x14bc359828d0d4e 0xac0cc80430f2e 0xae01581690196) (w 0xac06e83b90f35 0x122431886f88083 0x1e5c4a18b9f02ea 0x134c284404380da)) (q (w 0xa942b98a8109ba 0x10043cf8bdb0842 0x203409b838b15d6 0x80410486df0b2a) (w 0x10342f488170086 0xaac29586b30d4e 0x104293826f0042 0x10439482490056))) (q (q (w 0xdaa015c02b0042 0x1e2a020ca130b4e 0x10e010807100de 0xd52065c0c90bd9) (w 0x1fbc2a684df085e 0x6345d44113902e 0x195c010414781de 0x1ae03584728297)) (q (w 0x55e2c884a909fd 0x159426289630901 0x1b414786f90836 0x1e4c0128475171e) (w 0x164425187950952 0x5c60cc81570f22 0x5d603685b109e1 0x25040794191829e)))) (q (q (q (w 0x3dc078895d00c6 0x82079c5c9105e 0x5c60b88197895e 0x6de25589ff0041) (w 0x29f20e0c1710f36 0x2fc188849b13ce 0x1acc30f853b06f2 0x1ac441786a7102e)) (q (w 0x53c0f941c58a5a 0x7ce53d89c483d7 0x252c2838aa101c1 0x10bc2a6878283fb) (w 0x19ba100c6a7102e 0x1f9c5ce421b88a2 0x8d61ab8432844f 0x9be28788eb161a))) (q (q (w 0x9b2142c2650e49 0x85c0ec426d81da 0xa7e046812683b3 0x2b2100c2dd0401) (w 0x5a43b640ad8b2a 0x10dc21e8324855b 0xbf635582c085bb 0xb741a082db0741)) (q (w 0x12ac01082c905a6 0xb76254878b0582 0x1192180c58f1665 0xf5c17e87370b2a) (w 0x1cca16ec2c105ba 0x5a406e8303895e 0xc763558646861b 0xb7432582d3061a))))) (q (q (q (q (w 0xc72186c2d90582 0x1cca18ec2c102d2 0xb74325831d0952 0x169216ec30d0582) (w 0x27cc34784251452 0xcb44d4430d88f2 0x7343978607061a 0x197c23a84b1172a)) (q (w 0x1acc30f82c90c7e 0x205c43586a90cf6 0x14b4358882f0d4e 0x192c24f86490c8a) (w 0xb0439b82dd0cce 0x21bc4f3887e839b 0xc9c0a488690ade 0x67c16c85390ada))) (q (q (w 0xb2431f81cd091a 0x1ac445986a7102e 0x192c24f86490a5a 0xb0439b82dd0cce) (w 0x45c16c414985fa 0x1ccc17e87370b22 0x5261608149022f 0x2fe51980bf1359)) (q (w 0xb0408b831d0291 0x820a4c4a9022f 0x6dc08b419f8956 0x1e2a08bc1490f16) (w 0xa3c377859b13fe 0xed40918667004a 0x192a0a4c117029a 0x52408b814d01ba)))) (q (q (q (w 0x48a06ec6470042 0x73c1864149822e 0x73629686a7102e 0x124421281630be1) (w 0xbfc17d846308c2 0x181c1c681cd08fe 0x129432f84750e5e 0x1acc30f83b514b2)) (q (w 0x1a9c43586a90cf6 0x199c29686b1105e 0xeb4324863f0292 0x45c0a6864501ba) (w 0x52606e83030c8e 0x3740a484ed0605 0xadc35d40dd8c8e 0xc5418d832102d2))) (q (q (w 0x33a0a4c64701ba 0x33e1d783ab0836 0x12bc06780250041 0xf520a6c3d90952) (w 0x2c7a0b1c2c50586 0x154c32c84750bb2 0xc4431c85d51282 0x11841f9837305fe)) (q (w 0x25740b1842108be 0x344031867b105e 0x2dbc52c86a90d62 0x8425586450a62) (w 0xc8418d863f13fe 0xb140a6878b062a 0x6c091866701ba 0x192c323811704ee))))))) (q (q (q (q (q (q (w 0x2a342d1401b8292 0xe340e68b7f0962 0x187c23a872f0c0e 0x21ac354867b0d66) (w 0x14c4358882f0d4e 0x58c2528b1e82c7 0xa3c6168a710c92 0x19144ff8a590042)) (q (w 0xc54190863f036e 0x48c333814d0f16 0xc6c00d81490c96 0x45c32380dd058a) (w 0x3764788b7e8037 0x38a091c451162d 0x110410d40e381da 0x5362518ba68293))) (q (q (w 0x167a03bc58f00ed 0x3428041638192 0x86e08b8584839b 0x21fa15bc4e10925) (w 0x12d453942c1896e 0x1fe0f0807e85bb 0x44a05bc00d016d 0x11d401e411385ca)) (q (w 0xb9618782f8807b 0x8210ac2150041 0x1294010415d82ba 0x86610c802085f3) (w 0x82107c20f0041 0x1bc010407180e2 0x57e0af802080df 0x82131c2630041)))) (q (q (q (w 0x624010418b8316 0x61e0c380208313 0x652010c2690041 0x6640b541958332) (w 0x5b60cc816c82d7 0x1ca03ac19900e9 0x66413840738332 0x6660cc826a84d3)) (q (w 0x135a135c4b70991 0xa4400d427188a6 0xbf61ad819685f7 0xb4217fc4a30cbe) (w 0xdd4435896f0852 0x1ab407b86bf0b82 0xacc0bf83b7058a 0x199c115801b022e))) (q (q (w 0xb8425486450fb2 0x99403684a30cbe 0xbec17f8659032e 0xa5c22142b38f16) (w 0x192c08b801b0b5a 0x45e17d878b0566 0x14c408b42b394b2 0xbfe4f383be858b)) (q (w 0xbfc434829d04d9 0x18fc29d828b052a 0xbec13181170036 0x9b4302864884db) (w 0xbec034822b04c6 0x1a9c40b82b300da 0xf5c59c426d858a 0x1a434d838b0b1e))))) (q (q (q (q (w 0xa5417f43038566 0x192429d88970516 0x18fc13686590606 0xacc03680690036) (w 0x1a9c40b86b30c3e 0x79c137426d858a 0x79e1288255044a 0xb0c2108a0d07a9)) (q (w 0x199c10d8a3f0166 0x6c1cc82fb04da 0xbec14b8443022e 0x286416840b38036) (w 0x2b5c1e1856b0722 0xb843f780db023a 0x86e23a886b1512 0xf041c887c70d39))) (q (q (w 0x29a4170886b05a2 0x130c59642258fde 0x1634346837d0622 0x98c18389ab044a) (w 0xda410d86590306 0xbec31f82e11566 0x1aa433d86b30b96 0x1ac4459886b0fde)) (q (w 0x1a9c17c865f08ea 0x2cc325801b0a5e 0x27fc08b401b822e 0x79a00dc6450036) (w 0x14ec1528b0d052a 0x45c0db801a8167 0x79e1ce848a8037 0x59628e80c702c9)))) (q (q (q (w 0x4645b0811f0109 0xf143e24085818e 0x86e26f881a823f 0x85610a820f0385) (w 0xec2128c58710b9 0xcbc1cc82d50192 0x165c022426d8626 0xe6438c404587b6)) (q (w 0xace14887d084df 0xf7405682970fa1 0xb4c1a280830e0a 0xb0e1c383dd0816) (w 0x6940bc80230475 0x193c4468a691286 0x18b44df806d05c2 0x8ee26882c2834b))) (q (q (w 0x79c08b80390115 0x17cc31280870b72 0xa5c14a82910e0a 0x9d40f480ad0fa2) (w 0xd3c10487c5057e 0xd1403c809f0146 0x186c2dd838509a2 0x8ec3748209034a)) (q (w 0x1e6c3df847b00da 0xf7420582d304de 0x25b201cc4a1033e 0x97c12e829d0a42) (w 0x1fbc0c4883301a2 0x114c38d4079902e 0x22e06480ba810f 0xb5c3d08253032d)))))) (q (q (q (q (q (w 0x39407686f70ede 0x114c589808b0bca 0xe6425187a30e42 0xd72045c08701a2) (w 0x1c8423d8901010a 0x10645c98625010e 0x6ac1cc808b0c06 0x39408b40858946)) (q (w 0x21c04287a105ae 0x1fb417686250bca 0x22c30184191726 0xe643d484a30356) (w 0x106416983b2810b 0x22e16b85e4810f 0x1a9c30788170165 0x2b2c08b409f8d66))) (q (q (w 0x1a941b340ad92ae 0x6640cb40b3819a 0x288c0a340bb93ee 0xb6419e833f115e) (w 0xe640088009019e 0x45a004c5910952 0x33e28688570192 0x652072c3991479)) (q (w 0x39c44c825b03ea 0x1bc0cd41178466 0xa9c2708998828f 0x66e17b84d68313) (w 0x69661b84191461 0x12b20f3c43d0ead 0x14dc5a141e98e1e 0x84c11241f5887e)))) (q (q (q (w 0x22cc5598369060e 0x19ec3f7886b0306 0xb8435486a70d62 0x6e41e0421388ea) (w 0x1dea0dcc9931036 0x7d2112c7c106b6 0xf5c1d0858106ca 0x6a0fac43f0732)) (q (w 0x3e00c8015001e 0xf5c4b581b110a6 0x10ec222800e802b 0x6c60ae83088033) (w 0x8da119c15f047d 0x8de131818701de 0xc420d8c2630361 0x29c5b0423b973a))) (q (q (w 0x6a614681a884a7 0x1bfa137c3e50f95 0x91213ac7c10676 0x24c00742c38a46) (w 0x7060e0802a858b 0x3c224840903d1 0x7a62c3855104a2 0x1acc2e581e516dd)) (q (w 0x24fa0f2c5ef0a5a 0xbc40c5806f01d6 0x94614782748317 0x7dc0ca42758522) (w 0xb4e11681c283ef 0x31e06389910489 0x155a024c04903ed 0x152400741cf839e))))) (q (q (q (q (w 0x10fc2c782390afe 0x1edc0f486fc83ef 0x6bc0d480f083d3 0x1a432141a9843e) (w 0x41e083813c8473 0x29c4176c405001d 0x51a178c1090aa2 0x32c007801b0106)) (q (w 0x7c14381a8828f 0x172c30787c10ef6 0x2614148852d0d66 0x4cc0fe401f85e2) (w 0x1adc00d86eb00de 0xeec164833705aa 0x9120d4c0c10832 0x189414e85830a3a))) (q (q (w 0x8e407b41fd82be 0x26cc01b886903be 0x13bc08d801b03fa 0x13e406081a9001e) (w 0x1a9c43585cb0732 0x1acc30786b11166 0x13ec22641a98a62 0xca0efc5490b06)) (q (w 0x1acc2e5860f1366 0x67c16340338a62 0x4c40ef81010502 0x12c0f18033053a) (w 0x4407583d505b6 0x1c1c0a187c90732 0xbc43e0877b0352 0xcc464819a8067)))) (q (q (q (w 0xce29886b30b96 0x2ac017819f05b1 0xdbc16d830500aa 0x1adc37583830126) (w 0x3fc51882150592 0x13bc08d841f103e 0xe640d480330626 0x1dec35888b30f82)) (q (w 0xbe00f82f10a62 0xce5ab804d07a9 0x118c14a8ab70371 0x181c5dd83f10516) (w 0x187c2b3872f08ea 0x1a9c43586b30b96 0x14b4358882f0ec6 0x3fe09980b6809b))) (q (q (w 0x864080c133028d 0x3040cf86e30263 0x67c37e419b89f2 0x64a0cdc19b0353) (w 0x13447b870107de 0x1aa435c867b052e 0x3fc371404d8a5a 0x6a4060801b033e)) (q (w 0x1a4026819b0236 0xa5c178839914b2 0x15426d86e4809b 0xcdc10a8a590d6e) (w 0xb1c1dd822d0592 0xe64007819f0832 0x1bfc27c86b11166 0x1b941c184da8327))))))))) (q (q (q (q (q (q (q (q (w 0x85452c805500d2 0x1bfc0c984ef103e 0xbc2968297009a 0x4c4370402f803e) (w 0x13e40608a5900d2 0x13617887ab0b7a 0x6c03480ff0dc1 0xe6408d80c114b2)) (q (w 0xbc3d5804d0b7a 0x6a00fc2f1003e 0x3600b800d0026 0x832009c2f9003e) (w 0x67c3db40178c16 0x1a9c43585cd08ea 0xae417887c10a5a 0xe64076886305b6))) (q (q (w 0x7e17c80130522 0xe641b1855f07a9 0x334119402f801a 0x8dc01780e70036) (w 0x4c00f822b04c6 0x1ad408c81f48027 0xbe400fc58f002a 0x218a009c9ff0026)) (q (w 0xd24169402f814e 0x24461b800f08ee 0xf54097836d0096 0x32a026c00d0732) (w 0x132053c133016e 0x2e8407583d504a6 0x141c09980a70036 0x3427c80c10732)))) (q (q (q (w 0x29e0a18016809b 0x114c00940b7955a 0x3fe61b8a308027 0x46e14581c505fd) (w 0x4cc59f82c5015d 0x12dc5868144815f 0xe0c00741318976 0x64e10c8b3f015e)) (q (w 0x66e10e8b4511d5 0x24c2be845117fd 0x3409980ed0706 0xdd411383108353) (w 0x3ec09541b9884a 0x64e099819283bf 0x3dc36d81f580aa 0x7d437641fd8052))) (q (q (w 0x7742ad422781ee 0x138c2b981f10da2 0x1ba2116c2a50856 0x7d601480f703ea) (w 0x10ac1b984df1679 0x1b442e581f48467 0x94e15283e110de 0x26cc14682390631)) (q (w 0x22cc41782bf035e 0x1a0433f861f0c1e 0x1b0a0d7c21f143e 0x1ed20a0cbd50282) (w 0xcc419a81af033e 0x1efc11982530be2 0xa943e281030a9e 0x6be1f78a710fa6))))) (q (q (q (q (w 0xff41168b9d0cc1 0xbac0a0422d8be2 0x22544dc86bb14de 0xc9c19883750283) (w 0x153c0d78253045a 0x1f4c1cc87c50206 0x19320d7c3ef14e2 0x18ec1468b9d0dce)) (q (w 0xff421583730cc2 0x402116c7c50be2 0x40631b82190352 0x1ba45ea837b1379) (w 0xf84212810104a7 0x1ba2140ca710fa6 0xb1644a81010f4e 0xb12169c1e10865))) (q (q (w 0x1de4140822d0662 0x1f4c081854f035e 0x6be0cb83ef14e2 0x4f4072422d9806) (w 0xf644768adf0d2a 0x8b409ec4a30732 0x65c15983ef035e 0x146c0198be0835f)) (q (w 0x3b41ae857f04ce 0xce2c584a30572 0x17c2116c45105e9 0x6bc14887c50696) (w 0x7441d3830a84cf 0x2ad2140c1330106 0x4441d58781017a 0x4cc041828103a2)))) (q (q (q (w 0x26e413689e504a6 0x10843df87050732 0x341f782910fa2 0x32c1408576817b) (w 0x22541298a6f001e 0xcc40a04111801a 0x116c21585f1064e 0x29c43e98111084a)) (q (w 0x1f141f787bf017a 0x1c1414887d10732 0x187c2e58040817b 0xc0b681d88083) (w 0xe241858aa3045a 0x4cc065808309a6 0x108412984511372 0x1c1414887d107de))) (q (q (w 0x1f42001c00d035e 0x1ca041c29113aa 0x13cc057836f008e 0x2d410880990706) (w 0x3444a8bb501fe 0x41c40b867c808f 0x279400d85c1011a 0x2d606480c301ee)) (q (w 0x1b740a988b70ef1 0x11c16481b50f6a 0x11e0068a31176a 0x2d454d837504cd) (w 0x1f441f78253008e 0x20c3e9806d0e0a 0x6bc14880bd0006 0xcc446984b28007)))))) (q (q (q (q (q (w 0x109422d842b0be2 0x1b404187d30006 0xa3c14887c5035e 0x3b400480e48007) (w 0x1b2429c88390ee6 0x2fdc34888590aba 0xf6456f84210952 0x16441cc81850b36)) (q (w 0x34251810b0f86 0xa440d783ef0f82 0x1f52023c0030946 0x217429282610af2) (w 0x1ee2041c0df043a 0xb1c16c808303d2 0x12a40cc80ef035a 0x14f43c782c905f6))) (q (q (w 0x6142cd83d915be 0x40c25188d10732 0x205c0cd4083801a 0x1dac07781ad0cf2) (w 0xb2417d877b01be 0x2b7c29e8ba50842 0xe640c2859b07b2 0x216446040b5801a)) (q (w 0x11c04180b50b22 0xfbc0d782910006 0x20e00480ce808f 0x1edc0c2822d0b35) (w 0x20a05ac00d07de 0x2ea041c00d07b2 0xc05a808307b2 0x4f2023c0470522)))) (q (q (q (w 0xc02380b587de 0x66422980328007 0x2b7c42e82d88067 0x12a41cc859b07b2) (w 0xc1f683ef0b22 0x128c0088116808f 0x112c01786dc8023 0xbe0068133073e)) (q (w 0x1de2023c0470169 0x14435d40b5885a 0x1234235838506fe 0x11c00187a907ae) (w 0x110456f857680a3 0xe641f780510f7e 0x11c00187a907ae 0x2f440074051801a))) (q (q (w 0x1654220813508ba 0x30e037801a817b 0x1dc2c7845d001d 0x1444f14077826a) (w 0xf5c3d44051808e 0x3a064c0470006 0x165409686a303ce 0x32c02887d08197)) (q (w 0xc3d484410192 0x6aa001c3ef008e 0x1c9c1c2800f0872 0x1b44b140478602) (w 0x209c30a40518ed6 0x2f542d540c986e6 0x10f41e440cf8dd2 0x101c00740df886e))))) (q (q (q (q (w 0xdec47340ff8832 0x8ea083c6e917aa 0x118c43681dd06ea 0x19dc455886f112e) (w 0x172c3f988170c3a 0x42e15285c10b92 0xa443e8889503e9 0x4463e280030216)) (q (w 0x4443e981d50565 0x225408041118f52 0xc08382b30203 0x300c08887790f52) (w 0xdcc0dc87d2820f 0x19dc3e8846303aa 0x17242e582910c3a 0xc036861301ee))) (q (q (w 0x300c08387a90f8a 0x4460d2800e820f 0x218c291804904c1 0x340e140498096) (w 0x45e00688ac8097 0x157a096c00d0561 0x342e7413d801a 0x5b60068bbe8283)) (q (w 0x22ba070c00d01c1 0x3423e4199801a 0x69600684128337 0x2d820d5c00d0aed) (w 0x340c241ad801a 0x6be0068bf0830b 0x2b20e1c00d1301 0x3400440ad801a)))) (q (q (q (w 0x3600682148013 0xf5c20680df0195 0x7664f187d08197 0x41e1598125020d) (w 0x4be0768049025d 0x5ce0b9807f0345 0x3920d1c7fd0371 0x102c00740e581da)) (q (w 0x249206fc43d01be 0x71c2e3822111ea 0x293c07b8601059e 0x146036815300a2) (w 0x3720dcc2910f81 0x18c38d85a70842 0x1fdc07b80d101a6 0x1f543e482a50216))) (q (q (w 0x245c148821f090e 0x3da069c4a30372 0xdcc03686130346 0xbc10b819a81bb) (w 0x24072402f8896 0x41c1ec84a30176 0x9fc06e85888013 0xf641cc800301a6)) (q (w 0x41c0cb8009020e 0x1f3402887b88007 0x12a425180030f86 0x1bea001c107032e) (w 0xa3c09281070106 0xfb408383d90176 0x65a001c003020e 0xc2c5878f0066))))))) (q (q (q (q (q (q (w 0x3ec0254003820e 0x2f4c3c5812b011e 0xe0c049857d004e 0xc4c1bf84f68013) (w 0x2cfc4478c4a8067 0xdc402180af0162 0x11d406781a70266 0x1e6c170819f0f6a)) (q (w 0xabc118404390ae 0x1de4021800d0a8e 0x363cd81bd0852 0x1f4c0848bdd035d) (w 0x1f4420d800d0087 0x1540c98bd4801b 0xf7c148800c80ab 0x1ea414787050006))) (q (q (w 0xea4159400d8f7e 0x3600680030f36 0x1952041c32b0c25 0x354041868d0082) (w 0x10a417187eb110a 0x10603683b705c2 0xa3c382841b0086 0x1f143e883a90f7e)) (q (w 0x343d480030f36 0xb5c365400d8522 0x30ec22e8ac88087 0x1654206828f0e0a) (w 0x2be3e88421001a 0x2c65ec8c3b0d75 0x2af43e986890d99 0x14e426e87b50212)))) (q (q (q (w 0xe142338509033e 0xcc10780b109a6 0x16542068c030332 0x1f441d487bf001a) (w 0x2ee05780030f36 0x288c01c88290f69 0xad405884d310a6 0x165420681350066)) (q (w 0xd6c3bc8c030332 0x1efc05780bb04d2 0x1f441d4840d0b2a 0xa4400680030f36) (w 0x103c27c8076801b 0xe615a8aec8067 0x1e7203bc4331049 0x1fbc2c940af82e2))) (q (q (w 0xfd41ba86be8163 0x32621580c88177 0x1c403e810d0325 0xc14880ae81a7) (w 0x1c406140af801a 0x30e069801a80e3 0x3a069c1970019 0x214c21d801912ce)) (q (w 0x19d43d7401987ba 0x3425187730952 0x1443b840dd81a6 0x3741ad87750952) (w 0x37606980af001a 0x13d42e080b10105 0x20e147805d121e 0x13cc0e6808f0035))))) (q (q (q (q (w 0xc5c07e800f06be 0x844048819b024e 0x54c0ce86e50266 0x12a40b686370f5e) (w 0x66406881b50376 0x153c2c8841b0106 0x11642b380dd0006 0x1eec14786ff0852)) (q (w 0x3425180af01a6 0xe00684a30372 0x1bfc041c1350031 0xc3d18597051e) (w 0x1dfa001c00d0946 0x23e267800d0b22 0x289a020c28f0081 0x2c625b84b90d0e))) (q (q (w 0x10a405882910081 0x2c6254800c8083 0x2c43d080830df9 0x34c0018041051e) (w 0x1440068591015e 0x341f6800301a6 0x2bc06980030082 0xaf425487b08083)) (q (w 0x3406982e10082 0x62001c003015e 0x4240dc4019826e 0xae41ae81c9001e) (w 0xc3e1858b01ba 0x8f2006c00d0946 0x1ee41478709011e 0x75437e40038006)))) (q (q (q (w 0xa4414780b10f6e 0xaf402840038006 0x3417080d30006 0x165c0414003815e) (w 0x106265801a801b 0x9ca028c16d04b5 0x27fc001408380d2 0x2be0f687c0811f)) (q (w 0x2c638381690df1 0x12dc0a28b0d0f99 0x6043d140d38976 0xdec13940dd8006) (w 0x37617c80dc81cb 0x172c615889503f9 0x3743b6877b0d66 0x1e7206ec0030a62))) (q (q (w 0x225405e41078382 0x37417c8274817b 0x172c39d822681bb 0x1f541478709112a) (w 0xc29886b30026 0x150c5cd80b08213 0x1e743cf8587051e 0x1df2058c0030212)) (q (w 0x2c2084c76d0026 0x313404140dd81ba 0xa3c37f81010dca 0x1ac441787a30f82) (w 0xbe41cc80030a62 0xbe4057408381ba 0x20e001808301bb 0x20e04182f904a1)))))) (q (q (q (q (q (w 0x20c3cb801301a5 0xc29886a7102e 0x1f54009879c8107 0x20c1da80dc8203) (w 0x20e00189ff0006 0x42e34c89c909c9 0x49e25b872b0f49 0x392041c2910105)) (q (w 0x396358882f00d2 0x4ae3c880130f59 0x21040e5828703c9 0x183c357821f02f6) (w 0x205c098886b0b6a 0xc29486b30d4e 0x26242b48868828b 0x17ec0ad820b08ea))) (q (q (w 0x17bc2d78b910ba2 0x1fc34f41538006 0x2e40a9407f8006 0x1aa400382870446) (w 0x51401481310b6a 0x1acc14685cb01e2 0x1fc52c806300b6 0x14a4353886b102e)) (q (w 0x3a003c0830006 0x1c058405b97b6 0x1e5c00987cc800f 0x1e148800680ff) (w 0x1dea058c1690f55 0x174c0ad40b9855a 0x60c2d3851308ea 0x3c452c80d900c6)))) (q (q (q (w 0x1acc2da85cb0ffe 0x14a435387ef14d2 0x23c04180070006 0x2a3441b85f68007) (w 0xbb2003c95d0c22 0xec52c4063882e 0x14c435985cb01e2 0x1ee400987928077)) (q (w 0x23e0b68a568107 0x3c638480130df1 0x287a0a2c3f50a89 0xca0a9c0f9098e) (w 0x123c5864033888e 0x5b40ef804a82b7 0x24e04983830afa 0x5ee13c81d1001d))) (q (q (w 0x1f40b6829f0035 0x18dc07e810d0102 0x66c28f81d680fb 0x3fc03e8457186e) (w 0x2060038c3080fb 0x12840d4802f0221 0x164c135402f81da 0x1fbc12688b314d2)) (q (w 0x48435386b10546 0x36c02e82e10a52 0x1894161838e821b 0x2ac09d41118006) (w 0x65406081ef0112 0x13c345801b00e6 0x8b4431812f0092 0x5b4076839905ae))))) (q (q (q (q (w 0x126001822b011e 0x6c03183a50245 0x22600180c5019a 0x17c4eb84890df5) (w 0x23e00182490a4e 0x2ae20d880f15f5 0x48e0db84a90fa1 0x1ea2045c0cd0115)) (q (w 0x64412340cb8196 0x256c0f5412f8006 0xc097808902ea 0x1efc267824913ae) (w 0x67c0db81230942 0x9dc0b380488113 0x48c25084590c4a 0x2243bc822b033e))) (q (q (w 0x202044c003036e 0x205c47a867702e6 0x17042e385cb10d6 0x1c14097c0f70103) (w 0x12843e987bf0112 0x1b43e28123184a 0x6dc06581b7033e 0x1de2044c4a90246)) (q (w 0x12843df40cb8296 0xc31280aa8247 0xd844988a208157 0x4ee03687c50852) (w 0x1c1409d8c250fa5 0x11641ef84cf0156 0x6dc3e880890f36 0x6dc3e88c1b033e)))) (q (q (q (w 0xc11740898952 0x47449c82548297 0x296c08d82be82e7 0x1acc30f82a5052a) (w 0x14ec29686a7102e 0xfc019879e8237 0x22a0bac00301e2 0xa543bb408b8006)) (q (w 0x624437828b0323 0x17042e588170cee 0x25e20cdc53b0192 0xa5c044419d81a2) (w 0x19dc15181908347 0x3d42e085cb023a 0x1c14312839500aa 0xa2c1da83df0f8a))) (q (q (w 0x1ea406d805d15a2 0x58406f405d8006 0x2f3206fc3d712f2 0x12ca0b0c3fb01f2) (w 0x73c16e832d01f2 0x3da07cc53b1152 0x48c152806d0336 0xfc3d487c50112)) (q (w 0x646001819f036e 0x16fc06886330979 0xdec1048627161e 0x5dc229804d0dd2) (w 0x1ea41cc819f00da 0x6dc0c887d3007e 0x1c140db81230006 0x6dc3cd81a3036e)))))))) (q (q (q (q (q (q (w 0x1341ad8122809b 0xb02026c1b7033e 0x5141f885dd0152 0x117c0fd865d024e) (w 0x1164214872b0062 0x1a9c40b86a90d72 0x2a629d86b1105e 0x44c34684030cd9)) (q (w 0x78c29686a70fde 0x58407c412385c2 0x1ac445986a90d72 0x3e629d806d0a5a) (w 0x22c07380ef0035 0x23ba045c3d701be 0x37e001822b031a 0xbcc0bd807500a5))) (q (q (w 0x12c01c818d012a 0x103c312810f01f6 0xe600180e9026a 0xc0db804d0195) (w 0x1de411582448097 0xc312804d036e 0xfbc14185e680a7 0x1243748a3116b2)) (q (w 0x59c029814f005e 0x12c11587050c4a 0x1de404587a90942 0x4bc00181b7009a) (w 0x1efc025806d0f8a 0x1e6c04587a90942 0x14e0db804d0ef2 0xb6c02786ad0209)))) (q (q (q (w 0xbc13880490dd2 0x18940b3812d01da 0x1284025806d0456 0x1de404587a90732) (w 0xc04481b7009a 0x6d40248a30805f 0xbdc09e8195083e 0xae43698271009e)) (q (w 0x1284044854f01da 0x6dc3bc808b0456 0x1f4c0178003009a 0x6dc3cd804b00a6) (w 0x24c1088008805f 0x59c0a5807d02da 0x1c1406881330c4a 0x4ec3f580cf09ba))) (q (q (w 0x8ac2b384290646 0xb840448459076a 0x1343bc84a10f7e 0x6dc025806d005e) (w 0x10c3c540098006 0x38435d80df0576 0x59c04383950c6e 0x1de415c822b0c4a)) (q (w 0x278c001804d036e 0x11641ef80090fa6 0x6dc0178089076a 0xe4063878a8013) (w 0x4d431b840f0456 0x8ac31281670006 0xbc1da804b0942 0x243d4804d0ef2))))) (q (q (q (q (w 0x2244f18003036e 0x2eea004c4a9036e 0x3240bf80bb09c2 0x14ec170806d0646) (w 0xe6006899a805f 0x1940d080230609 0xd8a011c6290bbe 0x8fa021c0030c4a)) (q (w 0xc12140498006 0x13600182408097 0x1892027c0030489 0xc06240538006) (w 0x1d600180cc80cb 0x8aa03ec00302b1 0xc18440878006 0x22e00183528113))) (q (q (w 0x6ca049c00306c5 0xc1c740958006 0x30600180c08177 0x8a2062c0030665) (w 0xc1f540c98006 0x2e001800a8197 0xa6a066c00304f5 0xc01240cf8006)) (q (w 0x37e0018426804b 0x139a070c0030939 0xc36340e78006 0x3b6001853481d3) (w 0x175a077c0030281 0xc01f40fb8006 0x4160018672807f 0x154a087c0030d2d)))) (q (q (q (w 0xc13b412f8006 0x5060018338827b 0x9920a5c0030c05 0xc010414f8006) (w 0x566001815e8043 0x98a0afc0030509 0xc0ae41618006 0x59e00181b082bb)) (q (w 0x2ca0c6c003046d 0xc0b240b38006 0xe00180c682cb 0x2b4c14582950469) (w 0x17c38340c792ee 0x138426f8bba8323 0x46608c81f6832b 0x1f420cdc0210e45))) (q (q (w 0x4ac3d4419f87c6 0x19c5268b748343 0x3f40c940678412 0x3ac046806f0252) (w 0x8e452c406f8266 0x26cc4e881c7011b 0x1acc353860f102e 0xa9401288690a5a)) (q (w 0x17e425f40eb8012 0x2dbc2f785a51282 0x274409881c70512 0x183c2e58817112e) (w 0x3f635986a70c3e 0x1b9a094ca5b05a5 0xbfc43482a70552 0xa2c14a8a33038a)))))) (q (q (q (q (w 0x1a9c40b853b0ec6 0x4c629686b1105e 0xb2409986b70db5 0xe6420d813d0196) (w 0xb3c03e41a38012 0x279c285847f0902 0x21a401b89f91862 0x1a9c40b86a90cf6)) (q (w 0x14b4358882f12ba 0x1c3d986930ba6 0x4c43bd81a30dea 0x14b435888b3105e) (w 0x9407587710eea 0xb2c3c640378012 0x82c546837b00d2 0x17cc0a285f9113e))) (q (q (w 0x8cc15b83590b4a 0x4a44cc40698a76 0xaa42f9407d8a76 0x4cc0bd40eb8ec6) (w 0x81406886e90aaa 0x183c41780eb1412 0x1efc03e86d10d9e 0x225c14581c700d2)) (q (w 0x1c1402987c50732 0x2415287b5052e 0x296c3b181f880d3 0x171441789b310de) (w 0x186c30e87f3102e 0xa943e280690c2e 0xb2454140698a76 0x225409e80cb00aa)))) (q (q (q (w 0x243e883990836 0x3d4000894080fb 0x30c411c85ef041a 0x183c2e589b313a2) (w 0xa941448897038e 0x2744079860c8003 0x433b80071862 0x3cc3674001912e)) (q (w 0x1f1403e87050002 0x1f4382400180d2 0x1a4000861d01e6 0x9401b87790f8a) (w 0x12fc2d440018012 0x941cb86350bf2 0x11d40c040078012 0x71c06780070686))) (q (w 0x26cc2ac886f01ae 0x183c2e5881716de 0x21a435986a701fa 0x1e5c152811b0a5a) (w 0x43b6879b0f26 0xc009004a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1116992771669631062),(1,990889785295085701),(2,17047003262),(4,229),(5,15302590611),(6,16711950493),(7,14631420108),(8,9187446923794593243177),(9,17114521721),(10,140752589611168),(11,1824111788833562630),(12,140754200305809),(13,9798992004),(15,140203169423575),(16,16711622696),(17,1855521532135391237),(18,125350835830825),(19,7674638256168252850309),(20,2293777),(21,1139536065151549495),(22,855784546460033047),(23,38388006936221095545200681),(24,114860939934234693262360653),(25,17114603677),(28,1121520014488215606),(29,991239),(30,1612442605139566599),(31,15101255837),(32,1026939472229482628),(33,12349530269),(34,1121520017173307552),(35,1148541614803321047),(36,101167016476820),(37,101166680875141),(38,12349489300),(39,11946721428),(40,828762948696899734),(41,1286293),(42,9150566931598420541449),(44,153937466695687),(45,9335065932174101938336),(46,5030592216626573588888579308060700),(47,572023680243523613),(48,1823980390281453574),(49,16980353230),(50,1220755),(51,2751774737),(53,34087612235793),(55,8191322728968320245800),(56,80274080735272),(57,75325540171817),(58,1220741),(59,21103969139626272919885149391475294252),(60,1022608294705032899583736995880),(63,69277353599062),(64,695760689384330146686714486792),(65,1026889992394014806),(66,77077286114673359315730528),(67,1499315),(68,12349530276),(69,16711606436),(70,4464332767511173201938),(71,626465364410318826890437517353),(73,12349530260),(74,16711606405),(75,1603372183966228548),(79,13909417057456000262166),(82,572017632325853239),(83,222669896097847),(84,113945944534676807516340264),(85,139104060375197),(86,534855083523314640797819764856),(87,1035945570361876582),(88,1008874494372872279),(89,136903627563141),(90,1117016417075396662),(91,96724396290845444044824605),(92,963870384137904182),(93,139102718148765),(94,1139534415548571805),(95,520009945263184050020176301467082112221228),(96,14429692051),(97,48362825728837330718998568),(98,16845832340),(99,4686036011202946514990),(100,1787960941527588882),(101,1026941675413700765),(102,32038858752763381045100562),(105,210023767433302),(110,963838498099216424),(111,12349489309),(112,136901949841543),(113,100615448461398),(114,1697975271112318993),(115,1026922426577371176),(116,12349489285),(118,17181941917),(119,9335183005970855198870),(120,702630819223224348),(124,21104030033899525672213954476474966044),(125,1148539963522310316),(126,113945944516656359545307165),(127,14832746653),(128,1134976383652405334),(130,140754200232119),(131,1013427572224737335),(132,819724409534857270),(133,8032780027623971774169237972172876),(134,4649124498761077940279),(135,1507475),(136,139102717771933),(137,15237582630763155349583),(139,140204578291884),(140,9408852905719221198999),(142,15237402456538739040278),(143,8053940326),(144,1697904892972613687),(145,38388007003776739625852972),(146,16980386007),(147,14094321348458006274135),(149,1008875593884500054),(150,140200551833772),(151,107605171299158485924904964),(156,138555177050236),(157,74958086829587018495107101),(159,193520556802065),(160,1343635),(161,8120623111),(162,15053106172381042024526),(163,4422097670079130550668317504446504),(164,122609976574048),(165,120960776290461),(166,136904097587406),(167,16711622839),(168,13909308957866978517030),(169,114861087508187283341484109),(171,16980582625),(172,11074052136),(173,115457101795687592563761191),(174,11611185192),(175,140204444491959),(176,12416639016),(177,981903479848280197),(178,138000320405637),(179,12282339368),(180,16979533911),(181,1026915284114505769),(182,12819292332),(184,139104932773974),(185,8377402761072106501554490648748054),(186,1013379193511788572),(190,2576175541247500705901034825154582),(191,563003285842878534),(193,15237474529527617470473),(194,136904097628375),(195,100616522227752),(196,1720444885033345071),(197,1040449721154461736),(198,118209782013992),(200,76168082591897965904609335),(201,981871040161447976),(202,38388006958740743352172620),(203,2039848),(204,140754468700334),(205,1139547610023649320),(206,123709958053911),(207,138546787582048),(208,1117015861346697302),(210,140204713124023),(213,1040453574210543748),(214,17114325164),(223,4685968444013859799102),(225,140754602811564),(234,17114833053),(236,138555109376120),(248,572017632124321840),(249,11474338738489728098345),(256,113949375732673804147286095),(259,1333121018059104264),(262,222669895254022),(265,113945907641191959571914806),(268,11879456808),(269,13208440770560342483014),(274,9298194941127789568041),(295,572025878461734967),(297,1116971880478941278),(299,15238595941778422685775),(311,1860040528415645746),(318,572010484828921904),(332,32039854985043496916934660),(341,1139536064412590180),(347,4686022490508392587311),(355,15436906723),(358,124833692506833000094949431),(360,886403153092134329877170602060),(369,6308945927),(370,945824578020966750568317640748),(371,188022797295635),(372,31133566412661803815411720),(375,1040435979809603719),(380,1892392),(382,136896110583863),(396,1585447395251560456),(399,1824111783464550406),(404,2695441),(428,1842030525603495980),(429,56630687752233),(436,180326685523973),(457,1139547610023682263),(458,120411020042388),(465,1788082989532782610),(475,53332153065480),(497,138555176222816),(499,767611684168060962188527058950),(526,1860056471401062422),(527,1135030266232430748),(537,4095636594410358423596),(538,125354795573348),(577,2751758353),(578,34087612104721),(589,224858517356590),(595,1134975282261442614),(601,180325276221481),(608,1026944424730042468),(636,17114554525),(641,8486511197877111808041),(650,38388006936216696827510830),(651,1878068121400131634),(665,140204444491933),(684,11437553349376742924335),(718,197367706468360),(723,222652312633348),(729,38085775467805539186163720),(732,3318031),(734,123155772317792),(737,7047228249940882546696),(740,3514649),(741,3547417),(752,55617339782627599774916695),(756,3547433),(757,572008835561480233),(759,1783483730447679532),(761,1819512527466643500),(762,1585336894333091927),(766,1373656166504710220),(771,13209454080476299665487),(772,117658214178902),(775,3547447),(780,14093884495994609393686),(783,3547457),(785,14094753694022032089135),(791,3481929),(796,1783483732595425356),(808,3375126),(813,2924897),(814,14093884498192760496175),(820,262473817026211139638289022980),(822,37782842978067640651989036),(824,193520556818449),(829,3416421),(838,1540300898462031959),(848,1860053722890649650),(858,140202833797270),(860,3416445),(883,1819524075560099884),(897,572025878663061559),(903,140754468700333),(909,136904097587350),(918,210564999929897),(919,1612464595372122159),(945,193522435891277),(990,6510313489),(1011,175930383654953),(1015,3383639),(1016,436896997912526856),(1017,3383607),(1018,279253416017051656),(1023,18791194679),(1026,6308945939),(1028,12655038443398636167190),(1032,8523409190731657134287),(1035,3383679),(1038,9371981886633818906665),(1044,470472832268456805746699124823),(1047,3514721),(1052,1720444884831944759),(1058,140203236532407),(1059,32039854985043497118449708),(1066,93695846661227923003334678),(1069,140754468700365),(1070,140754468577437),(1076,8120680496),(1077,3383655),(1079,1720444883154198590),(1089,136904097587398),(1106,140754468946145),(1113,3514697),(1118,218254266122244),(1134,139104932864184),(1146,3481897),(1148,1148555359906676919),(1151,140203706245310),(1152,1026939476390346884),(1159,18790817814),(1161,3375112),(1169,1144002826575265808),(1172,137454121574547),(1175,1720444885033271351),(1177,122602056810537),(1187,140754200305848),(1188,136904298913976),(1189,936844940499099784),(1194,38387490413869084560539692),(1198,193520556679197),(1204,9445746394417134698656),(1210,1612398074918617126),(1211,572025880273731646),(1219,9335079443514820132892),(1226,1612345298226176038),(1227,140754468692125),(1229,100066028134454),(1230,138550680191030),(1232,138553901416550),(1233,1585447395251576900),(1241,170428463505427),(1247,1477237308465381417),(1251,1216014784571498502),(1259,136351858475049),(1261,13023973324872827199510),(1265,136349911851128),(1279,991273),(1286,1237113),(1292,1612345298024915023),(1300,210015244501051),(1304,120960709066900),(1314,1148555359436914878),(1315,8120885303),(1324,991240),(1327,8412697201091672653972),(1328,76170591758970140002320532),(1332,188023401275411),(1335,127008023109777),(1336,17114833116),(1340,175925551816745),(1343,17114833069),(1346,2555893127110045134517148888711244),(1366,14906410421715883859997),(1368,3375225),(1369,1603350193599430733),(1375,1333121018059104261),(1384,563003285842878486),(1385,572025880273862718),(1390,115457101791187840623108118),(1391,120960776290437),(1399,1153061709118496990),(1403,1153061708313141438),(1404,140754602811582),(1407,972895731106570390),(1432,3506297),(1440,136354878750761),(1444,1148518522240155798),(1463,991254),(1464,1008906931979452512),(1472,1720444884026613847),(1473,314468810017979606455237853228),(1475,193520556818509),(1488,1040453574143393927),(1502,119688342114800850189107244),(1513,1116993323036344440),(1519,1720444885033271343),(1533,1148557009844887672),(1534,945824577910272770929064509484),(1542,1603336999258103813),(1560,222108462727197),(1562,175926021578769),(1570,1540300897656692758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733144 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x232003c41b0195 0x15644d987ab011e 0x1e9443481c70c1e 0xde29686b3054a) (w 0x10cc23a8c0d0119 0x2b4c2f983570b4e 0x35c01b828b125e 0x21a45b78559038e)) (q (w 0x205c354867b0f4a 0x183c15289b30d4e 0x243d0852d0d66 0x1e0048006806f) (w 0x304029806f0185 0x1dbc01b87a880d3 0x3a400d40018002 0x1d400d4037821e))) (q (q (w 0x634049806580ca 0x564024406f82c2 0x61c01b404980ea 0x21c0b3816d04be) (w 0x38c046c16100fb 0x21c01281610092 0x1ba047c0090002 0x23c3d4879113fe)) (q (w 0x1c40c940018002 0x28402b89c680e3 0x27407a40578146 0x185c2e08461057e) (w 0x23e152841d13b6 0x1d8a01ac03502d5 0x204ecab30cb6 0x107c0a640a1832e)))) (q (q (q (w 0x9405040a3830a 0x2cc05640c38012 0xf642938087015b 0xb6c0f982548167) (w 0x5dc1e783cd01a2 0x10843688838819f 0x5dc12a80cf0c1e 0x4405640e3854a)) (q (w 0x38c3b78087029e 0xf8c57f853b01a2 0xf640a580bb01fe 0x1e8423a85270732) (w 0x425180c30f46 0x216a056c0090142 0x1c6c57f814900c6 0x3442c8839907b2))) (q (q (w 0xa5c3d5806d0fea 0x128c3d182a502ee 0x30c05686fb0002 0x4405940ad8142) (w 0x284056876f029e 0x1e42000c0010186 0x240508001004a 0x31141a685fc8003)) (q (w 0x2024230820b170e 0x23c0e381e113b6 0x1f1413e80a5054a 0x452380db0852) (w 0x23e0b085e08023 0x23c05780791561 0x10a41da80b902c2 0x1245e9808c80f3))))) (q (q (q (q (w 0x1de40b0808d810e 0x1e6000801100f2 0x4400080a90a59 0x584021408f80f2) (w 0x23c3bc82970e0a 0x1942008c01100f2 0x1e606d8429083a 0xd2008c1970021)) (q (w 0x2ac08883b309aa 0x33201ac0090836 0x9bc1de848f02a2 0x10a41c8886f1702) (w 0x11d435388170fde 0x2e1c1d18638811f 0x10cc55f88bc8143 0x14fc5c0808f0216))) (q (q (w 0x95c2fa8b870142 0x1f9c02c82e71452 0x17a43f78817105e 0x1a9c358861f0b96) (w 0x1edc3e4852d0d66 0x23e00484290fa2 0x2860df82891779 0x25542f7820303e1)) (q (w 0x10a41fb83f30512 0x28614984290142 0x1c1402983df0069 0xed404781690276) (w 0x4400080790002 0x197414a80be806b 0x20bc01886a7102e 0x1aa435c853b0d62)))) (q (q (q (w 0x205c09384290a5a 0xc6000852d0d4e 0x1da03cc72d17bd 0xedc145849b028a) (w 0xa5403c806d005e 0x14ec21480310f8a 0xc601a80110002 0xd600084290bd5)) (q (w 0x53c03685c31051 0x1edc3e0877b010e 0x1de00484a30852 0x8341d186e70141) (w 0xb8c40282930102 0x1dd43b986f500da 0x53c04940798852 0x1c3c0b5808a8103))) (q (q (w 0x2040828075074a 0x128c2c880ed00f2 0x401a80770012 0x1dca01ac0310022) (w 0x1d63818775005e 0xa5c37f8701005d 0x1d4043814f01be 0xc425180110002)) (q (w 0x2e43bc4011806a 0xc62918900805f 0x243da82ab0f6d 0xda40bc8668806b) (w 0x1a344ca821b137e 0x1fbc435862f14d2 0xb8407b85c10b8e 0x1e943d0819700da)))))) (q (q (q (q (q (w 0x2c43d484a30f46 0x1d600480110002 0x186408e8855013d 0x1acc30780db054a) (w 0x1de29686a7102e 0x37c2de40798002 0x4403a808702c2 0xc7c06a890e8103)) (q (w 0x2043f380590be6 0xa5403c876f0516 0x14b4359861f0b96 0x400880750f4a) (w 0x4740ad825480b3 0x406d87f3102e 0x1ffc0004079854a 0x128c3d180790b82))) (q (q (w 0x1d603a853b0022 0x26540b78b7104b9 0x443d0800110d6 0x1f2000c009010e) (w 0x21c008804916e2 0x2540004079829e 0x4425187a3029e 0x1dbc03c806d1226)) (q (w 0x4402c87a900ea 0x261c05e86fc8003 0x2ab2008c00908b2 0xec52c80fd00c2) (w 0x187c30789b30022 0x1ec4008c5310d66 0x243c98001054a 0x4dc03386e28077)))) (q (q (q (w 0xf6c0bb84c112d2 0xec3da819b0726 0x2400087930b2a 0x128c00887b48077) (w 0x4152803b0f5e 0x4600487930f62 0x59c5b780d100a1 0x443b8808701ce)) (q (w 0xee4ff80090f6e 0xec3da814f1291 0x43c980110ee2 0x1dc2008c0090f6e) (w 0x1ebc0a7802106b6 0xed401a84a311ba 0x2400087b70022 0x1e4c01f84348023))) (q (q (w 0x8600480110002 0x4201ac01100ee 0x39c021403b852e 0x3e2028c0090ee2) (w 0xa54091820105ca 0x1bf4207805300a2 0x1ec422c80350076 0x14b435388170002)) (q (w 0x4600480110042 0x2425182fd0f5d 0x2401080110f6a 0xd60a789468043) (w 0x42cb80210ee2 0x4600480110f6a 0x401f81250321 0x14ac353881701a6))))) (q (q (q (q (w 0x92c4ba40218ace 0xfa4068851707a6 0x6240a9866d02fa 0x25dc1ab842108ea) (w 0x1a9c40b886b0cf6 0x1ae414a8ad3096e 0xa9429d852b0d52 0xee00083d70022)) (q (w 0x108401d819d013d 0xa94000852b12ee 0x49425340218042 0xee010800108b2) (w 0x153c000803f1339 0x27fc010803b00de 0xee09a805a8043 0x14601081070001))) (q (q (w 0x169c02782cf012d 0xa2c28b85f3043a 0x6540be83e901ae 0x2b4c23a818902a6) (w 0x1a9c40b867b12ee 0x1e5c02f86f900a6 0x1ae414a860f1366 0x1acc29d82a50d52)) (q (w 0x31a02cc0110a56 0x187c29d82a50c46 0x14ac35388170d66 0x146010805100b2) (w 0x10544cb885d0075 0x3bc452403b8b2a 0x5840b38b6f01a2 0x43ce85950eda)))) (q (q (q (w 0x1664ff802100a2 0x27fc0b080430c11 0x84028876d00b2 0x2b7c1ff8a5e8043) (w 0x2e840d5881100ca 0x241eb83990882 0x1164092819e80a3 0x1e6a02cc0010042)) (q (w 0x11640cf805902e2 0x202cc0210002 0x16401089e3007e 0x268423a80ce807f) (w 0x128c1cc854f054a 0x4d400083db032e 0x401f8441008a 0x201fc0590022))) (q (q (w 0x4d44ce405b816a 0xf6c2cb8045020a 0x401f844100b6 0xfe02c854f0042) (w 0x1e6a01ac5970069 0x401f8021001a 0x3601f80590c12 0x954090848f01b9)) (q (w 0x2e406d82a515ba 0x205c359860f076a 0x1dc00640218d4e 0x1a3428a8bfc807f) (w 0xa5400681530312 0x1dca022c0110a76 0x19ec022805985f2 0x1ae435388170fde))))))) (q (q (q (q (q (q (w 0xfc3ba852d0d52 0x342968021008b 0x60c52c405b82c2 0x14b435384750492) (w 0xbe40578011001a 0x3429683b50042 0xb9c06486a08043 0x211c5c185ef0722)) (q (w 0x44c14b87ef0e02 0x19ec23a81530312 0xa5401f86a7102e 0xa2c35486b90a76) (w 0x2684008800d0a5a 0x153c02282f90086 0x1de2010c05b0042 0xfe00481610056))) (q (q (w 0x47433c8ab30a29 0x11d415b824f05c2 0xa9400680db0f8a 0x1efa021c0110a76) (w 0x10e021804585f2 0x341da803f0fa2 0x840b087790002 0xac0468778807f)) (q (w 0xed40008459033e 0xfc021805b8012 0x1c12021c00d0042 0x21c14b804d00a6) (w 0xfc02d80430ef2 0x32a010c00d0042 0x27fc010403f8a46 0x13c0e9816a8087)))) (q (q (q (w 0x2402981150006 0x13e004802a8007 0x103c004803f01bd 0x13c3e889e3026a) (w 0x841da800113ae 0xfe00680430ef2 0x13e06585230005 0x21c035802d0909)) (q (w 0xbbc5a0402d856a 0x2444a5802700e6 0x21c1c581370422 0x120a013c009056a) (w 0xa842f788bd02aa 0x44006880505c6 0x12cc194805680b7 0x2e0c1bb82cb00f6))) (q (q (w 0x1b9c2dc805b085e 0x82401682a10526 0x76c38280270dd2 0x165420681990076) (w 0xfc00087c5001a 0x4601080430022 0x1c1409a840f0005 0x443e88297010e)) (q (w 0xfc02180010042 0x1b92008c1970007 0xa941ad84850032 0x42cb84a301b6) (w 0x340ab81390072 0x3600880010006 0x3400180350001 0x21c07080368003))))) (q (q (q (q (w 0x291c0414003829e 0x1ed43b880010012 0xa4491400d8012 0x30c2003c001000e) (w 0xf400380f1002e 0x1acc2e5861f0e5e 0x1fc29586a710d6 0x4600080130732)) (q (w 0x29fc0e1806314e1 0x443cf80178b0e 0x408080010212 0x6608682cc8023) (w 0x1a9c00883b5005e 0x3429586b11166 0x5c3e840118002 0x4600080110fa6))) (q (q (w 0x4fc33886071509 0x11440a340218002 0x86409980690896 0x400980c10dda) (w 0x13e40058070804f 0x9c3cf83df0dbe 0x116414b80f10052 0x14ac35985cb0022)) (q (w 0x5d2016c0090002 0x5d2017c0010206 0x44016812b052e 0xa8c61a402d8002) (w 0xb7c2ce8a18806f 0x1ef43e2814504a6 0xdec14a803706b2 0xde14587c50136)))) (q (q (q (w 0xe6374813300d1 0x13e42298055006e 0x1de43e9801108ea 0x4016800d0f36) (w 0x842298038806f 0x185c30e886b105e 0x1e6c3e987c5006e 0x440068475013a)) (q (w 0xb44f18001005a 0x123400f40218022 0x1f4c3cd80210342 0x1a9a00fc001005a) (w 0x14ac35888b30032 0x84c29540198002 0x7c00680110032 0x116402e400d8002))) (q (q (w 0x1de4081801105c2 0x1ea200cc01f001a 0x343e980190066 0x3400889e30002) (w 0x6c0628928801b 0x283412e401180ca 0xb1c0248011030e 0x340b08087091a)) (q (w 0x57404440198012 0x440c38259025a 0x460b080870092 0xb1c00680190fa6) (w 0x360048001091a 0xf9a00cc1410035 0x3c28983e10532 0x6400e82d5025e)))))) (q (q (q (q (q (w 0x18c51882c91346 0x29c2e985db14de 0x62c078806512ba 0x3940a186ed000e) (w 0x141cc80510342 0x183c00687c30f3e 0x22cc354867b0b96 0x14b435986b1105e)) (q (w 0x2400087b90f9a 0x39401380f0800f 0x1f0c02881a1052e 0x43cf8399001a) (w 0x429680070faa 0x1df452380010efa 0x1c436f40078002 0x13e41ef800b0052))) (q (q (w 0x2400980f1005e 0xa5c3ce400b8002 0x1acc2e5800b002e 0x291c00380130a56) (w 0x1c0068058800f 0x1c0068044800f 0xb1c00887c2800f 0x3417c80090002)) (q (w 0x28a003c197000e 0x29e4003400b88a6 0x172459887d2801b 0x36c40e890f0946) (w 0x43be87ad004a 0x1a007c009000e 0x22c3e9401193fe 0x1400780010022)))) (q (q (q (w 0x2402740058002 0xc4026400f800e 0x3ec02640198012 0x58c0258455035a) (w 0x275c02983950032 0x211a00cc00707be 0x19dc1038319001a 0x172c47a862f0c3a)) (q (w 0x47c3d785c70b92 0x243c3f8828b15a2 0x9403680db06b6 0x3032006c009000e) (w 0xb4445e86850cf6 0x5fc06a80d90c72 0xb842d983b7013a 0x1dd43b8877308ea))) (q (q (w 0x642518225001a 0x440368025076a 0x24000800703aa 0x1e441ec80848033) (w 0x1ea425187a306b6 0x1400880190ede 0x344cd4019800e 0x940ec84a3044a)) (q (w 0x140a006c0070012 0x1dbc3d484a30016 0x4400c8017001a 0x2fea005c007000a) (w 0x5bc011400d834a 0x18e45a4886b117a 0x34406a80d905a2 0xb842d9809d02fe))))) (q (q (q (q (w 0x1f1404387bf08ea 0x1c03687b5076e 0x7fa00bc0090002 0x45c04c818f0a0a) (w 0x115457c88f902ca 0x14c27c804102c6 0xae404382ef09d2 0x24cc52240198012)) (q (w 0x1c1453083f90a36 0xbbc00c88ff00ca 0xf7c3e8801709d2 0xed415c800d010e) (w 0xc0048007004a 0xc3d4400d8572 0x2c00882b9001a 0x102c08c4003800a))) (q (q (w 0x2da002c047002a 0x2e00080070f9a 0x1c242078135001d 0x1acc30f85cb0016) (w 0x2e000877d0a56 0x220c37682db05d1 0x1e7c00a8441026e 0x128c2cb87c3103a)) (q (w 0x1b43be800b0fa6 0x2400080070f72 0x4401a87d28017 0x2e00080030016) (w 0x1db40ba807f016d 0x14bc35985cb0c3e 0x266a000c001000e 0x452380b90066)))) (q (q (w 0xf5c00240018026 0x1822002c58f0d6a 0x1e6c3b681070a66 0x1fcc0b9400d800a) (w 0x2bdc28c85c1053a 0x1efc2748aef01ea 0x3e22380db0b1e 0xcc00784a31341)) (q (w 0x1c036835b0056 0xcc4ce400f8012 0x34007877902ae 0xc0058001000a) (w 0x1c0af8b408003 0xc00588450012 0x2 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h10 h12 h16 h28 h30 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h100 h106 h116 h120 h122 h123
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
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
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733144 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1182,Z2358,Z3564⟩,⟨Z287,(R u85 Z1490 85),(R (R Z2563 u52 52) u58 58),Z3783⟩,⟨(R Z669 u69 69),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u120 (R u116 Z2898 116) 120),Z3955⟩,⟨Z959,Z2046,(R Z3262 u123 123),Z4086⟩⟩,⟨⟨(R u1 Z39 1),(R u57 Z1242 57),Z2382,Z3620⟩,⟨(R Z377 u16 16),(R u32 Z1557 32),(R u120 (R u116 Z2674 116) 120),Z3833⟩,⟨(R u79 Z766 79),(R u101 Z1898 101),(R u121 Z2943 121),Z4000⟩,⟨(R (R Z1013 u28 28) u52 52),(R u121 Z2106 121),Z3321,Z4133⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1337 u94 94) u122 122),(R u79 Z2415 79),Z3680⟩,⟨Z491,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2745 85) 101),Z3878⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1938 101),(R u57 Z3118 57),Z4021⟩,⟨(R u85 Z1073 85),(R (R Z2194 u44 44) u59 59),Z3432,Z4152⟩⟩,⟨⟨(R u12 Z155 12),(R Z1393 u123 123),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3749⟩,⟨(R Z538 u15 15),(R u36 Z1773 36),Z2824,Z3909⟩,⟨Z924,(R u101 Z1987 101),(R (R Z3207 u94 94) u122 122),Z4044⟩,⟨(R u21 Z1133 21),Z2276,Z3509,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 Z1199 32),Z2365,Z3575⟩,⟨(R Z298 u69 69),(R u32 (R u30 Z1503 30) 32),Z2586,Z3789⟩,⟨Z706,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u120 Z2909 120),Z3960⟩,⟨Z971,(R u120 Z2053 120),Z3293,Z4094⟩⟩,⟨⟨(R u65 Z64 65),Z1256,Z2388,Z3652⟩,⟨Z401,Z1566,(R u120 (R u116 Z2684 116) 120),Z3859⟩,⟨(R u79 Z772 79),(R u37 Z1906 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4004⟩,⟨(R u116 Z1025 116),(R u106 Z2161 106),Z3327,Z4138⟩⟩,⟨⟨(R u65 Z126 65),Z1341,Z2420,Z3701⟩,⟨(R u106 Z503 106),Z1712,Z2771,Z3882⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1959 37),(R u121 Z3143 121),Z4027⟩,⟨(R u21 Z1080 21),Z2211,Z3437,Z4158⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1435,Z2482,Z3757⟩,⟨(R u79 Z555 79),(R Z1791 u33 33),(R u120 Z2837 120),Z3915⟩,⟨Z929,(R u101 Z1998 101),Z3226,Z4049⟩,⟨(R u21 Z1143 21),(R u37 Z2287 37),Z3515,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z1218 120),Z2369,Z3602⟩,⟨(R u79 Z334 79),(R u32 (R u30 Z1513 30) 32),(R (R Z2615 u52 52) u59 59),Z3813⟩,⟨(R Z721 u94 94),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z2926 57),Z3984⟩,⟨Z982,(R u57 Z2076 57),(R u120 Z3301 120),Z4124⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1274 121),(R Z2404 u15 15),Z3658⟩,⟨Z405,Z1592,(R u116 (R Z2697 u100 100) 116),Z3863⟩,⟨(R u79 Z776 79),(R u37 Z1910 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4011⟩,⟨Z1036,(R (R u106 Z2168 106) u122 122),Z3335,Z4142⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1364 u28 28) u59 59),(R u79 Z2426 79),Z3721⟩,⟨Z512,(R (R Z1737 u33 33) u42 42),(R u120 Z2791 120),Z3886⟩,⟨Z896,(R u37 Z1969 37),Z3166,Z4032⟩,⟨(R u85 Z1103 85),(R Z2220 u123 123),Z3491,Z4165⟩⟩,⟨⟨Z179,(R (R Z1446 u76 76) u96 96),Z2486,Z3761⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),Z1811,(R u120 Z2841 120),Z3943⟩,⟨Z941,Z2011,(R (R Z3234 u59 59) u64 64),Z4057⟩,⟨(R u85 Z1157 85),Z2332,Z3522,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z1227 120),(R u106 Z2373 106),Z3615⟩,⟨(R u79 Z346 79),(R u30 Z1520 30),(R u116 Z2623 116),Z3821⟩,⟨(R u79 Z756 79),(R u101 Z1892 101),(R u121 Z2939 121),Z3992⟩,⟨Z989,(R u121 (R u106 Z2093 106) 121),(R Z3313 u96 96),Z4128⟩⟩,⟨⟨Z88,(R u30 Z1293 30),Z2411,Z3665⟩,⟨(R u1 Z421 1),(R u79 Z1598 79),(R u37 (R u21 Z2719 21) 37),Z3874⟩,⟨Z818,(R u101 Z1933 101),Z3105,Z4015⟩,⟨(R u85 Z1064 85),Z2183,Z3388,Z4147⟩⟩,⟨⟨(R u12 Z149 12),(R Z1389 u123 123),Z2435,Z3743⟩,⟨(R u12 Z521 12),(R Z1761 u100 100),Z2797,Z3901⟩,⟨Z904,(R u37 Z1974 37),Z3187,Z4040⟩,⟨(R Z1128 u94 94),(R u106 Z2252 106),Z3501,(R Z1128 u94 94)⟩⟩,⟨⟨Z247,(R u30 (R u21 Z1456 21) 30),Z2537,Z3775⟩,⟨(R u79 Z645 79),(R u36 Z1819 36),(R u120 (R u116 Z2886 116) 120),Z3951⟩,⟨Z946,Z2026,Z3253,Z4062⟩,⟨(R u85 Z1168 85),Z2345,Z3545,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u32 Z1187 32),Z2359,Z3568⟩,⟨Z288,(R u85 Z1493 85),(R (R Z2565 u52 52) u58 58),Z3784⟩,⟨Z671,(R (R u36 Z1840 36) u44 44),(R u120 (R u116 Z2902 116) 120),Z3956⟩,⟨Z967,(R u120 Z2047 120),(R Z3263 u123 123),Z4088⟩⟩,⟨⟨(R u1 Z45 1),(R u57 Z1245 57),Z2383,Z3632⟩,⟨(R Z379 u16 16),(R u32 Z1558 32),(R u120 (R u116 Z2678 116) 120),Z3835⟩,⟨(R u79 Z769 79),(R u101 Z1901 101),(R u121 Z2944 121),Z4001⟩,⟨(R (R Z1014 u28 28) u52 52),(R u106 Z2154 106),Z3322,Z4134⟩⟩,⟨⟨(R u1 Z103 1),(R Z1338 u122 122),Z2416,Z3689⟩,⟨(R u106 Z492 106),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2746 85) 101),Z3879⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1939 101),(R u121 Z3132 121),Z4024⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2195 u44 44) u59 59),Z3433,Z4153⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1422,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3752⟩,⟨(R u79 Z550 79),(R u36 Z1774 36),Z2826,Z3910⟩,⟨Z925,(R u101 Z1995 101),(R (R Z3209 u94 94) u122 122),Z4045⟩,⟨(R u21 Z1140 21),(R u37 Z2278 37),Z3510,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1205 u56 56),(R u106 Z2366 106),Z3577⟩,⟨(R (R Z326 u5 5) u15 15),(R u32 (R u30 Z1504 30) 32),(R Z2592 u122 122),Z3791⟩,⟨(R Z718 u94 94),(R u37 Z1873 37),(R u57 Z2923 57),Z3981⟩,⟨Z972,(R u120 Z2057 120),(R u120 Z3295 120),Z4098⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1265 121),Z2390,Z3653⟩,⟨Z402,Z1571,(R u120 (R u116 Z2686 116) 120),Z3860⟩,⟨(R u79 Z773 79),(R u37 Z1907 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4006⟩,⟨(R u116 Z1030 116),(R (R u106 Z2164 106) u122 122),Z3328,Z4139⟩⟩,⟨⟨(R u65 Z127 65),Z1355,(R u79 Z2421 79),Z3706⟩,⟨(R u106 Z504 106),(R u36 Z1724 36),(R Z2776 u56 56),Z3883⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1960 37),(R u121 Z3144 121),Z4028⟩,⟨(R u30 (R u21 Z1081 21) 30),Z2214,Z3439,Z4159⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1441 u76 76) u96 96),Z2483,Z3758⟩,⟨(R u79 Z556 79),Z1808,(R u120 Z2838 120),Z3916⟩,⟨Z932,(R u101 Z1999 101),Z3231,Z4052⟩,⟨(R u21 Z1144 21),(R u101 Z2304 101),Z3517,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1220,Z2370,Z3610⟩,⟨(R u79 Z335 79),(R u32 (R u30 Z1514 30) 32),(R (R Z2616 u52 52) u59 59),Z3816⟩,⟨(R Z722 u94 94),(R u101 Z1889 101),(R u57 Z2927 57),Z3985⟩,⟨Z984,(R u57 Z2080 57),Z3302,Z4125⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1277 121),(R Z2406 u15 15),Z3660⟩,⟨Z406,(R u79 Z1595 79),Z2700,Z3864⟩,⟨(R u79 Z805 79),(R u37 Z1911 37),(R u116 Z3096 116),Z4012⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R u106 Z2169 106) u122 122),Z3337,Z4143⟩⟩,⟨⟨Z139,(R (R Z1365 u28 28) u59 59),(R u79 Z2427 79),Z3722⟩,⟨(R u12 Z515 12),(R u106 Z1755 106),(R u120 Z2793 120),Z3896⟩,⟨Z898,(R u37 Z1970 37),(R u30 Z3167 30),Z4033⟩,⟨(R u85 Z1108 85),(R Z2221 u123 123),Z3495,Z4166⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1447,Z2487,Z3762⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R Z1812 u100 100),(R u120 Z2842 120),Z3944⟩,⟨Z943,(R u36 Z2016 36),(R (R Z3236 u59 59) u64 64),Z4058⟩,⟨(R u85 Z1158 85),Z2333,Z3524,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1229 u96 96),(R u106 Z2374 106),Z3616⟩,⟨Z353,(R u30 Z1525 30),(R u116 Z2626 116),Z3823⟩,⟨(R u79 Z759 79),(R u101 Z1894 101),(R u121 Z2940 121),Z3997⟩,⟨Z990,(R u121 (R u106 Z2096 106) 121),Z3317,Z4130⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1312 u10 10) u28 28) u58 58),(R u79 Z2412 79),Z3666⟩,⟨(R u65 Z434 65),(R u79 Z1599 79),(R u37 (R u21 Z2720 21) 37),Z3875⟩,⟨(R (R Z829 u76 76) u96 96),(R u101 Z1934 101),(R u57 Z3106 57),Z4016⟩,⟨(R u85 Z1066 85),Z2188,Z3394,Z4148⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R Z1390 u123 123),Z2437,Z3745⟩,⟨(R u12 Z522 12),Z1765,Z2798,Z3902⟩,⟨Z906,Z1983,Z3192,Z4041⟩,⟨Z1129,Z2255,Z3505,Z1129⟩⟩,⟨⟨Z262,(R u21 Z1458 21),Z2541,Z3776⟩,⟨(R u79 Z647 79),(R u36 Z1822 36),(R u120 (R u116 Z2890 116) 120),Z3952⟩,⟨Z954,(R u36 Z2029 36),(R Z3258 u123 123),Z4063⟩,⟨(R u85 Z1170 85),(R Z2351 u42 42),Z3546,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1190 32),(R u106 Z2361 106),Z3570⟩,⟨Z290,(R Z1496 u94 94),(R (R Z2567 u52 52) u58 58),Z3786⟩,⟨(R (R Z693 u10 10) u16 16),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u120 (R u116 Z2903 116) 120),Z3958⟩,⟨Z968,(R u120 Z2051 120),Z3291,Z4090⟩⟩,⟨⟨(R Z61 u10 10),(R u57 Z1248 57),Z2385,Z3635⟩,⟨Z391,(R u32 Z1560 32),(R u120 (R u116 Z2680 116) 120),Z3854⟩,⟨(R u79 Z770 79),(R u101 (R Z1904 u69 69) 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4002⟩,⟨(R (R Z1015 u28 28) u52 52),(R u106 Z2156 106),Z3323,Z4135⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1339 u94 94) u122 122),(R u79 Z2417 79),Z3694⟩,⟨(R u106 Z495 106),(R u101 (R u65 Z1703 65) 101),Z2753,Z3880⟩,⟨(R u21 (R u1 Z849 1) 21),Z1957,(R u121 Z3137 121),Z4025⟩,⟨Z1076,Z2200,Z3434,Z4156⟩⟩,⟨⟨(R u36 Z157 36),Z1424,Z2465,Z3753⟩,⟨(R u79 Z551 79),Z1782,(R Z2829 u56 56),Z3911⟩,⟨Z926,(R u101 Z1996 101),(R (R Z3210 u94 94) u122 122),Z4047⟩,⟨(R u21 Z1141 21),(R u37 Z2281 37),Z3512,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1214,(R u106 Z2367 106),Z3578⟩,⟨(R u79 Z331 79),(R u32 (R u30 Z1511 30) 32),Z2594,Z3792⟩,⟨Z719,(R u37 Z1875 37),(R u57 Z2924 57),Z3982⟩,⟨Z979,(R Z2059 u100 100),Z3296,Z4100⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1268 121),Z2394,Z3654⟩,⟨Z403,(R Z1579 u15 15),(R u116 Z2688 116),Z3861⟩,⟨(R u79 Z774 79),(R u37 Z1908 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4007⟩,⟨(R u116 Z1033 116),(R (R u106 Z2166 106) u122 122),Z3333,Z4140⟩⟩,⟨⟨(R u65 Z128 65),Z1358,(R u79 Z2424 79),Z3716⟩,⟨(R u106 Z505 106),(R u36 Z1725 36),(R Z2777 u56 56),Z3884⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1961 37),(R u121 Z3150 121),Z4029⟩,⟨(R u21 Z1083 21),(R Z2217 u123 123),Z3458,Z4160⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z1443 u76 76) u96 96),Z2484,Z3759⟩,⟨(R u79 Z557 79),Z1809,(R u120 Z2839 120),Z3917⟩,⟨Z933,(R u101 Z2000 101),(R (R Z3232 u59 59) u64 64),Z4055⟩,⟨Z1154,Z2325,Z3519,Z1154⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z1221 120),Z2371,Z3613⟩,⟨(R u79 Z343 79),(R u32 (R u30 Z1515 30) 32),(R (R Z2618 u52 52) u59 59),Z3817⟩,⟨(R Z723 u94 94),(R u101 Z1890 101),(R u57 Z2928 57),Z3986⟩,⟨Z985,(R u57 Z2083 57),(R u120 Z3304 120),Z4126⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1280 121),(R Z2408 u15 15),Z3661⟩,⟨(R u1 Z417 1),(R u79 Z1596 79),(R u37 (R u21 Z2710 21) 37),Z3866⟩,⟨(R u79 Z807 79),(R u37 Z1913 37),(R u116 Z3098 116),Z4013⟩,⟨(R u85 Z1060 85),Z2170,Z3339,Z4145⟩⟩,⟨⟨Z141,(R (R Z1366 u28 28) u59 59),(R u79 Z2428 79),Z3724⟩,⟨(R u12 Z516 12),(R u106 Z1756 106),(R u120 Z2794 120),Z3899⟩,⟨Z899,(R u37 Z1971 37),(R u30 Z3178 30),Z4034⟩,⟨(R u85 Z1109 85),(R Z2222 u123 123),Z3496,Z4167⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u30 (R u21 Z1449 21) 30),(R u57 Z2490 57),Z3763⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z1813 u100 100),Z2850,Z3945⟩,⟨Z944,(R u36 Z2022 36),Z3241,Z4059⟩,⟨(R u85 Z1166 85),Z2343,Z3525,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨Z35,Z1235,Z2375,Z3618⟩,⟨Z372,Z1553,(R u116 Z2627 116),Z3825⟩,⟨(R u79 Z760 79),(R u101 Z1895 101),(R u121 Z2941 121),Z3998⟩,⟨Z1001,(R u121 (R u106 Z2100 106) 121),Z3318,Z4131⟩⟩,⟨⟨(R u1 Z91 1),Z1328,Z2413,Z3668⟩,⟨(R u65 Z437 65),(R Z1601 u96 96),(R u101 (R u85 Z2736 85) 101),Z3876⟩,⟨Z830,(R u101 Z1936 101),(R u57 Z3111 57),Z4017⟩,⟨(R u85 Z1068 85),(R (R Z2191 u44 44) u59 59),Z3399,Z4149⟩⟩,⟨⟨(R u36 Z151 36),(R Z1391 u123 123),(R (R Z2456 u44 44) u64 64),Z3746⟩,⟨Z528,(R u36 Z1770 36),Z2806,Z3905⟩,⟨Z920,(R u101 Z1985 101),(R Z3205 u122 122),Z4042⟩,⟨(R u21 Z1130 21),(R u106 Z2261 106),Z3506,(R u21 Z1130 21)⟩⟩,⟨⟨Z284,(R u85 Z1487 85),Z2551,Z3780⟩,⟨(R u79 Z648 79),(R u36 Z1825 36),(R u120 (R u116 Z2896 116) 120),Z3953⟩,⟨Z956,(R Z2035 u56 56),(R Z3259 u123 123),Z4064⟩,⟨(R u85 Z1171 85),(R Z2354 u42 42),Z3551,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u32 Z1193 32),(R u106 Z2362 106),Z3572⟩,⟨Z291,(R u32 (R u30 Z1501 30) 32),(R u116 Z2583 116),Z3787⟩,⟨Z698,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u120 (R u116 Z2904 116) 120),Z3959⟩,⟨Z970,Z2052,(R u120 Z3292 120),Z4093⟩⟩,⟨⟨(R u65 Z62 65),(R u57 Z1251 57),Z2387,Z3645⟩,⟨Z400,(R u32 Z1562 32),(R u116 Z2682 116),Z3858⟩,⟨(R u79 Z771 79),Z1905,Z3052,Z4003⟩,⟨(R u116 Z1022 116),(R u106 Z2158 106),Z3325,Z4136⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1340 u94 94) u122 122),(R u79 Z2418 79),Z3697⟩,⟨Z502,(R u101 (R u65 Z1704 65) 101),Z2770,Z3881⟩,⟨(R u85 (R u65 Z862 65) 85),Z1958,(R u121 Z3138 121),Z4026⟩,⟨(R u30 (R u21 Z1078 21) 30),Z2205,Z3436,Z4157⟩⟩,⟨⟨(R u12 Z158 12),Z1429,Z2471,Z3756⟩,⟨Z554,Z1785,(R Z2830 u56 56),Z3913⟩,⟨Z927,(R u101 Z1997 101),Z3211,Z4048⟩,⟨(R u21 Z1142 21),(R u37 Z2284 37),Z3514,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u120 Z1215 120),(R u106 Z2368 106),Z3579⟩,⟨Z332,(R u32 (R u30 Z1512 30) 32),Z2613,Z3810⟩,⟨(R Z720 u94 94),(R u37 Z1879 37),(R u57 Z2925 57),Z3983⟩,⟨Z980,Z2064,(R u120 Z3298 120),Z4102⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1271 121),Z2399,Z3656⟩,⟨Z404,(R u79 Z1591 79),(R u120 (R u116 Z2691 116) 120),Z3862⟩,⟨(R u79 Z775 79),(R u37 Z1909 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4008⟩,⟨(R u116 Z1035 116),(R (R u106 Z2167 106) u122 122),Z3334,Z4141⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1363 u28 28) u59 59),Z2425,Z3719⟩,⟨(R Z506 u76 76),(R u36 Z1728 36),(R u120 Z2790 120),Z3885⟩,⟨Z883,(R u37 Z1962 37),Z3158,Z4031⟩,⟨(R u30 (R u21 Z1085 21) 30),(R Z2219 u123 123),Z3488,Z4161⟩⟩,⟨⟨Z173,(R (R Z1445 u76 76) u96 96),Z2485,Z3760⟩,⟨Z558,Z1810,(R u120 Z2840 120),Z3942⟩,⟨Z936,Z2009,(R (R Z3233 u59 59) u64 64),Z4056⟩,⟨(R u85 Z1156 85),Z2329,Z3521,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z1224 120),(R u106 Z2372 106),Z3614⟩,⟨(R u79 Z344 79),(R u32 (R u30 Z1516 30) 32),(R (R Z2619 u52 52) u59 59),Z3820⟩,⟨(R u79 Z754 79),(R u101 Z1891 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3990⟩,⟨Z986,(R (R Z2086 u33 33) u42 42),(R u120 Z3307 120),Z4127⟩⟩,⟨⟨Z87,Z1288,Z2409,Z3663⟩,⟨(R u1 Z420 1),Z1597,(R u37 (R u21 Z2716 21) 37),Z3868⟩,⟨(R u79 Z812 79),(R u101 Z1932 101),(R (R Z3101 u122 122) u123 123),Z4014⟩,⟨(R u85 Z1062 85),Z2181,Z3341,Z4146⟩⟩,⟨⟨(R u12 Z146 12),Z1373,Z2429,Z3742⟩,⟨(R u12 Z520 12),(R u106 Z1758 106),(R u120 Z2795 120),Z3900⟩,⟨Z903,(R u37 Z1972 37),(R (R Z3179 u58 58) u64 64),Z4037⟩,⟨(R u85 Z1112 85),(R u106 Z2250 106),Z3500,(R u85 Z1112 85)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u30 (R u21 Z1452 21) 30),(R u121 Z2516 121),Z3764⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R Z1814 u100 100),Z2852,Z3948⟩,⟨Z945,(R u36 Z2024 36),Z3247,Z4060⟩,⟨(R u85 Z1167 85),Z2344,Z3540,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1239 57),Z2379,Z3619⟩,⟨(R Z374 u16 16),(R u32 Z1554 32),(R Z2646 u123 123),Z3830⟩,⟨(R u79 Z762 79),(R u101 Z1896 101),(R u121 Z2942 121),Z3999⟩,⟨(R (R Z1011 u28 28) u52 52),(R u121 Z2102 121),Z3319,Z4132⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1336 u94 94) u122 122),Z2414,Z3670⟩,⟨Z455,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u101 (R u85 Z2742 85) 101),Z3877⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1937 101),(R u57 Z3117 57),Z4018⟩,⟨(R u85 Z1069 85),(R (R Z2193 u44 44) u59 59),Z3427,Z4151⟩⟩,⟨⟨(R u12 Z152 12),(R Z1392 u123 123),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3747⟩,⟨Z532,(R u36 Z1771 36),Z2823,Z3908⟩,⟨Z923,(R u101 Z1986 101),(R (R Z3206 u94 94) u122 122),Z4043⟩,⟨(R u21 Z1131 21),(R (R Z2274 u76 76) u100 100),Z3508,(R u21 Z1131 21)⟩⟩,⟨⟨Z286,(R u85 Z1488 85),(R (R Z2562 u52 52) u58 58),Z3782⟩,⟨(R u79 Z656 79),(R u36 Z1831 36),(R u120 (R u116 Z2897 116) 120),Z3954⟩,⟨Z957,(R u120 Z2045 120),(R Z3260 u123 123),Z4084⟩,⟨Z1180,(R u106 Z2356 106),Z3557,Z1180⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
