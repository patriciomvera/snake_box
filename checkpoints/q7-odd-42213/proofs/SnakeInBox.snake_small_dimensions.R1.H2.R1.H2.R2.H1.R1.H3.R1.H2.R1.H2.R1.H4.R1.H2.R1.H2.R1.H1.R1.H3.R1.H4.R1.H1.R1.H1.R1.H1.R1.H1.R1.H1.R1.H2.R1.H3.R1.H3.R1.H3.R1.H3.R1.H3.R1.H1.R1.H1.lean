import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2755963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17047249022) (lf 57349) (lf 57349)) (lf 7449468967) (lf 7449731143) (lf 16040960209)) (node (lf 112711552868493) (lf 12819161239) (lf 52232641372183) (lf 69827176546398)) (node (lf 32987496529932) (lf 1432213954964701230) (lf 139103322218701) (lf 3350935)) (node (lf 11342766215) (lf 12027664488512300269574) (lf 130307497435301) (lf 15033172003))) (node (node (node (lf 106662426886276) (lf 138552827412566) (lf 106662426886276) (lf 106662426886276)) (lf 35737416572945) (lf 53331750395921) (lf 67076786634802)) (node (lf 7674566190327676371080) (lf 4094124083) (lf 136903762043093) (lf 3293443)) (node (lf 794657) (lf 17114325167) (lf 140202833862875) (lf 3342667)) (node (lf 468400752277372936) (lf 14027382921) (lf 127008828350631) (lf 11275165736))) (node (node (node (lf 1105927) (lf 15772467302) (lf 1105927) (lf 1105927)) (lf 7084346957107568115856) (lf 15101206673) (lf 8389615707)) (node (lf 7748434236364146507923) (lf 4094124085) (lf 4501428942933745877018) (lf 3244315)) (node (lf 811043) (lf 869299194305118384) (lf 1843297) (lf 3211631)) (node (lf 385059) (lf 876635) (lf 1958123) (lf 138550545711156))) (node (node (lf 7305658333200028598407) (lf 4026966052) (lf 6174711890) (lf 68727664902204)) (node (lf 1761431) (lf 106115557138605) (lf 8389369947) (lf 3260715)) (node (lf 125906229469349) (lf 55531042021381) (lf 6913040483) (lf 117657408552976)) (node (lf 7315234853) (lf 6241755205) (lf 139104127590573) (lf 14362001475)))) (node (node (node (node (lf 155655) (lf 126458065109076) (lf 155655) (lf 155655)) (lf 16040468655) (lf 4058707078566841466894) (lf 15973843152)) (node (lf 1215997189231337478) (lf 104465954029718) (lf 51682885550102) (lf 572024230268092478)) (node (lf 10805764239) (lf 12953575599) (lf 1826911) (lf 3293509)) (node (lf 15503581351) (lf 15503843527) (lf 1062975421309026468) (lf 16643981347))) (node (node (node (lf 4630585349) (lf 15033262176) (lf 4630585349) (lf 4630585349)) (lf 11879702697) (lf 1712335) (lf 1859795)) (node (lf 7674638256168252833928) (lf 12819341499) (lf 15101272277) (lf 3211529)) (node (lf 4362346513) (lf 35738356162593) (lf 15101321431) (lf 3260753)) (node (lf 101716705222823) (lf 14564335753) (lf 127008761233574) (lf 139649252048936))) (node (node (node (lf 2617434119) (lf 16643981419) (lf 2617434119) (lf 2617434119)) (lf 3959840787) (lf 5704933395) (lf 114248139091603012690067514)) (node (lf 116558232961156) (lf 4362575925) (lf 14832853147) (lf 3195173)) (node (lf 29139809902597) (lf 869298094524989600) (lf 53332622835744) (lf 3342703)) (node (lf 10994736881380318609442) (lf 1925325) (lf 68726792429645) (lf 116561118134336))) (node (node (lf 1140924421) (lf 103915996881045) (lf 119311307530389) (lf 139105067180221)) (node (lf 180232) (lf 864795044787683500) (lf 68725987057741) (lf 3211569)) (node (lf 810742502202318980) (lf 15369609413) (lf 1876069) (lf 9664552976)) (node (lf 11879686285) (lf 14832771277) (lf 69826438291503) (lf 15301640259)))) (node (node (node (node (lf 548883) (lf 138552693194836) (lf 548883) (lf 548883)) (lf 12819226767) (lf 14966972615) (lf 15973613744)) (node (lf 11745222791) (lf 16711622837) (lf 122609976533143) (lf 140203706269886)) (node (lf 999887088542466190) (lf 140200686117039) (lf 69825498701911) (lf 3227975)) (node (lf 26940786663461) (lf 15503777927) (lf 61029808365639) (lf 105564391079976))) (node (node (node (lf 11074084997) (lf 139653010145376) (lf 11074084997) (lf 11074084997)) (lf 106114751766697) (lf 14027448465) (lf 2039929)) (node (lf 5570224147) (lf 16845889723) (lf 1117015867454570708) (lf 3195149)) (node (lf 12953329809) (lf 35738289143840) (lf 140202699612375) (lf 3318163)) (node (lf 6789194545579406164104) (lf 118760544960648) (lf 57731273498665) (lf 116560312827956))) (node (node (node (lf 10134560903) (lf 17046683755) (lf 10134560903) (lf 10134560903)) (lf 12148170899) (lf 14698586323) (lf 17114816731)) (node (lf 5838659603) (lf 8389140541) (lf 14698569883) (lf 3326245)) (node (lf 55528894275589) (lf 680003) (lf 123709890961569) (lf 3277179)) (node (lf 1532079) (lf 1794243) (lf 13429788191944845393964) (lf 126456722931776))) (node (node (lf 9731907719) (lf 846776247694688404) (lf 121510330671253) (lf 139105000063164)) (node (lf 1270064576834265106) (lf 1135012671898681516) (lf 6241820749) (lf 3195187)) (node (lf 1026919682631049348) (lf 15369543813) (lf 59930162274341) (lf 139647641436176)) (node (lf 15906218149) (lf 15906611405) (lf 16040911055) (lf 876611)))) (node (node (node (node (lf 1597573) (lf 126458199326806) (lf 1597573) (lf 1597573)) (lf 35737416622121) (lf 16040714383) (lf 1007667)) (node (lf 44533509398537) (lf 106115288703145) (lf 999917878962077846) (lf 3195139)) (node (lf 999903581216882830) (lf 17114325179) (lf 12913153249393756520526) (lf 3195211)) (node (lf 57727649128485) (lf 8486466157489704943750) (lf 4058752127208773959718) (lf 117659019165736))) (node (node (node (lf 11074183301) (lf 136354743648356) (lf 11074183301) (lf 11074183301)) (lf 11879686289) (lf 15101206733) (lf 16711876792)) (node (lf 14161191059) (lf 1548349) (lf 8255152219) (lf 3293455)) (node (lf 123158188531856) (lf 106115691323553) (lf 14967038159) (lf 3195245)) (node (lf 828759099802173576) (lf 876621) (lf 909419) (lf 126455917625396))) (node (node (node (lf 13355835527) (lf 139654889193596) (lf 13355835527) (lf 13355835527)) (lf 33538661834789) (lf 14698569875) (lf 68727732019293)) (node (lf 14429642899) (lf 8389107757) (lf 68725987057755) (lf 3326247)) (node (lf 99517413531813) (lf 1728707) (lf 1013431976714698912) (lf 105562780467216)) (node (lf 4094042157) (lf 5436448837) (lf 16980484301) (lf 138551351017536))) (node (node (lf 11342585993) (lf 12416606359) (lf 990909030104334484) (lf 2089087)) (node (lf 4093911067) (lf 1432179870104240174) (lf 139103322218715) (lf 3211583)) (node (lf 10846892702916925472774) (lf 8412670172895966150788) (lf 486444291670442020) (lf 548899)) (node (lf 3288719399) (lf 5436465223) (lf 16040714415) (lf 16644595832))))) (node (node (node (node (node (lf 155653) (lf 117661971955796) (lf 155653) (lf 155653)) (lf 7449600047) (lf 5302181903) (lf 16040960177)) (node (lf 94567664820356) (lf 104465954128038) (lf 51682885648454) (lf 69827176546366)) (node (lf 50579682574348) (lf 12953575611) (lf 139103053717709) (lf 3178821)) (node (lf 15503532199) (lf 12027736546106338197510) (lf 129757741859012) (lf 15301640227))) (node (node (node (lf 1089541) (lf 139652339056726) (lf 1089541) (lf 1089541)) (lf 11215841098488869093392) (lf 1513254010252525584) (lf 2056419)) (node (lf 7674638247921714299016) (lf 8254890043) (lf 15101272279) (lf 3318163)) (node (lf 4362346513) (lf 1581121) (lf 15101321435) (lf 3178833)) (node (lf 468400752277356552) (lf 14564253833) (lf 131407143297191) (lf 15771959336))) (node (node (node (lf 1543577607) (lf 136354877866086) (lf 1543577607) (lf 1543577607)) (lf 1466419) (lf 1728595) (lf 8389615675)) (node (lf 117110136283283) (lf 68723570860085) (lf 14967087323) (lf 3277083)) (node (lf 1351717) (lf 869299194305118368) (lf 53332690051105) (lf 3244399)) (node (lf 483375) (lf 12175328519692063703106) (lf 1925347) (lf 139650057355316))) (node (node (lf 1122313) (lf 103916265447589) (lf 5704925252) (lf 68727664771132)) (node (lf 14429642887) (lf 139101174472885) (lf 53332555767885) (lf 3309867)) (node (lf 125905424130181) (lf 11953868503918561476612) (lf 106993846205060452603936802) (lf 123154966773776)) (node (lf 7315365933) (lf 7315497029) (lf 9298226494919463764140) (lf 14362894422)))) (node (node (node (node (lf 286727) (lf 14227955796) (lf 286727) (lf 286727)) (lf 12819226791) (lf 14027448519) (lf 15973843120)) (node (lf 9731956871) (lf 104465551376534) (lf 119311441748167) (lf 140204511707358)) (node (lf 14966595735) (lf 1581247) (lf 53332690034775) (lf 3342661)) (node (lf 15503515783) (lf 13893165191) (lf 129757741613220) (lf 16912449571))) (node (node (node (lf 4630814725) (lf 15772418144) (lf 4630814725) (lf 4630814725)) (lf 106114751783057) (lf 14027448465) (lf 1859763)) (node (lf 1204243) (lf 12685107379) (lf 136904298930389) (lf 3293449)) (node (lf 6509830161) (lf 35738221944865) (lf 140202833862863) (lf 3293521)) (node (lf 101716168335497) (lf 118761216065732) (lf 130857387475110) (lf 105565196386356))) (node (node (node (lf 4764917767) (lf 16644923512) (lf 4764917767) (lf 4764917767)) (lf 11289668610479358230546) (lf 6107619411) (lf 17114833147)) (node (lf 116560313360530) (lf 68723839311925) (lf 14967070931) (lf 3227941)) (node (lf 55528894308389) (lf 1597507) (lf 53332488618016) (lf 3252619)) (node (lf 1433773) (lf 1695939) (lf 68726792429613) (lf 117660629778496))) (node (node (lf 2751537157) (lf 846777897163571364) (lf 121510330785941) (lf 139105067049149)) (node (lf 2147663880) (lf 1135012671898730676) (lf 6510321741) (lf 3244337)) (node (lf 1026919682631073957) (lf 13758931077) (lf 59930162520133) (lf 15771762704)) (node (lf 15906250925) (lf 15906513101) (lf 13503516619794991923246) (lf 15302418532)))) (node (node (node (node (lf 9518817198302440767492) (lf 139652204838996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 16040714439) (lf 15839396016)) (node (lf 13892968591) (lf 12953526441) (lf 999917878962176198) (lf 1148555359906676926)) (node (lf 999903581619568790) (lf 17114341567) (lf 69825498701903) (lf 3293511)) (node (lf 22542605918217) (lf 127008023109831) (lf 61029808136231) (lf 11274838056))) (node (node (node (lf 13221568645) (lf 126459138850916) (lf 13221568645) (lf 13221568645)) (lf 11879686313) (lf 15101206733) (lf 2040024)) (node (lf 369322658980085779) (lf 12550824091) (lf 1794139) (lf 3244301)) (node (lf 15100813457) (lf 35738289045536) (lf 14967070935) (lf 3342687)) (node (lf 828759099802173604) (lf 118761216065672) (lf 66527500754985) (lf 117659824472116))) (node (node (node (lf 11208302727) (lf 17047576702) (lf 11208302727) (lf 11208302727)) (lf 1532083) (lf 14295916691) (lf 17114816699)) (node (lf 5838659591) (lf 4094074925) (lf 9224371956933029675162) (lf 3211559)) (node (lf 88253503491431971867082756) (lf 811075) (lf 1013431976714764496) (lf 9663963152)) (node (lf 128655344124076) (lf 1925339) (lf 16980484325) (lf 12885778496))) (node (node (lf 11342520455) (lf 846777897163456660) (lf 990910679573217476) (lf 139104999932092)) (node (lf 12550627475) (lf 1564735) (lf 8389369941) (lf 3227955)) (node (lf 1368103) (lf 125908377247941) (lf 486445941139456068) (lf 11274616867)) (node (lf 15906349229) (lf 15906480269) (lf 16040911023) (lf 1925187)))) (node (node (node (node (lf 1204359) (lf 14362173526) (lf 1204359) (lf 1204359)) (lf 35737416622097) (lf 8781650092566125265038) (lf 811091)) (node (lf 97317584773261) (lf 1116998273120764072) (lf 999917328870719638) (lf 3227907)) (node (lf 1318945) (lf 1564847) (lf 12913288357932669026382) (lf 3244363)) (node (lf 57727649128457) (lf 14027382981) (lf 468430992672604198) (lf 123156577386536))) (node (node (node (lf 13221666949) (lf 138553766936676) (lf 13221666949) (lf 13221666949)) (lf 12953460905) (lf 1843409) (lf 16711876792)) (node (lf 10403111059) (lf 35738222026805) (lf 6241869851) (lf 3162391)) (node (lf 303139) (lf 106115557171377) (lf 17114587351) (lf 3309933)) (node (lf 828759099802157192) (lf 647235) (lf 876643) (lf 12080472116))) (node (node (lf 11208417415) (lf 32988906012708) (lf 8043744303020015894674) (lf 68727731888189)) (node (lf 14429642899) (lf 106115557187765) (lf 6510321755) (lf 3162411)) (node (lf 95119098552453) (lf 1859779) (lf 1013431976446263456) (lf 9664225296)) (node (lf 7315267629) (lf 6241787981) (lf 16980484269) (lf 139650862661696))) (node (node (lf 756683911430455428) (lf 12819308711) (lf 990910679573102740) (lf 69827243663455)) (node (lf 6241624091) (lf 11732696719620923932718) (lf 139103053766869) (lf 3277119)) (node (lf 10847144907794593103878) (lf 1630279) (lf 486445941139210276) (lf 1597475)) (node (lf 4228259887) (lf 6376005711) (lf 140203773452495) (lf 16912449603))))) (node (node (node (node (node (lf 286725) (lf 123159530176596) (lf 286725) (lf 286725)) (lf 11879702695) (lf 7449862223) (lf 16040730801)) (node (lf 112161729937549) (lf 104465954128022) (lf 51682885648406) (lf 69827176415294)) (node (lf 50581561671692) (lf 12953575611) (lf 1008927827197329612) (lf 3195205)) (node (lf 127004935774343) (lf 12027736550504384708614) (lf 129757741858980) (lf 15435874339))) (node (node (node (lf 872488965) (lf 125359358771296) (lf 872488965) (lf 872488965)) (lf 11215908654132681342992) (lf 1513262256791060496) (lf 2056403)) (node (lf 7674638256168252850316) (lf 4228341811) (lf 136904298930391) (lf 3326211)) (node (lf 6509830161) (lf 35738356260913) (lf 123710025162959) (lf 3211601)) (node (lf 101716168335525) (lf 14564335813) (lf 130857387704518) (lf 136350717116456))) (node (node (node (lf 2617319431) (lf 138553901154406) (lf 2617319431) (lf 2617319431)) (lf 3959857203) (lf 5839167571) (lf 8523833435)) (node (lf 117110136283269) (lf 8389107771) (lf 14832853203) (lf 3293467)) (node (lf 29140078370853) (lf 869299194305052832) (lf 53332622934096) (lf 3285391)) (node (lf 876591) (lf 1695949) (lf 2056427) (lf 12885450816))) (node (node (lf 1140924423) (lf 103916265447573) (lf 6174711876) (lf 68726725247036)) (node (lf 2214780937) (lf 139101174472877) (lf 68725987057749) (lf 3326251)) (node (lf 125906229502117) (lf 11953940561512599404548) (lf 15504023779) (lf 125353990062096)) (node (lf 11879686309) (lf 5167947789) (lf 1957999) (lf 15033172035)))) (node (node (node (node (lf 548871) (lf 15772319828) (lf 548871) (lf 548871)) (lf 11745419407) (lf 14966989007) (lf 130857723101360)) (node (lf 11745239183) (lf 12953526453) (lf 122610110881991) (lf 140204511707326)) (node (lf 14966595727) (lf 17114341567) (lf 69825498701915) (lf 3162439)) (node (lf 1035923583082487942) (lf 15503909063) (lf 1892455) (lf 17046683683))) (node (node (node (lf 9463472261) (lf 136354475212896) (lf 9463472261) (lf 9463472261)) (lf 12953460911) (lf 15101206735) (lf 1728691)) (node (lf 1812127763) (lf 12685107355) (lf 16711885013) (lf 3326217)) (node (lf 6510092321) (lf 292768064666468384) (lf 15101321423) (lf 3342673)) (node (lf 97318121808009) (lf 972891882010476680) (lf 1071983720075411622) (lf 12080144436))) (node (node (node (lf 4765048839) (lf 16912449643) (lf 4765048839) (lf 4765048839)) (lf 1482931) (lf 5839151123) (lf 16980599003)) (node (lf 116560313360516) (lf 4362575917) (lf 16846151899) (lf 3260709)) (node (lf 55528088969221) (lf 565315) (lf 123710025212121) (lf 3187075)) (node (lf 1532077) (lf 1794255) (lf 68726792233005) (lf 123158187999296))) (node (node (lf 2751602697) (lf 846777897163571348) (lf 121510599237829) (lf 139104127525053)) (node (lf 262152) (lf 1135012671898730668) (lf 8389402717) (lf 3309873)) (node (lf 1026915284316102788) (lf 15369674949) (lf 55531981545509) (lf 136349106503696)) (node (lf 12684992677) (lf 14832738501) (lf 13503584176538449985582) (lf 15435874371)))) (node (node (node (node (lf 1106053) (lf 123159664394326) (lf 1106053) (lf 1106053)) (lf 8781505959783715618958) (lf 16040845519) (lf 1007715)) (node (lf 1187857) (lf 16711688377) (lf 999917878962176150) (lf 3162371)) (node (lf 999903581619568782) (lf 1564859) (lf 69825364451415) (lf 3342663)) (node (lf 26940786663433) (lf 118211393151111) (lf 495453140528414790) (lf 13087604776))) (node (node (node (lf 10000375941) (lf 15301697636) (lf 10000375941) (lf 10000375941)) (lf 106114751766673) (lf 1712333) (lf 2039992)) (node (lf 10134659219) (lf 16845856923) (lf 6376104027) (lf 3293453)) (node (lf 15101075617) (lf 35738154827808) (lf 17114587355) (lf 3309923)) (node (lf 792726454291169416) (lf 118761216049288) (lf 66527500738601) (lf 123157382692916))) (node (node (node (lf 13355786375) (lf 138555109113976) (lf 13355786375) (lf 13355786375)) (lf 1466515) (lf 14698602707) (lf 16846119099)) (node (lf 1252047976952643590) (lf 68723570810925) (lf 1810525) (lf 3227943)) (node (lf 88255274378863047984037892) (lf 1614019) (lf 8302034753247350751392) (lf 92368640737296)) (node (lf 1417261) (lf 1053962173398220994) (lf 15906676941) (lf 15772155968))) (node (node (lf 9731907717) (lf 12819308723) (lf 990910679573217428) (lf 1139548160517701820)) (node (lf 14698373275) (lf 69823350956091) (lf 8389369933) (lf 3277107)) (node (lf 56628003282983) (lf 125907840311429) (lf 486445941139456036) (lf 12080021539)) (node (lf 15906218125) (lf 8707854109071898083468) (lf 17114718415) (lf 1597547)))) (node (node (node (node (lf 1597575) (lf 15772336214) (lf 1597575) (lf 1597575)) (lf 35737416605737) (lf 1712209) (lf 811059)) (node (lf 97317584773257) (lf 1531963) (lf 123709622509781) (lf 3252619)) (node (lf 270353) (lf 17114325167) (lf 12913288357382577635406) (lf 3260747)) (node (lf 468400752277372964) (lf 14564253893) (lf 495453140528185382) (lf 125355600674856))) (node (node (node (lf 13221798021) (lf 139653278580836) (lf 13221798021) (lf 13221798021)) (lf 11879653521) (lf 15101206673) (lf 2056315)) (node (lf 14161207443) (lf 4362575931) (lf 6376087635) (lf 3277079)) (node (lf 319523) (lf 106115557105825) (lf 17114587343) (lf 3342701)) (node (lf 483373) (lf 876623) (lf 1007723) (lf 15772057652))) (node (node (lf 13355901063) (lf 4026966066) (lf 1744981) (lf 68726792364093)) (node (lf 1237127) (lf 139101174472891) (lf 68725718605909) (lf 3195179)) (node (lf 125905692598437) (lf 1613893) (lf 1013430876934635680) (lf 13087408144)) (node (lf 4094009381) (lf 7315529805) (lf 15906480301) (lf 14227767363))) (node (node (lf 5167521805) (lf 12416508055) (lf 1761367) (lf 69827243663423)) (node (lf 6241624097) (lf 1432213955031851066) (lf 123709890928845) (lf 3309887)) (node (lf 11745435815) (lf 56630687948871) (lf 130307497681061) (lf 14227767331)) (node (lf 7449485359) (lf 7449747535) (lf 140203773452463) (lf 16913031292))))) (node (node (node (node (node (lf 548869) (lf 125358553464916) (lf 548869) (lf 548869)) (lf 12819243183) (lf 7449731087) (lf 15906513073)) (node (lf 112161729912964) (lf 101167016493206) (lf 47834259308566) (lf 69826371108926)) (node (lf 10805797015) (lf 140200686117051) (lf 1135030266232520908) (lf 3227973)) (node (lf 11745419399) (lf 14430101703) (lf 125909249589412) (lf 1925155))) (node (node (node (lf 2483101701) (lf 126458870415456) (lf 2483101701) (lf 2483101701)) (lf 106114751783081) (lf 15101206735) (lf 2056371)) (node (lf 7674638256168252850312) (lf 4228341787) (lf 16711885015) (lf 3350935)) (node (lf 6510092321) (lf 35738356260897) (lf 140202833862871) (lf 3244369)) (node (lf 92919941079177) (lf 14027366537) (lf 130857387704486) (lf 138549740404776))) (node (node (node (lf 4764803079) (lf 139653412798566) (lf 4764803079) (lf 4764803079)) (lf 3557187603) (lf 6107603027) (lf 8523833403)) (node (lf 98966046916740) (lf 35738221977645) (lf 16846135515) (lf 3178789)) (node (lf 55528357437477) (lf 869299194036617376) (lf 53332622934048) (lf 3309935)) (node (lf 876603) (lf 1679555) (lf 1941613) (lf 13087801408))) (node (node (lf 2751537159) (lf 101716973625493) (lf 121510599237843) (lf 139105067180253)) (node (lf 262166) (lf 139100905971885) (lf 6510321749) (lf 3178801)) (node (lf 125906229436549) (lf 14295867589) (lf 1053968771944571074) (lf 126453501706256)) (node (lf 12685025453) (lf 7315628109) (lf 69826438291535) (lf 15033983072)))) (node (node (node (node (lf 286739) (lf 136353669906516) (lf 286739) (lf 286739)) (lf 16040452263) (lf 16040730831) (lf 130857723101360)) (node (lf 13892722831) (lf 12416622761) (lf 118211661586583) (lf 140204511576254)) (node (lf 855771900466610318) (lf 12953575599) (lf 53332690001999) (lf 3211591)) (node (lf 1384489) (lf 14430036103) (lf 61029942616135) (lf 98967321215016))) (node (node (node (lf 10000343173) (lf 138553498501216) (lf 10000343173) (lf 10000343173)) (lf 11879702673) (lf 123709085573265) (lf 137454121795762)) (node (lf 3422740499) (lf 16845873339) (lf 16711950553) (lf 3178765)) (node (lf 53330676293649) (lf 35738289143856) (lf 17114603743) (lf 3211615)) (node (lf 101716168319113) (lf 114362498449544) (lf 66527500755045) (lf 13087703092))) (node (node (node (lf 9597689991) (lf 16913358972) (lf 9597689991) (lf 9597689991)) (lf 12550840499) (lf 14430150867) (lf 16980598971)) (node (lf 1237015) (lf 68723839311917) (lf 14967070875) (lf 3309861)) (node (lf 55528894341157) (lf 581699) (lf 123710025212065) (lf 3219847)) (node (lf 1925293) (lf 1925327) (lf 13429720636300764741676) (lf 125357211287616))) (node (node (lf 9740061023700435124228) (lf 828761849185206420) (lf 121510599237781) (lf 139105000063196)) (node (lf 6107127827) (lf 1135011022429913260) (lf 68725718556749) (lf 3326257)) (node (lf 1026919682362613892) (lf 14295801989) (lf 57731139018789) (lf 138548129792016)) (node (lf 11611185293) (lf 15906480325) (lf 17114718439) (lf 15436636262)))) (node (node (node (node (lf 1204357) (lf 125358687682646) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 14966972559) (lf 1007699)) (node (lf 26939175837705) (lf 16711622825) (lf 972895731106496662) (lf 3187075)) (node (lf 999903581619536014) (lf 17114325179) (lf 69825364418639) (lf 3162443)) (node (lf 26940786647049) (lf 127008023044231) (lf 495453140528414758) (lf 116559507521576))) (node (node (node (lf 11074117765) (lf 15772450916) (lf 11074117765) (lf 11074117765)) (lf 12953460909) (lf 14027432081) (lf 16711876792)) (node (lf 10403094675) (lf 9224227824150620029082) (lf 6241869907) (lf 3326221)) (node (lf 123708011454609) (lf 106115691421857) (lf 140202699579599) (lf 3178861)) (node (lf 828755251310133384) (lf 630851) (lf 893035) (lf 125356405981236))) (node (node (node (lf 11208351879) (lf 139654620758136) (lf 11208351879) (lf 11208351879)) (lf 1482805) (lf 14430134419) (lf 2072701)) (node (lf 1237139) (lf 8389107765) (lf 53332555817045) (lf 3260711)) (node (lf 88255274414894044026257412) (lf 1630403) (lf 1013431976714764448) (lf 98965710602256)) (node (lf 3288703013) (lf 1679437) (lf 15906676909) (lf 136352327729216))) (node (node (lf 11342520453) (lf 12416606375) (lf 972894631594852500) (lf 139104060407996)) (node (lf 119859250946194) (lf 69823350956079) (lf 123709890978005) (lf 3309875)) (node (lf 56627600613383) (lf 125908377182341) (lf 468429893160960036) (lf 12885426211)) (node (lf 1433647) (lf 1695823) (lf 17114718383) (lf 16643981379)))) (node (node (node (node (lf 1597587) (lf 136353804124246) (lf 1597587) (lf 1597587)) (lf 35737416605713) (lf 53331750412305) (lf 679987)) (node (lf 6493974569610265067656) (lf 4228358203) (lf 14564384981) (lf 3260675)) (node (lf 532513) (lf 2089151) (lf 123710025195735) (lf 3293515)) (node (lf 468396903785332744) (lf 14564335815) (lf 495452590436827174) (lf 126455112319016))) (node (node (node (lf 7231862348606289805445) (lf 15435915366) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12953460881) (lf 1712273) (lf 8523849851)) (node (lf 14161240211) (lf 68723839311931) (lf 6376087579) (lf 3293463)) (node (lf 417827) (lf 7121298999747529801888) (lf 9371954918371161194702) (lf 3162479)) (node (lf 876589) (lf 745539) (lf 1941739) (lf 136351522422836))) (node (node (lf 13356032135) (lf 3557179428) (lf 50583239802948) (lf 68727664902236)) (node (lf 14429642887) (lf 139100906021045) (lf 6241869909) (lf 3244331)) (node (lf 99517145063557) (lf 55531042086981) (lf 1859683) (lf 116557896908816)) (node (lf 3020201997) (lf 5436448781) (lf 139104127590605) (lf 14228676692))) (node (node (lf 9887797121270329483268) (lf 12013854871) (lf 52232641470487) (lf 69826438225983)) (node (lf 6241624077) (lf 1432213955031851054) (lf 139103322218709) (lf 3326271)) (node (lf 127005338443943) (lf 56630687883271) (lf 125909316706469) (lf 14362001443)) (node (lf 4228243495) (lf 6375989319) (lf 9372022478413690945710) (lf 17046683715))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa12324c5bd0c91 0x18fc342485b849a 0x217e222848490bb 0x218632f861708bd) (w 0xc1e183831103a5 0x169a431c6170d09 0x189434548658c56 0x14b429183d490cf)) (q (w 0x21ae30f848490d3 0x21b6337862508e9 0x1182437c64b0cdd 0xe1c24c4871888a) (w 0xdbc23b48738a4a 0xb2412e4875818a 0x1b5a43cc61f10ef 0x174c3db46d78e8a))) (q (q (w 0x174c403487b8f82 0x4d43ec487d9022 0xc3c0e9487f905e 0x15842ca4305860a) (w 0x1efc25687b0861f 0x220e25687c89103 0x192c33948858fae 0x20b409a87d6910f)) (q (w 0x222e2e9886e9113 0x1f643ed888d8f9e 0x1e9c445879c911f 0x1d3c38c48918f52) (w 0x225621d85529127 0x74a44bc2e3110d 0xc4c34748998642 0x227618f82889137)))) (q (q (q (w 0xc7c142489f8306 0x228e2e985829143 0x22843ed48a586da 0x22a61c68496914f) (w 0x1a02455c5290929 0x22be24188ad8c2e 0x19c2458c36708e5 0x93445048b38c96)) (q (w 0x22de1c78498916b 0x74a45cc5af1049 0xd9c23d48bb8462 0x22fe11d8348917b) (w 0x186412286810601 0x230e2e986769183 0x1c7a351c6a30d7d 0x7241e186e30e62))) (q (q (w 0x23162fb81d28d7f 0xb7417288c78b82 0x232e0c082869193 0x2336061825104d9) (w 0x100e2018407115d 0xa12203c23b0681 0xb8c33948af85e6 0x135415c8672919f)) (q (w 0x1b92468c1030202 0xa22372c1c90d4e 0x15da469c30b0302 0x193c0e948d58c3a) (w 0x2366179833291af 0x8246dc1e503a5 0x176433b47f98ff2 0x237e1c7849691bb))))) (q (q (q (q (w 0x16aa470c2550041 0x5f414448e38306 0xc5e18b81d291cb 0x118a473c5c70ced) (w 0x191434248e9888a 0x23b62e9860891d7 0x134a477c62d050d 0x14042a948f18c9a)) (q (w 0x23d630f846291e7 0x17fa371c6e30391 0x238414348f78826 0xd1a470c1830722) (w 0x8cc30948f98476 0x218c24248fb8bb6 0x23fe11d81b891fb 0x982480c2d70cc5))) (q (q (w 0x18c1da49038296 0x13543314905883a 0x242631f8662920f 0x8843af490b8596) (w 0x243e267853e921b 0x18ba488c36d0b0d 0x10d41da49138caa 0xb5c12d491586ce)) (q (w 0x246630c8662922f 0x120a48dc61f04b9 0x224c3a0491d8a22 0xb2419a491f8786) (w 0x248e325868a9243 0x1a6a492c2050c21 0x4c36f89278e96 0xb7c17381d29253)))) (q (q (q (w 0x4c493871a9257 0x171c33049278786 0x24be3138692925b 0x15d2498c74b0e35) (w 0xae433049338c2a 0x24de222891c926b 0x15da49cc5df0b05 0x1a9c352493b8296)) (q (w 0x1a9e12880c08d4b 0x15ca49ec5c70cbd 0x74a49fc45f0c36 0x9bc136831503da) (w 0x18ba4a0c24d10b6 0xd742c1494384a6 0x52c0ce494588be 0x252612981d2928f))) (q (q (w 0x18ba4a5c61b08c5 0x14fc265894d8c9a 0x253e27384608a7f 0x198a4a8c2170669) (w 0xe7c30849538596 0x255e096854692ab 0x182c20585dd07a9 0x18224acc3570c22)) (q (w 0x18cc0e9839f0bba 0x1714328865307aa 0x9ec348868d0822 0x7ac304495b86ae) (w 0x256c31a495d8c22 0x18ca4adc5a30312 0x25742f144a18942 0x194c0e9495f8c12)))))) (q (q (q (q (q (w 0x258e256880292c3 0x18ca4b2c2cb0669 0x25444aa48839106 0x168c31888810596) (w 0xa541488883025a 0x85c4b248838c66 0x259e06780ea92ab 0x152a441c8830c69)) (q (w 0x18fc32f4969883a 0x25b649e858492d7 0x4a4b7c61708c1 0x20f234dc69d0d36) (w 0x1a760a1814b12da 0x97a4b6c61f08c1 0x1ea44b7896d0d3a 0x256c0c184e50b42))) (q (q (w 0x8141a0469d9106 0x18fc480496f8416 0x1a76441869d09ca 0xa12480c96d04bd) (w 0xa443e1496d8616 0xe3449b87b292e3 0x25d615c866292e7 0x18d4148837b12e5)) (q (w 0x18d44b888830d3a 0x3aa34ec95b0d3a 0x1154489488380da 0x25ce372874892e3) (w 0x197a4bbc0cf01cd 0x2524142497987c6 0x934135497b8312 0x25fe158862e92fb)))) (q (q (q (w 0x6240e9897b04a6 0x260e0bf81d29303 0x7224c2c2f30d05 0x186412e49299252) (w 0x254e4a982cb130f 0x197a36fc6df0391 0x15ca4c4c4610c2e 0x46c076498b8c2a)) (q (w 0x1c6e38d83c2931b 0x198a4c7c2db03a5 0x264e22f89918c2e 0x8140e9864f1285) (w 0x3b24cac61112ba 0x174c2c2499780c6 0x266e47a825e9333 0x16124cec1ed04d9))) (q (q (w 0x1864342499f8bc2 0x1a5c34a80129343 0x1a5e27388708d2b 0x151a4d1c38d1042) (w 0x4842a349a589ce 0x26a60678488934f 0x25824d5c31f0d25 0x14d434949618b8a)) (q (w 0x14242a349ad8ca2 0x268e34e89a2935f 0xada4d8c35d08bd 0x192c34649b384a6) (w 0xfc04d8112936b 0x134422c80210196 0x174c4ca83d502d6 0x182412085bf0bb2))))) (q (q (q (q (w 0x26d429f861112ba 0x624148827b04ee 0x17c1ab80cf0306 0xe7c31a85a10b46) (w 0x18cc1c4839d0746 0x150422e838d1346 0x1114243409b8646 0x4b404d80e68227)) (q (w 0x5ae14a87ca8137 0x26d229fc2950c69 0x18d429f87db04f6 0x18d449b816a936f) (w 0x26c1bd85a3136e 0xba204dc38d1346 0x19cc33782ad03e6 0x17ac17a89729347))) (q (q (w 0x25ce34086850406 0x204c4ca84431239 0xdec256839f101a 0x26d4319809b0b42) (w 0x16862d1863504f6 0x26c2d0838d12c5 0x18c07545a18c66 0x26563a686c692c7)) (q (w 0x161a4dbc4ad0c71 0x14442a349b986ee 0x26c34e88109377 0xb2c496409b8b42) (w 0x1a7648c825c8b43 0x972496c24304b9 0x187c48e49bd8596 0x27061218284937f)))) (q (q (q (w 0x14244e1c4ed0a8d 0x271e10b860c938b 0x27263cc85110f51 0x272e22982550c5d) (w 0x1e424e6c3190d25 0x12b431949cf8306 0x198a04dc09b13a3 0x113c24a49d389ca)) (q (w 0xad4159862e93ab 0xad611083348567 0x224e1e188930e5d 0x194c4e6451d8a3a) (w 0x275e0678486939b 0x9b44c7c2e1131d 0x276e0f682ec93b3 0xbc24eec5c70cc9))) (q (q (w 0x1d8a175c2eb039a 0x46c2ac42f180da 0xa4431a49df89aa 0x278e257863a93c3) (w 0x18ca4f2c14304c1 0x256c41889e7895e 0x14a42aa495b8136 0x27ae227847693d3)) (q (w 0xb444f6c11f0669 0x27c6279866293df 0x97c4f9c61d0ae9 0x27de279887093eb) (w 0xfae30883eb0c15 0xd1c1a1822b131d 0x27ee252863693f3 0x19c431381e504d5))))))) (q (q (q (q (q (q (w 0x8b41a349fd83d6 0x280604680a693ff 0x16a2501c4f308c1 0x14942494a058aca) (w 0x282624e89ea940f 0x7240ab89950db5 0x115428f8492932b 0x283622b84969417)) (q (w 0x149c3474a0f81b6 0x213c4c74a11861a 0x14bc3474a1385c6 0x285e11b8348942b) (w 0x1c94382c74f0e09 0x27c631f89f09433 0x9aa453c0cf114d 0x286e0e6824f02da))) (q (q (w 0x287602e805f050d 0x25f405a80390ff1 0x1afa50fc24d04da 0xed2510c5e70bd2) (w 0x15942d34a238876 0xa14105818c944b 0x263a513c62d11de 0xb8450b4a29845a)) (q (w 0x28ae219855c942f 0x1ef44344a2d8a02 0x8dc18248698f5e 0x156a517c3430692) (w 0x14942ad4a318a52 0xdec2d64a33885a 0x33c1434a358bca 0x135423d4a3782e6)))) (q (q (q (w 0x9b415489da9473 0x8d418249db84de 0x85251dc3430692 0x8d41a44a3d811a) (w 0x27e41888307131e 0x62414149f9826e 0x29061868282947f 0x19c2521c49d13a9)) (q (w 0x81c46d4a458ba6 0x9b4139824f11b7 0x188c3464a478692 0x292e18389fe9493) (w 0x9ba526c5ef0d15 0x1a940094a4f8c56 0x294629384988d4b 0x263a529c18b050d))) (q (q (w 0x29561a483470612 0xa0c2fb85ef0319 0xc7418b4a578d1a 0x29660b3826e862f) (w 0x1a3452dc20f0505 0xa1a52ec64b063a 0x297e126885b0416 0x165a530c64f03a6)) (q (w 0x26741374a638ac2 0x29962938494933b 0x216a533c2f30505 0x15842cd4a69862e) (w 0x250652f894094d7 0x106a536c30d10b5 0x29744954a6f811e 0x25843464a71849a))))) (q (q (q (q (w 0x29d61b6816c94e7 0xeca53bc26f08ee 0xc141a34a798876 0x13fc23a4a7b826a) (w 0x74c18489fe94fb 0x160a4ffc2e505ba 0x74a53fc5d506d2 0xbba540c2e505ba)) (q (w 0x1a32177c1cb03a2 0x15942d24a838c4e 0x2a1e1858288950b 0x29e2544c63f0d05) (w 0x17dc4b04a8b8722 0x2112546c6910d1e 0x24c43834a8f85a2 0x2a32498c3650786))) (q (q (w 0x22662f789cd1132 0x28a652a8a29145d 0x19bc52ac6230b11 0x74c18c868e9523) (w 0x16fc3384a9392c2 0xd0c1368a470c4e 0x7bc0b64a4785c6 0x17042ff4a95806e)) (q (w 0xe661ab83988bff 0x116a2b3c35b0acd 0xd541bc445b86b2 0x21ce251887286f3) (w 0x23da2f1c5bf0bc5 0xa3453648f78b82 0x17462db85d094db 0x5e22e7c5b70b9d)))) (q (q (q (w 0x4f40bd4179827a 0x92e09f824a82f7 0xe021b2c34d06c9 0xd3c1c24381869e) (w 0xe0e1a78382870b 0x17b20a9c13b02a5 0xd341b145ed8b72 0x17ae2dc85ea86c7)) (q (w 0x5522b1c5bb0ac5 0x4ec0ab41558276 0x234e06e88d282af 0x25624fec2e713f9) (w 0xd5c4704959839e 0x100e28b840291c3 0x4a510c5b91441 0x1a6400946a18d42))) (q (q (w 0x4e34f80128d33 0x72234fc6db0391 0x1b840e446db8dba 0x1b76379824a8393) (w 0x92a370c6f50495 0x1bdc12546f18de2 0x1bce38b83c28497 0xf0a37ac7190785)) (q (w 0x1c7c1e146f78e3a 0xf0e39083c28e2f 0x19222b1c7350ac5 0x1d3435d46498ea2) (w 0x1c363a6870c8d77 0x1a7a38cc74d0e7d 0x1d34379469f8e9a 0x1ac63a786b08de7)))))) (q (q (q (q (q (w 0x1ce2364c74f0d91 0x1d3c34c471d8e9e 0x1b6e3a786da8d33 0x1bd2378c74f0de1) (w 0x1d2c36546f58e9e 0x1b563a586d48d97 0x1c42383c74b0e0d 0x1d2c36e47118e96)) (q (w 0x1b363a286cc8dbb 0x4a38fc7450e51 0x1d140e440138e8a 0x1bde3a286f68393) (w 0x1ad2355c7310d55 0x1cc435c46b58e62 0x1b1639886c48d73 0x1c4a384c7310e11))) (q (q (w 0x1cc439547138e62 0x1a8639886a08e43 0x1bfa38bc7310e2d 0x1c0436846ff8e02) (w 0x1b6638086d88da3 0x1ada356c7010d59 0x1c0437746b78e02 0xf2e1e580208ddf)) (q (w 0x821acc3590041 0x1dec010435586aa 0x1ca63fa80208e03 0x821a5c34b0041) (w 0xd6c010435786ae 0xf1e1e3802086b7 0x821e8c3d10041 0x1fac010472b8f2a)))) (q (q (q (w 0x1cd63ef80208e63 0x8239cc7c70041 0x2004010473f8ffa 0x1d2e3f180208e8b) (w 0x823a6c7ef0041 0x1ebc010474f8fce 0x863ae80208ea3 0xf5200fc01f07a9)) (q (w 0x741ea40198032 0xf5614988d2803b 0xa222b1c1410ac5 0x187412f475d92f6) (w 0x1e560a589f48ef7 0x1ebe00e801906b1 0x1f1e22988670bea 0x1f7e0a588d504b5))) (q (q (w 0x17643e3852b0f5d 0x21b422984510b7e 0xd623d7c4ff08ea 0x11d423d845306de) (w 0x91449447c789fe 0x9740a487e3848e 0xdb41da47e784c2 0x7c3fc47eb8876)) (q (w 0x1fbe4258019003a 0x1fd621d83710769 0x18223fec1830b51 0x72400c5d50872) (w 0x19ca433c5210a56 0xbb4136486d83e6 0x234e3138653133a 0x1afa46ac3170509))))) (q (q (q (q (w 0x15dc2db81db07c6 0x57c137497b8aea 0x154a54bc24d13eb 0x17bc4324a99885a) (w 0x2a7618483469537 0x2a7e51d8a810456 0x18f42d685e50d05 0xe41354aa18c46)) (q (w 0x286e50d824f1547 0xd0c4fe820703a6 0xd8a1a4ca470692 0x111c4934aa58e06) (w 0x139c2324aa78892 0x2aae0a185769553 0x972556c067154d 0x7ac46b4aaf91ea))) (q (q (w 0x24a246bc6770ce6 0x1a3a494c17502ee 0xb8c1a44ab18c96 0xe40f8816c8693) (w 0x19cc313826b04da 0x5cc0ce4ab38cee 0x9344be82830286 0x93c50d826c956b)) (q (w 0x8d411581d29437 0x8d628688ea8457 0x23ae09e813b0339 0x1af255bc1310ec9) (w 0x2ab235ec0d50026 0x139c076846100d6 0xc2c1468ab4955b 0x2ae6070896c956b)))) (q (q (q (w 0x188255dc24d051a 0x46c4bb4abd8ad6 0x2b062868546957f 0x28dc0734ac389ae) (w 0x14ec5584a37833a 0x2b1e26a88e6958b 0xbf617e81c305fd 0x25f217fc56d0c41)) (q (w 0x13542a34ac9851a 0x105429887ee9597 0x19ca566c9b51562 0xc4c5584acf8c9e) (w 0x2b02569c53b15a3 0x30c1aa4ac189b6 0x5341b14ad5871e 0x28da56bc5730aea))) (q (q (w 0x934146897d0286 0x2b6630a8ad6946f 0xd2a56dc0c50e71 0x1fba56ec0c3018a) (w 0xfc43394adf87da 0x2b3632588b3159a 0x1fba570c5031161 0x1254571c5390a66)) (q (w 0x113c24f8ae101c2 0x7400f873895cb 0x743a24ae78032 0x1182574c8530032) (w 0xc4c1a24aeb89aa 0x2bbe146833e95db 0x1f3a578c28d0509 0xc2c5774af39576)))))))) (q (q (q (q (q (q (q (w 0x5042ba878295df 0x38c3a24af58276 0x22de06f88b695ef 0x213257cc4e50a95) (w 0x2bee2db85bd0cc2 0x11d257ec5bd0cbd 0x190428e4aff893e 0x2c0e4848b018cc6)) (q (w 0xd8a46fc0df11bd 0x2c160d1857b00d6 0xb14583c6430cc5 0x36406f87f89613) (w 0x7ec0fe868281bf 0xd441a6845e9617 0x7ec0fe8686961b 0x1bcc2238460961f))) (q (q (w 0xf741fd85d10e6e 0x16dc586854b0a8e 0x3b2588c1db0242 0x16ec4bd8b13832e) (w 0x1c9437a81c7038a 0x2c5e03680ec962b 0x9c258acb150846 0x1240cf4b19849a)) (q (w 0x2c5258dc06701d6 0xc7c5584b15961a 0x2c541e08aac963b 0x4842a5854707f6) (w 0x24fc1af8af5161a 0x1c743744b119622 0x76c1ee82250ba2 0x1bcc39b85d0963f)))) (q (q (q (w 0x16dc0ed83dd1643 0x2c862db8b209647 0x17ac3404b2583b6 0x75c4bd86150ac2) (w 0x1ba43a08225037a 0x1a7c3734b278dea 0x1c8a594c2250dcf 0x2b5a595c4230de6)) (q (w 0x1c9438286f506a6 0xe342494b2d8846 0x2cc60ed85d0965f 0x2cce126828d04d9) (w 0x2cc459685bb15ad 0x108c39287050e3a 0x113c24f849495af 0x28f618d8a3c965b))) (q (q (w 0xf7459acb130af5 0x2cb259bcad707b2 0x3ac3e48b39819e 0x143459b806d0442) (w 0x204a59bc3fb0a12 0x2cee0708b2d163a 0x2c4455d8b370a12 0x2cde09085470a96)) (q (w 0x15d259ec1891255 0x1b7436f4b3f8b76 0x211a5a1c2a51683 0x24aa59ec853167a) (w 0x1a0a5a2c5c1041e 0x3845964b478bd6 0xd041708a8c9693 0x1cfa5a5c28d061a))))) (q (q (q (q (w 0x21d45a6c0e301b6 0x2d3e227849f165a 0x151c59b88110a12 0xf0a588cb110242) (w 0x16dc2e482250dde 0x144c32f8b0b03b2 0x2cde31f89090a1a 0xd4c59482a10c41)) (q (w 0x7641a887790fe2 0x18fc4848b371616 0x2bf62db8afc966f 0x14342a583fb1656) (w 0x2d4631f865f0b92 0xd4c36f86dd0c41 0xafc1a887790022 0x2c2c57e8b3716a2))) (q (q (w 0x2c5c48481d90c7e 0x7643324b3784ae 0x2ab25a9c5cb16a3 0x2c342a583fb15fa) (w 0x17241af893e955b 0x108a556caad16ab 0x8943768b578e42 0xfec5a98aad0382)) (q (w 0x1b8a556cb550a96 0x2c0c15f8b5796ae 0x2c0e58683fb15fa 0x152a583c2bf160d) (w 0x17bc3064b039606 0x17b42cc878516b3 0x1c8c38687190702 0x1e3457a85c70846)))) (q (q (q (w 0x2c0c09e800b0282 0x2d4c10b8aad0432 0x2d542a583fb083a 0x2c245944599962e) (w 0x40a386cb5315fa 0x108c39286b100fe 0x12fc07686b180d6 0x1c661fd8afd0a3a)) (q (w 0x263c391c13115d9 0x1fcc3e2875b0ffe 0x197a38cc54b0e32 0x262e2e483d91316) (w 0x85c38681f70e31 0x4842a5898b16a6 0xd8c38486ec8e1b 0x5040e08577044a))) (q (q (w 0x2d4c38680050276 0x1bb6090854b1316 0x262c1fd8afd16ad 0x108a386cb070a96) (w 0x5042bb83631432 0x86438680050276 0x262c1fd8b530dda 0x166458b81210a96)) (q (w 0x165888121166e 0x269a376c53b0fb5 0x12c2cd4005800a 0x286603380d48e33) (w 0x2ab60fe81f914c5 0x15d2581c06b01d9 0xd7c5534b118ac2 0x2d4e586846108ca)))))) (q (q (q (q (q (w 0xffc5abc4050b29 0x2cce1718b3296b7 0x1c625aec03902d9 0x14ec34740498092) (w 0x1f643ed864b063e 0x1bae34d86ea8e33 0x21625afc3d906c5 0x2c7c57a4b618a76)) (q (w 0xe342d44b638382 0x18425b3c84716cb 0x15842b94b698bde 0xa34171897c96d7) (w 0x2dbe186834096db 0x15d40de83e71641 0xf9c2bd4b7192f6 0xbe43414b7387c2))) (q (q (w 0x2c2c11285eb037a 0x185437d86ef0e8e 0x16ec37b83c30e2e 0x2dcc5928b110aea) (w 0x144c25a85431626 0xa2a37bc543162e 0x1c145af4b7581c2 0x17ac593874109ae)) (q (w 0x16ec581868107fa 0x2c442ba857b0c2a 0x2c3c58f8b631626 0x2bfa58fc54907b6) (w 0x2c5c58f4aff889e 0x1bde00286f70242 0x19ca58fc5db0609 0x352593c2710c4e)))) (q (q (q (w 0x239a5b1c7370d76 0x1fec3e2857305c6 0x135437b834d06a6 0xf9c59246f7800a) (w 0x2de60968b1296ef 0x1bd417a8741168d 0x2c4430a85bb0d7e 0x2de45a3cb730aea)) (q (w 0x12d42898b7715ea 0x1bdc10e8219000a 0x2df6372873c96f7 0x1a025bfc5b71662) (w 0x1a025c0c5bd0b72 0xbd411a4b838c2a 0x25ca5bbcb7f16ee 0x2ddc2ba8b110c2a))) (q (q (w 0x2dfc2ba4b779702 0x1a1c34082f50c2a 0x2dde1ed8b7707fa 0x1cdc35d80d501cd) (w 0x2ddc0078af51662 0x15241ed8b791636 0x864096800516f6 0x2042007c6f7043a)) (q (w 0x2c4c5a34b7b95fe 0xbd432386849627 0x15245bc8b76968f 0x2cc45b180ea96ef) (w 0xedc2bb8573032e 0x34008834d06a6 0x3e37b812d001e 0x102228ec4b50a39))))) (q (q (q (q (w 0x2aec38c4385870a 0x2d8e1f385728def 0x2d845c2c5ef0d21 0x1bda5c3c859108a) (w 0x10fc30646f7801e 0x16925c5c5ef1713 0x2e3e2f78b8d871a 0x2e1a5c8c5610091)) (q (w 0x11e25c3c859063e 0x2de437b4b93889e 0x14742dd8b7096f3 0x1bd228ecb73096a) (w 0x15d45af85bb09ae 0x1c1438e8b310af6 0x1c165b984230e4a 0x152238ecb1102f5))) (q (q (w 0xeba28ec51d0e0a 0x1c961c68705887e 0x2d9a598c8470ee2 0x19bc311864b167a) (w 0xae41984b3d8cee 0x2ac433982f316bf 0x15ec1ae8b310c96 0x29ac5c38b3d0b8e)) (q (w 0x2d9e26a850907fe 0xbcc4da8b450515 0x192c33982b90662 0x171c2bd835d1662) (w 0x29ac1268b87167a 0x14745b3854907f2 0x13540768063032a 0x88410c80e7019e)))) (q (q (q (w 0x145bc8b03025a 0x147637b812d001e 0x15ee32585c70cdd 0x1bde3c5878d15ea) (w 0x1fec3ff857b0ae5 0x1bdc28e834d06a6 0x3e00284d5001e 0x144c2a483fd0d01)) (q (w 0x15ee2db8b3e8a3b 0x1bde2e581d90cc1 0x2bc2598c2f50661 0xf41aa4af1849a) (w 0x172c49986f6967b 0x14276800e8def 0x3e0618730800b 0x125c43a8475071e))) (q (q (w 0x39c067844f093e 0x3b259fc4d51267 0x139c4034b6780ce 0x2cfe0028121167e) (w 0x36c398849f10e9 0x201c596844f01c6 0x2de6058846096e3 0x1e0c5bc8b670d79)) (q (w 0x39c0968b030fd2 0x151c2848b71025a 0x1cc2579caf3025a 0x2dc600c801f003a) (w 0x160028b3f15e5 0x1c72579c1db16a1 0x51c0f1819d1636 0x1be437d86db0dae))))))) (q (q (q (q (q (q (w 0x2b6428e471d91d6 0x136c27587170ba2 0x1a7c37187030e6e 0xa7c38e830111d6) (w 0x1c2a38ec333066a 0x2c44582817b0db2 0x78c0ce8b731636 0x1c7619a871d028e)) (q (w 0x2b660a6806b0345 0x113c1ae849f08e5 0x16dc2dd880b0ae6 0x2d845a78810960b) (w 0x234632588d09637 0x2cfe227849f1151 0x2c6c4688813108e 0x3fc53180fb12ee))) (q (q (w 0xccc10182f703fe 0x2df42e840fb866a 0xd4c1db8573059a 0x2c1407d871d069a) (w 0xa7c47584d509da 0x1427383350666 0x11cc56a849681f7 0x113c24f887508ea)) (q (w 0x234657880ff8f92 0x1ce43e4836f1725 0x2dec07180db1666 0x2b6e56d87c895ab) (w 0x2342582c0c50e7d 0x2b6c56a48d192ee 0x135407f80e301b6 0x284c51b40ff89da)))) (q (q (q (w 0x135407f88d10612 0x3ee07d800509da 0x3ea07fc5ef0b55 0x1a1207dc12109ce) (w 0x2ce407348d185e6 0x126256ac5470a12 0x151c56dc0cf0a12 0xf7c1e14b1b81ce)) (q (w 0xbdc28681030dca 0x39c35e8b3b015a 0x151c28483fb16ce 0x20441998ad90a96) (w 0xcd416682bd05a2 0x1df43ee880b0f92 0x1f545734ad595aa 0x3ec0028ad495cf))) (q (q (w 0x2ce6168833495ab 0x2b5251bc2e3146d 0xf7449f4ad59576 0x1c9c211493f87b2) (w 0x1124033806d0d36 0xfec49f846101da 0x2c0c586854b0a8e 0x3ec0028b3b91d6)) (q (w 0x1dc207dc12115aa 0x1adc3964ad5847e 0xf7e1ef807f0846 0x1c7c00983b70845) (w 0x2b425f80f10d86 0xb3407383df0206 0xa7c076806700da 0x2b6447583350666))))) (q (q (q (q (w 0x40e2a5854707f6 0x248a1dbc6470d05 0x176c45943df8bea 0x17944c244bf85ce) (w 0x1b0e0968b388d6f 0xcd415c88871076 0x5cc145471f825a 0x2d3e00f83568e5b)) (q (w 0x14243618ab11075 0xbcc38f84d50a8e 0x1f3c002812d0666 0x7744ca46c381f6) (w 0xa2c0358173033a 0xbdc12680e101da 0xbcc14f86c3107a 0x1f3c09683350666))) (q (q (w 0x1e0c41a800504ae 0xf7443046c381f6 0x33c536471f87b2 0xae455a499581ce) (w 0x173a55ac4ed1212 0x20f25a8c7170e76 0x17aa4cac995156a 0x28dc41d4ab58e92)) (q (w 0x3ec3618121132a 0xa0424d4005800a 0x2de435e40fb8d26 0x139c07680e700ce) (w 0x1e0c49988071606 0x1b0e00285b50fd2 0x113c24f89af0925 0x265622184609267)))) (q (q (q (w 0x28de07085090936 0x135449988070a8e 0x16cc419838d0d86 0x184a002c0050b6a) (w 0x12361c345163e 0x17bc2d340058242 0xcc417989b49267 0x221c49582b90bee)) (q (w 0x1f2c40e84ed1042 0x2d862fb892a963f 0x1c325b9c8871246 0x151c1108219043a) (w 0x2084386cb390b6a 0x2c7c2a3850916e6 0x2c7e3e5877f103a 0x1b8a598c2bf1661))) (q (q (w 0x1afa59cc219043a 0x2dee19982cf05ee 0x2cc45becb39066a 0x13a426c851d0e2e) (w 0x16d45bb4b878c7e 0x2c4a5bbc21d0432 0x87410c85b5164a 0x2e1c5bb84b50a26)) (q (w 0xccc17b871c9627 0x1dfc5c384eb1626 0x16d43e5881b0fc2 0xbdc199471d88ba) (w 0x262c59b8b7a9627 0x1f843bf8909160e 0x14342a583fb1036 0x1440b85b50a8e)))))) (q (q (q (q (q (w 0x17cc0c485a696ef 0x2b5c1ec8b3496f7 0x40c56bc2211646 0x152c1fd850d16ee) (w 0x2c7c411871d0a8e 0x16d43e587e108ba 0x208238ec005102e 0x151c284859916e6)) (q (w 0x207433c84e71676 0x1c7440188170b6a 0xfec5954599800a 0x151c2a5893f0442) (w 0x208c56184e71676 0x1f8438e88030b32 0x205c2da87cb1036 0x1dfc3864599800a))) (q (q (w 0xc5c558470d8f96 0x1c3441084bf103a 0x166426a85470a12 0x2b5a386c005102e) (w 0x14342a583fb0fc2 0x16d43e584d50a8e 0x1f2c26a810308ba 0x24fc58a41038b6a)) (q (w 0x143408188031676 0xfec386882316ee 0x166426a85470a96 0x205c2da877f0f96) (w 0x13b44104103800a 0x2a322ccc4d5112e 0x1c361868b4b046e 0x16662cc85470a12)))) (q (q (q (w 0x7c00c801d0e95 0x1b4358471d903a 0x1a6c07680e7015a 0x2b643f0877f16ce) (w 0x2cdc4c585cb0e36 0x151c2a5865f0a1a 0x1f8431f851d09da 0x40c2cc88231036)) (q (w 0x166600288170b6a 0x1ac614683090681 0xa3456bc30b0681 0x2c544fe8b5c962b) (w 0xb8c1468b3316da 0x63c08185991042 0x1992002c121000a 0x2c0416881038b92))) (q (q (w 0x21242a583fb05a2 0x166600288390fee 0x1692580c6fb0601 0xe342f7849b0c52) (w 0x16662cc8546963f 0x2caa591c5c90cbd 0x152c4078b55162e 0x14243fb8849165a)) (q (w 0x207c070850d0a26 0x20e427685990a8e 0x1a4a2ccc0050fae 0x16941408b358c46) (w 0xe342f780ff163e 0xf5c38b8b7c963f 0x11542d285f10fde 0x1434070849b0c52))))) (q (q (q (q (w 0x2c7c42b8b070a26 0x1fdc42487890a12 0x151c276838d0fae 0x20e427685b11086) (w 0x1666002881f0b32 0x29da58fc0df0929 0x21d412880c3133a 0x133c1c38ade94ef)) (q (w 0x304507847508ee 0x237c3fc80db0186 0x113c43a824d163e 0x12fc18b868e8183) (w 0xaf419844cf8c96 0x26d45b08acc95bf 0x215442584bf062e 0x2cde0b9819e959b))) (q (q (w 0x1afa59dc4e7101d 0x2b9459d4b4b968e 0x2d4a5b0c85516bb 0x21243c4806b00ce) (w 0x2b944078b6101da 0x2d8642a881f0a26 0x151c59d849f0181 0x1664566885716c2)) (q (w 0x3060028839103e 0x29ca2ccc3071519 0x29ce11b822d060e 0x207a566c5610aed) (w 0x1600280c11576 0xd12060c9670935 0x1b0a5b0c23f0262 0x1b0e11f843f0262)))) (q (q (q (w 0x2cbe24f844f165d 0x74a5b9c5e50d01 0x193c2d485a5041e 0x19dc33985db0c46) (w 0x2df62f887ee96ef 0x1fba5c3c38d0765 0x19da5c9c429086a 0x4840024b959596)) (q (w 0x2e5e1e68506800b 0x151a5ccc64f0ce1 0x17cc2d54b9b87f6 0x2e7e2ed8670973b) (w 0x2cf25d0c1d31256 0x188c2d24ba3803a 0x143438b4ba58d16 0x143438d4ba78a26))) (q (q (w 0xe242d54ba98a26 0x13542a54bab8be2 0x214c00f8ae8975b 0x2ebe314849a95d3) (w 0x151a4b3c967092d 0x3844504bb189ca 0x2ed6210854a9767 0x2ede11b822d03a5)) (q (w 0x1daa5dcc4bf060d 0xe3c5a74bbb847e 0xb441984b4f870e 0x2efe0618356977b) (w 0xed25e0c44f10e9 0x170c2b34bc386d6 0xecc01983aa8acf 0xde61bc83aa8067))))))))) (q (q (q (q (q (q (q (q (w 0x289a5e2c0c308ed 0x2a8c136448f891e 0x2a8e22b8358944f 0x2eca5e3c63f0d01) (w 0x17d44af4bc9849a 0x1764281886e9797 0x17dc190868c979b 0x2f4618d8a3e979f)) (q (w 0x9c2002c9e10009 0x26bc2cc447188e2 0xcd25e9c34105c2 0x2ab41994bd5859e) (w 0x2f6658687dc97af 0xe025adcb5b0a91 0x1c2439d4bdb809a 0x21825eec5cf06ca))) (q (q (w 0x152a430c5c906be 0x1b9c1114b9b9736 0xff41fc85948dcf 0xcd25adcb5b17bf) (w 0x5f41414be1843e 0x2f961b0846497c7 0x185434985e50b2d 0x169a5f3c6630c7a)) (q (w 0x256e33c85a512b6 0x173a5f4c2cb0cc1 0xb40434beb8e6e 0x2692016c0a5014e) (w 0x109c2ad40a5824e 0x10441cc4bed8a5a 0x2fc6284848297df 0x19ba5f9c4ff08f5)))) (q (q (q (w 0x2fde3268bf58ba6 0x29ca4ffc9ff145d 0xae44834bf98bde 0x2ff62e3858a97f7) (w 0x22ca5ffc5d50c25 0x17dc54083410c06 0x168c0c64603936a 0xd0a2d1c05f041e)) (q (w 0x2772600ca17060e 0xdbc53a4c038572 0x301620e83ae94eb 0x301e34a870306c9) (w 0x30262eb81650b09 0x26e2d2809b0b4d 0x160a605c5650b09 0x84c52d4c0d8aca))) (q (q (w 0x35c06e872a94b7 0x30462278496981f 0x2812609ca7508f5 0x16c0c64c158316) (w 0x100e2018408982f 0x18e2204c44f08e5 0x296c4b04c19894e 0x306e18b86910d1e)) (q (w 0x27a60ec22d0681 0x2aec4e44c1f806e 0x12a41b684729843 0x304e2548c129847) (w 0x19da612c2050319 0x10ec3094c2789fe 0x2a7e09b8a9e9853 0x30ae26c850b0a8d))))) (q (q (q (q (w 0x30b61678af30669 0x128c617c43b0ab5 0x12d425e84609863 0xd341a88462897b) (w 0x30d62b2862e9867 0x11d261bc63f0c41 0x39a61cc4730076 0xb444f84c3b8242)) (q (w 0x30fe090854a987b 0x39a586c4e51619 0xb444844c41825a 0x311628880a49887) (w 0x154a623c5f70d21 0x1922624c43b0946 0x11042ac46498392 0x31361c485a49897))) (q (q (w 0x16d42bb4c4f8bf6 0xd441a7891c98a3 0x17d4295869098a7 0xd340a58c5098ab) (w 0x7c40b44c5186a6 0x316624387e098af 0xca62dc36d08ed 0x1a4262ec38d0876)) (q (w 0xde262fc5f50a7a 0x128c2ec83798066 0x1f72630cc290876 0xb241984c639866) (w 0x1254208849698cb 0x31a662987e498cf 0xcca635c2d704b9 0x17942ca4c6d8442)))) (q (q (q (w 0x31c6099855a98df 0x31ce249805d0929 0x125a1cac3950931 0x17bc4ad4c7580b6) (w 0x31de131858492b7 0x160a63cc5090aa5 0x127c5704c7b86da 0x47c1984c7d889e)) (q (w 0x22da640c2d118ff 0x149c6184c838a52 0x321e11d8612990b 0x154a644c2090c11) (w 0x48c19a4c8b8a4e 0x323e2e98b98991b 0x183a648c52d0ab5 0x19442694c93840e))) (q (q (w 0x103c3484c958a42 0x31cc1ab4c97881a 0xd4c1a88c369933 0x3276312866e9937) (w 0x31c264fc38d0b55 0xb2c12d4c718a5e 0x328e27289529943 0x182a652c4290c21)) (q (w 0x1de43734ca7881e 0x24142a546e78fe2 0xdb41d5490581da 0x162a654c3870852) (w 0x17e43054cab8286 0x32be0938330995b 0x1022658cc970c1d 0x115424a440986da)))))) (q (q (q (q (q (w 0x32d631485829967 0x18a42c38c570b05 0x1fcc18b875c98af 0x32e62eb858a996f) (w 0x188465dc2430515 0xd4c1a882f30cfa 0x32fe10085ec997b 0x2272660c1730b35)) (q (w 0x29ac3ff80cf02e6 0xd441a7891d090e 0x60c3c94cc38b5e 0x33162d785b50fda) (w 0xa1a663c4ff08e5 0x24b41424cc98306 0x332e26a8674925b 0xf7a666c24d04dd))) (q (q (w 0x7bc0b44ccf8a56 0xe4412a834a83df 0x6943fe81630516 0x160c0f88cb70536) (w 0x192265bc5650b0e 0xa8c16582c703ee 0x94c310825b03a6 0x1de41a887f30486)) (q (w 0xa8e1df83530fe2 0xa1414581a50535 0x160c0a181f10546 0xa8e12b83230b0e) (w 0xa2c2f281730b3d 0xd3c311862b0d26 0x1fb4151864986a6 0x1ffc1b6831f196e)))) (q (q (q (w 0x33c12b8323123a 0xd4424384830a12 0x1612151c7e1069e 0x12a43f24cb78bae) (w 0x1f7431882a319a3 0x2a6c14542a39866 0x1f9448e87ff063e 0x30cc3ee81830952)) (q (w 0xd3c1a88487019e 0x97254dcc510f26 0x335615d8cd3848a 0x53c0bc86d30db6) (w 0x29ac2ca85770402 0x314454d87ed0b5e 0x1de41a782a30fd2 0xd4c1a6800d0fe2))) (q (q (w 0x26ac3ff42a38fc2 0x1794284863d0cf6 0xcc41508b408cf7 0x443f887791686) (w 0xccc65e83008ef3 0x1b5c37c8179043a 0x1de40de86e10de2 0x8040b98011001a)) (q (w 0x118c25487dc837b 0x18840de812d0fca 0xd3c2ca859b0cf6 0x33c1a9834d06a2) (w 0x144466887dc837b 0xa3c45087ff08c6 0x33c0de85b30f26 0xd441a784870906))))) (q (q (q (q (w 0x1eb412687e1069a 0xc7c14541bd8546 0x1bc647487dc8cf7 0xd3462987e50952) (w 0xd3437847798fc2 0x3cc15b46f18fc2 0x98c0e989610696 0x1594488816502ce)) (q (w 0x2a6e18f824d0fe6 0x85c1108b8b0eb5 0x171c58c82b9066a 0x16d42bb85730286) (w 0x1f940968a9b0fd2 0x1e4c37884a915ba 0x19ec14781890316 0x1de43ff831f050a))) (q (q (w 0x9341a9834d019e 0x6f43f682a30f5a 0x1f841a8834f090e 0xa8e147826c837b) (w 0x33320dec49f0379 0x1f72378c28f02c2 0xd341a881bd08c6 0x159432487ec837b)) (q (w 0x160c0f885988c93 0x1d6e1b687f31222 0x5cc2f2892f0cf5 0x1d6a3bcc59b0b2a) (w 0x14243ff830b0c92 0x121c241891d019e 0x127c25487e10fca 0x6f43e28351069e)))) (q (q (q (w 0xd342bb464998c6 0xc244ec475b86a6 0x23fc039828315ba 0x1fcc2da8cc50f26) (w 0x3162497c28d049a 0x61c14480cf01c6 0x9bc4c78add0612 0x24bc3ad814312fa)) (q (w 0x1fcc1a7824d051a 0x30cc3ee87e906a2 0x33c44f87fe8eb7 0x330c243891d0fda) (w 0x127c25487e10fca 0x1eb462887930526 0x1fa461987dd0eb6 0xd3c0de87c50c92))) (q (q (w 0xb2c19841bd86a2 0xf142168bca8c93 0x6400f87348eb7 0x2a8a3f9c80d003a) (w 0x227e24c8495072e 0x24be0b0824f04d5 0xe6245dc2271175 0xeac1da841300aa)) (q (w 0xf9c25a83c293b3 0x2a8e25586329537 0x7b456ec03d02d1 0x188c2c28b418b06) (w 0x2e2e2e988c30cde 0x16542cd820102f1 0x31662b287fc9797 0x264a537c42b14dd))))))) (q (q (q (q (q (q (w 0x30c3534cbd89ca 0x10cc00e4cc388a6 0xc5c4da4cc5884e 0x7cc15481d2999b) (w 0x6c2668c6730cde 0x97266bc039005e 0x13f445847e38fc6 0x33661fc83829163)) (q (w 0x188266dc51110bd 0x1bc43c14cdd8886 0x337e2d985af0ee6 0x338613680b50e01) (w 0x18da671c0dd0e01 0x47c07344ab8956 0x339e179833099cb 0x2422674c30917c5))) (q (q (w 0x3144fa4ceb89aa 0x232e07188ca93eb 0x2f4a5e0c49f1781 0x270a5e9c4ed0242) (w 0x289c67049c3824e 0x4f4036819e99c3 0x1e1c54f87530276 0x74c2b3897e99db)) (q (w 0x25fe3c3815902c2 0x6ec677c11f132d 0x9ac4c781e70eee 0x2e44bf831503a6) (w 0x60c42d8a5f0f0e 0x25fe147824d050e 0xc540e981e7144d 0x1c040af802f0376)))) (q (q (q (w 0x297c42d818112fe 0xa3c1268787050e 0x57c01781b692ff 0x2d4147828119c6) (w 0x339411d877699e3 0x1c040af802f0376 0x2d4678828300b6 0xa3c126897f019e)) (q (w 0x1444095854892ff 0x33ce10381b299e3 0x5f467ac31b0511 0x1df4254847499ef) (w 0x13b427984430f02 0x18fc484862109aa 0x1e1c09f892b0f16 0x338a67cc2b90282))) (q (q (w 0x5f418d828901ae 0x9b4137815f19f2 0x338e4bf828f049a 0x35c06e8a970e01) (w 0x934671878d1142 0x11e24bfc97f051e 0x1df448484d514ea 0x27c6599878b13e2)) (q (w 0x18341d785811529 0xdec3a9843f0146 0x67c2cd822100c6 0x50409d813d11d6) (w 0x27c43bb4a958ee6 0x337c15c897f152a 0xed24f8c9e10f12 0x6245124ce3887e))))) (q (q (q (q (w 0x296c54a8776944b 0x25fc3b988eb042e 0x1e0254ac24d04de 0x85c3c389f917a6) (w 0x18fc66e89f093f3 0x2ccc3c589f90f1a 0x4fc136826f152a 0x85c1268a5b0396)) (q (w 0x67c036875311d6 0x25fc3b981410276 0x27c6106820b027a 0x1e124fcca5b1479) (w 0x1d4c4fc818913e2 0x23ac0cf821700da 0x1dcc126813b027a 0x28943c149f192fe))) (q (q (w 0x27c42d985b50f0a 0x27843c4824d14b6 0x1d4a4f8c97f0ee6 0x39c08e8abf013e) (w 0x61c3808035005e 0x2d4067820d040a 0x1dda01aca5f13e2 0xd4141830919ca)) (q (w 0xd61268a5f019e 0x166c031837b00c1 0xdec382875280c3 0x184076409f86ba) (w 0x4f407380cf0122 0x1c0408f81870282 0xa343bb80c50186 0x27843c485b3006a)))) (q (q (q (w 0x27a030c97f0ee6 0x118c2cd822100c6 0x1df422288eb033e 0x4ec09e85b300c2) (w 0x1ddc4bf87730282 0x27843c48035051a 0x1e0c2e3857480c3 0x17cc21f8a250c1a)) (q (w 0x23ac10b82210ea6 0x2892048c1410276 0x2442da87830be6 0x1e2403080918f0a) (w 0x1ddc4bf877313c2 0x2812030c035051a 0x16d43c1809f871a 0x1dfc0c48c9e93e3))) (q (q (w 0x1c443a149f98be6 0x165c20085ed0702 0x2c09e86790b36 0x1e242d981c10282) (w 0x2e4bf877313c2 0x17943a9843f0c21 0x23ac2cb82170442 0x1ddc0e0c141027a)) (q (w 0x278414687890b66 0x27e43c2897f0ee6 0x1e12030c03500c2 0x337c0e0400b8016) (w 0x1ddc030897f0ee6 0x27843c48035051a 0xd414687770122 0x25fc3b989e10f12)))))) (q (q (q (q (q (w 0x115c4a6801e806b 0x16142c18b3d06d2 0x38424d40618ba6 0x110c4fcc5090123) (w 0x1e2c31f86210d02 0x1e342f285f100c2 0xe345c7818b0b4a 0x5043c3813f13e2)) (q (w 0x1e142da87830aca 0x135449e40618b66 0xdb461189f18b06 0x1114288877d0f02) (w 0x18fc31086810886 0x4fc2f285ef0f1a 0x7a51ec5650282 0x175438081d30caa))) (q (q (w 0x24442c1816702ca 0x1884222877d06da 0x5043c3813f0c7a 0xe242d3818b006a) (w 0x16d43c185650b4a 0x27843c485b30f0a 0x1e32380c97f0ee6 0x120c31f85091356)) (q (w 0x1c0431784430c42 0x4fc51e85a506f6 0x16cc3c285650282 0x16d43c180610efe) (w 0x27843c4897f0ee6 0x332c22f4701849a 0x1df432784451357 0x5941ae836d03a6)))) (q (q (q (w 0x24ac2e985850b06 0x1843bf87010f16 0x159401a824d0f0e 0x16cc3c285b50f06) (w 0x27843c4897f0ee6 0x93406e8ce080c3 0xd43c3898f051a 0x1e2645684848e03)) (q (w 0x22b610b843f0c25 0x67c036875311d6 0x1dcc030813b027a 0x15dc3c14a9592fe) (w 0x12a41da835d06da 0x50409d84450efa 0x33b461b878a8efb 0x50409f843d0efa))) (q (q (w 0x1a14179885a8283 0x1df6536878d051a 0x3942c08c050a91 0x24742428ac906f6) (w 0x14443be861715ea 0x29b43c681410f02 0x1e1c146898f0e02 0x1b43a98063006a)) (q (w 0x18409d813d033e 0x2a542e3897f0ee6 0x2bd42e9878a8283 0x1842380c5c70c7e) (w 0x2bd42e9878b147a 0x1ddc0e08785087e 0x85c54a85c70282 0x67c036875311d6))))) (q (q (q (q (w 0x1dcc030813b027a 0x15945c7414192fe 0x1c043c6800b0383 0x171c57a81410efe) (w 0x38c670400b80c2 0x7c40e9830315e2 0x263c146824d1592 0x198201ac0350f0e)) (q (w 0x174c3c5870185a2 0x2c01a877715ea 0x5043bf80610b8e 0xd625183b48017) (w 0x1b43a9800b1159 0x4ec09e88eb033e 0x2e030897f0ee6 0x267a030c5d91165))) (q (q (w 0x127c62d413d82ca 0x17bc4da4141889e 0x1dce05b82b68ea7 0x1a423bbc1590365) (w 0x1444340477d8a12 0x1394438477f8c7e 0x5fe0bf8b9c8f03 0x24ba3c1c45314ed)) (q (w 0x3b23c2c29905b6 0x46c4d74787823a 0x285c525898e8f17 0xc3447c478d9802) (w 0x1dd409d825e915b 0x11e2005c13f0016 0x17d4652413b86da 0x6141c885a8827f)))) (q (q (q (w 0x1dd60ad81ba830b 0x18e2475c2530505 0x13942304639852e 0x24be26a89b091f3) (w 0x982473c2b911cd 0x17dc540497f8572 0x26c6206855c935f 0x15724abc51112ad)) (q (w 0x247251ec43b0952 0x292e28e83f90c2e 0xcd253bc41d0a91 0x103c2ff4a95825a) (w 0x184a55fc60b0c26 0x158a57ac5d90872 0x128c641456386a6 0x102624f8408973b))) (q (q (w 0x2a5a3f5c4a90fd5 0x16bc5354a97851e 0x30062d78a6297a7 0x1c8a5c8c5af1721) (w 0x127c6544723847e 0x2a6e2db8a9a980b 0x234a3e3c4a90f8d 0x16bc58848d38c96)) (q (w 0x21862778860986f 0x28a23adc3cf0eb5 0xf6c5914a29851a 0x320e2d88acc9647) (w 0x2e5a37bc1d70ded 0x4844d24b97878a 0x32c00b80cc994b 0x3362778b548197)))))))) (q (q (q (q (q (q (q (w 0x262a49fc3db127d 0x13bc38f498b87b6 0x16cc2da88328e3f 0x1d942d7876696ab) (w 0x283605a8a0c9953 0xf0a66ec15916d9 0x24ea66fc4d709c6 0x7c5d1493b8ac2)) (q (w 0x33862d7893a9747 0x67a676c15104bd 0x301a67cc17700ce 0xa5c31a4c078016) (w 0x33f611c861299f7 0x2bac3374cff8bb6 0x340e2b3862e9a03 0x19da682c7210e75))) (q (q (w 0xa4431b4d0787de 0x342621e855c8c6f 0x342e22680d1090d 0x1baa686c43b0ab1) (w 0x1b9e00582230dce 0x18ba375c83716e1 0xb9c33b4b718c96 0x14043754d0f8bb6)) (q (w 0x33445464d1189f2 0x148449185f703e6 0x221c33785d90dd6 0x192c41b8ccf1a22) (w 0x10ec25485529a23 0x345606884849a27 0x249a68bc5b50f51 0x217c24180d106fa)))) (q (q (q (w 0x1cbc28d49278016 0x3145df451b8dea 0x11e41ce84748e5f 0x137422f4bbf8e5e) (w 0x2c3528c070786 0x13bc4bc845e9a33 0x34760eb81569a37 0x174268fc4ed0edd)) (q (w 0x186c2bb857303c2 0x6400f80209a43 0x155a3b5c76b003a 0xa4c14449b19362) (w 0x12746634d238616 0xa8e12682a29a4b 0x282a5f0c12917c1 0x14543404a0b871a))) (q (q (w 0x1c541c14d278c8a 0x145428b86be9a53 0x18a423c4d2b8016 0x15241ed85469a5b) (w 0x25ce005897287b7 0x1f9a510c00b1441 0x2c49447e78016 0x25ee005897a9253)) (q (w 0x4a34ac00b0d29 0x2c34c40138016 0x2a9e0058aa68d33 0x1a6a352c00b0d49) (w 0x2c350469b8016 0x1b8e00586e28d43 0x1b7a372c00b0dc9 0x2c34f46df8016))))) (q (q (q (q (w 0x1b6e00586da8d3f 0x2d4a0e4c00b0391 0x2c35e4b538016 0x2d2e0058b4a8d7b) (w 0x2d0a35fc00b0d7d 0x2c59c4b438016 0x2ca60058b289673 0x1f8a5bfc00b16fd)) (q (w 0x1a84371400b8016 0x205c0a587988fc7 0x15d41f185d09a5f 0x34c60a585611276) (w 0x193c143817d03a5 0x7943064d338c4e 0x1a843674d3583e2 0x1b540bc4d3782aa))) (q (q (w 0x743a74d398dbe 0x34ee415801f0032 0x34f62ec84350c11 0x125269fc6a50785) (w 0x184a6a0c45701b6 0x351621d8d438ba6 0x97a683c3ed1a0d 0x26bc4da4d478296)) (q (w 0x6e401881b2935f 0x352e313866e9a93 0x3de05f84d101ed 0x186431f825d0f85) (w 0x7441744d4d8cc6 0x7245804d4f8396 0x35460a7825a9603 0x1c6a6a9c28f12f9)))) (q (q (q (w 0x17aa6aac50f0a16 0x5f44a44d5783fa 0x1a724a4c28911aa 0xc5c3494d5989e6) (w 0x2160fa80849ab7 0xdbc23d802f0759 0x357614789f483eb 0xada6afc0c508f1)) (q (w 0x1e8a6b0c6230c56 0x52c4804d638476 0x358e2da8d629acb 0x16fc2e0843b0c11) (w 0x170c2df8c7a9acf 0x160c11d8adc98f7 0x170c2df81cf0b0a 0x1c0a0e7cd63106e))) (q (q (w 0x1c441c14d638d3e 0x17143384d698e36 0x1b45dd4d6b8b7e 0x35b6273854a9777) (w 0xf241e78d3b024a 0x359c63d880d07a6 0x16fc2e08609083a 0xf4c1e7823f0ed6)) (q (w 0x5cc1414d6f8792 0x20de6b788369ae3 0x52c3de824d1ae1 0x35be2d881a30342) (w 0x35bc5ddcbbb0f45 0x20dc3d1830b042e 0x52c14687bc9adf 0x16c410b8bbb0346)))))) (q (q (q (q (q (w 0x20de6b788370f46 0x2eee1418c170509 0x9345788c170505 0x20de11d8836982f) (w 0x12bc31dc2950c75 0x170404d882b1adf 0x20ae41b88410b86 0x1ef40e789470dd5)) (q (w 0x33c4068af118f6 0xdec3d18489126e 0x169c2d281730306 0xf4c1e783c9042e) (w 0x214c288882b1096 0x20742e2830b0d1a 0x21042e085c3171a 0xf4c6b38d3b106e))) (q (q (w 0x34a20e7c3c9079e 0x1b9455a43c98d4a 0xa2c1bd89a8879f 0x161456e858287a7) (w 0x171628286748b87 0x1e8e01d80b706ad 0xae41688d6b109d 0x73c3ea8217066a)) (q (w 0x203609683328f7b 0x30e240ec44f1a49 0x1252415c4ff089e 0x13544ab483791de) (w 0x212e49786749083 0xa3c427c24d0505 0x7740f1857490a7 0x914123892891df)))) (q (q (q (w 0x24de1798c80925f 0xa2c144824d0535 0x2ad6067828a9353 0x1b2c36f4add85e6) (w 0x31ee18f8a14971b 0x1ef2692c4ff17e9 0x73e0e787d5023e 0x18ba3dec05f18e9)) (q (w 0x14a424947d5849a 0x34a631f866098eb 0x96a6b3c4d91441 0x4840764d6b8296) (w 0x484276854a9ae7 0x16fc2e0860a9aeb 0xe40b441cf839e 0x17060b98c008b7f))) (q (q (w 0x96a6bbc28d182d 0x179c3404d79848a 0x12742aa4d7b8a26 0x1a7c39b4d7d8a52) (w 0x51c10e81a29aff 0x2e442408bca9b03 0x3440744d838ac2 0x5341b085769b0b)) (q (w 0x5dc1bf8bd29b0f 0x362e28b83c29b13 0x1b926c6c2f5076d 0x128c4f44d8f8402) (w 0x36465bc86bc93d3 0x364e076806b0d41 0x365606880d30d49 0x365e32182c30cc1))))) (q (q (q (q (w 0x19226ccc2b90ced 0x13b44d34649825a 0x367614983469b37 0x1b8a6cfcbe100dd) (w 0x36726d0c2f705ea 0x111468d4d9d8616 0x368e20083c29a37 0x2ed26d2c6150b2d)) (q (w 0xbcc3be4bb589d2 0x7fc10185968efb 0x36a609289a49b4f 0x31b26d5c41d0759) (w 0x187c4a74c6d825e 0x1640884dad90ee 0x19c06980e880b3 0x36c61668da09b5f))) (q (q (w 0x14bc58e4db3866a 0x36de01581a29b6b 0x3654352837f090d 0xa94150832e9b73) (w 0x2d8c22f4dbb8496 0x1b843104b6386be 0x20f2370c5bd038e 0x209441d8dbd9a22)) (q (w 0x2f4c20085ec9b7f 0x370e25c86209b83 0x16e42bd819314c5 0x249c1be8b569b8b) (w 0x4c37083c316af 0x137c07380d11b2a 0x95c2b08d89023e 0xd8423083e1069a)))) (q (q (q (w 0x2f1a6e3c44508c6 0x145c2418dc98802 0x3736094806e9b97 0x1a6c3708b570e35) (w 0x312a009c4450026 0x1d9c1bd813317e2 0x3b4031806d075e 0xd7426a843b023e)) (q (w 0x209c222846108c6 0x10ec2584b579b8e 0x248a6e3c3b1075e 0x36843b8876f0bde) (w 0xb3468681330ed2 0x1d8a6e7c333066a 0x1b46e784b119c6 0x142408f86a101da))) (q (q (w 0x121c24180d101a6 0x11743188dc706f6 0xd7423084d508fa 0x338e2228463069a) (w 0x338a6e7c11f01d9 0x196c1974ce399de 0x36ec0bd862103fe 0x15b434c86a10da6)) (q (w 0x3a40d081a301a6 0xd841a684451b0a 0x1b8c0ff819c9ba3 0xb3c31085bb0ada) (w 0xcd46dd829f0cb6 0x34407286a10666 0x19c6e3837b090e 0x18c46718dd100c6))))))) (q (q (q (q (q (q (w 0xd74230847d08ba 0x11142318361069a 0x371a072c2570b1a 0x11f41bd856d99de) (w 0xcc415381008cb7 0x1fc2bd86e3057a 0x1a5407686af032e 0x344069811f0d42)) (q (w 0x1174318865b090e 0x11841f0834d06ba 0x884222846306c2 0x2d5c0728219043a) (w 0x1abe099855c81cb 0x33925abccd90905 0x1a5c0724ce3819e 0x133c28b87a881cb))) (q (q (w 0x365428484bd0786 0x1e9c32d84870906 0xf841a6835d08ba 0x1e84222846108c6) (w 0x14bc6254cef839e 0x18c44fb8cee9b77 0x394222846306c2 0x14bc18f869081cb)) (q (w 0xc7c3a94cef8bde 0x1b862dd86e09ba3 0x1f6a6e9c5cb0cc1 0x137c2304dd58d0a) (w 0x2d8c0098dd7888a 0x95c22285611b0e 0x376642f80d301a2 0x1f6a6edc30b15e1)))) (q (q (q (w 0x376c6eec7cd1b6a 0x7dc49586729bbf 0x191c0e7868705f2 0x139c6ef86810c7a) (w 0x118426a80cf01ca 0xf2420086990df2 0x344069846306c2 0x11142418dd910be)) (q (w 0x27dc6ed87d89bb3 0x33c0728dd91bc3 0x7e40bd4dd990be 0x1f320bdc19f0346) (w 0x3226f1c7591896 0x37965998b6d0072 0x379e26a845d1bc6 0x280c3b78c4b105d))) (q (q (w 0x1b408d85431bce 0x2ac0688d8501ce 0x118425e84d50026 0x376428480e504ae) (w 0x15845b18d871b12 0x365466f4013888a 0x11842a1850f01ce 0x19c0744b63888a)) (q (w 0x37726c2cd950d4a 0x241c14de78a2e 0x36546c2870f090e 0x379c6f4c3c30dea) (w 0xf8425e87d316c6 0x379e222846108c6 0x37ae2bd814316d9 0x145c24380cf1bbd))))) (q (q (q (q (w 0x37ac6f48b6307fe 0x11841f084bd1bce 0x377e222846306c2 0xffc24380cf1bc1) (w 0x27dc4264de1888a 0x379c6f08de89bcf 0x12f41f083611bbe 0x377e222846108c6)) (q (w 0x19c243804d033d 0x4c6ef4de181a6 0x118a009c0e51bb2 0x4e2228013069a) (w 0x2aca6ecc0cf1bb5 0x27dc3d34ddf85c6 0x118426a8ddf1bcf 0x1e441468569088a))) (q (q (w 0x301a009c0e50026 0xd3c06980e581a2 0x37ae1f084831bd3 0xac0cf81730b51) (w 0x1f442b28deb0052 0x1f3c222848306f6 0x19d431e86809bdb 0x1d6421e8d429bdf)) (q (w 0x1f3c273811d0f9a 0xac0d182171606 0x34c0688c070052 0x120c1a7846107c2) (w 0x37c642f844508c6 0x1f6c6f88bc70fb1 0x67c0b985930cf6 0x37b460380290056)))) (q (q (q (w 0x34c06880cf049a 0xf84241834f10be 0x37b6222846108c6 0x1b7a6f8c11f1605) (w 0x68c0fc86d5043a 0xa4015819f02f6 0x34c5c08b471bd6 0x11146f88dea82f7)) (q (w 0x37d6126867a9be7 0x190c3304df790b2 0x118c6f98dec9bf3 0x4c42f844508c2) (w 0x2a1e1468a869bdb 0xac6f9c19f02e6 0x11842318deb0052 0x37b4222885f019e))) (q (q (w 0xd346034ded8026 0x378a6fec0d11bf7 0x1354284811f023a 0x37f458185430236) (w 0x4c2318daf07c2 0x378e6f6844508c2 0x378a6facdf50fb5 0x37f4014802b1be6)) (q (w 0xf846d78013019e 0x378e222846108c6 0x1da46f9c43d075d 0x1b42a189311052) (w 0xdec1ff806300d6 0x378c24380e901ce 0x12f41ae834d07c2 0x4c222846108c6)))))) (q (q (q (q (q (w 0x2c743ed4de39bda 0x37fe1ec854a9bdb 0x38060cf8d1d0341 0x373c701c029180d) (w 0x4c42f80d101a6 0x118423183e10f26 0x24c2702cde3088a 0x121c07483ff0052)) (q (w 0x382601480ec9c0f 0x118c2308b630a86 0x362c3d44b63888a 0x1e9c0148db51b2a) (w 0x1e6c08f8a0301da 0x381425e8e0716c6 0xf843d087930026 0x378c222846108c6))) (q (q (w 0x217c25e8e069c0b 0x1114230846307c2 0x38143c88dd91c17 0x378c00987a10f26) (w 0x376611f83448027 0x9826f1c8a10f85 0x2fa43e94e058cba 0x1a22706c5b70b7a)) (q (w 0x90c30c828505e6 0x52c6ee840104be 0x1f4c3d587d90786 0x1a262228483069e) (w 0xd3c1e48dc50785 0x2ce46d983329b8b 0x1f0a707cb471b67 0x38463e087b51b6a)))) (q (q (q (w 0x52c709c2c904c1 0xef47078e111c2b 0x1a2408f80ed1b8a 0x11841f080cf09be) (w 0xd3c6c280d30d42 0x118c42f80d10906 0x34460389f7088a 0x120c1a7885f01a6)) (q (w 0x1114230846307c2 0x5ec2c986868d13 0xca419582611c22 0x3f4130417b8906) (w 0x217c0bd87ab1b8b 0x5ee222846308c2 0x227430c82f31ba9 0x37563d5825f0512))) (q (q (w 0x1f0c3da8dbb0ead 0xca4195885d04c2 0x5cc0bd8dd50252 0x2c0c0cf81a30236) (w 0x1a241b080290056 0x1114230846309aa 0x4c14d885f019e 0x7c3a8417b8c62)) (q (w 0x2bd403a80710653 0x1564291823f075e 0x3b408e8757087a 0x1a260e7813506ba) (w 0x18c0368df30ead 0x137c1e183f70d12 0xdec3dd87b50f82 0x120c1a7885f1b2a))))) (q (q (q (q (w 0x11841f0835d09aa 0x1742344c44508c6 0x1e540a5826103c6 0x365439e86891bab) (w 0xf8442f8483069e 0x37ac222846108c6 0x1114230846310be 0x148c194468993ee)) (q (w 0xb42ac84170116 0x2a443ab85df087a 0xd141728169023a 0x1ed43db87c10616) (w 0x3714194c1cf0236 0xa2a20bc21709aa 0x27dc20b4deb8616 0xd741b0802b0346))) (q (q (w 0x1ac581846108c6 0x11140bd86890046 0x37f4703417b8026 0x105e1a68daf0f76) (w 0x16f42dd82470c41 0x1a260748e0b1c06 0x1a241a68daf01c9 0xd3425e8daf082e)) (q (w 0x1114230846307c2 0x36546c58e1081cb 0x312c3ab44178f76 0x3a4073806d0236) (w 0x12f428487b5082e 0x118c1f0834d09aa 0x174220bc44508c2 0x91c4778d850e7a)))) (q (q (q (w 0x52c2b5825f04c2 0xf841a684170f2a 0x394222846108c6 0x3960bd801313ee) (w 0x1eaa125c6a10495 0x27dc1944417823e 0x13545818023082e 0x85c1b0846106ba)) (q (w 0x1114231802b0346 0xca6072806b0026 0xa6c45387d31a55 0x91419581d91bd6) (w 0xca412f82610486 0x67c0d1817303f2 0x3a41f0802b019e 0x1ac581846108c6))) (q (q (w 0x11140bd80e5000e 0x152a003c6310026 0x1a5c00340e5825a 0xb1c0a78260800f) (w 0x1a1c25c8da282f7 0x26f2194cda10d0a 0x36d445087a70486 0xca635083288973)) (q (w 0xf841b0817b1b2a 0x37a22b5c0d301a2 0xc9c4d0468987c2 0x1a24015825f04c2) (w 0x1ea42b58e0301da 0x1e4c3c8829b0972 0x118423183e10f42 0x33c22284830f1e)))))))))) (q (q (q (w 0x4c42f80d301a2 0x1b0a4dec0070c62 0x53c37181f71502 0x3f43aa826119a6) (w 0x3f60e787a1023a 0x3f407680631b8d 0xf0c2008bc70f4e 0x1e8423e845d1bae)) (q (w 0xdec23083e106ba 0x1a843cd89bd0906 0xd846ca80d301a2 0x217c222878f08c6) (w 0x1c3c986310026 0x1ea46da8de681fb 0x3f6003879b01fa 0x3b4344802b1b89))) (q (q (w 0x34406980fd1c06 0xf843c9885f0906 0x11143c7846108c6 0x373207ec0070026) (w 0x121c07480e7008e 0x12e2344c6ad1b2a 0x145c24387a9019e 0xd8434483c307fe)) (w 0x118c1f087a10f26 0x12f43cd844508c2 0x18c43c8829b01fa 0x26f600380130f1e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227353051177),(3,6198651001501764984873),(5,262463237818372264577114095620),(7,68916630846242718391238756),(9,6678478025947689443413),(12,1053962173398220933),(14,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(22,62871669684270893737582734),(25,118761216065669),(26,1013428127618597000),(36,468430992672219143),(44,8191250673024153862279),(48,140204712763580),(66,130305819279501),(72,122060220809414),(77,1121527164602957921),(79,127008962699430),(82,53332622876737),(96,8191322758108934307848),(101,14228553877),(102,563007134804648013),(111,1117010915222388856),(114,53332488618049),(123,14161494171),(125,631424986680919950936589779111),(126,50779349004307407162761301),(127,140203236311206),(129,563005484933161020),(137,47834460635158),(157,1031445275242807444),(158,1139536614974202029),(159,17114456240),(160,125908511531156),(169,10773132750418941878276),(170,10773348923201055662084),(171,10773348927599370608644),(181,1121513967375269952),(188,1324083581899038726),(189,55529699713069),(191,127006881996969),(194,127008760995975),(222,14563614787),(224,140203236565207),(228,1806001728584532012),(231,235),(247,810740302977540228),(250,8117540287063663362181),(277,1053948428160475281),(282,69825498669118),(293,19949416080169151068422148),(337,103366241099924),(345,124258908332187),(346,292766963879641105),(373,138551351550132),(375,138551150149807),(376,1008885487810977801),(382,174830805057599),(383,4501460462632102674469),(386,128655814025388),(387,1148546560793501868),(391,495453140528439366),(395,140203437580460),(404,37269707993553474998644113508798271820652716539908),(420,626468390451434468412533047456),(421,80273342496835),(426,108311694327940),(427,109411205955716),(428,116008275722372),(429,124804368744580),(433,1459212463857246212),(434,1459221259950268420),(444,8412688191693260423366),(448,1468220762757849094),(449,1468229558850871302),(450,6612337908430164117279736797970438),(458,8191327264457945694343),(460,1035945575865442438),(475,69826370846779),(481,15053020595190753755202),(483,112709740839044),(484,30830486412040401280090116),(485,113809252466820),(487,33551602663459632861003820),(488,120406322233476),(489,7342659923133277651031),(490,12953395335),(493,53332622811168),(495,140204712902863),(501,15973589168),(513,38387453479846891496267846),(515,869299194305118377),(516,125908847091925),(523,105565196288033),(557,981902380739747986),(568,66801010733996155004666020),(583,69521167678161807784345734),(592,16711868629),(597,136904298897592),(604,631417428902055769419878408232),(606,6376087637),(607,140204712566957),(615,1148557008905683125),(653,311992929976338370547801489474),(654,572024229395554336),(671,2040001),(689,222108194734179),(691,15436906723),(693,11601851323299260587757382152198328815997503840279),(694,9150548947441716592705),(701,58830852235300),(716,1148546562739675308),(720,1067421839351357493),(721,131404995559591),(735,810742502202318997),(736,752167665607172197),(737,8707894651362471149736),(738,626473226450000462390811525308),(743,1639370194458083372),(744,1639378441399271468),(753,1135037413527748780),(757,1648378493358686254),(758,1648386740299874350),(767,1144045712428351662),(769,9408979016953410076856),(795,16711876789),(796,16711876777),(797,16711876801),(804,563003284097843253),(813,9150539931438918721601),(829,140199679279254),(836,123615875158396116266188804),(842,1751936540138848260),(843,6510272597),(844,1769950938648330244),(845,1787965337157812228),(846,68725651243061),(847,1751958533056086060),(848,1823994134176776196),(849,3318039),(850,1842008532686258180),(851,7748447747163028619411),(853,3318025),(854,3350793),(855,1013430876934635665),(856,869298094323663023),(858,3318029),(859,131404458352762),(860,3318031),(861,3186967),(862,3173137230899041058820),(863,262470492037476332793191841836),(865,1139539361538736273),(866,3318043),(868,3219749),(869,3252517),(870,3285285),(872,3350821),(874,3252519),(875,3285287),(876,3350823),(877,1769972931565568044),(878,1787960941393371154),(879,1783483730447679532),(880,1801498680323637266),(881,1819512527466643500),(882,1842030525603495980),(883,1176501089039917271056484411686916),(885,1026940575633997924),(886,1004420927289540672),(887,3350833),(888,125906229469332),(889,14352044320389790793794),(890,14499618272979467206722),(891,563007134804353069),(895,3350847),(896,68727664902209),(898,108864805675144),(899,3252549),(900,3318085),(902,140202632290485),(904,3252551),(905,3318087),(907,14942340130748496445506),(908,968379481457655872),(909,14610298737421724516418),(910,981902380337037398),(911,68725181653069),(912,3318097),(913,140200686092433),(914,1040449724577095816),(916,80273342496875),(917,756685010740740136),(918,104465551245351),(919,959376134184804486),(920,1026900988382969956),(922,954843394345042004),(924,864771401797632064),(927,1134987379439861884),(930,1143994578694602878),(933,963850593599782998),(934,1035908187637710950),(935,1008886589873487968),(936,810728206269186100),(937,140204712976574),(941,1148556458747240655),(942,8634116662475946819734),(949,981897982155816976),(953,75564874335441879278198931),(954,6789194547778630516869),(955,6789217067426303516838),(956,631416522428970897253002395718),(957,6644211748),(958,140203705229375),(959,572025879535558743),(960,68725987008597),(961,7969952807730374049939),(962,1031430430090764457),(963,139272),(964,572017632124526614),(965,122606351818844),(966,9408893426019897614496),(970,486445941139087401),(977,896324638145159302),(983,9408979012007151444116),(990,972895731106242695),(995,1139534415078260870),(1002,137454121795765),(1007,3837377668281373466665),(1009,262463237744553761983627837444),(1011,262463237818372264577114382342),(1013,125909182619784),(1015,1117012568181407864),(1017,981901280825409620),(1018,1031448024222597253),(1020,1116972980930379896),(1022,127008761233577),(1024,130857253478605),(1030,53330676531248),(1038,1139534415213011140),(1045,9335065929974877429893),(1051,8191327264456402321558),(1056,995365343147515969),(1061,76473782525619976647909458),(1063,104465954152614),(1065,104465752727718),(1069,104465954152598),(1070,69827377741886),(1071,51682885672982),(1072,68726255427661),(1073,69825297276990),(1074,130857387319462),(1075,9408893443614701092999),(1076,1013432525396541492),(1077,51682885394454),(1078,1139548160584810669),(1079,140204713017564),(1080,6174728277),(1081,123709488226454),(1082,972894631594729605),(1083,4362510386),(1084,5570568245),(1085,1067452076055625780),(1086,1067469668241670228),(1087,1134995625105686592),(1088,977380083239649332),(1089,22542136033297),(1090,977386680309416000),(1091,140204712886460),(1092,1116981226327769152),(1093,140204712960220),(1094,9408979009256760836160),(1095,8117432152838212714560),(1096,8117324066447155822632),(1097,12950091770787864870978),(1098,123709958095064),(1099,1148557007965921461),(1100,1148546563343892652),(1101,140204511576257),(1102,140200081932438),(1103,8523395679932774531204),(1104,140200082030742),(1105,139103590695108),(1106,139103590695125),(1107,7084378484500895105047),(1108,1040450275608510614),(1109,1013428677844287638),(1110,1148524020200972448),(1111,101167016362047),(1112,1013428677710069965),(1113,140204713017532),(1114,140200082055318),(1115,122060287959175),(1116,8412724170455587283040),(1117,1053948428160475305),(1118,990910679573176468),(1119,869298094524932256),(1120,96113661366432238636785710),(1121,139103590645948),(1122,1148549312323993772),(1123,140203773083820),(1124,1148557009240989885),(1125,968375086901174407),(1126,959370087072440467),(1127,1139548159443738805),(1128,105011884277854),(1129,9408969986663807099028),(1130,9408893421071692562582),(1131,9335106464568734785710),(1132,105007722922016),(1133,1053947328648847525),(1134,139102986543292),(1135,118761685926023),(1136,8523292079546071957636),(1137,130857387475113),(1138,855785096015585430),(1139,139102985756733),(1140,5839167556),(1141,104466155503782),(1142,139104194699472),(1143,468429893160902701),(1144,9335052421375286984858),(1145,9335065933273479381197),(1146,5704810547),(1147,1144045712428294318),(1148,68725986992210),(1149,139102180974761),(1150,572008835561537558),(1151,869295894495019144),(1152,50583239565348),(1153,55529364168745),(1154,972885278161862688),(1155,121504424476732),(1156,69827377725500),(1157,572025878327337013),(1158,7822068051783042080809),(1159,9371954918370892693659),(1160,125909249728676),(1161,1017933926403367090),(1162,118761551667336),(1163,68723033915428),(1164,68725651243059),(1165,5570527285),(1166,572010484829143110),(1167,13540387581146570522690),(1168,35737685065760),(1169,140204713033950),(1170,130855843782823),(1171,144296839291692997547935750815164783443972),(1172,2150190453584585897409895756611588),(1173,1139539361270243502),(1174,855785094336970805),(1175,2150190453584401461496005454520324),(1176,262473514794756239832709087236),(1177,140203236540582),(1178,103912238432364),(1179,12818817089),(1180,1139536614974398660),(1181,3837386693623106936873),(1182,130300517498972),(1183,468429892288651341),(1184,1053943480022384788),(1185,137454121795771),(1186,8707894651356564856914),(1187,3837377660034230853670),(1188,77077654932444201771933846),(1189,6644473924),(1190,1139534965237235890),(1191,6510256210),(1192,97311141625888),(1193,68725651284021),(1194,797205857883824160),(1195,572010485164728385),(1196,1071976571437711533),(1197,140204444541154),(1198,15973613741),(1199,9298230998519091167436),(1200,140204578291884),(1201,9194176534),(1202,562985691106377760),(1203,7969961829224419688456),(1204,114905475416096),(1205,69827377856604),(1206,106115221569686),(1207,869298094524981415),(1208,1017933926738911410),(1209,314473646127153998484904353836),(1210,103912238432348),(1211,1237024),(1212,563017029805252677),(1213,17282012711237326575327518455906025508),(1214,103366442524836),(1215,12684009508),(1216,579425762190514891892708401302),(1217,8634116660276118233255),(1218,105011884277870),(1219,8254881845),(1220,68726725247061),(1221,563007134804615245),(1222,1318920),(1223,1053948428361834670),(1224,68725651431484),(1225,563000536661000252),(1226,14160724053),(1227,1122336),(1228,139103590695076),(1229,46733808017444),(1230,828761849185280148),(1231,1139536614974136484),(1232,69825297104947),(1233,9335178522163041173659),(1234,53332622876704),(1235,6510329948),(1236,9150449856153273024662),(1237,76473782525615021933346884),(1238,140203706245310),(1239,9408979016953410076861),(1240,1013430876934627488),(1241,1126004373065261210),(1242,140204713033918),(1243,16711852216),(1244,1031448573777313925),(1245,572010485164728352),(1246,475419754434590335717339750485),(1247,572010484829044787),(1248,104465953898547),(1249,68725987065921),(1250,122603935899680),(1251,130857723101233),(1252,9371909852130196578344),(1253,137454121820307),(1254,140203706269883),(1255,1040437078246555688),(1256,2040021),(1257,563017030140862524),(1258,999917878962200726),(1259,83018967040070),(1260,8818579613909079687364),(1261,76169411045734638519992468),(1262,130300517253180),(1263,1013431975908450337),(1264,2039989),(1265,16711950520),(1266,11073454133),(1267,2040033),(1268,1013430876867526816),(1269,972895731307806868),(1270,4362567728),(1271,8389140528),(1272,8449626720783949602938),(1273,486445941139071012),(1274,7859141737249454235781),(1275,8389320789),(1276,118211594469471),(1277,136904298913976),(1278,1139511872942645421),(1279,1139539361538703520),(1280,7674638264415596716168),(1281,8389304402),(1282,127008962560166),(1283,8302007728900404797638),(1284,1013428127954141332),(1285,1040455223679320279),(1286,972895730300788883),(1287,118761685827731),(1288,1148555359034204353),(1289,869298644079460476),(1290,140204511600830),(1291,869295895300382880),(1292,10256777037091996581897),(1293,8412562077158187901096),(1294,109413756452999),(1295,74960337620640570996211832),(1296,314470321470415540720478142508),(1297,123709555245192),(1298,130857387729071),(1299,846777897163571333),(1300,128655813943456),(1301,1013430876934611104),(1302,1139534415280054432),(1303,1053948428294750368),(1304,1013428677844271264),(1305,1013428677844263072),(1306,1040455769877504071),(1307,968382777911902293),(1308,972894630654935133),(1309,8633945524590595014801),(1310,123709823819936),(1311,1040435979876712623),(1312,1148524020201046182),(1313,1013431976379195542),(1314,139105000005820),(1315,9334921797192333394068),(1316,140203706310846),(1317,4685909891720273322016),(1318,140204511650014),(1319,1022418282630906004),(1320,9408852906269715513494),(1321,1040432680938946695),(1322,1130533264211607716),(1323,77078245228254560880230534),(1324,8449437547608159715461),(1325,131403989008559),(1326,1148557005549879471),(1327,101167217893526),(1328,76473819410093777517641878),(1329,495453140528439334),(1330,9408852906269715611798),(1331,101167016493119),(1332,9408893421071893889174),(1333,468430992873930790),(1334,140200686035094),(1335,1071978770998018193),(1336,9408979016953141592245),(1337,1148548762568237233),(1338,959375034069352613),(1339,114905475432480),(1340,123709555261576),(1341,8634089642527450071212),(1342,9335065929974743187604),(1343,15369781453),(1344,1139539361538744494),(1345,140203706007731),(1346,130857387729094),(1347,106115020144790),(1348,69827377872958),(1349,1040455223477338247),(1350,140202632265900),(1351,1135033556780195901),(1352,9335115476717939490980),(1353,1148546562739519660),(1354,53330676514864),(1355,99517144924293),(1356,1013431976714764495),(1357,15053034108739421585474),(1358,869295894964854944),(1359,9335106467317849456785),(1360,9261305965378909757502),(1361,16711950549),(1362,1747442840008957956),(1363,262468981064678267941168398340),(1364,6510256196),(1365,743151119899574340),(1366,468430992873758767),(1367,46733808074805),(1368,140204712902846),(1369,76472970796818191319736488),(1370,104465551376407),(1371,1026926828717899792),(1372,118210453504178),(1373,14429986997),(1374,4501496501875354673202),(1375,1144044063160664238),(1376,69825498669088),(1377,572010485097603104),(1378,140204712845502),(1379,139100838273117),(1380,106115490029732),(1381,121502545199136),(1382,468430992873914404),(1383,139102986404027),(1384,140204712902849),(1385,140204712845505),(1386,1144020420103487504),(1387,106115490054320),(1388,468429889805295621),(1389,972895730300346391),(1390,97867675459607),(1391,35738289135648),(1392,1139529467276443853),(1393,1117015317564457080),(1394,1139547059596730488),(1395,981897982156210240),(1396,1144034165945630846),(1397,14831755346),(1398,1148524020469465248),(1399,869298094323663008),(1400,106115624247446),(1401,68725651152941),(1402,139103322087600),(1403,9371914346387263750270),(1404,563003285440167968),(1405,16912310332),(1406,8389484636),(1407,120960709206164),(1408,4649056922773817245740),(1409,2751725573),(1410,76170185763930494244798588),(1411,68725651284027),(1412,8389361723),(1413,69827176046639),(1414,68725986992195),(1415,69825296998447),(1416,486445941273698340),(1417,571992890025566240),(1418,106115490029744),(1419,2751725585),(1420,103366241058964),(1421,7969961822620572418080),(1422,17114833118),(1423,74961592143371466978656376),(1424,37480722203628425615786028),(1425,563017030409265229),(1426,37480722203628425615786033),(1427,9335043396581295685780),(1428,32038895664264827462058000),(1429,32039854998555396720312336),(1430,122060220833942),(1431,127008492937429),(1432,572025876515348512),(1433,139101174407316),(1434,1148548762098712766),(1435,752158315127275528),(1436,14905446628855839596585),(1437,1117009263874285661),(1438,108312969494662),(1439,127008023158934),(1440,71335072983966311997833381),(1441,32038858743756181790359570),(1442,1139542110049312935),(1443,69825297129531),(1444,14899929301),(1445,21103644601263457654040081686669410348),(1446,1135025313731870844),(1447,8634058129426028748932),(1448,269902968788186869195566759980),(1449,32040260876468462655946756),(1450,1035953266741813289),(1451,98531217857769513719308294),(1452,1148547662855405744),(1453,3837386691975785865248),(1454,9335169512210174845021),(1455,103908211408928),(1456,106115624304785),(1457,3911146645022921367618),(1458,127008761372838),(1459,2751725575),(1460,140203236393136),(1461,486445941273698372),(1462,139101174407332),(1463,1148524020469530800),(1464,1148557008368713906),(1465,131400163344478),(1466,118210252128422),(1467,9335106470618196394172),(1468,50583239319571),(1469,15503999151),(1470,9150661547879103561848),(1471,37480722140567033904218156),(1472,8523702366),(1473,69826371149918),(1474,140203236507838),(1475,1040450275608494216),(1476,130857722839185),(1477,1139536614571540648),(1478,1319612968828518444),(1479,140203236540631),(1480,544992186538844167),(1481,136354073288824),(1482,9335115454169695895584),(1483,138553499295951),(1484,139104060145851),(1485,53332488609824),(1486,15101255815),(1487,139104999669933),(1488,9335178529859219923118),(1489,8634058124478226407589),(1490,1148548762367148230),(1491,122408425186410819356295234),(1492,119688342092277903713206338),(1493,15503843494),(1494,121502545084448),(1495,1022439175633813654),(1496,563003286044188704),(1497,140202162454706),(1498,563003284902903825),(1499,128655813984433),(1500,9408979016953410085045),(1501,8486358059002610696360),(1502,68723839320096),(1503,8117526774614909689990),(1504,118211795656837),(1505,972891882479747205),(1506,7969952822025031950483),(1507,69827377872990),(1508,140202162454709),(1509,88859885128367218314510342),(1510,140204712829133),(1511,17114808495),(1512,127005942497455),(1513,544992186539229222),(1514,562985690770808864),(1515,31435871794158843363450912),(1516,14227832899),(1517,1468220762757849127),(1518,4021840609817492029444),(1519,468430992672694351),(1520,35738154803217),(1521,855785096216961193),(1522,55531511914501),(1523,5172564151737207253092909745405990),(1524,563017030878896181),(1525,1747456585514975276),(1526,123709555335328),(1527,1035950524204638342),(1528,122601385640006),(1529,9335065929974743072916),(1530,139105000005852),(1531,139103590645979),(1532,1148546563343655089),(1533,121508719468666),(1534,125907236061293),(1535,125908041703600),(1536,544996034964398118),(1537,130304812490844),(1538,125908511531215),(1539,30225949706249592599789572),(1540,125909249466541),(1541,129757876101284),(1542,129757876101316),(1543,92369111253032),(1544,972895731307823254),(1545,68010194880076613185478804),(1546,127008962560135),(1547,69520355926838725850808488),(1548,16711868600),(1549,9408893441962816192684),(1550,869299194305118383),(1551,53198824209243672341971077),(1552,76773910803985302521897000),(1553,1031448024491663570),(1554,1035925232349929606),(1555,1139540463198052540),(1556,15839535280),(1557,563003285842878496),(1558,563000535318634528),(1559,123709958062240),(1560,123709958054048),(1561,696387),(1562,1126026915805282482),(1563,544994935452770340),(1564,990910679573217413),(1565,794646),(1566,69827377668161),(1567,6510313552),(1568,6510092310),(1569,69827377725505),(1570,572010484829167681),(1571,140202632265903),(1572,123709958095063),(1573,1013431976714305681),(1574,130857387704527),(1575,140203236540623),(1576,544991084745760809),(1577,69825498636355),(1578,140202833731774),(1579,8449559153044570308740),(1580,127008962560169),(1581,1031443076219551892),(1582,1040455223477985413),(1583,17114456254),(1584,76472970819351034742751408),(1585,1736771),(1586,35738289086496),(1587,972895731106570390),(1588,123153825849411),(1589,8389042226),(1590,436884902143926289),(1591,1076417492459208774),(1592,1148541614534819985),(1593,999917878962176135),(1594,1013428677844287686),(1595,8707894651363075236021),(1596,1013430876934635615),(1597,17114808545),(1598,139102651064525),(1599,4362584124),(1600,8389140542),(1601,463926291520102436),(1602,140202833797280),(1603,129756332302505),(1604,129756332171439),(1605,9408852908468806017232),(1606,35738154827793),(1607,139103590383803),(1608,1013428677374501024),(1609,1071986467646464175),(1610,9408852908469007302810),(1611,140201759989950),(1612,67103352950441143683924100),(1613,69827377520690),(1614,139104060408019),(1615,130857387614374),(1616,562985691106394148),(1617,563003285440045109),(1618,6510329941),(1619,129756399526064),(1620,8486529173794392449040),(1621,129757741613093),(1622,129756265054383),(1623,53330676531260),(1624,9408911464059450671280),(1625,999919528296767638),(1626,129757741736132),(1627,125909249400996),(1628,125907236135076),(1629,104464745938995),(1630,563003285440069692),(1631,1648386740299874343),(1632,752158319288533062),(1633,959366236768223379),(1634,1053966022494265479),(1635,9335065929974743187652),(1636,1040432680939102358),(1637,1139548160517439581),(1638,1148557009174216876),(1639,140204712927439),(1640,9335178529861501706414),(1641,4027015221),(1642,4362559541),(1643,6789194545579406041221),(1644,1468229559052197894),(1645,572010484829167638),(1646,1139516820744937641),(1647,123314344747336099095494722),(1648,4464575992129231691817),(1649,1237057),(1650,532502),(1651,105007723020320),(1652,869295895099072681),(1653,121504558719036),(1654,55528894382085),(1655,17114652897),(1656,572010484829126673),(1657,7047484994707095077028),(1658,101166815166614),(1659,101166815191190),(1660,468430988847120391),(1661,2039977),(1662,129756332138641),(1663,139102180974737),(1664,1139548160516595794),(1665,1126026365982359730),(1666,2990417),(1667,139101979844796),(1668,1013430876934242449),(1669,5839044627),(1670,123709958095008),(1671,139102986346669),(1672,1148557008503054436),(1673,123709958095061),(1674,51682885648403),(1675,9371702663459204046949),(1676,170158797759864816824706172686144343425028),(1677,563017029469773901),(1678,10773348927599706152964),(1679,1134986277444886544),(1680,110016824845891427021455428),(1681,106114214838422),(1682,1139548160047980757),(1683,69826371084375),(1684,69827377856572),(1685,2576128491667288936085707345477676),(1686,1022438075987951764),(1687,8412679160296561352741),(1688,901257829137551587253078556713),(1689,76473819410093776913637526),(1690,130855843766437),(1691,247607956756593339174915981316),(1692,32038674249289998237229062),(1693,1008926177124515936),(1694,16980492493),(1695,262470492037476332790507159556),(1696,122060287959187),(1697,139103590547632),(1698,139103590686896),(1699,55528894382121),(1700,828759099802173573),(1701,139104060407987),(1702,1144013269787967548),(1703,105565801316527),(1704,454896551270432813),(1705,103366241099940),(1706,119687567288493311217205314),(1707,1648378493358686257),(1708,68725181481013),(1709,9408965508356302946476),(1710,959366238378991749),(1711,8117526774614708363397),(1712,1022421581635739802),(1713,1463728156904374316),(1714,454914145603985449),(1715,21104030009139818081447655068085469228),(1716,262474119257666047147430658054),(1717,454896551270432809),(1718,53332018855968),(1719,16711950529),(1720,104465954127911),(1721,794632),(1722,8389402704),(1723,8486371573100229017768),(1724,32989308690468),(1725,572024229798355023),(1726,8302025743299115614368),(1727,1643872141999194156),(1728,3837377666631099293704),(1729,5963328036398969960842355181682711),(1731,3837377684775725506565),(1732,4464575992130506661895),(1733,1010197459362780703868869771330),(1734,69826370871355),(1735,15089936610131060293671),(1736,27808467073959402814881796),(1737,14942159959822279262214),(1738,1842020080779714564),(1739,68726724976693),(1740,139104060407869),(1741,8389402718),(1742,106114684625056),(1743,653651988001061495690041016324),(1744,14905541226988472623148),(1746,554003234286264358),(1747,468430992672546863),(1748,53332622876689),(1749,972886384317628497),(1750,53332018733109),(1751,5838807047),(1752,14905541226988472623165),(1753,122106193731489567393259552),(1754,17114833121),(1755,3837233542096905895941),(1756,123616465476733269268643844),(1757,1148541614802862225),(1758,1139536065150828644),(1759,1026889992595341408),(1760,906210194384828244073138995238),(1761,441403896880578610),(1762,51130847756321),(1763,9150548947441716592776),(1764,572025878461669447),(1765,572025877991931983),(1767,532488),(1768,17114833127),(1769,563017030409093165),(1770,110016824845891426551504937),(1772,869299194304921745),(1773,12953493654),(1774,1139516267297505344),(1775,76472970796820940098805928),(1776,3837314625581896466439),(1777,6789212564924643917876),(1778,1139527266910773394),(1782,1139532764401352768),(1783,76473265944723366846775390),(1784,4362412037),(1786,7084364967106554347584),(1787,9297974255951700541564),(1788,68726724984891),(1789,3689691126247949647876),(1791,436899746557763616),(1792,722988418703555085364703068164),(1793,30225949706249592599814150),(1794,563009883046584356),(1796,4630773765),(1797,3911160151423622594582),(1798,105561505751093),(1800,810717210481524788),(1801,4362510372),(1802,55529699713065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755963,get4 s2755963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36546c2c0291b9d 0x12e43d485170786 0xa6c4de8e0b019e 0xf843d087930f22) (w 0x1e6c222846108c6 0x1c3c780fd097a 0x1ba009c6310026 0x3a40738047023a)) (q (w 0xf0c3568d95090e 0x12f423083e10a2e 0x12e6222846306c2 0xa40158dc501d9) (w 0x4d468646ad9b2a 0x1e6c07e85090026 0x1114003846109aa 0x1bfc17c40138d2e))) (q (q (w 0x374a07ec2030786 0x10ec1d549bd859e 0x17bc29789229b47 0x374e15f8df89b9b) (w 0x36da194c6a50651 0x73c5304db78052 0x375e0c585a894c3 0x234631e88d10509)) (q (w 0x379e0e783050509 0x191e323829f0d09 0x20926f4c5ef1509 0x73c6664deb9b7a) (w 0xc5e0e78316999b 0x37ce27784dd0e35 0x162a6fec3170515 0xb0c6bc4e078ba6)))) (q (q (q (w 0x118c1f08c069af3 0x22343ec4e0f88c2 0xae44f28a90911b 0x231270bc5d31186) (w 0x7b454689230552 0x73c3258a451c0e 0x386658e8830918b 0x165a0f7c03703dd)) (q (w 0xb4c1304e1b9252 0x17bc3464e1d828a 0x362e28a8d8a9c3f 0x173a710c1750b39) (w 0x38963328e2387c6 0x2142499c5651265 0x1c243674e27899e 0x402715c3651c53))) (q (q (w 0x73c7134e2d80fe 0x1f0c56887aa9c4f 0x38c631185829c5f 0x5a2719cb1d0f85) (w 0x73c1834e358bc2 0x74e0e781d2860f 0x1d72182c1cf0609 0x73c4c0475d839e)) (q (w 0x25060e789409303 0x257a4c7c1cf131d 0x73c517495f839e 0x22660e78898945f) (w 0x236a514c1cf1451 0x73c53d48db839e 0x2a060e78a8094f7 0x2a4a495c1cf1255))))) (q (q (q (q (w 0x73c5384a93839e 0x29a60e78a6894e3 0x6246ac1cf11a9 0x73c1a44019839e) (w 0x28ee0e78a3a8693 0x8aa46bc1cf11ad 0x73c00e422b839e 0x7e0e7801e803b)) (q (w 0x1b0a433c1cf10cd 0x73c26746c3839e 0x2dde0e78b76899f 0x2e82539c1cf14e5) (w 0x73c2cc4ba1839e 0x180e0e786028b33 0x1e325dbc1cf176d 0x73c5dc478d839e))) (q (q (w 0x2fe60e78bf89773 0x2d3a4ffc1cf13fd 0x73c60d4b4f839e 0x2a7e0e78a9e9837) (w 0x22ea668c1cf19a1 0x73c66248bb839e 0x2e8e0e78ba2998b 0x260a6adc1cf1ab5)) (q (w 0x73c4d74983839e 0x25260e78948935f 0x21320e7c1cf1a65 0x643a84d3395fa) (w 0x38e606e82889c6f 0x38ee10081ff1511 0x198232cc6591579 0x38bc3e04abd8c32)))) (q (q (q (w 0x38f60998c4a9c5f 0x6471fc01f0e7d 0x33162198427198a 0x6400f801d0e99) (w 0x1e0c780069c83 0xa0a6dccdb90785 0x8ec6ce4e43863e 0x391e09a8a289c8b)) (q (w 0xd1c1a182db1175 0x5f44c74e498626 0x7c00e8e369c97 0x393e0ae8cb69c9b) (w 0x252265cc15d1971 0xc5c5464e51863e 0xc2c09a83429ca7 0x395e16e88ba9cab))) (q (q (w 0x2ee61718bb9080d 0x1cae00c801f0e55 0xb7454088bb1539 0x2f3c54948bf917e) (w 0x2f3e1908c46953b 0x29c41514e599256 0x94c08382b69cb7 0x2f2a083c94903a6)) (q (w 0xb2c33240498092 0x397630c825a9293 0x38fa72fc28f0025 0x1b8a71fc019003a) (w 0x1cc2730c2bb058e 0x198a731c0dd01ae 0x2f4c4224e5d9cba 0x7dc4954e6582e6)))))) (q (q (q (q (q (w 0x39a62fb892a9ccf 0x32fe1878cbf17a5 0x6e272cce59110d 0x16744134e6b847a) (w 0x101414181730306 0x1f9428d831f07fe 0x93443884b509e2 0x1a5c003879b1cbe)) (q (w 0x39c06788a09cdb 0x39c6126811b1cdf 0x39243ec811f1cdd 0x397c1268db51ce2) (w 0x392673689f70026 0x1f02736c4b50a35 0x21c428484e5163a 0x1940754e6f9c92))) (q (q (w 0x39b6736887080cb 0x39bc738c9f71c21 0x8cc0e94e499c92 0x39ce0da8e6f8452) (w 0x386273acc3316c5 0x27dc73a882f0a12 0x1f641ea873e9c33 0x4d46ee4e758f4e)) (q (w 0x39de686854110fe 0x2c03f821b1241 0x1b04078810103be 0x984015869b0d66) (w 0x39dc164811f19a6 0xffc24380d301a2 0x111461984630a36 0x150425a84d50a12)))) (q (q (q (w 0x13c42798e491c32 0x5846a9421b90e2 0xc6c18a81d29c33 0x4d472b8d9c9c93) (w 0x2d8c4188d9d9caa 0x1c3d487db0526 0x86c4fb88590ffe 0x5e47338e189caf)) (q (w 0x1b4c6c1859d107a 0xa46648699108e 0x101406780d301a2 0x118c07380ed07fe) (w 0x397c278811f1cda 0x1c3d48445049a 0x395c5b189f710b2 0x360e438821b0ffe))) (q (q (w 0xcb40ef809700fd 0xa2c07882f30202 0x1a6c0c186b30d82 0x9842ca8029108e) (w 0x90c30e824501da 0x34443b811f0592 0x101424380cf01a6 0x118c1f08e6d07fe)) (q (w 0x395c5b18d830f86 0x1ea443884b5088a 0x25e10d87ff000e 0x77e72f82930f55) (w 0xd041138231020d 0x18c6d54107861a 0x1a2a10dc0ed0a92 0xcb61cc84110826))))) (q (q (q (q (w 0x19c430982091255 0x1b062ec84351a7a 0x2d8e29a853d15cd 0x24ac73785f70c1d) (w 0x19bc33883e905be 0x19da6c1c64b0bb2 0x257418b4dab83da 0x399e49586729caf)) (q (w 0x25c42f80cf1169 0x346430a8d1a916b 0x8c1be8c010b2e 0x1a4c3a887b90bca) (w 0xc7c0b981810306 0x189c12a852f113a 0x3447088de30906 0x1ed442f80cf01a6))) (q (q (w 0x25c22288b50f5a 0x39c245ac0130d2e 0x22d634b88b51cbe 0x346629a853d1a75) (w 0x21fa68dc43b0c21 0x221c19f869b1be6 0x97c1be82b90056 0x8c4121882704ba)) (q (w 0x348c72888a10306 0x1e6c3f287cd0526 0x118c23084d5000e 0x383a19fc31f088a) (w 0x4a43b148a18056 0xec4031807901da 0xdec19f846306ba 0x33c06980d10906)))) (q (q (q (w 0x11f422e84b110be 0x22d404b8631088a 0xcfe34b80070f36 0x229a45ac2c71aa1) (w 0x39da453c0cf12da 0x118426a89f70a5e 0x15b219fc33f088a 0x11f422e846306ba)) (q (w 0x1114241837b0c62 0xcfe04b833f0adb 0x25b62f782330c15 0x34da395c01d0e55) (w 0x20c269bc02b058e 0xcfc6a8c445129e 0x21645408e549bc7 0x33c691817d13ee))) (q (q (w 0x25c1498de310be 0xcfc3ed80070f52 0x332431587fc867f 0xcfc04b856c9bc7) (w 0xcfe1268cc8812f 0x21fa2b6c62b0505 0x35c73a4df39666 0x57c523824d1bce)) (q (w 0x213a523c27302b2 0x291c509830902fa 0x74a427c0071be6 0xc1469182b702fa) (w 0x8ec4ec8d1a948f 0x2dc0e78a469a47 0x93466e8de5016a 0x28a443f82e308ba))))))) (q (q (q (q (q (q (w 0x1a5c4fb884f909e 0x35c39c4a478026 0x5f418d828901ba 0x37ce54b82a31256) (w 0x15dc1af83611b71 0x2d419f87d10ac2 0x1f3c0a180c90156 0x117470c8d53144e)) (q (w 0x25c28b8515088a 0x335a6dcc7c5049a 0xa2405a80c90452 0x36e4495817d0636) (w 0x38e266bcdf308ba 0x335c3ec4db98302 0x291e4fb8013148e 0x1eac66bcd9d0f81))) (q (q (w 0x1a5c0098a470f6a 0x291e00981df13ee 0x196431085910ac5 0x1a043238df9054a) (w 0xd3407e45638c7e 0x111424186810802 0xd3420087170ac6 0x137423184830d02)) (q (w 0x18fc42e887109de 0x213a07ec097088a 0x3f400982990d2e 0xadc0e944dd948e) (w 0xa2439c817d016e 0x56472481cf1b72 0x37cc1268d53144e 0x24ac72488e4839f)))) (q (q (q (w 0x33c0e7856385ce 0x3f43ec885f039f 0x291c00984dd03be 0x77c07e8cd689bb) (w 0x291c26e87b50f56 0x6ea07ec0130d2e 0x77e0b087851176 0xb9416e88bb14f5)) (q (w 0x35c06e874e89bb 0x19660eb83348b23 0xf841e18d850d11 0x11144388463069a) (w 0x145c28a80fd000e 0x5647244689812e 0x81c0d8484f9aa6 0x24ac4274a479256))) (q (q (w 0x335e10185ea909f 0x1aa41668d9f1b9d 0x12c1a786990652 0xf846c284450906) (w 0x3f4344885f10e2 0x3444748007012e 0x1a1207ec68910be 0x355c19743298c2a)) (q (w 0x10b42ac46898d06 0x1aa6585832e8d33 0x1c25c86ad1c15 0x14541f083c301fa) (w 0x23a41a680970a2e 0x38c225cc44508c2 0x982356cbf50ba6 0x383c076802b064e))))) (q (q (q (q (w 0x11142b580d11c06 0x268402583e1069a 0x3f404b856b90ee 0x12e442f84450906) (w 0x3b408e87589aaf 0x11746e3806300f2 0xdec1ae863108fa 0x39126c2c4450906)) (q (w 0x36746cfc54110fe 0x12e46ab8d850526 0x6ca6abc8e913ee 0x378a6c2cd4902e2) (w 0x15ac24148e191c2 0x101a2b5c85f088a 0xa4c18588e51502 0x139c067882f0f9a))) (q (q (w 0x3f442f88e90ad6 0x25c25c89f71aae 0xd12009c01310e2 0xcfc41f4097976e) (w 0x5e4394859701ae 0x1b8412586d70046 0x16ec2dc81c5038e 0x3f63dd87a10fe2)) (q (w 0x20fa125c0d119c9 0xdec1bf883518b2 0x34c0a984870af6 0x1b8407e86cd0002) (w 0x1f4a07ec7a1037e 0x13cc4268d9d0496 0x20a46dc80fd10e2 0x1a04341851105e6)))) (q (q (q (w 0x16e42de84450c42 0x397c00387a10b76 0x20fa07ec0130f76 0x16e40b981830b2e) (w 0x1e8472181bf8b76 0x93407e8851000e 0x3f600987bb1cbe 0x217c06781bf050d)) (q (w 0x92e00380130f42 0x36d44288a670d05 0x1e840df85b90b7a 0x14447218850880f) (w 0x12e420388288973 0x1e840df8a03109a 0x16f43108243000e 0x92c00984450b76))) (q (q (w 0x11142de86210486 0x3392125c0130b76 0x214434182f3156a 0x90c2dc88291b6a) (w 0x1f4c5f4884d037e 0x1114310824b0526 0x3f400387a10b76 0x3f600985b70b7a)) (q (w 0x214407380cf0cf5 0x90c07e85110a86 0x1c3d08461037e 0x16ec22285bd0c42) (w 0x19ec42840fd8026 0x3f442f8681019e 0x11143108243037e 0x1e842dd85b90b7a)))))) (q (q (q (q (q (w 0x1fe2003c0070026 0x263a009c0dd01ae 0x9a452340fd99d2 0x13c403e81048497) (w 0x3f612680fc880f 0x182a25cc4d510e1 0xeba2a1c3410d6e 0x5744cf456b8732)) (q (w 0x1b3603c8e6a8af7 0x1fba36bc5f30b4d 0x14b434c46e18a5a 0x355e2fc860e948f) (w 0x371e495866d0452 0x74a6f1c5350fdd 0x9b4139824f02b2 0x39561b08462849f))) (q (q (w 0x249a72fc37d0911 0x21a42ac49279caa 0x16602e80589cab 0x158a735c5f50fdd) (w 0x371a736c28f019e 0xda42c54dc7885a 0x14f46f14e718baa 0x13e42808e4c9bc7)) (q (w 0x1aa617b86a89ceb 0x39de1d8837b0905 0xec41da840b0731 0x397e28b8e5e8817) (w 0x39e60b183710b15 0x1cfa73dc02b155d 0x173a73ec0d701ba 0xc6c1454d7f9afe)))) (q (q (q (w 0x3a0609480e69cff 0x39a741c4350c25 0x53c35f4e858236 0x367e1918d9e9d0f) (w 0x34fe1bf837d1a7d 0x118a744c62b0b59 0x3a2e12f8e0f0056 0xc746c4e31261)) (q (w 0x3a2e745846308c2 0x97412f82c702a9 0x3a360008e8c9d1f 0x3682748cb8d02a9) (w 0x34dc12f4e938d42 0x176c0e94d3784ba 0x378a74bc6771d2b 0x192c52685ef1a7a))) (q (q (w 0x2fd431189989d33 0x3b40348d949d37 0xf0c74fc0e71d3b 0x145c08f82c9080e) (w 0x2bac6254ea18a2a 0x1424750876d0266 0xa2a750c7f7088a 0x23ec2ff8e490306)) (q (w 0x19dc6a58d4f1a7a 0x148c3f784390bb2 0x353e6da8d0d148e 0x353a751c8fb1c91) (w 0xf0a6a7c44515d6 0x47c16484071d3a 0x3a7636b81d2880f 0x3924145862b04a6))))) (q (q (q (q (w 0x2abc45082609d4b 0xda4718866e9143 0x9c1304e318bbe 0x144458e88569d4f) (w 0xa4c6ce4ea98a12 0x176c18283409b3b 0x41a755c2930476 0x41e14988bf0c96)) (q (w 0x2ac2756c2170345 0x3abe325868d082a 0x1114758caeb0ce5 0xd242a88ab29d67) (w 0x4ac58b455185c6 0x220e09588829567 0x4d41a182e50eb9 0xb7411543438616))) (q (q (w 0xc2c0988a3b068e 0xa0c4b78bba9477 0x3ad670e87e692df 0x1e52301c30d0c05) (w 0x1f32473c26111ce 0x14fc34b8eb793ce 0x3aee25c8b8a9d73 0x3a9275ec5db060d)) (q (w 0x176c18b4ebf8312 0x17c43084ec18ea6 0x3b1626187ee9d87 0x161a763c2050b55) (w 0x182a71ac5831c6a 0x2fe42f787531d7a 0xdc40b385869d7b 0x2e8c21486129d93)))) (q (q (q (w 0x160c3268bb706d2 0x16d44124ba38b0a 0x10ec2e98ecb8f36 0x6e2766c6110c16) (w 0x188c5d14ecf9176 0x2e8e2e98a45191e 0x2edc614894f104d 0x2d542e98ba305ba)) (q (w 0x345c41e4ed18f3e 0x3b4e2fe89b49a2f 0x1e3a76ac5fd0b4d 0x1e6a76bc7b70b6a) (w 0x251276cc79d1a8a 0x230c52284d50c46 0x2b1c3ca49458ba6 0x1b43c34ac788c2))) (q (q (w 0x3b7611f876d1db7 0x3b7e222894f1111 0x3b7c76e830b0689 0x222445f4edd9d72) (w 0x1e9475c82930d2e 0xa0a76eceb91dba 0x240c41c4ee1860a 0xb941838ed29dc7)) (q (w 0x297460b4ed39502 0x2976146824d061a 0x8ec1a08cdd0609 0xa645dc4c178532) (w 0x34448188a09773 0x1efc222885f01a6 0x337617187f70572 0x3434335866d1a01)))))))) (q (q (q (q (q (q (q (w 0x3b7c66e8509088a 0x3ae476e8697105a 0x137434b882c99bb 0x33743d28eb90526) (w 0x383a26eceb91dba 0x209266ecc33048e 0x3b6c3b24e0f9746 0x16d45d186c31dbb)) (q (w 0x17cc7664edf800e 0x11147688ecd976e 0x1c2d98697031e 0x3b4676f82dd1502) (w 0x19dc52385d90e55 0x94c15b80f50972 0xc2c1a28bb70c9e 0x12e6768879b026a))) (q (q (w 0x8ec76fc29315ad 0x301a25cc6970972 0x1372603c8e91c12 0xa4c1a044b98972) (w 0x253c7664ee58476 0x3612766c5af0f3e 0x22ec6c2c29302fa 0x1c22285691d9a)) (q (w 0x253c5db8ed89d9b 0x2bac3564ed9888a 0x3b9e22288e906ba 0x3b3476c88bb1b0a) (w 0xb8c16e82e51502 0x12e626e84b91da2 0x3ad226ec4d51c2d 0x323c5db4ecd83ee)))) (q (q (q (w 0x26be18689ae9da3 0x17c45734ed9820e 0x341c522860b0c9a 0x170c2c181ed03ca) (w 0x1f442e985650b0a 0x63c2da85b30f9e 0x90c56e89a09dd3 0x23a42b7825f10be)) (q (w 0x2b9a775c0070a22 0x19ca776c4f90a02 0x19dc2ec8ae70c9a 0x3bac3e68bab1dda) (w 0x1eac2d787d1139e 0x3ae43eb80071dd2 0x3b9c3e74eef8972 0x3bbe25c8eef1de3))) (q (q (w 0x2b9a779c0cf1d49 0x19bc15685d909a6 0x5fc311862903a6 0x217c1bd85090ffa) (w 0x3bb447d8ef3090e 0x2eac77587cd0876 0x11142d787d1139e 0x1c77487910f56)) (q (w 0x12e47778eb90fae 0x2d8a775c4b91de2 0x192c52685ef1a7a 0x3bb625c8eeb0fb6) (w 0x1f442d78aeb1119 0x1f6c32b84451dda 0x3ae43eb80071dd6 0x176c4b6488d8972))))) (q (q (q (q (w 0x74c4c18ed492db 0x24e61b489389307 0x184a761c4291d85 0x3b0c57384350bb2) (w 0x3acc326864f1cde 0x16d43c885af0fa2 0x12e475c87d7000e 0x346c34b87cc9dab)) (q (w 0x3b5449585f30452 0x1f442da8791111a 0x3ae43eb80070b5e 0x10a43044ed58972) (w 0x74c57385f31dd7 0x174c5228c8f0c9a 0x182c1cd8ec69ddb 0x3bb449585f30c12))) (q (q (w 0x159409e858306d2 0xe6e2e985b30fa2 0x184c5a283a71ce5 0x24ac16f82290c16) (w 0x381c2c28623148a 0x174c1cd879102c2 0x1f5c0038ed50f9e 0xe6e4468eb90972)) (q (w 0x32921d3c0cf0225 0xe245bb44b98a22 0x223632686670fde 0x215a5a2cec11165) (w 0x17cc0e94eb99d32 0x176c311864f0136 0x3b1e56586729d83 0x2e541cd812d1d82)))) (q (q (q (w 0x2e561cd8511025a 0x2ddc32683891a75 0x2dde2ec8aeb0ce6 0x2ddc76acaeb0ced) (w 0x2dde22289e7172a 0x22362ec888d1d61 0x182428084f916f9 0x20b421d888d0cee)) (q (w 0x22362228b770d2e 0x2dde2f785f115d1 0x2df63e185ef1999 0x111476a8ec11d65) (w 0x2e545a28830972b 0x22364468eb913ce 0x188c3278b7b1d2d 0xc640e94b458ce6))) (q (q (w 0x2df64818b7c972b 0x10d45bb864d1a01 0x176c0f386130c16 0x2df615c844516fa) (w 0x1ed274bcc450735 0xae45be8e971206 0xe7c07f4b7d93ce 0x1d4c666895d04f6)) (q (w 0x79c305439f8bde 0x8bc5004eb38bb6 0x2df448187be9403 0x311441e4b7d8572) (w 0x279c3198825073e 0x22345be88390c6a 0x148c00c439f8736 0x2df62f88c4c911b)))))) (q (q (q (q (q (w 0x240a626c2050c15 0x16c45634eb98572 0x111441e88471d83 0x2ac413a862e9dab) (w 0x18428284c3098a 0x18d476a864b0ce6 0x9d62a0856708ba 0x3ac2262c4af1061)) (q (w 0x111431984c50c96 0x2ac213ac39f04ea 0x176c18b85050986 0x22cc0308673095e) (w 0x9d43e1864b0c66 0x21041cd427588ba 0xa2c10789249d63 0x33c53b81d31c92))) (q (q (w 0x2496288812d01ce 0x16c45884a778736 0x189c3278a769623 0x3ac433b86730bb6) (w 0x2094760882694ef 0x18cc53b84af088a 0x3b1a53bc275073e 0x3ac61cd812d0a22)) (q (w 0x135433b85db1249 0x3ac4313864f1376 0x18cc25787b5025a 0x9d613a8a770736) (w 0x2282492c5f71999 0x39c53bc0d301a2 0x111475c87e9025a 0x2092758c39b0572)))) (q (q (q (w 0x18cc26289031a22 0x131613a82b91d62 0x336a626c20f1899 0x111475c87e914ee) (w 0x12bc4124a778572 0x131453b86331d72 0x1a5c3da427584ea 0x9d613a8633095e)) (q (w 0xc5c2fa8ec50d1d 0x19cc2ed85d9199a 0x2c72262c64b1166 0x11145634a779bc6) (w 0x91c12f4ac78b62 0x210c75c8ac69a23 0x9d43df8839073e 0xe7e0f2861284eb))) (q (q (w 0x160c2e18585074a 0x9d675d8274874b 0x2b1e2e181e50b09 0x14f439585d91a01) (w 0x11143258b1d0a6a 0x340462287a89a03 0x1e944f3879b0736 0xbd4510427584ea)) (q (w 0x74a680c6850d02 0x378e311864f16f6 0x154a758c94f1049 0x1d7275cc4270a5a) (w 0x4a40764ebb9c92 0x346458e4ec180da 0x118474684629d8b 0x14d43954e8b9d16))))) (q (q (q (q (w 0x19bc31185c29d1b 0x3b56069885e9d8f 0x3aa12dc8c104b5 0x28b443448c180ce) (w 0x3bb65f68e750aae 0x1afa777c5351c81 0x62473f4ef1848a 0x17846d5899e9cff)) (q (w 0x36ae0f68588933f 0x20b22fec5fd1449 0x134422d4ef39b6a 0x94c4a182b7017e) (w 0x2161f98084817f 0x35721f9c4a31415 0x1274415445b849a 0xcfe147833e89a3))) (q (q (w 0x36ea415c5b11275 0xd44553493b8266 0x2a9e29d84ce9417 0xf225bfc1db16fd) (w 0xd3c70143c9869e 0x3f614c80fc9abb 0x22fa0efc29903bd 0x36d476248bf8526)) (q (w 0xd361a689309b77 0x37ca498c34f1ad1 0xa3c72d4b339666 0x34fe1a78d3e9ad3) (w 0x34c2630cd4518c1 0x189c4684d318b62 0x92e132824a91a3 0x3572132cb8112e5)))) (q (q (q (w 0xa4c4564973808e 0x357616b8d58915b 0x229a599c28f1665 0xc645d048a78cf2) (w 0x9d26f9c64b0642 0x13e42a94e0393c2 0x33ec7014e5b8a46 0x19dc3278e949c07)) (q (w 0x17e43084e958ce6 0x27643044ec58852 0x27641f6866e9deb 0x29dc4da84350bb2) (w 0x11f43258e99063e 0x3a5c42b4e999c06 0x20b42588e031d32 0x3a66701847d08ba))) (q (q (w 0x10ec47d8ce31d49 0x3a641cd8ce38306 0x118426f84069def 0xdf46a781330eda) (w 0x3a840738483019e 0x212419187f7088a 0xe6c13a811f1086 0x101e74c8e030f7e)) (q (w 0x3bdc2038ef310ad 0x380c13a8e990a82 0x101e313828a84eb 0x20b2370c5230dc1) (w 0x353e70188571d2e 0x2574120ca6f0481 0x17c474cc3891d86 0x140427c854d0fde))))))) (q (q (q (q (q (q (w 0x93473f892b168a 0x1b842ad454d8876 0x137c4934ea1945a 0x1534421887109e2) (w 0xc8c3fb8849088a 0xe6c07380cf1daa 0x153670182751a9e 0x4cc493cb170ed9)) (q (w 0x1e942a68ea11dab 0x15367018d4f0876 0x289c5d087730191 0x39b453088e50546) (w 0x3924147824d019e 0x11742a688fb10be 0x15366a7843b04ea 0x1e9426a8ed50ab1))) (q (q (w 0x142421d844508c2 0x353c1cd811f0a9a 0x3524009454d9c06 0x24ac2b1817d0452) (w 0xadc5d04563851e 0x32453088e5016e 0x158c1518a27143e 0xa3c47d8e491b72)) (q (w 0x380c126845d0a9a 0x2de6a7843b04ea 0x29140e986230279 0x1824104892b191e) (w 0x20e46a285d30a9b 0x9d4701843b016e 0x39a466640b79a9e 0x131625f84c50ac7)))) (q (q (q (w 0x2de7018275016e 0xeba13ac54d1a89 0x258c1d7454d80a6 0x287e03183ae8ee7) (w 0x1a426a7c2df1435 0x182c28282070986 0x17dc5fa85d30d82 0x1b063258a451256)) (q (w 0x1484433801f1c6d 0x24ac12748678a56 0x38de067833e9c07 0x15942c1835d08c5) (w 0x16d4423883d0ba6 0x1c22287a90b66 0x16bc3cf4e69816e 0x209a736cb550f3a))) (q (q (w 0x3b2a750c79b0b66 0x212a76ac007188a 0x4f42c182631bc6 0x212e2e985651816) (w 0x212c779cc451d41 0xc8c14d84451daa 0x2dc00386310736 0x1d4c3608e6c9097)) (q (w 0x39a277bc4bf062e 0xa6c0038ef71096 0x2dc318839b0646 0x2ad4089484b88ba) (w 0x16ac308837b040e 0x10ec55ac1890be6 0x39b45758b451256 0x2dc003824d088a))))) (q (q (q (q (w 0x1ea42d988469cd3 0x174c21d82749def 0xe6c191829b1cd2 0x9d642580b70c62) (w 0x1a043438327130d 0x24741fc84010a92 0x24c2425c4450a22 0x12c43884e309ae)) (q (w 0x24744258445090a 0x1baa4c3c4450a22 0xd744744e699cb6 0x3be62e985650b06) (w 0x24746f7840104c9 0x18f41cd84450a22 0x24e469d4efb8cea 0x26aa77ec56516fa))) (q (q (w 0x186474549ab8ba6 0x212c2c78d270d02 0x1c2228511123a 0x24ac2fb86089097) (w 0x192c3608a450876 0x2e044c346c18ba6 0x148c2ab4e8b8a22 0x2bac6684eff89f2)) (q (w 0xdec07f820b1e03 0x14243a984450906 0x1c736864b149a 0x3b541cd420b816e) (w 0x33fc3b24ed5816e 0xf846038ebb0252 0x23a423080d1019e 0x16d441a8daf1c16)))) (q (q (q (w 0x10ec7368275088a 0x82c68b8c331daa 0x3c0e05b839b000e 0x1e74474856f1c25) (w 0xe6c0038ed71e06 0x27f43094f03816e 0x93455a81d30bb6 0x39b413a8f031a9e)) (q (w 0x82c68b8ed50876 0x3be4105c0b7000e 0x24ac6f189aa956b 0x174c2c1835d027a) (w 0x37ea6a7c56516f6 0x2bac4454ed587b2 0x1c2228ab51dee 0x3bf255ac20b016e))) (q (q (w 0x7b44d58efb0c9a 0x1354605858d03aa 0x15942c1835d08be 0x2ad4222820b0ba6) (w 0x7b46a785c283db 0x111410585d30aca 0x26ae315828483db 0x2ad400381ed1de5)) (q (w 0x302a0f6c0b70736 0x4525a0c5651682 0x1054179811b055a 0x1064197833503a6) (w 0x85c0f382090bfe 0x2d0421d8d450c12 0x45615c86790ba6 0x24ac21d8c891a89)))))) (q (q (q (q (q (w 0x7b455a8945022a 0xe6c222820b0ba6 0x7b66e88d50822b 0x82e3a9896d062d) (w 0x98420cc2b91689 0x23a4230856f09aa 0x1c222883d0f86 0x7b60f68dcd016e)) (q (w 0x251641e85af108d 0x390413085d91b31 0x135475885af0ade 0x3abc00388e908c2) (w 0x111458e8535063e 0x16bc3dc456f816e 0x15bc4a2496d8f6e 0x2dc00381ed12da))) (q (q (w 0x22e645c88268adf 0x7b42b78db51289 0x362a0f6c0b7000e 0x196c08984831b2a) (w 0x11841ae83e106c2 0x18c4222845d11d2 0x3a2c414856f9866 0xbcc3434ab58b1a)) (q (w 0x16ac31585e50516 0x12141bd80cf0b52 0x1ed4605c511123a 0x2092644c183088a) (w 0x60c6448ab51816 0xe6c0f68115088a 0x196c1d34ab5816e 0x1174474835d1d4a)))) (q (q (q (w 0x60c21d88fb0c62 0x2ad405b839b022a 0x20fc4c38826874f 0x1c1d3896d0b5e) (w 0x196e05b839b03da 0x20cc41a884b1049 0xe9c4b6865b1866 0x2dc1cd81ed000e)) (q (w 0x16bc41f856e8cb7 0x1c1d3839b03da 0x14244d0456f816e 0x228408d83271a1a) (w 0x34c0688c071a6e 0x118470583e109aa 0x11142b7883511d2 0x25b46198115031e))) (q (q (w 0xe6c0f68007074e 0x184a0f6c65b016e 0xc9e19a821712d2 0x7b21d3c0dd0e89) (w 0x4bc07341ed9dce 0x33c41886cd0ee2 0xa3c19f81830416 0x10542658e40825f)) (q (w 0x12fc2678d83199a 0x105426586ea8adf 0x16bc2678d83199a 0x25145b884bf0ade) (w 0x1c126812f0ace 0x7b408a80b70736 0x60c2228c0a825f 0x3a043b144cb822a))))) (q (q (q (q (w 0xe6c09784cb0d9a 0xcfc0678183051e 0x22e2265c1ed022a 0x4bc05b80071d2e) (w 0x2d452f412f8996 0x1bc4495803b0192 0x584703828f1c32 0x7b408a845d025e)) (q (w 0xa0c21d8ea2825f 0x454147812f0306 0x2dc2265c1ed049a 0x9342b389450ade) (w 0x195c6df85af0996 0x1c0f6812f0a82 0x3c02265c115016e 0x44c1bd817f1542))) (q (q (w 0xbcc19f80cf088a 0xa3c0c1824d0506 0x132e265811503da 0x15be4958acf03a5) (w 0xa2422082110059 0x46c09480cf1952 0x6e403180ed01d2 0x15bc0be822915ea)) (q (w 0x118426a8d0f051e 0x4bc00384450996 0x2dc1cd811503da 0x7c00c835a816f) (w 0x29146e38211803a 0x266427c85010c46 0x4bc05b81611d36 0x19ca05bc11503da)))) (q (q (q (w 0x94c4c141158c46 0x33cc141412f8c56 0x162c336856f02fa 0xb9c147824d02c2) (w 0x385441c41ed9c32 0x132e3df87a50737 0xb2440389030f2d 0x132c3198881095a)) (q (w 0x52c47344cb816e 0x1b3606880e68cb7 0x2a425c0d301cd 0x22860bd826102a2) (w 0x1c5c66c84b70905 0x35c3a848e78e26 0x174c1d2498781ba 0x132c550c5650c66))) (q (q (w 0x203c2b288a4956b 0xe45f948a5816e 0xdb448884a91c6a 0x2d044614acf8aca) (w 0x10bc2aa4bf38ba6 0x132c55a88a4980f 0x13ec281872a8997 0x2ad629f87c8914b)) (q (w 0x2ad2644c36715cd 0x132c05b8ab593a2 0x12ae14a84aa9953 0x28ee08e8a3b0ec5) (w 0x1ec43d584ab0f69 0x142456889c899b3 0x14242888dec9393 0x34de2f9861099e7))))))))) (q (q (q (q (q (q (q (q (w 0x360e361823f1502 0x152420e8ab30eda 0x362e3d281211d52 0x26e46dfc03908f5) (w 0x362c3eb4dcd86ee 0x34da6c5cca90996 0x28f45a28a81067a 0x2dc40784ff0876)) (q (w 0x32a46c587d7105a 0x374440944cb8996 0x2ddc4ae8eba9953 0x107465484fb0a06) (w 0x2dc26a89570a96 0xcd40cb82609953 0x37b628888d09b17 0x33c65484191b15))) (q (q (w 0x3aea20cc0ed01ce 0x1d5c067843f19fe 0x106620c8ab301ce 0x1ea4654c5091639) (w 0x21ba705c9570a8e 0x19ba436c64b10da 0x1ea46f6867303e6 0x3aec70584d510da)) (q (w 0xa6c20c80e7019e 0x106626586310646 0x1dc2679ccf30a8d 0x144420e8ad11b06) (w 0x2acc2a3854b0a12 0x15944cf4cf399e6 0x33c32d87cf1d76 0x1eac14d8ee901ce)))) (q (q (q (w 0x10fc6c1499f8c62 0x382e18587530ee2 0x974308861916e5 0x2dce5a282b90676) (w 0x1d746f682e50ce5 0x37b6288830b16e6 0x10746f68d830ead 0x33c70585110a92)) (q (w 0x13544cf8ab301ce 0x33ce265841919e6 0x2d141728ebf1501 0x39c2a380cf09aa) (w 0x11f467987911392 0x3b3454044198832 0x106609084189393 0xc7c3ed8c650f85))) (q (q (w 0xaec59c4cf385e6 0x97417989c09b07 0x10041e449c18662 0xc140c48cba9bdb) (w 0xae41728a8104ba 0x37661858dd89c17 0x204c589c2191625 0x1a846c58db51cc2)) (q (w 0x1f7440588050f92 0x12a421e86ae9c6b 0x1abe418877109fe 0x13fc3e682c91b15) (w 0xa1c2ed89809d03 0x19cc33b86250c4e 0x267c6c582b9022a 0x2dc0358e351d02))))) (q (q (q (q (w 0x34c06880cf0536 0x309a4cfc63101da 0x352c4574e358bb6 0x38d415c81f30662) (w 0x1e443cd8ebb09fe 0x33c05b899f0f2e 0x132c20c86310536 0x1d5c0998eec915f)) (q (w 0x1ed425480ed00da 0x2dc45787b10f1e 0x1e52457c0e70832 0x38d62e3899f8b6a) (w 0x1f3a740c11f0f91 0x3ba427f865b17e6 0x1064740811f0f9a 0x105c26588af016e))) (q (q (w 0x12a46844417915e 0x121c1ff83c88997 0xf2630f824710d6 0x105c5f9c11f0f21) (w 0x23c08b4417915e 0x14043f948af8a5a 0x14245b94d0989f2 0x204c4578d091896)) (q (w 0x4dc1a1830b1b6a 0x1b4067875f087a 0x2dc3cb80ed01ce 0x1fcc70588dc8687) (w 0x22bc6848c4b0a46 0x4743af48af8616 0x2dc3d880cf115e 0x21f42c248af8236)))) (q (q (q (w 0x50c0a588070aca 0x3a403583c904be 0x20146d78343115e 0x163432b87b10f2e) (w 0x37643b14343816e 0x1e6c076806d115f 0x23763da80cf1c16 0x29a5b9c5651221)) (q (w 0x37660478117081a 0x22be3da8e0b115d 0x19cc46b8189080d 0x4744574407868a) (w 0x106420b80cf11ba 0x52c5b98824915f 0x1ac1e4825f0286 0x23766d7858d01d2))) (q (q (w 0x46c09882f101d9 0x1e6c3da88dd115e 0xbc620c84170686 0xc2c203ce0b080d) (w 0x237627f88af819e 0x52c2658acf0ec9 0x1b403583c904be 0x13fc2c688dd01d2)) (q (w 0x12a477643c99b5e 0x12a461c43c98792 0x132e27f86730c4a 0x4742848c4b0ea9) (w 0x132c15c825d10d6 0x22bc1858407181e 0x1e3c45780e709fe 0xbc409a84ff0792)))))) (q (q (q (q (q (w 0xbc620b84190686 0xd0e27d85030fdd 0x74a1e4cce70515 0x2b843f74407840e) (w 0x344a20bc6250c9a 0x6ca20cca3d0216 0xce4182867103e2 0xa4c66482890c4e)) (q (w 0x184a19cc8bf0306 0x2d12265c23b1d56 0x21063da87c31082 0x47c6728add0661) (w 0xb24457c25d0486 0x82c0c1884111bb 0x2b3e26a89a69083 0x1f6c5a28add8a22))) (q (q (w 0x210610588410f9a 0x3a92457c183115d 0x152420e88fb12ee 0x1ed43e1812d0a22) (w 0x22be1058183115e 0x1f343ed891b1815 0x210415c88af0f56 0x3932105c1830416)) (q (w 0x33cc75748418a6a 0x13ec2818ae70242 0x2dfc2ba48af8cf2 0x16ac43283d2981f) (w 0x218c34082f30bca 0xf4e2888c0b0c2e 0x16aa105c20b05e1 0xdec0da85590c0a)))) (q (q (q (w 0x21ac24380630a12 0x1ff2302c61f01d2 0x3aca605c35b06ae 0x1ade752828b0d6e) (w 0x33c073811b0c09 0x90c30c81430d6e 0x2d1415c825d04c2 0x13fc2a08ddd0306)) (q (w 0x338c3d580b70f92 0x2282105c20b05e2 0xb3437146059cc2 0x191426046b7857a) (w 0x1b8a260c5150896 0x2a5a2c2c105a6 0xce20a7c261029e 0x46c07380cf1c16))) (q (q (w 0x3b4c0834339917e 0x1ed41e987c2820f 0x41c6ce81830672 0x15da083c2f10416) (w 0x3274570420b8052 0x94c14542f18bb2 0x33260c183d28673 0x1794179856d0b59)) (q (w 0x12243c4886306f6 0x1964130456d890a 0x7c1aa42c7858e 0xdce1bb8373003a) (w 0x120a1bbc0d71815 0x37b22d6c34f06a2 0x3ac244878900ce 0x230606988c08cb3))))) (q (q (q (q (w 0x1e24200844b1655 0x14442448883090a 0xcc417a8b388f13 0x27443d84883866a) (w 0x33ce29e892299c7 0x377627d85031c99 0x218c3438a350905 0x37b616488a0946b)) (q (w 0x316a4f9c9f31ad5 0x32d62e9836d196a 0x382e27d845108e5 0x14d444388c90d21) (w 0x317c5e6872b114a 0x13ec37548c98626 0x2f343258887148a 0x2f345b1868e9d03))) (q (q (w 0x52c61b4e8b8c96 0x2d062e98b409d2f 0x120a74dc62d0505 0x25dc4724ea38c36) (w 0xc1409082931d53 0x8ec76f82e51502 0x3ac60698eb49d57 0x3ace3b884310c1d)) (q (w 0x1dc2758ceb101cd 0x3afe559830b16c2 0x171c0a58b111c81 0x221c4598e8109f6) (w 0xc4c62f8bcd135e 0x3ac2740ced91192 0xae454081f70242 0x45a766c7ff10a2)))) (q (q (q (w 0x2346ec810f121e 0x8ec14c8340821f 0x74c29a8bce921f 0xb8c17282dd1c9a) (w 0x2972769c31318be 0x221c27d8e4d1772 0x2f3475e8c5f1da6 0x5641354a5d8626)) (q (w 0x11c42c44bb98532 0x305e1718c1688e3 0x27f64fe8ed102d9 0x2b9c18cc31918bd) (w 0x289c4fe4ed39742 0xa345b6824d162a 0x183a4fec2e3182e 0x3b7e20685db03ce))) (q (q (w 0x11e2679c5f519e5 0x6400e8359018e 0x3b9e2ef8373003e 0xc86325832119a1) (w 0x2fd4356864d06e5 0x209474b88269dd3 0x1ed44168e978f36 0x3bce00f80c69ddb)) (q (w 0x382277ccdaf1d69 0x1304077869501f2 0x36241f18b210e6e 0x209c7768ce11a62) (w 0x52c13082d30fca 0x1ed4416879b104a 0x3e627f865a81df 0xae454081f71df1))))))) (q (q (q (q (q (q (w 0x3bca169c7e9106a 0x16d407c44c18032 0xb942e98ec69643 0x140c6568d3a99c3) (w 0xcec5408ce109f6 0x33862b48e0f0ba6 0xc141a3811b1d61 0x1ed43cd88290fca)) (q (w 0xb745db82e50572 0x2b5a698ca8103ee 0x2b5e6708d311da2 0x16262c485bf08f1) (w 0xb745408bb71aad 0x33865e68dba8b7f 0x17d46668edf1245 0x325415682e89a63))) (q (q (w 0xba622884ff0f52 0xba617480f91b79 0x39b464ac5211499 0x176c33482e91a2e) (w 0x1bac590872a85d3 0x345c07c87a88cd3 0x19a46678b21907a 0x2c82174c5d905d2)) (q (w 0xba617484ff10de 0x33322b1c4bf0ac5 0x221c27d8d3b0bea 0x158e5e684bf0ac6) (w 0x2db41468a2702d9 0x383a590c2e3049a 0x2f3a6abc56905c6 0x10c43b14dbd8a7a)))) (q (q (q (w 0x382610b82210c1e 0x383e27f8e851479 0x13fc68789250add 0x33c73f8846924b) (w 0x24c29681189d8f 0x3b403686ae8233 0x24943ed87a9023e 0xdec049841a8d5f)) (q (w 0x3b7e24284870a12 0x3b7c0678e490231 0x1764573842d0bf2 0x110c22880f70cde) (w 0x3de0e884ff0c4a 0x3aa208cca811d29 0x72c14983051476 0xc4c62f4a3b8232))) (q (q (w 0x3aa625f8ccc9d2b 0x3b7e27d85031a75 0x32b40e94eed9dd2 0x188c327857b1cde) (w 0x1484260457b8ba6 0x2ba2260cbcd0f5e 0x2bd42fb87af9cb6 0x8a4254843b1a36)) (q (w 0x32b627f8d0f0ade 0x3bce27f84a91d71 0x193422889a309a5 0x15ec77449a389fe) (w 0x3be61478a709dd3 0x154a77dc0b5018d 0x2a0277ec4a90866 0x188c63b4f0182fa))))) (q (q (q (q (w 0x2fd431a88c31716 0x3e43d54b8b8ba6 0x3c0e2ff860e98ef 0xdcc7738c9d198d) (w 0x14242444c9d89fe 0x2dbe1498b6e998f 0x16fa773cd0f0add 0x25fc4594f05885a)) (q (w 0x15840a585750b8e 0x158e2b187b49e0f 0x2e5662f8dbd1729 0x39026dec53d1ddd) (w 0x2f3c27d8ba10632 0x192c3dc8dbd1cb2 0x14d472c4319979a 0x37cc62f86eb09f6))) (q (q (w 0x3b3475f4ba18f6e 0x22d469c4dbd8fb6 0x1f0a720c61f1be7 0xb275fc7db13fa) (w 0x3bbe0e5802d845e 0x152a784c9fd0f21 0x1c5c6d94f0b89d6 0xf6c2a48a4b1582)) (q (w 0x14445a381271b67 0x3c3e35b83349e1b 0x23263c888c90f51 0xf0c59580690d49) (w 0x3b4366884b1e23 0x14442a483db1582 0x1e7c2b08b5b1097 0x1e843c981071cda)))) (q (q (q (w 0x3c2678481211192 0x27ca789ce810fa1 0x19cc43782b90b8e 0x395a4f9c64b0296) (w 0x107478987530bde 0x3c1c4f984d50a8a 0x135432d49f38b6a 0x3c4e2da85471caf)) (q (w 0x4ac1858ad50689 0x1f6c789811b1d9a 0x2c746de49f393e6 0x1eaa4f9c9f30a12) (w 0x27cc56acebf14ba 0x2d8c72c49f39e12 0x3b4a44bcbcd112e 0x225c27d8b63179e))) (q (q (w 0x95c52e8bcd0c96 0x27cc12b8ebf112f 0x14440908f1293e7 0x2d6c5598b2a96c7) (w 0x1ee42b08ac1179f 0xf6c5c08c53020e 0x3afe2da85110a92 0x135475f8d0f1641)) (q (w 0x2d8c09085110a8e 0x15845e74ebf9e12 0x1e240678e7f0fa2 0x151c56084d51dce) (w 0x2e0462983db0a92 0x1eac12685110b6a 0x48475f8f0916c6 0x3af4740478993e6)))))) (q (q (q (q (q (w 0x1f3c41e89f394ba 0xd145598ab694bb 0x464116830905a6 0x484288854709aa) (w 0xb4e52e87cf0f3a 0x1f3c16989fd0f6d 0x3c1c41342d38f12 0x20943cd8ebd0ac6)) (q (w 0xfdc07745639d96 0x196c08384d51dbe 0x1e6c318865704ae 0x158c41888251d96) (w 0x1ed2077c2d30f9a 0xb4c3e680ef13fa 0x2c7462f8e8c81df 0xb4e3d48bcd063e))) (q (q (w 0xb4a2b1c12d1e25 0x2c723c4c0ef1c2a 0x3aa2420cd311082 0x2c440c88a630bca) (w 0xcd417987530632 0x21bc2e385b50662 0x192c33988410572 0x151a18cc12d179a)) (q (w 0xc6426a81271952 0xc3c76384888633 0xad2420c3fd07f2 0x210438b8b2b0d6e) (w 0x15242a383db09b6 0x49c3ff88510b6a 0x644600484183ee 0x211a437cb110323)))) (q (q (q (w 0x1dc421f886f1a6e 0xcd410b8221164a 0x1c5c3a086b70bda 0x7dc3ff88510dea) (w 0x15845bd884690df 0xf641ee85730abe 0x142c43784eb0a96 0x49c2da88410a1e)) (q (w 0xcd46d386b69083 0x1c5c595822118da 0xf742b9486f824e 0x16d42b0886f07b2) (w 0x211c5bb8e988ae7 0x143c285841d0ae6 0x151c2a58ae90a12 0x3b9c26a84fb0a06))) (q (q (w 0x1f0c12681271082 0xb4c18c88510ffe 0x3bc19186570f12 0x30dc5ad8e8685a7) (w 0x41c736879f0ac2 0xcc419a82f716fe 0x314c32b82c91582 0xf6c12b8b471702)) (q (w 0x14442b1812d0a22 0x158e1668be08633 0x15ce5258b2b0d7e 0xf6c26a8ee703ee) (w 0x49c56085490a8e 0x2d1c5c08c530f1e 0x1ac6c047898a22 0x2e046298db29083))))) (q (q (q (q (w 0xc643c48511168e 0xb4e07782d3025a 0xb2419a82191d61 0x1e743f488350633) (w 0x2f345d080ef05a6 0x1e2607782d3025a 0x2b0419a82211655 0x15241ed8a4b0592)) (q (w 0x4b43ce87e9106a 0x2b042b9486f8a22 0x14445a3854907b6 0x20d477381f70ae7) (w 0x21bc3db812d0fd2 0x1e2441e85111596 0xb4e07782d3025a 0x1b346c9478999c2))) (q (q (w 0x27f659c8f0e90df 0x46c480d30cb1 0x2d1c4fe886f0012 0x19fc0c8897a8013) (w 0x158419a833105ea 0x12040c98bd28323 0x171c07380ed186e 0x145c0c882b90cee)) (q (w 0x357a32cc0090a2a 0x1644314886f86de 0x19644138e7f16f6 0x1ed477381f7049a) (w 0x1e6c41487e50cb6 0x20c407788251d96 0x39a32cc2d30f12 0x9024fec30f0902)))) (q (q (q (w 0x2eac1c4895d0312 0x90621485f11d86 0x3b4199819712f5 0x64415e89fd0cfe) (w 0x145412088270ac2 0xfdc58980090a12 0x1f9419186591dbe 0x2094765879b1052)) (q (w 0xb4c3c4883101de 0x1622077c0ef023e 0x189417282e306da 0x6465fa88c30c46) (w 0x23242888acf0ba6 0x223a120c0ef0f22 0x174c2b486570322 0x3a046988ae68323))) (q (q (w 0x13ec2e988b31682 0x2b540c88dbd0a06 0x1ac40b281d28323 0xb8c6478ed116da) (w 0x64444b87db05a7 0x19661b68e168323 0x1524358c41d0c11 0x18f434085e50242)) (q (w 0x64428885d317ea 0x6460c88511159e 0x188c17282e30b85 0x1e262e98bf51186) (w 0x90244bc511134d 0x271a0c8c0ef0322 0x9062a48335083a 0x232634085e5025a)))))))) (q (q (q (q (q (q (q (w 0x27f6548826908f1 0xcd410b82211d65 0x49c4fe83730bf2 0x195c44887c31dce) (w 0x189444585d30ad2 0x230c15c8bf50c9a 0x18f42e988c89123 0x144446182b917ea)) (q (w 0x317a448c6591122 0x1ea4452812719ce 0x23263478ae8914b 0x17d442887ff1d61) (w 0x142420e860f1192 0x152c10b821905e6 0xae419a83310a8e 0xae433588a5024e))) (q (q (w 0x135428184fb0ba6 0x49c18c466b9122 0x22cc3d488510ffe 0x13544ab85d30cd6) (w 0xbcc65843199122 0x17d419a8331042e 0xae42e987c31c9a 0xcc43be82408cd7)) (q (w 0x174c574892b0bee 0x17e449542418572 0x85c4b4860e8efb 0x19ac120877d066a) (w 0x140c27d84d50ba6 0x90644883190572 0x74c2fc86b10a95 0x2ba43e1847102ca)))) (q (q (q (w 0x323c45986230c4e 0x174c0938241148a 0x224428184fb09aa 0x224426a89570632) (w 0x2b5a0c8c0ef0322 0x9060c880ef1aae 0x222c4598d311dbd 0xc660c880ef0ba6)) (q (w 0x3ba335c22f03a5 0x38244f646598cb2 0x24ac4fe83730bf2 0x189432686590f6a) (w 0x1e6c07785d317ea 0xae40c882410f9a 0x1f945898eb08cb3 0x1ed408f82b91052))) (q (q (w 0x3bba358c7cd0f36 0x46c09187630862 0x17e47048093066a 0x140c76f86b11256) (w 0x3bc2e982b90cb2 0x20c412087cd0f36 0x184a18cc1910632 0xcd410b8e09081e)) (q (w 0x3a842f88eea881f 0x3bbc67f81d28cb3 0x48c3b18431011e 0x174c164840f0236) (w 0xbcc2c8828a881f 0x1d8c218802c8d63 0x1ac4199811b0246 0x38240ce81730126))))) (q (q (q (q (w 0x59c0b281d30bf2 0x103c3da84710286 0x189c2818edf0cb2 0x291464788c30c46) (w 0x1e6c12087cd0632 0xb607785d30322 0x1bea077c18b0505 0x150401641238392)) (q (w 0xcd46d8880c8323 0x2c3c40641c9824e 0x402120c57305ee 0xa12012c0ed004a) (w 0x365218cc243019e 0x292c2a4440f80d6 0x11c65c088508863 0xcd232cc5110861))) (q (q (w 0x1a02358c2cd043a 0x185c43186fb99ae 0x121402589308efb 0x136c2a3404b8906) (w 0x12043b948638a16 0x741ac477386f6 0x21443a9883e9123 0x23260118750914b)) (q (w 0xc9a190c3211d15 0x222c52284d50572 0x3c2a193c5d30c96 0x3aac3ed44218842) (w 0xdb41d749318322 0x41c740832093fb 0x1eaa190c54709aa 0xc860c883211db2)))) (q (q (q (w 0x11c449884311095 0x2242190c3210b5a 0x14d431788918032 0x3abc2fb81d30556) (w 0x272c1798ab10d1a 0x21b415c8567195e 0x41c5e688871116 0x1a469f42ab8c96)) (q (w 0xdf443180ed1656 0xaae26a82aa90db 0x82a525c3210a8e 0x21b2105c0ed02a2) (w 0x11c42d680e701a2 0x21e4241854907b6 0x1c5c58781c890db 0xf6c2d688630ae6))) (q (q (w 0x11c443687c30cb2 0x17aa0e4c3211496 0xc8611a8d2705ee 0x211c2b9c6591095) (w 0x16b40e4883f1496 0x1dec02441c9820e 0x3b42408d95004e 0x1f4a024c6d901ce)) (q (w 0x32a4498448195a2 0xaac2f5c1c90a22 0x26401386e68557 0x7ec152824701a6) (w 0x97407380ed058e 0x24841648caf04c2 0x12602483c28133 0x63c15580990a95)))))) (q (q (q (q (q (w 0x3c2a155c5eb0322 0x21443ff80490132 0x14440c8818f0556 0x17ac0e4850b0a1e) (w 0x72428885091c66 0x12458e88468093 0x41c0e485090a22 0x11ac2b38b708093)) (q (w 0x3be41368e190ce6 0x266325828f049a 0x6e20e4c28f039d 0x39bc0be81cf92c6) (w 0x72414782df1256 0x8a446b42ab982e 0x30c39c8181039e 0x305c0e482ab0546))) (q (q (w 0x644024845b051e 0x24aa0e4c54709aa 0xae465782f311ca 0x298433941cf851e) (w 0xa3c0e7897d02b2 0x39c26a80cf0557 0x1240c881c90a8e 0xf5406187448bd7)) (q (w 0x2643ed845b1666 0x5644bb88d48133 0xa3c1268ef912fa 0x1b9e0c8804907ab) (w 0x36e21d3c0d7074d 0x5641e5877b9c92 0xa8c4be8ae90186 0xaac0e784fb0a06)))) (q (q (q (w 0x1b9c147845b074e 0x6442f585110132 0xa0a04cc58d0092 0x3be444341cf862e) (w 0xcfc12088468557 0xaac23880e7019e 0x2640e4854709aa 0xcfa0e4c1910092)) (q (w 0x14441ea8847074e 0x1240c8845b0392 0x275c19f41c98132 0x7241a783510fda) (w 0x4840c880490132 0x26662688fe8093 0x144421884711095 0x1df4190804a8393))) (q (q (w 0xf6c06988e70e8e 0x14444ab80e70a92 0x16bc3e7404b8cb2 0x16b40e442418fa2) (w 0x27fc4a2811b0a22 0x644120829313e6 0x3c045d141c98092 0xaae14983050506)) (q (w 0x15ca190c8af1115 0x1f4c19087db0242 0x160c31582ab0f8a 0x174c1b68cb903da) (w 0xdda0e4c1910392 0x41c22d833f01ba 0x7260c881c903db 0x1144155c01906b1))))) (q (q (q (q (w 0x9dc0d48b71027e 0x2f3432589cb0302 0xc8406789c08643 0x64416488dd01ce) (w 0x1244b6812d0ace 0x314c2b943218392 0xc844a285111702 0xc860e48049025a)) (q (w 0x2dc46b4846b0ce5 0xd46126864b1df2 0x5f40c0800f1c05 0xa1a007c45b051e) (w 0x116c147800f1cc6 0x20fc025400f849a 0x251400785af0fda 0x159c096832106a2))) (q (q (w 0x3e0e480490322 0x18340eb85e504b5 0x85c5878da10dfe 0xcc41e18717083a) (w 0x19642a483db066a 0x314c09382c910c6 0xd6a024c5111702 0x13ec698801f003a)) (q (w 0x174c44588b3179a 0x96e70987c28097 0x18ac4d581a50515 0x12472489870643) (w 0x19d2024c14304b6 0xd6a12dc62312fe 0x12c024435181ba 0x39e465c8e070b06)))) (q (q (q (w 0x3c2e981c906da 0x5f40d940498322 0x386416f892b1cde 0x3c024828f02c2) (w 0x3e0c881ed0322 0x1b1c34a87f10d3d 0x91412380d302aa 0x39c163826103f6)) (q (w 0xb2419a833104ba 0x12e75380ec8093 0x1f3a024c2c90092 0x1b34350419198ee) (w 0xcd417a8b390393 0x221a0f6c11f0662 0x1d92174c7a905d2 0x16221bbc75701f2))) (q (q (w 0x4d43c843d59b56 0x10c409a81908863 0xb427f8a3d1cda 0x174c1b68ef48323) (w 0x396c5708ae688d7 0x2c8477380f71d72 0x11ac27f81911a1e 0x11f401684a90876)) (q (w 0x1e3c27f82e881ef 0x19bc2ec86688323 0x33c4688eb91cb6 0x1e3c0c8829b1c1e) (w 0x142421d84a90c62 0x64619184ff1a26 0x195c70880f91bd5 0x884099837681f3))))))) (q (q (q (q (w 0x234433982b9066a 0xa6c70780cf01f2 0x46c00786310322 0x13fc6898509147a) (w 0x13fc17840f98646 0x396c39541918952 0x2437542e99d72 0x16b42388eb91cb6)) (q (w 0x64417486af1626 0x3dc19180f9124a 0x46c284846b1cda 0x12a421d8a3d1a26) (w 0x3c23e802d09fe 0xde01b81688013 0x3de1da80550755 0x28f207cc0dd0515))) (q (q (w 0x19b426542e9826a 0x28ec76f84290c26 0x3c00487cd0476 0xdde6ce800885e3) (w 0x3ae4573446b85e2 0x64421d84a91cb6 0xbc6178846b09fe 0x32b2235c11d0ec5)) (q (w 0x338441844cb9de6 0x18646f94573801e 0x298c187868106fe 0x39022c4c2f705ea) (w 0x164c24484831722 0xdfc0bd8d388bd7 0xbd433f8a63061e 0x30c701417b85ee)))) (q (w 0x36e42c8874f11ca 0x37b2334c28f08b6 0x16242f5859b06fe 0xbdc33487b502f6) (w 0x1f940c782f305ea 0x5ee00785611052 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026920227353051177),(3,66527433515093),(4,9335088446320591970391),(5,262463237818372264577114095620),(7,1139527811834060887),(9,136349576364152),(12,119860593524869),(14,119860593524871),(15,119860593524883),(16,657604719426961424),(18,32987496529925),(22,9335061424722827747415),(25,118761216065669),(26,1013428127618597000),(27,810742502202318989),(36,3689740663647176556576),(37,32988905865221),(44,999908529421893767),(48,140204712763580),(50,17593662578695),(66,15905980557),(72,122060220809414),(75,869299194305134752),(76,8707732498685806059656),(77,1121527164602957921),(79,127008962699430),(82,53332622876737),(91,16979255381),(95,75566202618122521378521275),(96,8191322758108934307848),(101,14228553877),(102,563007134804648013),(111,1117010915222388856),(114,53332488618049),(119,1040435979876712583),(123,118761216049287),(124,104465551376519),(125,631424986680919950936589779111),(126,106115557138601),(127,140203236311206),(129,563005484933161020),(131,139103724535895),(135,42207532655818064223487422742362464392),(137,47834460635158),(138,139103456428220),(140,139102986444974),(145,1436706559140151340),(151,1148544910586380457),(157,1031445275242807444),(158,1139536614974202029),(159,17114456240),(160,125908511531156),(167,262473816140686350512723902468),(169,10773132750418941878276),(170,10773348923201055662084),(171,10773348927599370608644),(181,1121513967375269952),(188,1324083581899038726),(189,2821349196009008417737277615420412641550016575),(191,127006881996969),(194,127008760995975),(200,139103322153165),(222,14563614787),(223,92919940604008),(224,140203236565207),(228,14942254549158349291524),(231,1148519071996018854),(233,12483674284),(239,1031430429688012936),(246,2576128489248662484062457617760260),(247,98967322140813),(250,8117540287063663362181),(261,3837377684773577949189),(264,124809201172684),(269,7969885260327395508256),(277,106115355779217),(282,69825498669118),(288,8486529200182671515712),(293,626455393059973521956687487112),(295,6936804533563708219540),(301,9335115475618426691620),(306,38387896237737305700835372),(314,1139512421825306709),(337,103366241099924),(341,8043730788922128744582),(345,124258908332187),(346,292766963879641105),(355,35737685041184),(361,139103590424757),(372,123709823819969),(373,138551351550132),(375,138551150149807),(376,9335088446317437575232),(382,174830805057599),(383,4501460462632102674469),(386,12953575596),(387,140200686117036),(391,495453140528439366),(395,17114325164),(396,104465953087511),(400,1022421580360491158),(403,9408979014198187532320),(404,69825632911422),(406,9408965503956914069638),(412,104466155356310),(415,127005741097110),(417,9335169515514951745656),(420,76472970675218802156044448),(421,80273342496835),(422,32040223973969267557703684),(424,124804704387204),(426,108311694327940),(427,109411205955716),(428,116008275722372),(429,124804368744580),(433,1459212463857246212),(434,1459221259950268420),(441,1031444175731146949),(443,76473044606326228793630807),(444,8412688191693260423366),(448,1468220762757849094),(449,1468229558850871302),(450,6612337908430164117279736797970438),(458,8191327264457945694343),(460,1035945575865442438),(461,9150611947250038251561),(463,129756332138661),(466,8707894651364954243240),(467,139648111247486),(475,69826370846779),(481,15053020595190753755202),(483,112709740839044),(484,6567788570246478528544),(485,113809252466820),(487,33551602663459632861003820),(488,120406322233476),(489,1040422781911310423),(490,39216871107069651019518920144669016232),(493,53332622811168),(495,140204712902863),(501,15973589168),(505,127008694296791),(513,38387453479846891496267846),(515,105015844151468),(516,125908847091925),(517,8486475169086804394118),(519,15089828501748629823497),(523,76473819473161766634635384),(524,123709823819927),(528,53331481591825),(536,1013402285940146216),(557,117110136447109),(565,123154966773793),(568,17046528094),(576,1148557008099434560),(583,69521167678161807784345734),(592,16711868629),(597,136904298897601),(604,69825498636373),(606,6376087637),(607,140204712566957),(608,631425892895673820141607043252),(610,1148557009844871288),(613,9335065928323327926398),(615,140204712902837),(616,1139534415213011077),(622,1139536612960215093),(653,311992929976338370547801489474),(654,572024229395554336),(671,2040001),(673,71333744647253470022197370),(678,936857587298918535),(680,626466576952132673365574328488),(689,4362444817),(691,15436906723),(693,69521130771166710578872454),(694,69822255232231323395088406),(695,1139531664151920812),(697,9335061424720009175127),(701,1139548709803647145),(708,1416247061962520352206534022953315775705161768),(712,123155436830816),(716,140202632290476),(720,1067421839351357493),(721,131404995559591),(726,6308945987),(735,9335115465172194959549),(736,752167665607172197),(737,8707894651362471149736),(738,626473226450000462390811525308),(743,1639370194458083372),(744,1639378441399271468),(753,1135037413527748780),(757,11053843967970311202179490072854771283221142634535),(758,1648386740299874350),(766,140203236565167),(767,1144045712428351662),(769,140204712665272),(770,1000287592003346625994043015174),(795,16711876789),(796,16711876777),(797,16711876801),(803,69825297096763),(804,563003284097843253),(812,572010484829118496),(813,9335043350396437700649),(820,76472823191341503561932896),(821,102266461061265),(829,140199679279254),(836,906210496653136089734894305340),(842,1751936540138848260),(843,6510272597),(844,1013431976714690720),(845,1787965337157812228),(846,68725651243061),(847,1751958533056086060),(848,1823994134176776196),(849,3318039),(850,1842008532686258180),(851,7748447747163028619411),(852,572024227247915055),(853,3318025),(854,139103590645956),(856,35737148137504),(858,3318029),(859,1819512527936528430),(860,3318031),(861,3186967),(862,3173137230899041058820),(863,262470492037476332793191841836),(864,1148557008570056885),(865,139101174464657),(866,3318043),(868,3219749),(869,3252517),(870,5838733331),(872,3350821),(874,3252519),(875,127008761045158),(876,3350823),(877,1769972931565568044),(878,1787960941393371154),(879,1783483730447679532),(880,1117016417612955768),(881,1819512527466643500),(882,1842030525603495980),(886,1004420927289540672),(887,3350833),(888,125906229469332),(889,14352044320389790793794),(890,14499618272979467206722),(891,563007134804353069),(893,110621398517228527652814911),(895,3350847),(896,68727664902209),(898,108864805675144),(899,3252549),(900,3318085),(902,140202632290485),(904,3252551),(905,3318087),(907,14942340130748496445506),(908,968379481457655872),(909,14610298737421724516418),(910,981902380337037398),(911,68725181653069),(912,3318097),(913,140200686092433),(914,1040449724577095816),(916,80273342496875),(917,981897982156013608),(918,104465551245351),(919,959376134184804486),(920,1026900988382969956),(922,954843394345042004),(924,864771401797632064),(927,1134987379439861884),(930,1143994578694602878),(933,963850593599782998),(934,1035908187637710950),(935,1008886589873487968),(936,810728206269186100),(937,140204712976574),(941,1148556458747240655),(942,1040435979876663446),(949,981897982155816976),(953,7674728292422779461664),(954,6789194547778630516869),(955,6789217067426303516838),(956,631416522428970897253002395718),(957,101166613864583),(959,572025879535558743),(960,68725987008597),(961,7969952807730374049939),(962,1031430430090764457),(963,139272),(964,1139536614571647144),(965,122606351818844),(966,1148524020201070752),(970,486445941139087401),(977,896324638145159302),(983,628950012817071529995900911742),(990,972895731106242695),(995,1139534415078260870),(1002,137454121795765),(1007,3837377668281373466665),(1009,262463237744553761983627837444),(1011,262463237818372264577114382342),(1013,125909182619784),(1015,1117012568181407864),(1017,981901280825409620),(1018,1031448024222597253),(1020,1116972980930379896),(1022,127008761233577),(1024,130857253478605),(1030,53330676531248),(1038,1139534415213011140),(1045,463926291520200745),(1051,8191327264456402321558),(1056,3837377666631099293701),(1063,1139515721233318057),(1065,104465752727718),(1069,104465954152598),(1070,69827377741886),(1071,51682885672982),(1072,68726255427661),(1073,53332421566496),(1074,130857387319462),(1075,9408852910117267865652),(1076,1013432525396541492),(1077,51682885394454),(1079,990909030104211589),(1080,6174728277),(1081,123709488226454),(1082,972894631594729605),(1083,4362510386),(1085,1067452076055625780),(1086,1067469668241670228),(1087,1134995625105686592),(1088,977380083239649332),(1089,122106193731489567527477280),(1090,977386680309416000),(1091,140204712886460),(1092,1116981226327769152),(1093,140204712960220),(1094,1013432525530955909),(1095,8117432152838212714560),(1096,981900731069595794),(1097,12950091770787864870978),(1098,123709958095064),(1099,69825498677335),(1100,140203236507820),(1101,140204511576257),(1102,140200081932438),(1103,8523395679932774531204),(1104,262473816140708872359621541894),(1105,139103590695108),(1106,1139515167785967718),(1107,1148519071995133975),(1108,1040450275608510614),(1109,1013428677844287638),(1110,140200685936800),(1112,1013428677710069965),(1113,140204713017532),(1114,454899300049502253),(1115,122060287959175),(1116,8486529217774857560160),(1117,106115355779241),(1118,990910679573176468),(1119,139101174309024),(1120,47831507533831),(1121,139103590645948),(1122,1148557008570138820),(1123,140203773083820),(1124,810728206268530693),(1125,968375086901174407),(1126,959370087072440467),(1127,1139548159443738805),(1128,1130504671607119966),(1129,9408969986663807099028),(1130,1148519071996018838),(1132,105007722922016),(1133,105015844151461),(1134,11140603957),(1135,118761685926023),(1136,1040432680334966916),(1137,130857387475113),(1138,855785096015585430),(1140,5839167556),(1141,104466155503782),(1142,139104194699472),(1143,468429893160902701),(1144,9335052421375286984858),(1145,9335065933273479381197),(1146,5704810547),(1147,1144045712428294318),(1148,68725986992210),(1149,139102180974761),(1150,572008835561537558),(1151,869295894495019144),(1152,50583239565348),(1153,55529364168745),(1154,972885278161862688),(1155,121504424476732),(1156,69827377725500),(1157,572025878327337013),(1158,7822068051783042080809),(1159,869299194305093801),(1160,125909249728676),(1161,1017933926403367090),(1162,118761551667336),(1163,68723033915428),(1164,68725651243059),(1165,5570527285),(1166,572010484829143110),(1167,13540387581146570522690),(1169,140204713033950),(1171,1116971880478482464),(1172,2150190453584585897409895756611588),(1173,139100905971886),(1174,855785094336970805),(1175,2150190453584401461496005454520324),(1177,140203236565158),(1178,103912238432364),(1179,12818817089),(1180,139103590695117),(1181,140202833838225),(1182,130300517498972),(1183,468429892288651341),(1184,101167217688724),(1185,137454121795771),(1186,9371981942711529709673),(1187,3837377660034230853670),(1188,563009333223759925),(1189,6644473924),(1190,1139534965237235890),(1191,6510256210),(1192,97311141625888),(1193,68725651284021),(1194,797205857883824160),(1195,572010485164728385),(1196,1071976571437711533),(1197,140204444541154),(1198,15973613741),(1199,1135037963283595468),(1200,140204578291884),(1202,562985691106377760),(1203,7969961829224419688456),(1204,114905475416096),(1205,69827377856604),(1206,8486529193585601749044),(1207,69520355926840925075423400),(1208,1017933926738911410),(1209,3689691127350883926025),(1210,103912238432348),(1211,1237024),(1212,563017029805252677),(1213,17282012711237326575327518455906025508),(1214,103366442524836),(1216,69823804956923239918264470),(1217,9408879933363091505321),(1218,105011884277870),(1220,68726725247061),(1221,563007134804615245),(1222,1318920),(1223,106115557138606),(1224,68725651431484),(1225,563000536661000252),(1226,14160724053),(1227,1122336),(1228,139103590695076),(1229,46733808017444),(1230,828761849185280148),(1231,544994935318159401),(1232,69825297104947),(1233,76472860125377992693645492),(1234,53332622876704),(1235,6510329948),(1236,9150449856153273024662),(1237,124807321944214),(1238,140203706245310),(1239,140204712665277),(1240,1013430876934627488),(1241,1126004373065261210),(1242,140204713033918),(1243,16711852216),(1244,1031448573777313925),(1245,572010485164728352),(1246,563017030409134125),(1247,572010484829044787),(1249,68725987065921),(1250,122603935899680),(1251,130857723101233),(1252,5131927531704692757850184879513606),(1253,137454121820307),(1254,140203706269883),(1255,1040437078246555688),(1256,2040021),(1257,563017030140862524),(1258,999917878962200726),(1260,8818579613909079687364),(1261,76169411045734638519992468),(1262,130300517253180),(1263,1013431975908450337),(1264,2039989),(1265,16711950520),(1266,11073454133),(1267,2040033),(1268,1013430876867526816),(1269,972895731307806868),(1270,4362567728),(1271,8389140528),(1272,8449626720783949602938),(1274,7859141737249454235781),(1275,8389320789),(1276,118211594469471),(1277,136904298913976),(1278,1031441426616467592),(1279,139101174431904),(1280,936844940499099784),(1281,8389304402),(1282,127008962560166),(1283,8302007728900404797638),(1284,1013428127954141332),(1285,32039670540121858879045636),(1286,972895730300788883),(1287,118761685827731),(1288,1148555359034204353),(1289,869298644079460476),(1290,140204511600830),(1291,869295895300382880),(1292,10256777037091996581897),(1293,8412562077158187901096),(1294,109413756452999),(1295,114362498449417),(1296,314470321470415540720478142508),(1297,123709555245192),(1298,130857387729071),(1299,846777897163571333),(1300,12953493664),(1301,1013430876934611104),(1302,1139534415280054432),(1303,106115490054304),(1304,1013428677844271264),(1305,1013428677844263072),(1306,69823804758733514997424190),(1307,968382777911902293),(1308,972894630654935133),(1310,123709823819936),(1311,1040435979876712623),(1312,1148524020201046182),(1313,1013431976379195542),(1314,139105000005820),(1315,123709823770784),(1316,140203706310846),(1318,140204511650014),(1319,1022418282630906004),(1320,9408852906269715513494),(1321,1040432680938946695),(1322,1130533264211607716),(1323,77078245228254560880230534),(1324,8449437547608159715461),(1325,131403989008559),(1327,101167217893526),(1328,9335183005970720981142),(1329,495453140528439334),(1330,9408852906269715611798),(1331,101167016493119),(1332,1148519072197345430),(1333,468430992873930790),(1334,140200686035094),(1335,1071978770998018193),(1336,1148557005885472949),(1337,140203706032305),(1338,959375034069352613),(1339,1148557009845059704),(1340,123709555261576),(1341,1013416031379914924),(1342,9335065929974743187604),(1343,15369781453),(1344,139101174472878),(1345,140203706007731),(1346,130857387729094),(1347,106115020144790),(1348,69827377872958),(1349,1040455223477338247),(1350,140202632265900),(1351,1135033556780195901),(1352,9335115476717939490980),(1353,140202632134828),(1354,53330676514864),(1355,99517144924293),(1356,1013431976714764495),(1357,15053034108739421585474),(1358,140204511576236),(1359,1139534413736378513),(1360,9335174024613210783912),(1361,16711950549),(1362,1747442840008957956),(1363,140204712845493),(1364,6510256196),(1365,743151119899574340),(1366,468430992873758767),(1367,46733808074805),(1368,140204712902846),(1369,6509895697),(1370,16710795328),(1372,118210453504178),(1373,14429986997),(1374,68726724984883),(1375,1144044063160664238),(1376,69825498669088),(1377,572010485097603104),(1378,140204712845502),(1379,8707894651362471190696),(1380,106115490029732),(1381,121502545199136),(1382,468430992873914404),(1384,140204712902849),(1385,140204712845505),(1388,468429889805295621),(1389,972895730300346391),(1390,121504558489687),(1391,35738289135648),(1393,1117015317564457080),(1394,1139547059596730488),(1395,981897982156210240),(1396,1144034165945630846),(1397,14831755346),(1398,1148524020469465248),(1399,869298094323663008),(1400,106115624247446),(1401,68725651152941),(1402,139103322087600),(1403,9371914346387263750270),(1404,563003285440167968),(1405,16912310332),(1406,8389484636),(1407,120960709206164),(1408,4649056922773817245740),(1409,2751725573),(1410,76170185763930494244798588),(1411,68725651284027),(1412,8389361723),(1413,69827176046639),(1414,68725986992195),(1416,486445391383175204),(1417,571992889958408224),(1418,106115490029744),(1419,2751725585),(1420,103366241058964),(1421,7969961822620572418080),(1422,17114833118),(1423,74961592143371466978656376),(1425,563017030409265229),(1427,9335043396581295685780),(1428,32038895664264827462058000),(1429,32039854998555396720312336),(1430,122060220833942),(1431,127008492937429),(1432,572025876515348512),(1434,1148548762098712766),(1435,752158315127275528),(1436,14905446628855839596585),(1437,1117009263874285661),(1438,108312969494662),(1439,127008023158934),(1441,32038858743756181790359570),(1442,1819512527668027438),(1443,69825297129531),(1444,14899929301),(1445,21103644601263457654040081686669410348),(1446,1135025313731870844),(1447,981902929958592644),(1448,269902968788186869195566759980),(1449,32040260876468462655946756),(1450,1035953266741813289),(1451,98531217857769513719308294),(1452,1148547662855405744),(1453,3837386691975785865248),(1454,9335169512210174845021),(1455,103908211408928),(1456,106115624304785),(1458,127008761372838),(1459,2751725575),(1460,140203236393136),(1461,486445941273698372),(1463,1148524020469465257),(1464,1148557008368713906),(1465,127008962683044),(1466,118210252128422),(1467,1076487319165960318),(1468,50583239319571),(1469,15503999151),(1470,15503999183),(1471,4575283464424686755886),(1472,8523702366),(1473,69826371149918),(1474,140203236507838),(1475,1040450275608494216),(1476,130857722839185),(1477,1139547610292125864),(1478,1319612968828518444),(1479,140203236540631),(1480,544992186538844167),(1481,136354073288824),(1482,17114456236),(1483,138553499295951),(1484,139104060145851),(1485,53332488609824),(1486,15101255815),(1487,139104999669933),(1489,139103590424764),(1490,1148548762367148230),(1491,122408425186410819356295234),(1492,119688342092277903713206338),(1493,15503843494),(1494,121502545084448),(1495,1022439175633813654),(1496,563003286044188704),(1497,140202162454706),(1498,563003284902903825),(1499,12953534641),(1500,7121289988699581685929),(1501,8486358059002610696360),(1502,68723839320096),(1503,8117526774614909689990),(1504,118211795656837),(1505,972891882479747205),(1506,7969952822025031950483),(1507,69827377872990),(1508,140202162454709),(1509,88859885128367218314510342),(1510,140204712829133),(1512,127005942497455),(1513,544992186539229222),(1514,562985690770808864),(1515,31435871794158843363450912),(1516,14227832899),(1517,1468220762757849127),(1518,4021840609817492029444),(1519,468430992672694351),(1520,35738154803217),(1521,855785096216961193),(1522,55531511914501),(1523,5172564151737207253092909745405990),(1524,563017030878896181),(1525,1747456585514975276),(1526,123709555335328),(1527,1035950524204638342),(1528,122601385640006),(1529,105564390883361),(1530,139105000005852),(1531,139103590645979),(1532,140203236270257),(1533,121508719468666),(1534,125907236061293),(1535,125908041703600),(1536,544996034964398118),(1537,130304812490844),(1538,125908511531215),(1539,68010268698602297288294545),(1540,125909249466541),(1541,1040424432454123652),(1542,129757876101316),(1543,2515276312909971341079932716826660),(1544,972895731307823254),(1545,68010194880076613185478804),(1546,127008962560135),(1547,139101174407337),(1548,16711868600),(1549,1148539963119648940),(1550,869299194305118383),(1551,53198824209243672341971077),(1552,76773910803985302521897000),(1553,1031448024491663570),(1554,1035925232349929606),(1555,1139540463198052540),(1556,15839535280),(1557,563003285842878496),(1558,563000535318634528),(1559,123709958062240),(1560,123709958054048),(1561,696387),(1562,1126026915805282482),(1563,544994935452770340),(1564,990910679573217413),(1565,794646),(1566,69827377668161),(1567,6510313552),(1568,6510092310),(1569,69827377725505),(1570,572010484829167681),(1571,140202632265903),(1572,123709958095063),(1573,1013431976714305681),(1574,15839125671),(1575,140203236540623),(1576,544991084745760809),(1577,69825498636355),(1578,140202833731774),(1579,8449559153044570308740),(1580,127008962560169),(1581,1031443076219551892),(1582,1040455223477985413),(1584,9335065929424920166576),(1585,1736771),(1586,35738289086496),(1587,972895731106570390),(1588,123153825849411),(1589,8389042226),(1590,436884902143926289),(1591,1076417492459208774),(1592,1148541614534819985),(1593,999917878962176135),(1594,1013428677844287686),(1596,1013430876934635615),(1597,17114808545),(1598,139102651064525),(1599,4362584124),(1600,8389140542),(1601,463926291520102436),(1602,140202833797280),(1603,129756332302505),(1604,8043739796120914100288),(1605,9408852908468806017232),(1606,35738154827793),(1607,139103590383803),(1608,1013428677374501024),(1609,1071986467646464175),(1610,1148555359436939483),(1611,140201759989950),(1612,67103352950441143683924100),(1613,69827377520690),(1614,626466879183592093268825456820),(1615,130857387614374),(1616,562985691106394148),(1617,563003285440045109),(1618,6510329941),(1619,129756399526064),(1620,17114832991),(1621,129757741613093),(1623,53330676531260),(1625,999919528296767638),(1626,1139536614303375508),(1627,125909249400996),(1628,125907236135081),(1629,104464745938995),(1630,563003285440069692),(1631,906210194384796718875747663942),(1632,752158319288533062),(1633,959366236768223379),(1634,1135030815786934396),(1635,122601385541654),(1636,1040424431178752087),(1637,1139548160517439581),(1638,140204713033900),(1639,140204712927439),(1640,1139548159443722414),(1641,4027015221),(1642,4362559541),(1644,9187289249422479196212),(1645,572010484829167638),(1646,30226281806182569916547076),(1647,123314344747336099095494722),(1649,136901277941812),(1650,532502),(1651,105007723020320),(1652,869295895099072681),(1653,121504558719036),(1654,55528894382085),(1655,17114652897),(1656,572010484829126673),(1657,17114833103),(1658,101166815166614),(1659,101166815191190),(1660,468430988847120391),(1661,2039977),(1662,129756332138641),(1664,2576168108166656024956687278940204),(1665,1126026365982359730),(1666,2990417),(1667,139101979844796),(1668,9335065932723455115348),(1669,5839044627),(1670,123709958095008),(1671,139102986346669),(1672,3557064723),(1673,123709958095061),(1674,51682885648403),(1675,9371972902526926135401),(1676,1148541065248735328),(1677,15973753008),(1678,10773348927599706152964),(1679,1134986277444886544),(1680,110016824845891427021455428),(1681,569520428118585573869822156969),(1682,1139548160047980757),(1683,69826371084375),(1684,69827377856572),(1685,2576128491667288936085707345477676),(1686,1022438075987951764),(1687,8412679160296561352741),(1689,16912310364),(1690,130855843766437),(1692,32038674249289998237229062),(1693,1008926177124515936),(1694,16980492493),(1695,262474421489161483201370275844),(1696,122060287959187),(1697,139103590547632),(1698,139103590686896),(1699,55528894382121),(1700,828759099802173573),(1701,139104060407987),(1702,1144013269787967548),(1703,9335092958717184483410),(1704,1144037459110846549),(1705,103366241099940),(1706,119687567288493311217205314),(1708,68725181481013),(1709,1148555359906676908),(1710,8389304373),(1711,8117526774614708363397),(1712,1022421581635739802),(1713,1463728156904374316),(1714,454914145603985449),(1715,21104030009139818081447655068085469228),(1717,454896551270432809),(1718,53332018855968),(1719,16711950529),(1720,104465954127911),(1721,794632),(1722,8389402704),(1723,8486371573100229017768),(1724,68723436593188),(1725,572024229798355023),(1726,8302025743299115614368),(1727,32947139744644019507281964),(1729,122105418783588687511167017),(1730,68915892971991016540569769),(1731,3837377684775725506565),(1732,4464575992130506661895),(1733,2398346974699693801481),(1734,69826370871355),(1735,15089936610131060293671),(1736,27808467073959402814881796),(1738,1842020080779714564),(1739,68726724976693),(1740,139104060407869),(1741,8389402718),(1742,139103321989289),(1743,1135030814108885116),(1744,14905541226988472623148),(1745,123709555261636),(1746,554003234286264358),(1747,468430992672546863),(1748,53332622876689),(1750,53332018733109),(1751,5838807047),(1754,17114833121),(1755,468412297619251205),(1756,104465954054279),(1757,140204712755296),(1759,8117540287062857785477),(1760,906210194384828244073138995238),(1761,441403896880578610),(1762,51130847756321),(1763,76472860120867794385805481),(1764,572025878461669447),(1765,572025877991931983),(1766,8449626720235536687237),(1767,532488),(1768,17114833127),(1769,68726725025851),(1770,110016824845891426551504937),(1771,127008761233543),(1772,62568921720526574835605640),(1773,12953493654),(1774,9335047913926496256052),(1775,76472970796820940098805928),(1776,3837314625581896466439),(1777,139105067131052),(1778,1139527266910773394),(1779,869295895099048086),(1780,140203236565190),(1783,76473265944723366846775390),(1784,4362412037),(1786,7084364967106554347584),(1787,9297974255951700541564),(1788,68726724984891),(1789,3689691126247949647876),(1790,1148515773058433174),(1791,436899746557763616),(1792,722988418703555085364703068164),(1793,9334881263145949929620),(1794,563009883046584356),(1795,139103590449316),(1797,1139531116745236676),(1798,105561505751093),(1799,139103322152982),(1800,810717210481524788),(1801,4362510372),(1802,55529699713065),(1804,125906699329705),(1805,149741855825782718108185127149784916967428),(1806,3557138473),(1807,140204511649982),(1808,4058752127206894723113),(1809,1639370194458026028),(1810,110016861721360227189096492),(1811,1139532763663155307),(1812,2662693),(1813,1319609671501783044),(1814,663558832861343970122931503108),(1815,8191165085937522180148),(1816,139103590645965),(1818,1067419638918717481),(1819,127005741096983),(1820,104465954029703),(1821,69827377356839),(1822,123709958094993),(1823,1135026966690889852),(1825,140200082030758),(1826,12953395360),(1827,15101075637),(1828,1564844),(1829,869298644079419559),(1830,981897982156111924),(1831,125909249401001),(1832,1148519071593341078),(1833,17114579116),(1834,68010194857576208039936052),(1835,9334520931189858410537),(1836,1148557008100360373),(1838,563000534983155748),(1839,572013783364001814),(1840,14905446628856040955950),(1842,76170812890164860013027398),(1843,1139548159443640494),(1844,626466576952128178013760749668),(1845,9408956501705730130040),(1846,1035953269896061033),(1847,12483698857),(1848,15369609380),(1849,837762450564874376),(1850,9335065932723052249140),(1851,7969876220142590550098),(1853,382838957232398341),(1854,138548599619708),(1857,15839371440),(1858,1318934),(1860,1071983718196207782),(1863,88255274473445787856863236),(1864,262473513614020486333089488900),(1865,2576128482901765028581510140182532),(1866,17114456257),(1867,569521335107890976603534786613),(1869,116011228922022),(1870,1040455771220181158),(1871,1842020080779788305),(1872,8486511172590022500448),(1873,54432134520902),(1874,127005137092758),(1878,797194311400980488),(1879,140204712779966),(1882,32038969460250520578236422),(1883,136902083346496),(1884,123709823844559),(1885,127005942448278),(1886,140204712976577),(1888,4362412049),(1889,15503843504),(1890,13892976815),(1892,125909249466501),(1893,8412724196295184293984),(1895,7121280983148990349448),(1896,1139536612759666865),(1898,3689713644246086500356),(1899,8412526037911579992116),(1900,140204712665257),(1901,335889),(1902,125353990062121),(1903,9335061429123894853728),(1904,869295895099048102),(1905,9150611947249702707241),(1906,106115624304809),(1907,139102986346670),(1908,9335183030712350187689),(1910,9335083948771299147872),(1912,2150158270771006118239079124811820),(1913,139103322153167),(1915,9371981909726180876393),(1916,1148557005885448361),(1917,98966181159044),(1918,1013431976714739917),(1919,1139534415481471136),(1921,76775497444674020832575662),(1922,9335115474518043795645),(1926,38387305919405099762327593),(1928,2150158271677774314969486728437766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755963 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d45c880d10fc5 0x2d1c4d088fd0bd2 0x10d400c466d8d0e 0x47c63246af8852) (w 0x2684676866c8d8f 0x5ee0bd86c68cdb 0xc6e334831b109d 0x15cc18d817b0f69)) (q (w 0x1eba0bdc00f104a 0x64421d8d130982 0x3bcc27f82570952 0x195c2658e110983) (w 0x24178817b001e 0x113445a8e928997 0x18122b9c48510d6 0xdfc2b980d10d42))) (q (q (w 0x2e042c485eb0b36 0x15ce17b82f50ac2 0x10ec0de8c790b59 0x16b410585728b13) (w 0x344c51e85090236 0x2e0433645738ac2 0x188423f80e68b5b 0x19cc4bd863d04b2)) (q (w 0xcc455682b90576 0x1daa12cc5610666 0x1a642ac84391346 0x96408d81291896) (w 0x16b428485170a2a 0x15cc12b84ff0646 0x15ba12cc4ff0b12 0x23ec434828f11ca)))) (q (q (q (w 0x64421d8d13019e 0xaee17984ff1c1e 0xccc2f282171a35 0x28f4284811b0d0e) (w 0x63c12c82bb1a26 0x132c004817b09fe 0x3ae4734425985e2 0x13fc25481910876)) (q (w 0x240bd82590577 0x16bc15d417b85e2 0x5ee007817b1172 0x966069837f0911) (w 0x1d1215dc44d1a29 0x47c02442f18ef6 0x11fe7748bf48093 0x329c77644cb89fe))) (q (q (w 0x1f342e9823b190e 0x63c024456f801e 0x1ed22b7c56f0ad2 0x132c007856f0636) (w 0x209a0bdc00902f6 0xdde0bd800f06ee 0x3c0bd84c1104d 0x130477c87b88983)) (q (w 0x13fc0048847110e 0x13060bd800f104e 0x39c17b80d31141 0x15be08f86c70592) (w 0x1304419883f0fda 0x13060bd83770fa2 0x30c0ac877b0e99 0x33dc4958e031aa6))))) (q (q (q (q (w 0x3394067845b051e 0xddc3e884c10f72 0x24265817b0012 0x26007817b104e) (w 0x220bdc3031365 0xc6c0164377820e 0x612007c377001e 0x42410a402d8c52)) (q (w 0x2dec49541098516 0x29f46098629164e 0x61627f8d0f0952 0x1b7a07cc18b01f1) (w 0x60c42942159626 0x13fc20c833e8637 0x16ac1c8872e867f 0x17cc0c28611040a))) (q (q (w 0xcfc27f843b1dce 0x26004800f06ee 0x41a007cbcd14ed 0x128c249418584ae) (w 0x25640e9433f8a4e 0x19443298b7b0b4a 0x17bc5fc868d0c46 0x10244054377861a)) (q (w 0x213469984d509ca 0x21341688afa8833 0x214418f87d3114a 0x1306428883f06ee) (w 0x2992265c2911831 0x18b45d9457381c2 0x206a2b9c4a30ae6 0x31452c458981c2)))) (q (q (q (w 0x214430187d28b5b 0x17ac09683268bd7 0x22722f5c8510832 0x30dc0a587a1037e) (w 0xa1a301c5af0b6e 0x180c3dd824d0b82 0x16e42c485eb106a 0x214426085731052)) (q (w 0x306442445739036 0x1ca22b9c81b0ae6 0x162600e8019003e 0x34ca2e0c4a70c65) (w 0xa6a2f5c84d09da 0x15242848ad11c4e 0x5e40c78ab30846 0x1c5438886d90e4e))) (q (q (w 0x16542cb804d0702 0x16e41dc81c5077a 0x21442e085eb0b76 0x5e62b984c11036) (w 0x20d414983270fa5 0x5e42d985af0f42 0x21442e088490bd6 0x5e62b984c11036)) (q (w 0x5e4096853b0901 0x5e640d88510bd6 0x16cc2ca837b067d 0x284442487a10c4a) (w 0x16ec2dc82950526 0x7400c87288773 0x35046598cd10a02 0x12062938ab10c96)))))) (q (q (q (q (q (w 0x12022f5c4a31051 0x248c5588413063a 0x165218eca510a4e 0x21243d084818b66) (w 0x16ec2dc8291051e 0x180c5f487ba8c07 0x29441bd831d109a 0x1f4c2de85b70bd6)) (q (w 0x124a18ec8290772 0xc721dcc44f093a 0x206c2b9817901c2 0x1a1a0bcc4c110a2) (w 0x165a18ec2f30a12 0x13062dd85b90b66 0x124c26a89951015 0x128c1c385530772))) (q (q (w 0x2a122b9c81b085a 0x261414545eb8be2 0x18161c6883e8c07 0x18b414581730b3e) (w 0x38424c849506f6 0x16ec2dc8a8905e6 0x3845214669909a 0xbe437f87328cdb)) (q (w 0x7140e383bd0a32 0x128c33441c58782 0x35020e3c81b02f2 0x92c14143bd8946) (w 0x2a5c495802f02fa 0x232c1de8729144e 0x1622125c24d051e 0x3b9a1dec4f90a02)))) (q (q (q (w 0x1a0c179828b0312 0xf0612685b90b7a 0x20fc26081730c05 0x9342dc85bd0782) (w 0xef412587a101c2 0x174c6a582848497 0x63c4cf88350536 0xc8c3dd86310b6e)) (q (w 0x71412188768783 0x11c42dc85bd0d06 0x15cc0e3824b0f76 0x150440d81790cf2) (w 0xdec2518a788b13 0x5cc0c1883f0b3e 0x1624142828b0356 0xbcc0e283c10f42))) (q (q (w 0x92c070868308e2 0x19e42dd85b90b7a 0xef440d81790a82 0x18ca0d5c573038e) (w 0x6ac42481c5894a 0x6ae40d85291036 0x71e06d80e30e51 0x1a0c17980e10509)) (q (w 0x125a125c5b90b7a 0x127c27d81c7169e 0x113c2048bc118fa 0x353c221849a838f) (w 0x5cc260883f071a 0x10640e3828b1016 0x14243d0800501c2 0x1a0c238828f05e6))))) (q (q (q (q (w 0x206c2dc85bd0496 0x206a0e3c24d0cf2 0x71c42443bd8996 0x18120e3c829077a) (w 0x18b40b9849b0982 0x1a0c179824b0512 0x38428485b90b7a 0x1b0a1dec67908e2)) (q (w 0x4c408b808d1502 0x20d420c83bd0536 0x1e84559899f0ed2 0x1a0c17986310b6e) (w 0x38428485b90b7a 0xef63dd867908e2 0x20d41bd8baf1331 0x69441f85af0b3e))) (q (q (w 0x16e40b98183037e 0x112435e41a58b76 0x90c12f8621004e 0x213402181a50516) (w 0x4b45f480e701da 0x16ec2db82930fa6 0x16f434182f30fe2 0x1424596880b0b72)) (q (w 0x1eec33c847101c2 0x6ac41481c7077a 0x167a0d2c81b02f2 0x60c24d883f06f6) (w 0x92c144862d02e6 0xbcc2dd83bd034a 0x14242dc85bd0d06 0x19e40e3847101c2)))) (q (q (q (w 0x206c0d5882902f2 0x69648d846082f3 0x21220dfc4d50572 0x5e640d81790b82) (w 0x71e29184f70aa9 0x1612125c52d180d 0x6742cb81430abe 0x20443f5883a877b)) (q (w 0xfec75143c1905e 0xb6c5db441997be 0xb6e50b8a2f14f6 0x1f2a238c4f91129) (w 0x2392252c7c90012 0x33c07444c18526 0x11c425488028997 0x474625875e8ae7))) (q (q (w 0x13e468645898236 0xb246c580488b3f 0x167c09a87c90ade 0x16240768db51026) (w 0x2440587dd0f62 0x2f8a2b7c4f90ae6 0x1e5c147824d1c92 0x19cc49582e700da)) (q (w 0x4cc3af864d09f2 0x12946868dcf0012 0x193427c856f119e 0x15be23884a30ae6) (w 0xa2a2b9c04301d9 0x128c238458980be 0x2dc3d9459f8a3e 0x148444d45bb8f62))))))) (q (q (q (q (q (q (w 0x19cc15c89c88b7b 0x1ecc3f080ed00ce 0x148c6254603919e 0x13e4301811d0ec2) (w 0x148c2b746038c9a 0x1e640d586028adf 0x6ae09a859f117e 0x27fc14a84a9101d)) (q (w 0x3bfc0d580b7026a 0x6ac05b856f026a 0x2b6449789468357 0xc2c15c8345042e) (w 0x98412f8e1d1012 0x1f7412b814b020e 0x243cb85b51016 0x22fc14683488c07))) (q (q (w 0x336400487be8c0b 0x13fc51e46698f62 0x203c14a89fe8d33 0x1a64301c8070c06) (w 0xc8c2a086050cd2 0x174c7824699917e 0x1a6468486c7948a 0x1a64692869917ea)) (q (w 0x193c5db8d448d33 0x22fc30146d98d32 0xc8c36c86050cd2 0x26c420b46038a82) (w 0x2427f8d6f0952 0x105e09a86990c06 0x153c4018d411bc9 0x18146ef855109fe)))) (q (q (q (w 0x153e20b828d05a6 0x1b40a585b5033d 0x1e5c40788070f62 0x5cc0c68b3f0ebe) (w 0x36c6f382870396 0x95400d854f13f6 0x180e2da865a8aa3 0x13fc2558605903e)) (q (w 0x1ecc4018799102e 0x2a7c2a784170aa2 0x19a61c384928aa3 0x189c19b8b9f0609) (w 0x5cc4ff82870512 0x203c2da80e1033e 0x1ec44fd806d0296 0x200c3af8797100e))) (q (q (w 0x1a6654f854f082e 0x127426880c714f9 0x181440b46d9889e 0x1b64302c7b30f32) (w 0x154434c84ff0956 0xd52255c54f082e 0x31f446f8b4f141e 0x113c24e881d09a2)) (q (w 0xa5427f86050356 0x180e30188068aa3 0xd8c618811b1605 0xf8c6ea873b0e12) (w 0x267c6a3861d0aee 0x342429285b50296 0x201c3d8880f0c06 0xa542a888030f2e))))) (q (q (q (q (w 0x105c2a786570956 0x2a4417280368957 0xda42ef83f50cee 0x149454c40378866) (w 0x128c01b87f30aa3 0x124c31286c6806f 0xdc6848525070e 0x153c40181ab0946)) (q (w 0x326201bc4ab082e 0x327429283b91a82 0xee6227849d09a2 0x309c311862507a9) (w 0xdcc38e85df0cde 0xdc27f83b91de6 0x105c0d5854f0956 0x239454040379b3a))) (q (q (w 0x2c5a19bc293066e 0x2a7c1a487610236 0x36743cc828d05a6 0x350a169c037016e) (w 0x16d440b8349847e 0xcec5cc822a8773 0x1d8421e83488457 0x36743cc80ed00da)) (q (w 0x240219dc037016e 0x367419d8d2f09aa 0xdc05b82d30f66 0xee419d88170cb6) (w 0x3b40368761087a 0x36743cc8d6f103e 0xdc05b82d30f66 0xd266e289008677)))) (q (q (q (w 0xd7430f8aeb1521 0xd1415c8aaf04ba 0xd240a18d2f0456 0x2dc08e87610236) (w 0x4743b08a9f0616 0x2dc16987b31b3a 0x205a115c33b006e 0x36743cc899f0ba6)) (q (w 0x8ac2e382d30f66 0x1d82115c037016e 0x207c14a8a9f023a 0xdc05b833b0456) (w 0x14942518668806f 0xb4e19e86768457 0x22dc6a0803306b1 0x128c21383870456))) (q (q (w 0x128c519433b8a4a 0x2d3c1ac8c74867b 0xd2600e801f0032 0x128c1a4433d867a) (w 0x17641698af48693 0x128c1a48501145a 0xde01b81ab0676 0x6ae38e80b70fe5)) (q (w 0x3932169c6290925 0x147c23843b98872 0x14a409a8c3087ab 0x2cb42618b4e882f) (w 0xe4c2d244ab941a 0x36c1aa44d18bf6 0x8745ea454f81c6 0x30b458386de8bbf)))))) (q (q (q (q (q (w 0xa2c0d482848c07 0x2ac20d4ce4901c2 0x10c5a946058a4e 0x19a65f280e701da) (w 0x1a660b38a4f1371 0xbb2079c0f305d9 0x13641e142ad855a 0x1474288895707b6)) (q (w 0x1b6c37c83010c7e 0x282a180c12d0dca 0x119423080430052 0x166a363c0e701da) (w 0x2e440758045008e 0xd5c1ac8492808f 0x1b9e00387ca8db3 0xad2375c253176d))) (q (q (w 0xb5c13042b58252 0x3912393c14b0dff 0x16842c5472f826a 0x98412e81430c32) (w 0x2440245a18596 0x263c1274733816e 0x14c4726424f8532 0x242dd47698a6e)) (q (w 0x76c0ce476b8f66 0x14620a3c1471622 0x135433245199126 0x1df63258a448ef7) (w 0x11823d7c3ff0d7d 0x13f4515484b8892 0x118415c8990909f 0x21a64c8846090a7)))) (q (q (q (w 0x21b62cb83ff1705 0x165243ccba71b41 0xd8a449c59717b6 0xfa42ab489d8e16) (w 0x22be27b8556914b 0x27a245ac0e10cf5 0x9345b848cb887a 0x235e3888892919f)) (q (w 0xaa40e5831105d9 0x239e21b83ae85db 0xa34536805b1481 0x369c5eb48fb849a) (w 0x246e35f88fd8ac2 0x211a2f5c3930bd5 0x7c455f49219906 0x18da492c1cb03ca))) (q (q (w 0x204c42b87c3095a 0x24c609a8bec8c6f 0x279231dc63b0fb5 0xb2c72e49638592) (w 0x215c4b1863a92ff 0x261601e8dbe8c77 0x18ea4c3c36d18ad 0x316a31dc857095a)) (q (w 0x1abc1da4987930e 0x265606c8af68d5f 0x18de409863b0c6d 0x18ee6f3825303a5) (w 0x13dc574899510e5 0x268e24f844f1162 0x48410d8adb01cd 0x140c16b88588437))))) (q (q (q (q (w 0x237c3a280b50956 0x12ae24f844f04c2 0x30c3a2838f0435 0x268c41884ab0f86) (w 0x10241b6849f0286 0x86e40981410072 0x62255c393140d 0x268e4c284fd09ee)) (q (w 0x1ea423e800502dd 0xf44f549c18436 0x204c4e0849f0072 0x268c29284949383) (w 0xe524d1c49d089e 0x30c57487450a4a 0x11cc23b84fd09ee 0x127422789a302de))) (q (q (w 0x14a444f892082df 0x12743d4883d0286 0x20c40b7803d06ba 0x204c10d80e11382) (w 0x211c4a28acc82df 0x20f422781431152 0x14246cd439586ba 0xf44ca8394913f)) (q (w 0x28c08680a8872b 0x86c24f83948147 0x34b2054c8130c6e 0x1d145b284c3016a) (w 0xc402881a715d2 0xeac1d88429086a 0x127c59f838d165e 0x4ac076410d928a)))) (q (q (q (w 0xeac21d8831072b 0x72c47b8d349243 0x268c5e281709347 0x1d14490838d0742) (w 0xc403c80730ee2 0x5c2490c44f00c6 0x24963a28bc5124a 0x13543848b451cb9)) (q (w 0x57c4c283630f86 0xf8c10089250046 0x15dc2ba859b061e 0x2ba42b08e0b10b2) (w 0xe341c78435108e 0xec41da837b070e 0x113c0a188511242 0x5bc054810d107a))) (q (q (w 0x127c40986370436 0x76c19a40a99026 0x46c514410d83c6 0x23fa0b7c0cf01ce) (w 0x50c37f42018526 0x208c00488590437 0x18dc0b789218f86 0x24820b7c0a91026)) (q (w 0x18dc409816f1bb6 0x114c5e2416f8152 0x24962548a229243 0x1dee09d82b90ef5) (w 0x3aa4c2c6e51535 0xb4442c49a3823e 0xa3c06182f09383 0xa3c1d3894085e3)))))))) (q (q (q (q (q (q (q (w 0x5640af87c305e2 0x19411149c98f86 0x1b6c35086e901a6 0xcd419881fb0dc6) (w 0x275e165826080cb 0x21640a187a91392 0x27263ed88230012 0xd8c0ff82a51ac5)) (q (w 0x27960ce832f15b2 0x1c0c34f82490d29 0x1ffc4288df106c6 0x50c05488231bc2) (w 0x86430f816f0fb6 0x18742bb885113ca 0x18dc0b787db0b6a 0x17244e482d10286))) (q (q (w 0x204c00488590b96 0x5bc3ed80a91046 0x47c19942498c6e 0xa940ff8b008e07) (w 0x50c428819d0e06 0x3bdc1b68c0c9393 0xa9463f49e5831e 0x173c39b869f057e)) (q (w 0x204c004885910a2 0x5bc3ed80a91046 0x121a4f4c2490c6e 0x10fc06882bb0ee6) (w 0xb2c19586dd06da 0xf9c58386630dbe 0x88410c877113d2 0x2442c88511392)))) (q (q (q (w 0x5bc3ed80a91046 0x20f44f2861f0c32 0x204c31b85c70492 0x18c3f588309393) (w 0x87408681a3025a 0x204c0a189e51392 0x171c31b816f0fb6 0x1f0a4e4c249107a)) (q (w 0x27243d4816113ae 0x21640a18249107a 0x2a441188130012 0x1c0431b816f0fb6) (w 0x204c00488590c32 0x5bc3ed80a91046 0x244e042498c6e 0x2a4411816f0fb6))) (q (q (w 0x1f6c4f688130c6e 0xfec21149c182de 0x38b24e4c54b0a8e 0x2ca359c69b0d66) (w 0x230435980d1089a 0x2c1c6fc82a707ce 0x88410e8b031602 0x7ec3ff88510f52)) (q (w 0x2164168811f0662 0xab466140b38012 0xbc41d387450546 0xa3c0ac815f1b72) (w 0xb4419882f30166 0x32843e189c1023e 0x50c0b787db0492 0x2a4411800910b2))))) (q (q (q (q (w 0x2eda054c6371026 0xb4464640b39436 0x11841ae84dc82df 0x147c659424988c6) (w 0xa9e2b285868547 0x11d2178c38d1b45 0x37ea1d3c4530186 0x11945bc806707ca)) (q (w 0x39c58180ed020a 0x7640eb826087cb 0x139438f854a89bb 0x1ace2ee8e828c6f) (w 0x27065a783870031 0x130c20683e91c99 0x27a627b8e4c93cb 0x16ea4f5c21303a5))) (q (q (w 0x16ee3e0845d0b82 0x2cb429989c1092d 0x27b6070844f18fa 0x31a2ddc5bb19c5) (w 0x10b41dc49f3802a 0x27ee06d87508773 0x1d424ffc5290aad 0x10ec4af40338066)) (q (w 0x14246174a078bca 0x11f43b587c1178e 0x1c3d8884f140e 0x11f43b5878f0b66) (w 0x1c3d884a90f72 0x281e3dc878f0b66 0x2f1c28484a90ab5 0x1ec423e876b0f82)))) (q (q (q (w 0x16cc30485e5000e 0x135472a4a178f1e 0x285c2e385d512d6 0x1ee409a8a070876) (w 0x1efc23e876b0f82 0x24d41a24a079ade 0x171c2f28a8905e6 0x1f0431f86130c22)) (q (w 0x35bc3df847d0ed6 0x24d621d8a070476 0x184c30881f313d5 0x33ac2ac49eb8552) (w 0x24d609a8934940f 0x27fc519884f13d1 0x2a224ffc135093a 0x1cdc510869f1b4e))) (q (q (w 0x186c2238e2307c6 0x197c2328b0905b2 0x1eb427988691406 0x146250bc63f0f76) (w 0x16cc50b4a1b87fe 0x27fc3d885690f1e 0x1efc3dc89350f66 0x3b4430949ff9ade)) (q (w 0x1e2473a842d0b7e 0x15a44ff87c110f6 0x2f1c50d830e8b7f 0x182c1dc85e50966) (w 0x19842e385c90c26 0x15043dd87ad0572 0x1e263dc87c10c7e 0x46c09b8b170ead)))))) (q (q (q (q (q (w 0x21742848c3090f7 0x1e2443d834505e6 0x1ecc01b87c10f6e 0x1e3c2d985bf126a) (w 0x16fe6b787bf0f72 0x6840b984cb0515 0x16cc182825300da 0x2edc3ab87b90f1e)) (q (w 0x16fc10b823f046e 0x2ec2265cd6f0f7e 0x292404d45bf8242 0x17dc35989608f13) (w 0x2edc09f86111c9a 0xd024ffc6530ca2 0x27dc3d846eb8dd6 0x286e2f28bc6942f))) (q (q (w 0x1d5a515c4ed112d 0x27dc3e04a2d8256 0x14ec3d94a2f816e 0x1b1a519c7c3145e) (w 0x2ec457c8a3b87f6 0x198c15c83450236 0x30c251ec7bb09ca 0xf5c51e87b510f6)) (q (w 0x18f432885f51c9a 0x28cc44d8e2f0d22 0x28bc3d98323061a 0x28cc2cc487b8f86) (w 0x21ee3e1887b046e 0xce2517c43517fd 0x2a0476843398606 0x107c2a24a33845a)))) (q (q (q (w 0x1cdc39d86f3174e 0xd9c726441f8b9e 0x113c25582f107e6 0x301445889e88957) (w 0x113c255896d0812 0x133431744ab893a 0x22c62ea8c0c899b 0x2cbc1c689e50755)) (q (w 0x4945d6840893cb 0x27a620e843f0eae 0x18c03c83950ead 0x1e3c1b689e9076a) (w 0x10244f287b90b66 0x4ac075440986da 0x2e1c03180790eae 0x279622788a9019e))) (q (q (w 0x10d420685331c99 0x25b476b8b2f13ca 0x13b432f44098812 0x127c204440d8c7e) (w 0x102425587b48813 0x12ae09087b48813 0x152a4f2c1631221 0x150426a841d0956)) (q (w 0x109c1f98e4c8957 0x28f61f4850693d3 0x1eaa255c4ab0f69 0x10ec25540e581ca) (w 0x290e0968af88957 0xd2524c5d71819 0x18c1ae80358876 0x1efc3b580ed08ca))))) (q (q (q (q (w 0x292e08f86570b76 0x292e52580370f55 0xe1c7268e751c61 0xbc41d583d512da) (w 0x1efc3b5843b0946 0x2932527c6570b76 0x144c33447698ed2 0x31843da84e7134a)) (q (w 0x1edc3dd8335042e 0x47c20487b10572 0x1efc3b5896d071a 0x1da2528c6570b76) (w 0x1dac32585ef1a7a 0x1da632b85bb0f7e 0x25b43b48a510f85 0x1da632b85bb0f7e))) (q (q (w 0x10243d8841d1ad9 0x195c2dd87bf0ed6 0x1dc1f683ae94a3 0x2df43a88e4d0ce6) (w 0x18a422b8455005a 0x25b41c68ed70c4a 0x195c2dd87bf0ed6 0x1dac4fc8546805b)) (q (w 0x4b432b85bb0f7e 0x135408a87fc94b3 0x4b4528802d14b2 0x1dac3b4838d1dae) (w 0x195c2dd87bf12da 0x293c6838378822b 0x4543da843b0946 0x25b41c684090ed2)))) (q (q (q (w 0x195c2dd87bf0ed6 0x1da60908976822b 0x176472685330936 0x5fc5408c87005a) (w 0x8ec63087b51d86 0x102476b81150f56 0x1efc4b6876b071a 0x2942016c6570b76)) (q (w 0x1ed4016843f145a 0x4543d5823b18c2 0x1dac1c68ed70812 0x195c2dd87bf12da) (w 0x10a45fb8e4c805b 0x45651786130956 0x39320bfc02d0ba6 0x1ee2204c5330a72))) (q (q (w 0x1e3c56385b30aca 0x1dac2cf87b4945b 0x167e32b85bb0f7e 0x39bc0d4c2530351) (w 0x174c0bf8a2d0466 0x16ec3df876b005a 0x35c41de402d8cae 0x151c17987c30cfe)) (q (w 0x174c096880d064e 0x1ed41158e7482ff 0x85c3b584d502fe 0x18a4315829b0f1e) (w 0x174c56385650f72 0x1efc0168a330f56 0x188c5fa86570b76 0x1daa0bfc5d3158e))))))) (q (q (q (q (q (q (w 0x195c2dd87bf0352 0x5fe0bf8e6f0466 0x4520d4c4430121 0x31c208ac5d302fe) (w 0x377461c417f887a 0x128c73a8552864f 0x1efc3b587b50876 0x23c21dec6570b76)) (q (w 0x49421045538f46 0x1efc3b58387077a 0x2702210c6570b76 0x113c63e84730aa6) (w 0x1efc3b5838f0f62 0x32a2a9c6570b76 0x1b1a478c55308ba 0x2bfc516c7b109ce))) (q (q (w 0xe1c1de87bb11e2 0x195c2dd87bf0ed6 0x293e36387b091e3 0x29463dd84d51bba) (w 0x2944478849f1459 0xef409287bb0842 0x1ee42f383870a12 0x16ec3df876b071a)) (q (w 0x248c3e144218cae 0xc3c28485e50842 0xdec08a87b7005a 0x1efc3b5838d0f72) (w 0x2bfa210c6570b76 0x1ec426a849f0aa6 0xef409289a50a8e 0x16ec3df876b070e)))) (q (q (q (w 0x36a43d841258cae 0x10242948c7d0f6a 0x1efc3b58421024a 0x4963ab86570b76) (w 0x10864e080e11965 0x49421f823f0c21 0x4543db830f0bca 0xe343dc802d06f6)) (q (w 0x195c2dd87bf0ed6 0x1dac2ec84208aa7 0x108632b85bb0f7e 0x74c18a825316e9) (w 0x35b218ac22f0472 0x1ec41af812d1656 0x2dac4e0849f0966 0x1eb42e385d90842))) (q (q (w 0x179c09280950f76 0x248c3e185530f56 0xe1c1de830f0bca 0xb41bd81150f6e) (w 0x1efc3b5838d0f72 0xc5430686570b76 0x166c0b98125087e 0x1edc18785e50ac2)) (q (w 0x1ee4016837b022a 0x16ec3df876b071a 0x2aac0da40958cae 0x29aa11ec079047a) (w 0xd742b0823d02e6 0x1edc0168079076a 0xe343dc837b022a 0x2542468125087e))))) (q (q (q (q (w 0x195c2dd87bf0ed6 0x8bc0c68314847b 0x1efc3b5838d071e 0x8f409286570b76) (w 0x183c2ec8408847b 0xdec016830f0bca 0x1efc3b5838d0f72 0x4543db86570b76)) (q (w 0x8f404a8125087e 0xf1429483bc812b 0x16ec3df876b0f6a 0x135452541258cae) (w 0x15443da84ff0f62 0x128c2cf81251c9a 0x16ec3df876b0f6a 0x13450541258cae))) (q (q (w 0x2f945ad830f1802 0x1ec45d6893f129e 0xb43dd84d51bba 0x1efc49185e5024a) (w 0x1ee42b086570b76 0x4543db864b149a 0x176c09383311b32 0xbcc5698a9d0f56)) (q (w 0x1efc3b581251562 0x1f0c32586570b76 0x1efc3b587c30a76 0x27ea11ec6570b76) (w 0x14cc18ac499116e 0x10866528124877b 0x10843d8844f064d 0x195c2dd87bf0ed6)))) (q (q (q (w 0x31f465287b0864f 0x1dac19383bd1c9a 0x16ec3df8125012a 0x48409243278cae) (w 0x127c3d889a5077b 0x1efc092876b064e 0x27e2193c6570b76 0x1dac04a832708aa)) (q (w 0x108632b85bb0f7e 0x1ec4246c4e70cd1 0xef42108e4d18fa 0x1eec11e83270a26) (w 0x1efc08a87b70ed6 0x8f609286570b76 0xc9e3dd81210919 0x1efc04a89f90ed5))) (q (q (w 0xc521dec6570b76 0xc9c3d8849f03ea 0x1d5c095854709aa 0xfdc04a87b714de) (w 0x1dac11e81150852 0x49432b85bb0f7e 0x1bd409083da812b 0x185432288930e1e)) (q (w 0x17942f886810f72 0x11f43dd87ad012a 0xf7c3e183f7005a 0x16ec3df876b047a) (w 0x14e41de81250cae 0x195c2dd87bf0ed6 0xc9c3db402d847a 0x113c3d883f7022a)))))) (q (q (q (q (q (w 0xb411e81250ed6 0xb632b85bb0f7e 0x2562fa85371245 0x155a08ac6fb0d09) (w 0xa1a092c55b0956 0x27f20fac25501b6 0x393211ec0730716 0x38424a431589fa)) (q (w 0xef60998554864f 0x4842a38509064d 0x113c26a84fd0f6a 0x1afc16782f8864f) (w 0x1a145e382030c8e 0xf7e38b86fd0c7e 0x1ed4227889f0929 0x123601687c08843))) (q (q (w 0x108622788ab0842 0x3a1419384391af9 0x1ed2193c421019e 0x108406783271876) (w 0x6e00d89f2864f 0x108623987a309a5 0x48407380cf13a9 0x3932204c3270812)) (q (w 0xc9c336851f0a4a 0xcca193c4090f6a 0x127c19341d983b2 0x10266cd87c0864f) (w 0x246a28fc5271129 0x84c49145258dee 0x154e325868f19a2 0x1a3a2abc8c71ab5)))) (q (q (q (w 0x13dc18a459f85e6 0xdbc2a78b3e862b 0x2ab402387e28c8f 0xfe420c46f78ac2) (w 0xaa40f3840687f3 0x101e014836283cf 0x118c23083e11bf5 0x1fec00487dc8833)) (q (w 0x1bf61c88dd68df7 0x244a3d1c5651811 0x38fc0e987e388b2 0x1a9a44acb7d16f6) (w 0x1a9e126826d04fa 0x1cfc12685d51129 0x1e8c2b286fd1d92 0x2894109828a912b))) (q (q (w 0x29fc00f42138312 0x15942d488ab8826 0x9ec13648c788b2 0x7a154c24d0552) (w 0x161c2c283ef16fa 0x2fc42d826307df 0x115c22986250aca 0x169a22cc459017a)) (q (w 0x2e422c82a9118e 0x22ac2d340b98aca 0x2e431786550b52 0xfba154c565049a) (w 0x1a9c05a885b04ce 0xabc32a82b10552 0x159405c862f0566 0xb443e440b9849a))))) (q (q (q (q (w 0x62460481d28553 0x32da157c0b90aca 0x84c14381d304ce 0xabc05c824d016a) (w 0x7cc13842138aca 0x84c74e81650b0a 0x9342b280b9055e 0x7ce2b286fc8173)) (q (w 0x7cc39a82750e95 0x336a109c28f0172 0x1d2c3a2874f019e 0x3bc42d8ec90e6a) (w 0x9342b2830b051a 0x1dfc3a740ef8172 0x1bf4764874e84eb 0xabe05c85650efe))) (q (q (w 0x144c16786370d7d 0xbd417b86630a1a 0x4b454484e51762 0x200c3e587e1102a) (w 0x3bc31f82af1036 0x1bf47648744855f 0xabe05c8565055e 0x24ac0e98de3017d)) (q (w 0x4f4724824d17a2 0x3b2410940bf8aca 0x20ba05fc565017e 0x204441087d9188a) (w 0x3bc15780bf10b2 0x62c764835681df 0x2e42b285a70b4a 0x38f2109c5ef027b)))) (q (q (q (w 0x1a0403d84d50a12 0x180407783af12d6 0x1cfc2c1863f0b8e 0x302c1ab83550e8a) (w 0x179405c856503e6 0x3b2410980bf027a 0x26e41aa40bf8aca 0x62c1ab81670b0e)) (q (w 0x2e42b285a70b4a 0x12a413a40ef817e 0x174c30088950756 0x2a41ab874b0b06) (w 0x1bf4764836d16e6 0x117407785e50bde 0x2fe05c8565017e 0x375a077c0e1167d))) (q (q (w 0x17c400c413d872e 0x1d3a0f9c35506ea 0x174c39f8349081a 0x171c1e383cb16ee) (w 0x7cc2c3858302ce 0x6243d181d312e2 0x2e412685a90b4a 0xe342b280bf027a)) (q (w 0x11544a640b9817e 0x7ce10c8b00817f 0xc144c781651591 0x1e5c05b87988427) (w 0xabe16b87d884eb 0x1eca158c3730b05 0xace3d887bf000e 0xdce40780b7103d))))))))) (q (q (q (q (q (q (q (q (w 0x1f020f7c1ef07e9 0x6c23b4375942e 0x13f4395439788a2 0x94c46d43ef89ee) (w 0x5be110816e881b 0x1afa22cc36d1491 0xcc433281fb07ba 0x1a9e6168b07066a)) (q (w 0x1bf658188c10d35 0x198434483e7123d 0x198c25a863f1212 0x2a2442e84050c7e) (w 0x188c32989828d13 0x293410389608f47 0xa4c674420796d2 0x18546378692912b))) (q (q (w 0x80c5e348ab8c7a 0x13f43f7420390ba 0x13fc76f48c789ee 0x23c62978d1891b7) (w 0x1302336c5290cd9 0xb845dc44c18612 0x246e27e8efc9227 0x16f234cc0c50d31)) (q (w 0x4cc46545bd8ca2 0xbc625182f09197 0x367a109c3090425 0x79c4f5491f806e) (w 0x253621989e89247 0x36121e7c5b9079d 0x16c40a349718396 0x16c657e8602828f)))) (q (q (q (w 0xf7a023c5af008d 0x2bf435343df9702 0x1a9e2d786f68c07 0x1bde42285af1075) (w 0xc0c18288bb0eed 0x2512181c1830636 0x1dde181830d0426 0x44a4c1c43b16d1)) (q (w 0x11841f080e912e6 0xd324dcc8e9088a 0x26e442f800307fe 0x32e475249b98226) (w 0x23a4089835d019e 0x275662c837b0306 0x30a24f4c8dd0fb1 0x7bc73849eb8bae))) (q (q (w 0x3b6c3b741ef8baa 0x10ec309823f016e 0xd744b1858a93e7 0x1e9c4f987d911d2) (w 0x2dc05c87c113aa 0x3aec06789b892c7 0xa6c474846107c2 0x2dc42684450c62)) (q (w 0x9840a185869373 0xd7432a82b70572 0xc1407a844508c6 0x1f044ea85691372) (w 0x175471f84b30172 0x74c1298b7d016e 0x15945bd89630bae 0x22c215bc4451406))))) (q (q (q (q (w 0x194464a48b186d2 0x26e62d9884492c7 0x275605b891f0fb1 0x34c1f080291bf5) (w 0x118423180ed01a2 0x2754222811f19ca 0x27dc42285b30f4e 0xadc2b48007016e)) (q (w 0x23ae18b88ea856f 0x30a24f9c2cf17c1 0x287a4fcc5d70466 0xdec47480e906ba) (w 0x27dc37b41138226 0x27ee15b80b7000e 0x285e41d85b50f4d 0x275619189f713a9))) (q (q (w 0x275450fc9f7142d 0x275615b80b7000e 0xadc00380b7143d 0xdd471b8112856f) (w 0x60c05b845d11ba 0x10ec05b89f70fb2 0x44e15b89d513f6 0x188c4b082050b4d)) (q (w 0x9ee13d868e856f 0xd221bac52f1ca5 0xbc42f583f306d2 0x190425a866287e7) (w 0x27ee05b8806896b 0x75c2ba4a1f902e 0x28961468ee083af 0x1f5c3e481130f95)))) (q (q (q (w 0x292652a8a44945b 0x229629488a51461 0x28c605b80091011 0x2f1a525c3ff1b91) (w 0x74a1fec3fd07f6 0x26ac4728a519c9e 0x2956071828a91cb 0x2946315825314a1)) (q (w 0x2396142825311c9 0x29663d380090f2d 0xde2291c523115d 0x123a1f6c3ab07da) (w 0x13dc611448f943a 0x22ec0d948af88a2 0x1e1614c81610f0a 0xa2245dc12b0edd))) (q (q (w 0x1dc3ba4a1d9cfa 0x279c08988548eeb 0x1a6c6aa8e7694bb 0x34c031802909c6) (w 0x39c076846101a2 0x1fec42688e906ba 0x11f422e84b1088a 0x20bc0908a5d105e)) (q (w 0xf641a648e994ba 0x29de0b181ba94d7 0x20ba473c36911cd 0x11162228a5d129e) (w 0x1a3a3c4c5ef0f11 0x6324a7c6510a6a 0x6822a6c5a30a9a 0x2e40b445a380ce)))))) (q (q (q (q (q (w 0x285c22c8b7300ea 0x29763d385b3108a 0x3a943ae82771869 0x48407380cf1c92) (w 0x5a401c813b098e 0xe2471f84510172 0x22c452e83c1075e 0x11745b9836d08b2)) (q (w 0x16cc42285b5142e 0x2421e0c7a7087e 0x239c71f84550a66 0x35ca2f5c5eb071a) (w 0xfcc41785eb00c6 0xf0440888e91042 0x1e9c2d988450c62 0x114461a43c1942e))) (q (q (w 0x74c71f82530caa 0x11642b28b7b16fa 0x111440885eb9162 0x285c3d385b3108a) (w 0xfcc559882e8cab 0xf043b786551042 0x1e9c50b85b3108a 0x19565098ac88783)) (q (w 0x2daa3aec24d050d 0x60c47f48e98b5e 0x1ecc43887b09427 0x39c20780ec90e3) (w 0x285e1688602881f 0x297601684ed0f81 0x29e62e588ef1a51 0x1d2253dc5110405)))) (q (q (q (w 0x14ec5a44a7d9b1e 0x213c4338124950b 0xee44ae8206824b 0x81e2f789630d22) (w 0x21c2379c6f31549 0x101a433c45d09ca 0x21c6076840f0e16 0x12bc44088670f69)) (q (w 0x2eea433c631094e 0x8e4335488194b6 0x16ec43386328cd7 0xdc403b83b48b77) (w 0x296e03b8bc290cf 0x2442548cd410ea1 0x2a5e3148c570062 0x34a254cc5d719f9))) (q (q (w 0x13641ef8a9d821a 0x21742a383db0602 0x4b45988a7b0a3a 0x452180c5110c7e) (w 0x1c5c3a385110c7e 0x16343d687bb0a3a 0x1f0427484d90c7e 0x4842888547020e)) (q (w 0x95446443df8f86 0x36840c582850d42 0xba43d589a90536 0x308c3db8ed714f2) (w 0x16ec3df87ad0f76 0x219414548c985e6 0x33c06988c90306 0x179424484430c36))))) (q (q (q (q (w 0x2f1c5258dcb05e6 0x41c3e082bb10ba 0x1ec41fb83150a2e 0x23262dd87bf0226) (w 0x1c5c2e482d11a51 0x1edc39787ab1b42 0x2944693868303aa 0x219436b85e503a6)) (q (w 0x1eb43dd862b04a6 0x1f040c188c90c7e 0x110c23946d7820e 0x121c254836f1497) (w 0x3e406780d70ea2 0x179434182f30516 0x1ec43fe85a706f6 0x60c2dd87bf0226))) (q (q (w 0x54c1f085788ffb 0x1b2c2e480230cbe 0x1b7c69580d70ea2 0xbd417b828b01f2) (w 0x26f43d687bb05e6 0x32043d541538c7e 0x1ff42af81530af3 0x99436b8183031e)) (q (w 0x1eac46487b7137a 0x41c3e0863f0b1a 0x54c2b287fc82a7 0x1b5c08387c10c7e) (w 0xba43d841538e5e 0x16ec3df87b50226 0x2c0c46081ec8daf 0x1eb43dd82d1023e)))) (q (q (q (w 0x1eac08387c10f1e 0x54e3da81530dae 0x41c5be856512bd 0x12ac27e83150be2) (w 0x1ed408987b102a6 0x1f0c1ef85bb0f7e 0x139451b89a682a7 0x1ec41ae82f10f6a)) (q (w 0x6a422f42f1864e 0x6a619387b109ca 0x253450788b70065 0x6a60d487b50946) (w 0x128c4a68a0f0065 0xcc2df87b48067 0x2f1c2f285ab0316 0xe3417881a90a12))) (q (q (w 0x12343d983270f62 0x19ea019c7c302a6 0x60c019825501ae 0xcc1c880fe82a7) (w 0x1dc73941a98306 0x54c0d4875102b6 0x1eca0a9c183039a 0x1424248837b0912)) (q (w 0x33c3d18d5b11c6 0xc5c0c1812f0516 0xcc2f7803302a6 0x188c3158a56825f) (w 0x17bc07f85a50316 0xcc2dd83230536 0x81c3da4153825e 0x2304244812d0a12))))))) (q (q (q (q (q (q (w 0x171c6e941a981a6 0x85c59c843f0c1a 0x1a840b789ef0eae 0x1f042f787ad0f76) (w 0xcc2dd87bf0ed6 0x35c2103c12f0f1e 0x5343a8819f04aa 0x6a4103802300d6)) (q (w 0x54c1bd83911a16 0x16d419180330536 0x16ec3df87b30f1e 0x2fc4349412f825e) (w 0x1eaa0a9c6250886 0x4be019812f06ee 0x17bc4b188011c99 0x74c4b08942833f))) (q (q (w 0x17f42b284590353 0x81c3c087b0840f 0x67c1bd87b502a6 0xcc62785ef1bd2) (w 0x1efc3b587c10f66 0x4bc3db85650b76 0x67e5c28032825f 0x67a103c67910f5)) (q (w 0xc7c09780330a76 0xc043da40338066 0x1efc3d687bb0226 0x2d444b5412f8b76) (w 0x2b0c6bd8637185a 0x67e31f812d09ca 0x128c5ce88671521 0x67c3da85290876)))) (q (q (q (w 0x1eb43dd812f0f66 0x16cc3c785af12da 0x1efc01687c10f72 0x394a097c0330b76) (w 0x28ea178c52f13f2 0x2ec452184e50c6e 0x1ed41efc12d0603 0x1f0409787c305e2)) (q (w 0x16cc4b6802d0f1e 0x1efc01987b90f76 0x1eec1ef412f8b76 0x14ec18f8ab10f82) (w 0x117409782b30f86 0x128c53242f18b76 0xbc43da8a150c4a 0xacc07087c3063e))) (q (q (w 0xbc62dd845d025e 0xacc1efc4a30929 0x11663da85bb08ba 0x117e316829b091d) (w 0x2e744e08a5b0ea1 0x115c019848b08be 0x117415984550772 0x128c24c445f8b76)) (q (w 0x1ed4294845908be 0x4bc15980e10646 0x149222cc5bb08ba 0x67c4308b311af6) (w 0x12340968ac30c7e 0x1eb43dd880d033f 0xcc3dc8459025e 0x1eec0cf445f85e2))))) (q (q (q (q (w 0x4bc01987b90f5a 0x21e2097c2f108b2 0xcd42468bb1059e 0xbc43d687bb025e) (w 0x4be22f8459025a 0x4b409786370919 0x34ac680412f88b2 0x27bc17a82f703b6)) (q (w 0xc8c3d687bb0af2 0x34a427084f50c7e 0xcc3dc82d11212 0xc9c3b587c10f66) (w 0x16ec3df812f0f62 0x1eb450b80e4833f 0xc8c01687c1025a 0x2a143d9850b0a1e))) (q (q (w 0x1ed409787b10f86 0x3963da819f14ba 0x4b40728a5d0a8d 0x180c2a540e58f6a) (w 0x116627682d105e3 0xcc2092c11b0249 0x198c092863d0b3e 0x12a468984d505a2)) (q (w 0x19b43d841258f82 0x1ec222fc0e5025e 0x67c3e1812f024a 0x1efc22f876b01ca) (w 0x67c3e1852f0b76 0x114c09d40e581ca 0x10fc03c89fc824b 0x67e4ff889a825f)))) (q (q (q (w 0x2ed43dd8327149d 0x46c2a3854b07f6 0x1d5c01687c109da 0x117e07287ab0262) (w 0x1ecc288819f0f85 0x10742a3850908be 0x1f04276811b0a96 0x67e07287ab005a)) (q (w 0x8dc31e897515d9 0x14443e185991136 0x67c07287ab0a12 0x269c52e802d0f82) (w 0xb4204445f94ba 0x18840238a0a8813 0x2f944498a210542 0x107c38885af0ac2))) (q (q (w 0x198c0f18b2b1752 0x1434289863f12d6 0xa8657c871f09ca 0x1f0c45682070f1d) (w 0x1ec420481210542 0x1eec22f87b3064e 0x1efc01987b90f5a 0x67c07287ab0b76)) (q (w 0x2392016c02d0f82 0xa120cfc30b01c2 0x29da103c4c114a2 0x1cbc3d542a180ee) (w 0x1ee42d9878f01ca 0x10262dd87bf0066 0x14bc74a83150ab1 0x4d421d847d0566)))))) (q (q (q (q (q (w 0x1ed407287ab0812 0x1f0a159c5bb005a 0x1eac01982b3126a 0xace01687b501ca) (w 0x197c15c85c70a85 0xa4c11d84f30cc6 0x1f0431f80330996 0x1eac01687b5006e)) (q (w 0x1ecc19387b101ca 0x177430940338566 0xc3434885f51c9a 0x194c5db85271ca6) (w 0xee415987b31422 0x1eac01987c30b7a 0xb601687b501ca 0x2ca019c12708b1))) (q (q (w 0x2ce11d82e31466 0x2062072c98f0059 0x10ec69142b38ea6 0x13e4280871c862b) (w 0xee6171802c864f 0x1c721f0c3e112f1 0x21a2204c5210a56 0x2334582441f89e6)) (q (w 0x93e14c898f049e 0x93448983051439 0x116e004845b0532 0x116c0be8181049d) (w 0x33141d6424f8012 0x2caa22dc4a9115e 0x152456083db07f2 0x144409080ed00da)))) (q (q (q (w 0x59453a845b105e 0x1e9c1e087fb109a 0x17c47d88590caa 0x1cfc0c5884500a6) (w 0x263c466824d144e 0x2acc3b7445b851a 0x794577813110fe 0x1e9c191845b02da)) (q (w 0x263c1268a270caa 0x39f4543445b851a 0xa344c78a2708b6 0x934512445b849a) (w 0x12260988c1e88bf 0x12a4087448b9cfa 0x1b43b787830262 0xa3439f8e7d0f4e))) (q (q (w 0x1dba087c0630612 0x18c036810f0912 0xf043d38143166e 0x43e102820d030e) (w 0x29b2184c0c31609 0x814106810f0916 0x2cdc036876f00c6 0x61c184826f0286)) (q (w 0x1e9c14683c1049a 0x11f422d81cb08be 0x215414689b6821f 0x2824417410f821e) (w 0x16b41378005007a 0x9340718b4d0612 0x1274417403d9042 0x84c18480050f7a))))) (q (q (q (q (w 0xf457882871282 0x9340878821089e 0x21c201ec7a7051a 0x43e2bb857507c6) (w 0x27ea0c3c4e71021 0x4b45af445b8012 0x6f60de87f688bf 0xeb445b80750db1)) (q (w 0xe3421e84a3141e 0x122e32383b08913 0x3222246c8d30059 0x123e23a847b08a2) (w 0x2042248c7130701 0xb2255c821088a 0xd7441544cb9452 0x137626e8b288a4b))) (q (q (w 0x184c55f83a90131 0xf8c5ee40998476 0x15e627e88bc8a87 0x152a1c5c38b0755) (w 0x2e6c334459f87f6 0x16fe72587848b77 0x31ac16b84ed1231 0x194e24f89ec8c07)) (q (w 0x52c34a83e717d5 0x36bc6a68e1d1a52 0x195601682d70dfe 0x284a33dc28d0059) (w 0x149c72946958526 0x1b66375896e8daf 0x20f2375c2d71a51 0x1d7a38fc7a90f2a)))) (q (q (q (w 0x8dc359475180da 0x1e5c39388068eaf 0x3574401476b8226 0x1e3e10d8e708f0b) (w 0x15aa3d1c7850ed6 0xf1400a80770d2a 0x12ac21d87a306d6 0x1d821b5c037082e)) (q (w 0xb22b5c799162e 0xdae1b586959c8e 0xdac3d1c4fd05d1 0x16f462a801886d7) (w 0xbc51147ab861a 0x12a400c84f708f6 0x1eb6254893106de 0x4d42ad8bed1119))) (q (q (w 0x44c40947b18876 0xa842f147b39046 0xa4c11d8c290eea 0x91c32a45e3806e) (w 0x1e5c32ac02d18d6 0x28a401687850226 0x1ecc0de85e3026a 0x1eac3d684ab0f62)) (q (w 0x14fc011841706d6 0xd74655436b806e 0x19523bac5c70bc7 0x1f743cb86ff0292) (w 0xdc25587850226 0x28a4016872f0f66 0x44c3f94655826a 0xc342de8c550e3a)))))))) (q (q (q (q (q (q (w 0xd5c6d145bd8caa 0x12a400e801f06aa 0x4d42548bec8cab 0xba232ac5bd0caa) (w 0xdac2de865509ee 0x153c1ab83aa8b7b 0x270232ac0e301b6 0x128c06d8a0f0546)) (q (w 0x16f620b85bc8e5f 0x20222bcc4a90af1 0xb23d5c8190226 0x1dac3c247ad8e1a) (w 0x37406b83c68ed7 0x1d5c72885fe8f0b 0x8ec47084c11a36 0xb2260c3c50526))) (q (q (w 0xdc2558a6d0ed6 0x286c30747b1945e 0x34a450385c70a12 0x1ec41a287b30572) (w 0x1ec601b84ab0876 0x8dc0b48e710ed5 0x4d4514802d0f62 0xdc25584c10616)) (q (w 0x16f420b87a30f0a 0x2aec016436b86d6 0x16f616b88688983 0xbe23b5ca011501) (w 0x78413042f98df2 0x1e8e16a8d290f0b 0x1e34386810b14d9 0x38623d8c28d0e1b)))) (q (q (q (w 0x235c5d445bf8b7e 0x2c8c16c82c51442 0x15842d7854b1212 0x18fc3f08819102e) (w 0x2aec289850d0a22 0x48414683030b7e 0x173a181c51102f2 0x2acc1ee84231a0a)) (q (w 0xb644b5854b0847 0x308400286630ad2 0x269c28885130606 0x18fc33c802d0242) (w 0x93c01e430389da 0x2aec01ec8210956 0x2052127c02d0606 0x31451c43039576))) (q (q (w 0x27dc402866306de 0xa34513863f0572 0x1e0c40247b5849a 0x2d413680fd13ee) (w 0x93414687b50e9e 0x5b4483813a8f07 0x233413782b901fa 0xa343a780bd016a)) (q (w 0x2f61268a2500b6 0x158472f86f30aed 0x50c41384f509c2 0x9bc4128a3f1212) (w 0x16b415c898f1d96 0x8c51389f5018a 0x1e0c258845d017a 0x20a43f2828d08fa))))) (q (q (q (q (w 0x16c18280cf0c7e 0x2f6181824d144a 0x2f41708a270b21 0x376c016824d051a) (w 0xdac29f824f105e 0x2fe461240bd805a 0x20c20b6c341121e 0x1b6a127c28d0e1a)) (q (w 0x17b43a086f50b9a 0x19042cb859b0802 0x19943318b090c2a 0x3bdc42c884709da) (w 0x5f43d888510ffe 0x263c18281f7147e 0x93c126828d02e6 0xb8451282e10572))) (q (q (w 0x1ddc68b424f849a 0x2b22181c213051a 0x16fc77b44b18152 0x2e468b45ad928a) (w 0xc0e18185ad0636 0xc2c5788a271329 0x12c418180071046 0xdac127824d051a)) (q (w 0x23ec0b68a408607 0x2f41278303061a 0xb4126828d06d6 0xb8c0598b14817b) (w 0x2f6016828d017a 0x183a127c9c10935 0x10543278667176e 0xe1c13c84930c5e)))) (q (q (q (w 0x46446d842918ce 0x240213cc44f093e 0x9e4402828d9cae 0x9e63cd88250296) (w 0x2052171ca311031 0x2acc3b043038e66 0x4ac087431b8f32 0x1bec3af85610296)) (q (w 0x2405b845b14b2 0x195c17183030636 0x354074410f9cda 0xd8c203800301d3) (w 0x1cdc39d86bb0e12 0xf8c48188ef0ba2 0x52c4158cf91622 0xe1e3cb88070ac2))) (q (q (w 0x2acc3b2814b0519 0x12c627385ba851b 0xa343ce87550256 0x5e47368657070e) (w 0x112435e8c3a870f 0x240423284610056 0x176468383f509aa 0x4621facc33086a)) (q (w 0x10404183f50a0a 0xce407a818d002a 0x38423e81cd02f6 0x2e7c0e940838ca6) (w 0x3b945b08083039b 0xf1421a8f028107 0x4645db85050cce 0x9e219cc64f0c9a)))))) (q (q (q (q (w 0x2d8408786d90106 0x3b945d185671cda 0x20c1c388088107 0x1b6413c86530672) (w 0xdac5b0810f08fa 0x3b947368567017a 0x1412041cba30616 0x1d7a13cc5d90992)) (q (w 0x9e433843398f0e 0x38d433842798ca6 0x46413c8799102e 0x41c7728ba302f6) (w 0x34ea0bdc1cd04ae 0x135408d861312d2 0x2edc04b85db0eae 0x19346f1811916fa))) (q (q (w 0x20c0bd86230c9e 0x20e18580bd06d6 0x17cc0c4862b0211 0x267c40b410996f6) (w 0x359440241198f32 0x1d420bdc79b104a 0x16ec3ce41cd851a 0x73607681cd0f2e)) (q (w 0x11f40bc865302f6 0xdac26a8131021e 0x424736811b017a 0x20c11681d1012e) (w 0x43e5d1830b1dca 0x4645b086530399 0x46c2a3851102f2 0x43c33b85c70e3e)))) (q (q (q (w 0x74404b81091cda 0x3b94041822d1746 0x1bca0bdc0bd0616 0x13ac26d802b16b6) (w 0x30dc2b08b6b09ce 0x1e843c9879f0f3a 0x283439841cd9cda 0x2bfc61c88df1382)) (q (w 0x201c312864d093e 0x116c08c84e70ce6 0x2f40bd81cd0cb6 0x25c0848e6d0236) (w 0x3b94041822d03a2 0x17642e38ba30616 0xdac74b810f0cee 0x25c08480bd1dca))) (q (q (w 0xc2c041822d03a2 0x43c33b85c71746 0x3b40218eb48107 0x20943ce812101ce) (w 0x53a04bc7e9106a 0x158409080470416 0x240c3d087930f3e 0x43c481879a821f)) (q (w 0x7dc15c8e6d012e 0xe3408c40979502 0x41c30585ab0b8e 0x95c04b85f30312) (w 0x4bca81045a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1026920227353051177),(3,66527433515093),(4,139102516093015),(5,262463237818372264577114095620),(7,1148557009845133432),(9,136349576364152),(12,119860593524869),(13,12080816263),(14,119860593524871),(15,119860593524883),(16,657604719426961424),(18,32987496529925),(22,1474612),(25,4612122917074501124161),(26,123709488136328),(27,16980385985),(30,9298122889584891101305),(35,4464575992131244785671),(36,450407795855368232),(37,32988905865221),(44,999908529421893767),(48,140204712763580),(50,144294180267732053650733324581469654499332),(65,1144053406526570617),(66,15905980557),(72,122060220809414),(74,140204712845519),(75,626466576915131096627000844341),(76,76775497444678967762550953),(77,1121527164602957921),(79,127008962699430),(81,8228184702363708260488),(82,53332622876737),(84,139649050722388),(89,1139516820946329777),(91,16979255381),(92,15504023733),(94,12953002036),(95,1139534965237276850),(96,8191322758108934307848),(101,14228553877),(102,563007134804648013),(111,1117010915222388856),(114,106115557081140),(116,1252047976617017350),(119,15503909077),(121,9298023808193461969043),(123,118761216049287),(124,127006345150599),(125,631424986680919950936589779111),(126,106115557138601),(127,140203236311206),(129,563005484933161020),(131,139103724535895),(132,1040435979339817121),(134,59927746158624),(137,123703179010133),(138,13503588686185123004494),(145,1436706559140151340),(146,1031445275242299539),(151,1031441425945141393),(157,1031445275242807444),(158,127008761372807),(159,17114456240),(160,125908511531156),(163,463926289976598566),(169,9408911450314413629510),(170,10773348923201055662084),(171,10773348927599370608644),(181,1121513967375269952),(182,631407757716949871963026022534),(183,68723839148049),(188,876630),(191,140202833805457),(194,139103723774005),(195,1135023662652203101),(200,139103322153165),(207,1031442525121347753),(210,50583239622709),(212,1148542163887702188),(213,9335034403677772824780),(222,16644776003),(223,121508719140917),(224,140203236565207),(226,16711950551),(227,8302021240249244057760),(228,14942254549158349291524),(231,1148519071996018854),(233,12483674284),(235,3984965149814423953453),(236,292768064733552672),(239,1031430429688012936),(243,12819341489),(246,2576128489248662484062457617760260),(247,69219120677191388044361896),(249,311992928832496105195600969769),(250,118209849376915),(256,106114214838408),(257,69827377741871),(259,8449478084953011200150),(264,124809201172684),(265,125907034955957),(266,980486898419796451687397662752),(269,11073986613),(277,123709488251087),(282,69825498669118),(286,8449568166842706763911),(288,8486529200182671515712),(292,1139536605511041077),(293,8302025743848468381841),(295,8191336271657402204310),(300,56631157776391),(301,9335115475618426691620),(306,38387896237737305700835372),(314,1139528367697362984),(317,1148555358832631975),(336,1031425481550143621),(337,1013430327178879126),(339,127008962543780),(340,954868682508107837),(341,8043730788922128744582),(342,1135012671898615963),(343,1135012663509098549),(344,8707894651365021622478),(345,9408979005958091751510),(346,35738154770449),(347,9408970011955728621740),(349,6308945939),(355,35737685041184),(361,1022439175701061830),(365,1013416031379955872),(369,1139537163924217958),(372,123709823819969),(373,138551351550132),(374,1148556456263917743),(375,138551150149807),(376,2535541388632694783153534759567392),(380,1765446242529656878),(382,174830805057599),(383,4501460462632102674469),(384,4612163453319907909664),(385,1139533865389334624),(386,12953575596),(387,140200686117036),(388,9298118379386046562428),(391,495453140528439366),(394,69521536635569527254950057),(395,17114325164),(396,104465953087511),(397,963862688898490454),(398,122608365330542),(400,1022421580360491158),(403,9335065932723589333078),(404,69825632911422),(406,9408965503956914069638),(411,9334921799940307165334),(412,116557896908808),(413,15101255887),(414,8302016736649750872224),(415,1148541614467727558),(417,9335169515514951745656),(420,1013429777355882700),(421,80273342496835),(422,32040223973969267557703684),(424,124804704387204),(426,108311694327940),(427,109411205955716),(428,116008275722372),(429,124804368744580),(433,1459212463857246212),(434,1459221259950268420),(437,15101075577),(441,1139547059529613432),(442,17114603692),(443,17114652865),(444,8412688191693260423366),(448,1468220762757849094),(449,1468229558850871302),(450,6612337908430164117279736797970438),(453,972891882614456455),(458,6509699080),(459,8080646798915438805127),(460,1035945575865442438),(461,9150611947250038251561),(463,129756332138661),(466,8707894651364954243240),(467,990910679572979859),(475,69826370846779),(476,139101174472756),(478,8302034753247350751377),(480,1134999473396588649),(481,15053020595190753755202),(483,112709740839044),(484,6567788570246478528544),(485,113809252466820),(487,4095636594410358423596),(488,120406322233476),(489,1040422781911310423),(490,1139534415481471191),(493,53332622811168),(495,1013431976379170966),(496,68727664648261),(498,3689763192640899457056),(501,15973589168),(502,8412710711890688999622),(503,8302030245798761267240),(505,127008962781399),(508,468430991934496847),(510,69827377635407),(513,38387453479846891496267846),(515,1459212463857246217),(516,9408852910117939150934),(517,8486475169086804394118),(518,105015374389413),(519,1842020080779862048),(523,15101255873),(524,3689731665791421562884),(527,8389304380),(528,41542878107970445643222130851709100166),(529,32946918370207086231781417),(536,1013402285940146216),(546,138546787311701),(556,37782510936674313209126944),(557,1139536058171293783),(559,103910358917182),(565,123154966773793),(568,1139534415682822360),(575,1139536614571810985),(576,4464607518428148318249),(580,8523409194030191902865),(581,8523368657785120669832),(582,9408969986663806828596),(583,66498890031624430348828736),(584,1824005133320118278),(592,16711868629),(594,9335016377178527531072),(597,138552828133500),(600,477437092348731424),(602,68725852823612),(604,69825498636373),(606,6376087637),(607,140204712566957),(608,14429986868),(610,1148557009844871288),(613,12953321524),(614,1017936126030790834),(615,140204712902837),(616,1148544913740849359),(622,32038895664267026686656528),(652,262472306053458114634320543810),(653,311992929976338370547801489474),(654,572024229395554336),(655,1148541614803321047),(657,1013430327178862752),(658,887265758219247657),(671,2040001),(673,490947339595644932),(678,72241804161104485893341351),(679,118210721669252),(680,1013430876934693071),(681,140204712902876),(683,1148555358832640172),(689,4362444817),(691,15436906723),(693,963862688898400288),(694,69822255232231323395088406),(695,1139534415480692820),(697,2147672071),(700,123709353992340),(701,1139548709803647145),(708,896320791397974151),(712,123155436830816),(716,140202632290476),(719,436901396831920160),(720,1031432075196506165),(721,468400752277372935),(728,14610384306913283522592),(733,3911164660521278021664),(734,68725651447861),(736,2040023),(737,8707894651362471149736),(738,626473226450000462390811525308),(743,1639370194458083372),(744,1639378441399271468),(751,562985690569449504),(753,129757740572709),(757,1135034115060047996),(766,140203236565167),(767,1144045712428351662),(769,8389402677),(770,1148557008301646014),(795,563003285440143392),(796,16711876777),(797,869295894830612630),(803,127008023158981),(804,563003284097843253),(809,16980304085),(810,972895730971893892),(812,572010484829118496),(813,9335043350396437700649),(820,3911164657772029132832),(821,12483698833),(822,15101255893),(829,12953526324),(836,314474552821518694062750154812),(842,15101075508),(843,6510272597),(844,1031441425005715589),(845,1787965337157812228),(846,68725651243061),(847,1751958533056086060),(848,1823994134176776196),(849,3318039),(850,1842008532686258180),(851,164714279950016639465063052577125869699076),(852,572024227247915055),(853,3318025),(854,139103590645956),(855,981903479177019525),(856,35737148137504),(857,13758759085),(858,3318029),(859,1819512527936528430),(860,3318031),(861,3186967),(862,3173137230899041058820),(863,262470492037476332793191841836),(864,1148557008570056885),(865,139101174464657),(866,3318043),(867,3911124121526622322720),(868,3219749),(869,3252517),(870,5838733331),(872,3350821),(874,3252519),(875,140202833797292),(877,1769972931565568044),(878,1787960941393371154),(879,1783483730447679532),(880,1117016417612955768),(881,1819512527466643500),(882,1842030525603495980),(883,7896071221203576725568),(885,69827377856565),(886,1004420927289540672),(887,3350833),(888,125906229469332),(891,9298194966416557285481),(893,558512880086581315),(894,14647106643979600658450),(895,8389042212),(896,68727664902209),(897,4362584112),(898,108864805675144),(899,3252549),(900,3318085),(904,3252551),(905,3318087),(907,14942340130748496445506),(908,968379481457655872),(909,14610298737421724516418),(910,981902380337037398),(912,3318097),(913,140200686092433),(914,1040449724577095816),(915,68726255165481),(916,80273342496875),(917,981897982156013608),(918,104465551245351),(919,123709488201875),(920,1026900988382969956),(921,1139533859148005463),(922,954843394345042004),(924,864771401797632064),(927,1134987379439861884),(930,1143994578694602878),(933,963850593599782998),(934,1035908187637710950),(935,1008886589873487968),(936,954842291477225481),(937,140204712976574),(939,13758898349),(941,1148556458747240655),(942,101167217819798),(948,1237089),(949,76472232805458601143574664),(953,7674728292422779461664),(954,125901396811813),(956,631416522428970897253002395718),(957,69218862431772756050681964),(958,140204712960188),(959,572025879535558743),(960,68725987008597),(962,59927410679853),(963,139272),(964,1148554809680838753),(965,122606351818844),(966,1148524020201070752),(967,125907839721525),(970,486445941139087401),(977,69827377405997),(981,8486515701484524347494),(982,140202632290356),(983,2150170653798176453410861072367660),(985,9371959417022582866041),(995,1139534415078260870),(1002,137454121795765),(1007,3837377668281373466665),(1009,1017933924859789459),(1011,262463237818372264577114382342),(1013,125909182619784),(1015,1117012568181407864),(1018,1031448024222597253),(1020,1116972980930379896),(1024,130857253478605),(1030,53330676531248),(1038,1139534415213011140),(1045,463926291520200745),(1051,8191327264456402321558),(1056,3837377666631099293701),(1061,6174711827),(1063,1013428677710028960),(1065,103912238186581),(1069,104465954152598),(1070,69827377741886),(1071,51682885672982),(1073,53332421566496),(1074,130857387319462),(1077,51682885394454),(1078,38387453524891683795820582),(1079,990909030104211589),(1081,123709488226454),(1082,972894631594729605),(1083,4362510386),(1086,1067469668241670228),(1087,1134995625105686592),(1088,8818579599613415014568),(1089,122106193731489567527477280),(1090,977386680309416000),(1091,140204712886460),(1092,1116981226327769152),(1093,140204712960220),(1095,8117432152838212714560),(1096,981900731069595794),(1097,98531513050719486512644174),(1098,106114818891945),(1099,69825498677335),(1100,140203236507820),(1101,140204511576257),(1102,1837514832556367876),(1103,14966300769),(1104,262473816140708872359621541894),(1105,139103590695108),(1106,1013428677844246688),(1107,1148519071995133975),(1108,1040450275608510614),(1109,77077212210552893074104390),(1111,125909182669013),(1112,15504023757),(1113,140204713017532),(1114,140202162405542),(1115,122060287959175),(1116,8486529217774857560160),(1117,1134986279256858657),(1119,139101174309024),(1120,47831507533831),(1121,139103590645948),(1122,1148557008570138820),(1123,9150598491986426708088),(1125,123709823836305),(1126,959370087072440467),(1127,1148557008368713909),(1128,1130504671607119966),(1130,1148519071996018838),(1132,105007722922016),(1133,1139532216055480416),(1134,11140603957),(1135,118761685926023),(1138,1031428780621897878),(1139,1031437027898433672),(1140,544994935452770372),(1141,1148520721666113702),(1142,139104194699472),(1143,468429893160902701),(1144,140202699489376),(1145,9335065933273479381197),(1146,5704810547),(1147,1144045712428294318),(1148,68725986992210),(1149,140200686035079),(1150,3837386693622905561120),(1151,869295894495019144),(1152,50583239565348),(1153,55529364168745),(1154,972885278161862688),(1156,69827377725500),(1157,572025878327337013),(1158,7822068051783042080809),(1159,869299194305093801),(1160,125909249728676),(1162,118761551667336),(1163,68723033915428),(1165,123709958037709),(1166,572010484829143110),(1167,123708011520124),(1168,972894630655205523),(1169,13960208573),(1170,123709353918600),(1171,1116971880478482464),(1172,2150190453584585897409895756611588),(1173,139100905971886),(1174,855785094336970805),(1175,2150190453584401461496005454520324),(1177,140203236565158),(1179,12818817089),(1180,139103590695117),(1181,140202833838225),(1182,130300517498972),(1183,468429892288651341),(1184,101167217688724),(1186,9371981942711529709673),(1187,3837377660034230853670),(1188,563009333223759925),(1189,6644473924),(1191,17114554558),(1192,97311141625888),(1193,68725651284021),(1194,797205857883824160),(1195,572010485164728385),(1196,1071976571437711533),(1197,140204444541154),(1198,15973613741),(1201,140203236532443),(1202,562985691106377760),(1203,7969961829224419688456),(1205,69827377856604),(1208,8412584591307497136297),(1209,3689691127350883926025),(1211,1237024),(1213,17282012711237326575327518455906025508),(1214,103366442524836),(1215,563000535318700068),(1216,69823804956923239918264470),(1217,140203236532400),(1218,2211045118801780238390740591689772),(1219,69218973125743050730143876),(1220,68726725247061),(1221,563007134804615245),(1222,1318920),(1224,68725651431484),(1225,563000536661000252),(1227,1122336),(1228,139103590695076),(1229,46733808017444),(1230,828761849185280148),(1231,544994935318159401),(1232,69825297104947),(1233,4362256392),(1234,53332622876704),(1236,9150449856153273024662),(1237,124807321944214),(1238,140203706245310),(1239,140204712665277),(1240,1013430876934627488),(1241,1126004373065261210),(1242,140204713033918),(1243,16711852216),(1244,9298194909241751183401),(1245,572010485164728352),(1246,563017030409134125),(1247,572010484829044787),(1248,119861197504711),(1249,68725987065921),(1250,122603935899680),(1251,130857723101233),(1252,12396648917279309037584),(1253,137454121820307),(1254,140203706269883),(1255,1040437078246555688),(1256,2040021),(1257,563017030140862524),(1258,1013416027151327317),(1259,68723839246372),(1260,8818579613909079687364),(1261,76169411045734638519992468),(1262,130300517253180),(1263,1013431975908450337),(1264,2039989),(1265,16711950520),(1266,1031448573777354885),(1267,2040033),(1268,1135012670354718773),(1269,125909182316717),(1271,8389140528),(1272,8449626720783949602938),(1273,68723839180817),(1275,8389320789),(1280,936844940499099784),(1281,8389304402),(1282,127008962560166),(1287,118761685827731),(1292,10256777037091996581897),(1295,1139536064413335652),(1296,314470321470415540720478142508),(1297,123709555245192),(1298,869294245831606438),(1299,846777897163571333),(1301,69827377766487),(1302,9150598488138068787264),(1303,15369609392),(1305,139103590424753),(1306,69823804758733514997424190),(1310,1135030266232520913),(1312,1148524020201046182),(1314,139105000005820),(1315,123709823770784),(1316,9335115476716328812708),(1317,990910679573102675),(1318,140204511650014),(1321,1040432680938946695),(1322,968378385436033159),(1324,6198664521646495924264),(1325,972891882480017541),(1327,101167217893526),(1328,9335183005970720981142),(1329,495453140528439334),(1330,9408852906269715611798),(1331,101167016493119),(1332,1148519072197345430),(1333,32040223973970916959363076),(1334,140200686035094),(1335,1071978770998018193),(1336,1148557005885472949),(1337,140203706032305),(1340,4686036001857030864941),(1341,572025878663061551),(1342,13540410107939457957927),(1343,15369781453),(1344,139101174472878),(1345,140203706007731),(1346,17114521813),(1348,69827377872958),(1349,1040455223477338247),(1350,140202632265900),(1351,1135033556780195901),(1353,140202632134828),(1354,53330676514864),(1355,69218862436280206116585609),(1356,125908041441425),(1357,15053034108739421585474),(1358,4686035980413802225696),(1360,9335174024613210783912),(1361,16711950549),(1363,140204712845493),(1364,6510256196),(1367,46733808074805),(1368,140204712902846),(1369,6509895697),(1370,16710795328),(1372,118210453504178),(1374,68726724984883),(1376,69825498669088),(1378,140204712845502),(1381,121502545199136),(1382,468430992873914404),(1385,140204712845505),(1388,468429889805295621),(1390,121504558489687),(1391,35738289135648),(1393,1117015317564457080),(1394,1139547059596730488),(1395,981897982156210240),(1397,14831755346),(1400,106115624247446),(1401,68725651152941),(1402,139103322087600),(1405,16912310332),(1406,8389484636),(1407,120960709206164),(1408,4649056922773817245740),(1409,2751725573),(1411,68725651284027),(1412,8389361723),(1413,69827176046639),(1414,68725986992195),(1416,486445391383175204),(1417,571992889958408224),(1418,106115490029744),(1419,2751725585),(1420,103366241058964),(1421,7969961822620572418080),(1422,17114833118),(1423,74961592143371466978656376),(1429,32039854998555396720312336),(1430,122060220833942),(1432,572025876515348512),(1434,1148548762098712766),(1436,14905446628855839596585),(1437,1117009263874285661),(1438,108312969494662),(1439,127008023158934),(1441,32038858743756181790359570),(1443,69825297129531),(1445,21103644601263457654040081686669410348),(1446,1135025313731870844),(1448,269902968788186869195566759980),(1449,32040260876468462655946756),(1450,1035953266741813289),(1451,98531217857769513719308294),(1452,1148547662855405744),(1453,3837386691975785865248),(1454,9335169512210174845021),(1456,106115624304785),(1459,2751725575),(1460,140203236393136),(1461,486445941273698372),(1463,1148524020469465257),(1465,127008962683044),(1466,118210252128422),(1468,50583239319571),(1469,15503999151),(1470,15503999183),(1471,4575283464424686755886),(1476,130857722839185),(1477,1139547610292125864),(1478,1319612968828518444),(1479,140203236540631),(1481,136354073288824),(1482,17114456236),(1483,138553499295951),(1486,15101255815),(1489,139103590424764),(1490,1148548762367148230),(1492,119688342092277903713206338),(1493,15503843494),(1496,563003286044188704),(1499,12953534641),(1502,68723839320096),(1503,8117526774614909689990),(1504,118211795656837),(1507,69827377872990),(1508,140202162454709),(1509,88859885128367218314510342),(1510,140204712829133),(1513,544992186539229222),(1516,14227832899),(1523,5172564151737207253092909745405990),(1524,563017030878896181),(1526,123709555335328),(1527,1035950524204638342),(1529,105564390883361),(1530,139105000005852),(1532,140203236270257),(1533,121508719468666),(1534,125907236061293),(1536,544996034964398118),(1537,130304812490844),(1538,125908511531215),(1540,125909249466541),(1542,129757876101316),(1543,2515276312909971341079932716826660),(1544,972895731307823254),(1546,127008962560135),(1547,139101174407337),(1548,16711868600),(1549,1148539963119648940),(1550,869299194305118383),(1552,76773910803985302521897000),(1554,1035925232349929606),(1556,15839535280),(1557,563003285842878496),(1558,563000535318634528),(1560,123709958054048),(1561,696387),(1562,1126026915805282482),(1563,544994935452770340),(1564,990910679573217413),(1565,794646),(1566,69827377668161),(1567,6510313552),(1568,6510092310),(1569,69827377725505),(1571,140202632265903),(1572,123709958095063),(1574,15839125671),(1575,140203236540623),(1576,544991084745760809),(1577,69825498636355),(1578,140202833731774),(1579,8449559153044570308740),(1581,1031443076219551892),(1582,1040455223477985413),(1584,9335065929424920166576),(1585,1736771),(1588,123153825849411),(1589,8389042226),(1590,436884902143926289),(1592,1148541614534819985),(1593,999917878962176135),(1597,17114808545),(1598,139102651064525),(1600,8389140542),(1602,140202833797280),(1603,129756332302505),(1605,9408852908468806017232),(1607,139103590383803),(1608,1013428677374501024),(1609,1071986467646464175),(1611,140201759989950),(1613,69827377520690),(1615,130857387614374),(1617,563003285440045109),(1618,6510329941),(1620,17114832991),(1623,53330676531260),(1625,999919528296767638),(1626,1139536614303375508),(1628,125907236135081),(1629,104464745938995),(1630,563003285440069692),(1631,906210194384796718875747663942),(1632,752158319288533062),(1633,959366236768223379),(1635,122601385541654),(1636,1040424431178752087),(1637,1139548160517439581),(1638,140204713033900),(1639,140204712927439),(1641,4027015221),(1642,4362559541),(1646,30226281806182569916547076),(1647,123314344747336099095494722),(1650,532502),(1651,105007723020320),(1653,121504558719036),(1655,17114652897),(1656,572010484829126673),(1657,17114833103),(1658,101166815166614),(1660,468430988847120391),(1661,2039977),(1664,2576168108166656024956687278940204),(1665,1126026365982359730),(1669,5839044627),(1672,3557064723),(1673,123709958095061),(1678,10773348927599706152964),(1679,1134986277444886544),(1680,110016824845891427021455428),(1683,69826371084375),(1684,69827377856572),(1685,2576128491667288936085707345477676),(1686,1022438075987951764),(1687,8412679160296561352741),(1690,130855843766437),(1692,32038674249289998237229062),(1693,1008926177124515936),(1695,262474421489161483201370275844),(1696,122060287959187),(1697,139103590547632),(1698,139103590686896),(1699,55528894382121),(1700,828759099802173573),(1704,1144037459110846549),(1706,119687567288493311217205314),(1708,68725181481013),(1709,1148555359906676908),(1710,8389304373),(1711,8117526774614708363397),(1712,1022421581635739802),(1714,454914145603985449),(1715,21104030009139818081447655068085469228),(1717,454896551270432809),(1722,8389402704),(1723,8486371573100229017768),(1724,68723436593188),(1725,572024229798355023),(1727,32947139744644019507281964),(1729,122105418783588687511167017),(1731,3837377684775725506565),(1732,4464575992130506661895),(1734,69826370871355),(1736,27808467073959402814881796),(1738,1842020080779714564),(1739,68726724976693),(1741,8389402718),(1744,14905541226988472623148),(1745,123709555261636),(1746,554003234286264358),(1747,468430992672546863),(1750,53332018733109),(1751,5838807047),(1754,17114833121),(1755,468412297619251205),(1757,140204712755296),(1760,906210194384828244073138995238),(1761,441403896880578610),(1762,51130847756321),(1763,76472860120867794385805481),(1765,572025877991931983),(1766,8449626720235536687237),(1768,17114833127),(1769,68726725025851),(1772,62568921720526574835605640),(1777,139105067131052),(1780,140203236565190),(1783,76473265944723366846775390),(1786,7084364967106554347584),(1787,9297974255951700541564),(1790,1148515773058433174),(1791,436899746557763616),(1792,722988418703555085364703068164),(1794,563009883046584356),(1795,139103590449316),(1797,1139531116745236676),(1798,105561505751093),(1801,4362510372),(1802,55529699713065),(1804,125906699329705),(1805,149741855825782718108185127149784916967428),(1806,3557138473),(1807,140204511649982),(1808,4058752127206894723113),(1810,110016861721360227189096492),(1812,2662693),(1813,1319609671501783044),(1820,104465954029703),(1821,69827377356839),(1823,1135026966690889852),(1825,140200082030758),(1828,1564844),(1833,17114579116),(1836,1148557008100360373),(1838,563000534983155748),(1840,14905446628856040955950),(1842,76170812890164860013027398),(1843,1139548159443640494),(1845,9408956501705730130040),(1847,12483698857),(1848,15369609380),(1853,382838957232398341),(1854,138548599619708),(1860,1071983718196207782),(1863,88255274473445787856863236),(1864,262473513614020486333089488900),(1866,17114456257),(1869,116011228922022),(1871,1842020080779788305),(1872,8486511172590022500448),(1874,127005137092758),(1878,797194311400980488),(1879,140204712779966),(1883,136902083346496),(1884,123709823844559),(1886,140204712976577),(1888,4362412049),(1889,15503843504),(1890,13892976815),(1892,125909249466501),(1895,7121280983148990349448),(1898,3689713644246086500356),(1900,140204712665257),(1901,335889),(1902,125353990062121),(1905,9150611947249702707241),(1907,139102986346670),(1912,2150158270771006118239079124811820),(1917,98966181159044),(1926,38387305919405099762327593),(1928,2150158271677774314969486728437766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755963 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25a087c45b102d 0x25e05e808306d6 0x2dc19c875104e9 0x3b6c3b041198012) (w 0x4640bdc799029f 0x184c315843f16ea 0x25c2e985c3189a 0xb9418580bd04ae)) (q (w 0x25e0418a81045a 0x67c06b83d10355 0x28bc04c8efb196a 0x4246a480730ba6) (w 0x5f47678ec512e2 0x25c14988bf066e 0x20c54082dd045a 0x20e18580bd04ae))) (q (q (w 0x30dc56683e3080d 0x2662748d66812f 0x220a084c6db05f1 0x4663508b131cc2) (w 0x18cc2f584a70955 0x2e467d83a48313 0x1f8c00f419f8aca 0x7341b88354839b)) (q (w 0x67c2eb85d503a6 0x159404d85f116f6 0x305402e83c8833f 0x4b4165819f0316) (w 0x2fa20cfc0b9005a 0x171c05481cd8c7e 0x256c0cf8c0d054e 0x2e40168ca30aca)))) (q (q (q (w 0x16140a18916833f 0x90c12981d30bae 0xb42b28b7b033e 0x62631981890172) (w 0x2e40c48cfb1541 0x67e3bf87ca8313 0xe3422a827d092d 0x67c2538c19013e)) (q (w 0x2a8445887d915ce 0x14fc2f887db19f6 0x26c2f280b912b6 0x2fa204dc1890aca) (w 0x279c41741898c32 0x74605b8814833f 0x20c2105c0b91541 0x12bc01687cd039a))) (q (q (w 0x14fc05c8c0d0b8e 0x82c0cf856512b6 0x20141658aae839b 0x7341ae84af0f9a) (w 0x14fc05c802d095a 0x26c319820b033e 0x62412e409b99f6 0x73606e8a528313)) (q (w 0x2092002c0050059 0x9e604d820b9c2a 0x9e613c853f0f99 0x9e613c8cfb0f35) (w 0x9e4146c9e10059 0xb2c481427993ce 0xcc417b88a0854f 0x328c3c087ca85bb))))) (q (q (q (q (w 0xbe618f878885cb 0x200c0b5812d0961 0x12ac0838179102e 0x9e404d89d1094e) (w 0x26e31a863313c2 0x328c083c9d11005 0x26c31a827902d6 0x18cc25389e1005a)) (q (w 0xcde17c827882d7 0x9e404d8a2b02d5 0x9e417c87da82d7 0xce64e8881285f3) (w 0x26c4f0802d1946 0x18d414a816b05f2 0x1204dc33704f2 0x1954454416b9946))) (q (q (w 0xa5625a845884f3 0xbe612880c304e1 0x2b9a0e8c1d11009 0x1e9a19bc433084e) (w 0xe963c8838785a2 0x21a1e4c2d10f95 0x21e05380a103d2 0x2863e480b70f95)) (q (w 0x34ea053c1210961 0x14a440b41e98a66 0x101e26a893a87eb 0x193427d842108e9) (w 0x109e553802c8843 0x1caa219c2c51441 0x10c4291884f17da 0x1641cc44558646)))) (q (q (q (w 0x594170826a80b3 0x116e31e893c88b3 0x2b4c3cc800904e9 0x1e9a13ac53f0f4a) (w 0x1eb2253c27509da 0x289c01644b18c06 0x142425887a689b7 0x129c090854704ea)) (q (w 0x11de312847684eb 0xfba13ac2750f51 0x12a42ad855d0a56 0x44c6428798894f) (w 0x10c421d84a70f2e 0xc8c3d482750f36 0x115213ac53f0f4a 0x1e644ea87970952))) (q (q (w 0x10c620b853f0f4a 0x2aa42738dff0d8d 0x180c3cd44a78f42 0x1e9405e84310963) (w 0x20c3d344318a7e 0x1e9413a86790862 0x62c74444318a7e 0x1e6207cc39101f2)) (q (w 0xb2275c797000e 0x2a746d045059842 0x157632b83a48a67 0x1a322d6c43911e5) (w 0x394a2dfc5f71926 0x13b434e45c38a76 0x94401645cd8596 0xb1c778825c84a3)))))) (q (q (q (q (q (w 0x176e198833503f6 0x202a2f5c31f129d 0xb1a2f6c84d0012 0x99c0dc45f3823e) (w 0x5640164635836a 0x9ae135802c82b3 0xb2137c26f0059 0x9b4016465590b6)) (q (w 0xa46148802c84db 0xb2170c2e10059 0x9cc016427184e2 0x31e12b80c684e7) (w 0xb2061c0c30059 0x99c01640c5818a 0xa6614c802c84cf 0xb20afc15f0059))) (q (q (w 0x934016428f851e 0xb7e16f802c849b 0xb20b0c1610059 0x59c016416582ca) (w 0xa6e12b829a82cf 0x5c20b4c25702d1 0x95c175417184ae 0x98e131802c85d7)) (q (w 0xb2134c2690059 0x25f401642e785ce 0x1b664a0802c8ccf 0xb2379ca6d0059) (w 0x276c01646f5933a 0x1c7e495802c8e1b 0xb239dca710059 0x297c016474194d2)))) (q (q (q (w 0xbbe12b82ee8ea3 0xb23b2caf10059 0x12fc01644cf899e 0x1dde58a802c897f) (w 0xb23c1cb190059 0x1e34016478990ea 0x1e7e5e4802c8f1b 0x315a3d8ccc30059)) (q (w 0x2f0401647b584ae 0x1bc6378802c8f6f 0x32a3dccbbf0059 0x35dc01640cb84ae) (w 0x1ef66af802c8f77 0xb23dfca610059 0x37d401647c19bee 0x1f8e72c802c8f87))) (q (q (w 0xb207ec0fd0059 0x386401641df83be 0x1ff66e3802c8fe7 0xb2262c4c50059) (w 0x1b04016485b9d92 0x2186487802c8d83 0xb2433cc170059 0x1a6401648699dce)) (q (w 0xb6e16d802c8d33 0x3bea438ce670059 0xe9c016487584ae 0x1f563ea802c874f) (w 0xb243cc9210059 0x23ec016487b919a 0x2236467802c9107 0xb205cc0b90059))))) (q (q (q (q (w 0x95c0f742138426 0x22a6604802c83df 0x6a1cbc257072d 0x2894016401b84ae) (w 0x1d763ae802c915b 0xb245ec257152d 0xbe4016403d807a 0x21be437802c85f3)) (q (w 0xb2184c3090059 0x5b401640b38166 0x95e12b898682db 0xb222cc4590059) (w 0x9c4cd402d8c6a 0x26c40440298052 0x39ec1304635901e 0x146625e8518917f))) (q (q (w 0x35e06e80d70e95 0x16aa464c61b0b2d 0x17ec311862901f6 0x3ee1c9853709a2) (w 0xe4e31a80b71031 0x1fba29bc2b904e1 0x1a6a2d5c4c307d2 0xbd436f88c10d9a)) (q (w 0x32bc3588b131606 0xf6c5a54635824e 0x1b343fb86fc919b 0x234e2978d12919f) (w 0x6246bc2d70d39 0x1fd40188e710546 0x14044e047f58946 0x232c3af48e189f2)))) (q (q (q (w 0x238e484816f09aa 0x1a2a0ebc1db03ad 0x129247dc6510a62 0x240e23e8733006e) (w 0x2044417866d1041 0x1f2433684a4920f 0x194c402490f806e 0x241e483890f102a)) (q (w 0x20ba487c91f0781 0x240c3ec891386d6 0x2dc2224903920e 0x2ae431683de888b) (w 0x241e29480e10526 0xf7e255852907bd 0x1dbc231835d0911 0x15c0d0818d00da))) (q (q (w 0xf7c31684430516 0x45c48789070f4e 0x1f6443f80e10a52 0x15e22e84ab105e) (w 0x240c02b86790105 0xa2c52d818c87bf 0xcdc155838d0c5a 0x32cc24c849506b2)) (q (w 0x128c5ce88731a82 0x2843e6852901c2 0x240c22e805707be 0x7dc17b81fb03fe) (w 0x2e4002405785e6 0x13f427b8ae683ef 0x1cf416b85d0866f 0x251c6db80450d4a))))))) (q (q (q (q (q (q (w 0x23bc12387e10346 0x18742bb83e304c2 0x267c2da814b1a8e 0x8ec5b740458f32) (w 0x122628e86be87bf 0x162a28ec0670345 0x1df440b457782c2 0x208415c877c8ba3)) (q (w 0x3924144462d8792 0x240e301882091df 0x2a0448149078efa 0x112483c907121f) (w 0x205c53180ed032a 0x243c1a2811b120e 0x17bc40c87bb0b66 0x1163cc830d0bca))) (q (q (w 0x65618686030f75 0x20840ca860303ed 0x1e641868045136a 0x11411f814e808b) (w 0x2052022c799102a 0xdac0228c47113e 0x17dc6668821061a 0x1f2c1b580450396)) (q (w 0x17dc5418894808b 0x1141ef80fd121e 0x1f2c1b5830d102a 0x11429f881e808b) (w 0x4d416d40458f96 0x53e16487ca81fb 0xe942a3850f0529 0x1620cac7990f36)))) (q (q (q (w 0xac202cc54b0236 0xa5628382110ba6 0x1d8a158c7870edd 0x180c15842db8f0e) (w 0xa5427d82db00c6 0xfa421d843f0852 0xdb41d883ab00c6 0xa8443a82068563)) (q (w 0xdb465c8293060a 0x382c14a42078476 0xb6e602836d18fa 0x13541b681211209) (w 0x1e1e27f830287bf 0x2e5c1cc821b16e5 0xf7c3c382b1105e 0x316c017807a8f0f))) (q (q (w 0xc542ad88bd026e 0x1fac21d836d17de 0xc400f835680f7 0x4de2b28b7316fa) (w 0x18c21d898d0ab5 0x156c04e8610862b 0x4dc5f78314813b 0x1e1c3f588af09fa)) (q (w 0x22f462d41378562 0xc561b68077005e 0x141a3c3c1ad02d1 0x2cb43c7c4c30f1e) (w 0x20bc0a0831510ea 0xf7c09b866d05b6 0x50405a8b2c862b 0x23ec3758830912b))))) (q (q (q (q (w 0xe42c585c70c02 0x28f4261889507a2 0xb6c4178315076a 0xf7c09b81410cda) (w 0x1bac42b413786da 0x180425088fb10aa 0x1abc1da858b0b8e 0x5041b6802f0072)) (q (w 0xc5443a8494862b 0x1e3a0a0c44f0282 0x18cc42a866d05b6 0x4dc33682db0282) (w 0xf1445883988283 0xc5610d885485b7 0x1e1c30643c5826e 0xe4209840b1a6a))) (q (q (w 0x174c1a181851726 0xdb41e28e0b196a 0x50409b881f0562 0x47c4aa8610878b) (w 0x2e5c209807b0fae 0x102c1cc88550742 0xdb41e28b731c0e 0x27440a081370562)) (q (w 0x29fc3f5850680f7 0x32d412b862900e6 0x5400d839718b6 0x31a03dc36d00f6) (w 0x11ec31484531b9a 0x1ee1b6807b08e6 0x1ed41ac84290479 0x4de1b684531122)))) (q (q (q (w 0x50600e84290715 0xeac239843b0529 0xd5c1e383cb06b2 0x8f61b6807b10f2) (w 0x5060a0843501ed 0x95e42d86290f11 0x95c1b681410479 0x3b6c3cd414180f6)) (q (w 0x107402c823d8ec6 0x132426a88af079a 0x31cc2b280f7087e 0x130c43c825707a2) (w 0x11441b6807b08e6 0x181c01640598282 0x15402f80590aee 0x21e412b83d101ee))) (q (q (w 0x1ec0a0845118b6 0x46c088405586da 0x18c028804f01da 0x132426180550762) (w 0x5041e8845108e6 0xdb403d887904ae 0x1db455987a4809f 0x30fc11e4055905a)) (q (w 0x10fc027891102c2 0x11cc26a80f7083a 0x504457845107a2 0xdb403d887904ae) (w 0x13b458b87a6809f 0x107461f81211a3e 0x2418d4059887e 0x10fc027849f00b2)))))) (q (q (q (q (q (w 0x16410d816080b3 0x3de1b685a080f7 0x181c0dd8603051d 0x1641d4807b0b16) (w 0xa5203dc04f06da 0x4ac3b0411189f6 0x74a0a0c8bb0012 0xc5c26980f5188e)) (q (w 0x144442c865101eb 0x142423f88211c7e 0x10742a5854909aa 0x16465c8429086a) (w 0x10fc03d814106da 0x224202cc04f093e 0x1d3a03dc45308a2 0x8ec47f82a10302))) (q (q (w 0x1f3210dc5a10f9a 0xdb42d0821b0526 0x164181882f0752 0x127c21a842900f6) (w 0x6ea10dc04f0952 0x5842bb8607051e 0x13c1d4836d0436 0x16421f823c8437)) (q (w 0x12a421a842900f6 0xa4c0dd423d809e 0x1f3411d86ff0286 0x13c254836d0b42) (w 0xbe42e3877a84af 0x95c0b085770186 0x127c181882f06da 0x16411e821b0752)))) (q (q (q (w 0x12a421a842900f6 0x2ff43304059809e 0x31ac37f86190286 0xc0c417836d05ae) (w 0x86e02784a9093e 0x1f34016821713dd 0x1cc1d781df00be 0x4ec3de80c30e9e)) (q (w 0xb602784a906da 0x11bc02fc5370cc9 0x20bc02c802d09aa 0x13c254849f0606) (w 0x18ac1b685770b8e 0xb610d81611222 0x17d41d784111ab5 0x8f611d8a2e83bf))) (q (q (w 0x29fc4f2813702c1 0xb431484511222 0x14c028828a805b 0x24c0e94053875e) (w 0x17d429e841b139a 0x194453f8d3a8127 0x3ab430642578c46 0x23c473885d50286)) (q (w 0x33c4d142958d26 0xa542fb854d0516 0x18c1d1809304ae 0x13c254879b06da) (w 0x95e18b824d0172 0x27c202ec05d0b11 0x54c34987b90c46 0xe645f785f51156))))) (q (q (q (q (w 0x95c1d7837b00ba 0xc5c4138ea10f9a 0xdb405c80bd049a 0xc0c417881500b2) (w 0x13c254802d093e 0x5942c541538436 0x86c0a982578bae 0x171c380415386da)) (q (w 0x1f34181882f0c7e 0x127c0a98831017a 0x54e10d804f0952 0x8242c8854d1351) (w 0x162c304861302ce 0x2e405e8e4902a6 0x95c0168059095a 0x13c254836d0436))) (q (q (w 0x53e643814e805b 0x222c30484150221 0xdb42e98bcd118a 0x2cd2088c04f0952) (w 0x114409b41538a7a 0x155c17589b2826f 0x194426184c90b32 0x27742c5421b862e)) (q (w 0x50c0a78260852b 0xdb42e98e070012 0x53e02c804f093e 0x6b411488f7075d) (w 0xc820d6c6130c12 0x162c0d683170ed2 0x32e402c8583181a 0x141a0d6c02d06da)))) (q (q (q (w 0x90c12f42a1898e 0x50c150857d0c5e 0x53c0d685d508ce 0x1f62158c04f0952) (w 0x24a175c82112ae 0x86c10881df0746 0x180c42c41df8c46 0x240c09085470a22)) (q (w 0x244426a849f03be 0x53c0d685d50562 0x164027836d1972 0x14f46ad414f805a) (w 0x216410d82110bea 0x127c301882115ba 0x24442c585d70c46 0xb41b68e711c0e))) (q (q (w 0x12a45cb41ad809e 0x9fc4c041df809e 0x15941e98c3504ee 0x641cc84c71206) (w 0xb422e80a903be 0xc41d782db08ce 0x13c24f805906da 0x53c0d68169002a)) (q (w 0x642088e5283bf 0xebc16d81df0436 0xdb40b480150062 0x6b40278059093e) (w 0x2e5c2ff414f829e 0x53c2eb839e83bf 0x12920a7c1ad00b2 0x53c08880831c26)))))))) (q (q (q (q (q (q (q (w 0x164027849f08ba 0x77a0a7c1ad0286 0x171c30986090412 0x135417584d512d6) (w 0x162c6018782835b 0x13540d680a910b2 0x6742f289c6835b 0x39244d481730b2e)) (q (w 0x1e642af85b301ae 0xb8c2c1814302ce 0x6b42e98e070012 0x117405c80bd0de2) (w 0x16425484ad093e 0x95c027846f005a 0x16c20d6c36d029e 0x165c44981750e22))) (q (q (w 0x5d62af8b350bca 0x5d42c1845b0fa9 0x152c2a383fb0a12 0x208440c85b3025a) (w 0x5d605c8799008a 0x141a0efc2a10fa9 0x95c18b84a9129e 0x53c0d680590222)) (q (w 0x9de2ea836d009e 0x366c28487731155 0x1e443e885b30242 0x199432f82d104ff) (w 0x142c5a842a189aa 0x151c61683fb07ba 0x135457e812d0a96 0x152c5ad84228563)))) (q (q (q (w 0x16cc33181e30242 0xac43c887d104fe 0x9fe2af84d50542 0x39f428487730ef1) (w 0x1f64422812d0a8e 0x157c0b3827f0782 0x5d413b85830b16 0xc5c23384d50ad2)) (q (w 0x127c05c836d04ae 0x2f40de846f0de2 0x6b4088802d029e 0x53e02784ad00b2) (w 0x37620bac6030059 0xa6c108823f0262 0x2acc4d5894f0ede 0x12b40b487a71222))) (q (q (w 0x39f418f802d009e 0x223a0d6c0590222 0x63c47282930092 0x19e40a78569035a) (w 0x1640888e7d063e 0x6b602783a302ea 0x3d6328853501e9 0x5d40d680931c7d)) (q (w 0x11a407a80590222 0xd42049c14f009e 0x39c40f78321016a 0x1641b6809314fe) (w 0x2cd2049c31f029e 0xebc00c8bef0bea 0xbc5b98e711222 0x3d404980150072))))) (q (q (q (q (w 0x53c02c849f06da 0x24e18f804f08d2 0xdb42eb839f0b15 0x168441040f580b2) (w 0x127c1b68093008a 0x3d402c8111009e 0x14e02e80528127 0x97a07ac3950041)) (q (w 0x240c1bd8175937e 0x6bc0d388ee835b 0x16405a81ad075e 0x174c0a1804f093e) (w 0xb422e80930152 0xdb42c185d702d2 0x3d20d3c9110072 0xd5c1d7812f00c6))) (q (q (w 0x5a40168059034e 0xe41b685830bae 0x8043e540f59222 0xdec0ba882101ee) (w 0x3d40c08073075e 0x2a42e985d702d2 0x24442c181430072 0xb402c836d08ba)) (q (w 0x3d6027849f0126 0x127c016825b1205 0x15f40a78143009e 0xc840b440f781ea) (w 0x179417980cf1a6a 0x1444340868510d6 0x16412f861901ee 0x2a401c814301ea)))) (q (q (q (w 0xe6016845d0126 0x19641ed8f110a91 0xaec0908ac101da 0x392402940f78a22) (w 0x3da0b4c35b025f 0x2164422851104b2 0x6f43018821109a 0x3d42b280391c0e)) (q (w 0x12b424f836d0126 0x1b9201cc02d009e 0xb541e180991c42 0x34a42d984d909d2) (w 0x20643cc8d9712d6 0x6f448e881b1042 0x2fbc2098d5b0152 0x5401883af06f6))) (q (q (w 0x174c2eb83f716fa 0x1ec09b81630b8e 0x160c53f86250886 0xe4696813b1222) (w 0x12b424f836d08ba 0x53c0168059009e 0x114c0978358802b 0x164696813b10b6)) (q (w 0x9341b68257029e 0x1da432a4039802a 0xdb412b82671c92 0x1ee00a802d0072) (w 0x31403d81691221 0x95c12680390186 0x561b68059002a 0x18ac1b68257025d)))))) (q (q (q (q (q (w 0x4c3d840399222 0x195c3fc82f9055a 0x164062805e80b3 0x162c2e3862b04ae) (w 0x54416803909da 0xdb402784a9095a 0x1a6400940399222 0x166109867b0eca)) (q (w 0xe202fc89710ad 0x13c256801500b2 0x16618b868c8073 0x1db402c8cf110ad) (w 0xe420e843f0c02 0x20b4488858b0c46 0x12b400a881f0952 0xdb412b804f093e))) (q (q (w 0x12a421f80548073 0x58402784ad002a 0x119c0ef40558072 0x1fe203dc6570952) (w 0x1d040298267024a 0x144442b8e490026 0x95c24f881f0a8e 0x4b4126816706da)) (q (w 0x12a42568015105a 0x15453f807b009e 0x20b4276804f0072 0x13c00a84ad0952) (w 0x2204539861080f7 0x84c33d8a2b10ae 0x12a4416807b0fae 0x2e4126803902c2)))) (q (q (q (w 0x12b424f8015103e 0x183203dc055009e 0x19ec3dd8881045a 0x24e12680b90426) (w 0x22041418c250c19 0x26a405d8d608133 0x184c1048c2503a6 0x1fe404c82630c12)) (q (w 0x13c256801500a6 0x2e40b3836d04ae 0x1ec2be8093049a 0x392401c816100aa) (w 0x19d201cc36d04ae 0x17a029c13b04d2 0x1561a184290222 0x188c314805309aa))) (q (q (w 0x21542e98e070b06 0x12a4416836d0072 0x127c2568015103e 0x1544164039809e) (w 0x12b400a881f0952 0x14e26a804f093e 0x39aa02ac5c71291 0xc1c2cc868d0986)) (q (w 0x1ee515885680bf 0x175c02a87d700be 0x39c4488858b0c46 0x207c254882d06da) (w 0x14c42a84d5093e 0xe402784ad002a 0x188c2d5889a80ab 0x7942c18613027e))))) (q (q (q (q (w 0x15403d836d0bae 0x127c40f805310aa 0x12b400a84a9105a 0x8fc493405f809e) (w 0x48411e8a2f0f4a 0x17c10d882d0a0e 0x207c254882d00f6 0x14c42a8039093e)) (q (w 0x17e02784ad002a 0x50c02f897f1109 0x1354029885500aa 0x13c256801508ba) (w 0x1ab418a40538072 0x13c256801500a6 0x249a02ac36d0072 0x484416405f887e))) (q (q (w 0x13c25484ad002a 0x37f42fb854c80f7 0x26ec42b83070d1a 0x215a049c0b509da) (w 0xbc4dd83af065a 0x207c00d80c709da 0x1ec02f881f0126 0x2dcc24f84a9105a)) (q (w 0x18ac3118e0710aa 0x2444696858b0bae 0xe4029836d00aa 0x5402784ad0f4a) (w 0xbe16581888037 0x117400d805f910a 0x5470388550072 0x162c2e3804f095a)))) (q (q (q (w 0x17a00dc36d00aa 0x381c42a803908ba 0x171c02784ad002a 0x561b680550b16) (w 0x244469682070071 0x6c1b6805500a6 0x24bc12f4015802a 0x6543d3401b8326)) (q (w 0x1e6c3c881270f26 0xe62a087a709da 0x1e4c68081db13dd 0x18fc3318d2907ce) (w 0x14e2228a58809f 0x12ec02740559902 0xe1c08f80250cc6 0x1a84029863f0cae))) (q (q (w 0x543ce89bd1b42 0x19fc2c782bb09d6 0x18fc23e87930f42 0x15602a837f00a6) (w 0x198c694810d1309 0x1e4c3d08387023e 0xbd417b863f0cae 0x14c5e3851700bf)) (q (w 0x112c2ae804e80f7 0x1ec33f80550906 0x14c64080530646 0x1562998330809f) (w 0x1ee21781331921 0x18fc027805f04c9 0x31543d4404f80a6 0x32044f982f3009e))))))) (q (q (q (q (q (q (w 0x14c1fb84310f22 0x1ec3aa866d0f32 0x1940788024809f 0xcd4362821f1662) (w 0x4cc3aa86cd00aa 0x1e4c3d084b3038e 0x1e6400483a500a6 0x9622a87910cda)) (q (w 0x138438b8a4b1b95 0xd9c31f866300aa 0x1e84012872b07ae 0x13c1f780530f26) (w 0x19b43cc8009074a 0x9621d84550f22 0x96012845517e5 0xfbc01288d30f51))) (q (q (w 0x14a012c4a9009e 0x13e012879b1456 0x11f402782750071 0xe6012879b0012) (w 0x1222027c0250961 0x13a426c81db1662 0x2fa409686a9066a 0x14e31f82cb1212)) (q (w 0x9d433c85051b35 0x13e02780250f36 0x152c01983fb1385 0x13b402ac6630c82) (w 0x1e4409683a500bf 0x943cd8793009e 0xc2c5b040258cae 0x9432987a6809f)))) (q (q (q (w 0x344a012c0390f32 0x27443d2403989fe 0x13469c4025804a 0x1962188790809b) (w 0x943cb83a5083d 0x328c05c407b8f4e 0x26670289008127 0x16141ae81431335)) (q (w 0x76419840bb8b06 0x21dc30f824881e3 0x1854387889281eb 0x4461db86830db6) (w 0x49658581f91b49 0x18943268a7f049d 0x139c2cf412f8c46 0x4de0128797094e))) (q (q (w 0x1e5c09dc9f70889 0x17a4544414f804a 0x5a616481a482cf 0x1e5c09681371349) (w 0xf643634025804a 0x1974232413788ca 0x1cac29488f282eb 0x33c439807b07aa)) (q (w 0x1e64251811f01ce 0x10c43c8843b029e 0x1ec012879a80f7 0x594524402580ca) (w 0x1961dc83050bc2 0x227203dc36b103d 0x2c0c08c414f8d4a 0x179c28b84028233))))) (q (q (q (q (w 0x1fcc012418987fa 0x65627289888327 0x208a0c3c4ed030d 0x1d820d3c813016e) (w 0x4620d6c75f016e 0x69440141d999f2 0x2e2c2c584d508da 0x384c0a18d2f0ba6)) (q (w 0xa340c786330592 0x77e67d802483b7 0x14fc3e541db83b6 0xc03741db83b6) (w 0x47c3e5406f81aa 0x17e438f41e5806e 0xcd410b860f01ea 0xdc3e58327085a))) (q (q (w 0x1c720f7c2b90ba6 0x188c3268a4714fe 0xb440181ef17ea 0x7940ed881f0a82) (w 0x15ac0d287fc805b 0x135408d82b90266 0xb427f8803064e 0x39bc57a871c83cb)) (q (w 0x193c099856b0af6 0x46c0f28bf50c9a 0x19ac6a2402d805a 0xc9c2bd8c8f02f6) (w 0xb60168a451186 0x920bdc0451045 0x8ec01241bb8376 0x5860b0802483cb)))) (q (q (q (w 0x920f7c5b3000d 0x325c69d41b7836e 0x19445fc83eb16d2 0x7e62f783130d1a) (w 0x8065c7838d05a5 0x27020f4c53903d1 0xe3c2278c7d0842 0x84620283ce840f)) (q (w 0xcc42f981fb0015 0x3b407383350086 0xfc438e42138592 0x33943ec421b8986) (w 0x1db4089875e843f 0x4b43b1422d8ec2 0xe242f88a6e8477 0x17241f088e8847b))) (q (q (w 0x2b6415d869a8493 0x95e1ab8090849f 0x86a12dc2ab0032 0x221c26788b31d5e) (w 0x10ec476421b862e 0x99e20783c284cb 0x18e2134c12d0425 0x9213ac025095a)) (q (w 0x142412d42779992 0x31c23c84d50a8e 0xf441e5835906aa 0xd0212dc121078e) (w 0x940028a330cf6 0xee401b874f10c2 0x14012427f8e7e 0x96c13f886700ca)))))) (q (q (q (q (q (w 0x1d2c01b874f06aa 0x1fba032c73f0012 0xf441e580650a7e 0x27443f74065878e) (w 0xf441e3873f0012 0x135458d425b8796 0xd64096835708e6 0x19439c881d0e9e)) (q (w 0x96c3a5873f06aa 0x19612d874b093e 0x16ec09586c30041 0xd5445187310e52) (w 0x1cfc032873506b6 0x96c096873884b7 0x1ca40d282b90b76 0xd6c1aa88a30e62))) (q (q (w 0x1d3c39f80650e6a 0x20c6d6873884b7 0x17043fc87350cf2 0x1cfc1e880650356) (w 0x1d3a13fc3cb078e 0x1940d5827f0692 0x1c5c73085da84ff 0xf1c1e8827e8543)) (q (w 0x96a13fc73f0796 0x1d141ab8359067e 0xf1c1e881ab04fe 0x96e032873f0796) (w 0x4b45ad88fd0541 0x196c0128ed90e72 0x96c26a84e309ae 0x1d343a785610b5e)))) (q (q (q (w 0x9fc3a28b8f067e 0x228c2e087310ff2 0xd541a5835b0e52 0xf440d5835906ae) (w 0x1cd41e583c70e7e 0x111437d425b80ca 0xa8622285ec84ff 0x35a155c5270811)) (q (w 0xb8c1c940d781c2 0x7a629481e8855b 0x213a094c1290475 0x4cc125423b8952) (w 0xac61888c1c8497 0x1b02169cbb10889 0x93445642db802a 0xbe62db8d7e85d7))) (q (q (w 0x492183c66d18c1 0x16bc65f412583fa 0xc5631f86a88623 0x62204ec4410139) (w 0x1584023418986fa 0x8c61188024808f 0x92119c2330049 0x564012415b82b6)) (q (w 0x89e113802482b3 0x9214bc2970049 0xa6401242938526 0x8a611480248533) (w 0x9203cc0790049 0x57c012407380e6 0xa3e147802482bf 0x920bec17d0049))))) (q (q (q (q (w 0x57401241838306 0x58e0b1802482bb 0x9203bc0770049 0x60401241af835e) (w 0x6ce0d980248303 0x920d8c1b10049 0x6d401241b98372 0x6360c7818c804b)) (q (w 0x233a0c7c18f0535 0x95c0d541b5825a 0xf1c03283cb07a2 0x234212bc73f06b2) (w 0x7a406b8005051e 0x1cd405b82570a12 0xf2c1e881ab0c5e 0x1d1412683c700ca))) (q (q (w 0x96c1ac835b111a 0xd541ad88a30e7e 0x128c6d140658e7e 0x95e6ae80648357) (w 0x259a12dc1e50371 0x30214dc35906ae 0x2ec4284835706b2 0xeac031849f0e6a)) (q (w 0x1942a5841d075e 0xf2c1e881ab1a76 0x3061aa8357078e 0xa6a18dc0790e09) (w 0x1cd424f83b100c6 0x8409580c109ca 0xd540d58d3b0636 0xf441e3835700ca)))) (q (q (q (w 0x60439c40c18796 0x143c28580328257 0x13b41a5812d0a8e 0x1692019c74f00ca) (w 0x1d141ad85ef06ae 0x15c40ba8aae8357 0xa4c14440998132 0x1920bac30b0306)) (q (w 0x135434e429b8c06 0x31c23d831b85ae 0xa6c3a7849d06aa 0x95e03282570e6a) (w 0xb5c484852f0e89 0x31c23d84d500ca 0x226c3a2432186aa 0x11dc16b84d51212))) (q (q (w 0x19419080c708f6 0x13544a9432186aa 0xd5403280c708f6 0xd1a063c3210e72) (w 0x31a190c1e50526 0x1e8c08440c78952 0x31c14d874e865b 0xb2c46087e6818f)) (q (w 0x7ec16588a08537 0xa5c4f1433f8c92 0x14fc39c8ca30e9e 0xa5e063873500ca) (w 0xd0e08986970e9d 0x31c39a82570e96 0xeac5f7809c86a3 0x10ec25783b513b2))))))))) (q (q (q (q (q (q (q (q (w 0x328c760874f0042 0x26c14b853f0e72 0x31c39a83510ff2 0x861aa806504ae) (w 0xd204dc7f9051a 0xd6076806306aa 0xd420b811f0e71 0x27601084c0806b)) (q (w 0x152c1fd84b505e1 0xd2c2a380c785a2 0x1ce4096806509da 0xd604e80350e9e) (w 0xd43a583430135 0xcc2548da280cb 0xd5405e873906ae 0xd43a5809b0042))) (q (q (w 0x20ea010c0650e6a 0x61c2a540339802 0x19620e843b105e 0x2761d785810c25) (w 0x10fc21d812900c9 0x6e414987d9013a 0x2952032c015004a 0x8cc0e982531c92)) (q (w 0x16cc03980650452 0x281400a88450956 0x2764f4828e80cb 0x7340c181298526) (w 0x60c1c885a90c56 0x73641d86f70b6a 0x62e0c0818b1371 0x54032838f0955)))) (q (q (q (w 0xd2032c18b039a 0x62e01881af03ea 0x1cbc41788bb01d9 0x1e40c580351ce2) (w 0x54255806300ee 0x62e149825a806b 0x27a20d7c61f19b9 0x5840db41cd8316)) (q (w 0x16cc01a81cd051e 0x54255809f108a 0xa3c73e8286806b 0x27e010817104aa) (w 0x8c42687fb04d1 0x249441740238fb2 0x57c1b7818b0046 0x50407540238062))) (q (q (w 0x20bc0318079019e 0xa4c1b5818b050e 0x27c0ac825513d2 0x20ec2da80230042) (w 0x4a40d94023806a 0x8c01a883b0b6a 0x2d44f482728063 0x274141828703ce)) (q (w 0x8a40e9825303ca 0x237414740798466 0x1e439f8077036e 0x8c01881e50fb2) (w 0x8e01a883b0b6a 0x2cfc1d880771699 0x8c1c68647093e 0xd441d85b50dee))))) (q (q (q (q (w 0x2dd418e80908047 0x17bc42c862b0bca 0xe342d48629193e 0xd437b80230956) (w 0xa0c0ad83048047 0x2dd2018c293036e 0x63c126811f11b2 0x12c10940358fb2)) (q (w 0x194011404b8592 0x19608f804a8047 0x1a8203cc7fb109a 0xe7424a409d9096) (w 0xda4571809f8936 0x162c1b880df0b16 0x4a614c8340816b 0x6ea0a0c5e7061d))) (q (q (w 0x8a40e941cd8466 0xa4c52042138466 0x14a440142578306 0x22e045818c84b7) (w 0x11f40c280090559 0xbcc3158a3484d3 0x15b40678289050e 0x38c14442978306)) (q (w 0x2b640a742998302 0x21e43a7414f8b6a 0x13344e042ad8f6e 0x1d3c608856704aa) (w 0xd9c2a78647013e 0x27e22788df06de 0x122a178cbcd1a75 0x30e443a4305871a)))) (q (q (q (w 0xd0e1ff8380863b 0x9b623a8bfb04d9 0xc204fc09f0559 0x89c0b881d304a6) (w 0x60c0dc81b70462 0x237c00a809e8063 0x10340dc409f889e 0x74a0b8c289050e)) (q (w 0xc5c129828902fa 0x60c0dc422791aa 0xd2e2da8946855b 0x12121a8c2c319a5) (w 0xbe21aac48707fe 0x5c40db435787ce 0xa0c0f381b282e3 0x59e17b8166836f))) (q (q (w 0xc3c5e38da70f5d 0x18fc2b08a210d06 0xd6e288825886b3 0xbc21b4c0151171) (w 0xbc646d85530a62 0x35621b6c0cf1975 0x54412437d8572 0x90c14282930296)) (q (w 0xdfe186825d04c2 0x38415c837d100a 0x4a21bec82f017a 0xa0a1c3c1e50626) (w 0x19ec126888302da 0x16c0c6416d861a 0x2edc11b88eb0c76 0xc341a082b103ca)))))) (q (q (q (q (q (w 0x6340e585c280b7 0xdb463542b183f2 0x16c14982b101ce 0xac618681f902da) (w 0x46c1a282370b85 0x52c0d78804846f 0xb5c63586ff06fe 0xac402080e31606)) (q (w 0x5b402d8293046e 0x7e4417837d061a 0x3940be82ea8083 0x109c18141af85c2) (w 0xfa42df4237905e 0x1764030866f0e3e 0x13ec40240618c96 0x82e105888b01ea))) (q (q (w 0x384c0a580f51049 0x82c69d8bcd100a 0x1f3411b8303012a 0x25417840f5905e) (w 0x19dc4918ac48417 0x13546dd85d9086a 0x82c40282c9034a 0x82e3e6882f0606)) (q (w 0x1c7c57385f711f5 0x8de4d7809500c2 0x13ec158c1a50f91 0x26bc44582b909aa) (w 0xac2170c77d046e 0x13541708ae7179a 0x26bc04a888b0572 0x240211bc77d046e)))) (q (q (q (w 0x16a158c14b09ce 0x56c012405b8526 0x20ec158800485c3 0x9146a342b1888a) (w 0x14c42cc42eb96fe 0x4fc3098e3f0bae 0x1dbc11f843f145e 0x117425582b11566)) (q (w 0x30ec067892c847f 0xbc600a86f68563 0xd1628084f90691 0x184a1a4c0370f91) (w 0xc421b6c5d70466 0xc465e9830f14fa 0x2da415bc95d056d 0x14842ac437d8bde))) (q (q (w 0x64010437f89ee 0x10b400cc01f003a 0x258c0f28b6907d6 0x1774307401d8bde) (w 0x148c19e401f8872 0xcf624e8135114a 0x62045c08d0115 0x62046c5230a5a)) (q (w 0x10ec1bf855b0a56 0x156a11dc4a90476 0x6ea046c84f011a 0x199a0f5c1eb03e2) (w 0x38c3ae437f82b2 0xdfa071c28f0302 0x1f221bfc28f05ce 0x1cec10d438b8dce))))) (q (q (q (q (w 0xe4603080188437 0x86e25f828f0435 0x370a1c9c28f0f3d 0xaa402a4395896e) (w 0x119202ac7dd09da 0x139448081950eea 0x13944298192872f 0x48e09182fa8733)) (q (w 0xd1217dc5ad0031 0x253c00c439d999e 0x20ba1d0cc55073f 0x8cc35943a395a6) (w 0x328c58e8078874b 0x19e438c43a98a76 0xe5c04c87ce8757 0xea41d584e51312))) (q (q (w 0x2640f085428753 0xbc45f8aaf04c2 0xea43e6820b0596 0xd9471481548133) (w 0x2abc27781e10ae2 0x254c01788bf04c2 0xe7403c81e18596 0xea604c85271892)) (q (w 0x13541ce82af0349 0x26429383a91892 0x202c096804a8133 0xba025c7c90fba) (w 0x2012157c35105f2 0xea604c804b8096 0x322c1ce831b1021 0x2641d484a30876)))) (q (q (q (w 0x11142e884aa8133 0x20ba18dc2b90596 0x36b41d4c30303c2 0x36d425543b18132) (w 0x2641d881e1076f 0x9041cb84aa83c3 0x28b41c580a10f9a 0x26604c863103c2)) (q (w 0x1563e4812700a9 0x394a025c0990095 0x14bc18f83a1074a 0xe045e5404b8096) (w 0x107a04cc561008e 0x12c1c941e185a2 0x1d040ac81cc8727 0x3b40738063019e))) (q (q (w 0x86c25541cd851e 0x20540968301000e 0x12c1c9838b1036 0xd74232421b800e) (w 0x135446543018b16 0xe961b686d6872f 0x1184067844314c9 0x2e54193421f843e)) (q (w 0x12ac25f852f0fc6 0x86c1c9838b03c2 0x6ea10dc04b000e 0xcd4076821700c6) (w 0x5840c982b90763 0x264447c43c1851e 0xd7414a43c589ca 0x16bc40b42959326))))))) (q (q (q (q (q (q (w 0x2de05b82e305b6 0x2ec21e0c11f0781 0x22e40c38b0d018e 0x2dc255811f0782) (w 0x31e1c9821b0096 0x1f343ec83990481 0x86c02580c70142 0x13cc14a40a18726)) (q (w 0x2dc0b084ab0c5a 0x44c3d585af102e 0x12c10d83930142 0x2de09388628143) (w 0x31e14081e70361 0x73202ac0551021 0x12c05087c9023e 0x28629880188097))) (q (q (w 0x46c12e831901cd 0xa4c02d83470572 0x16e02581e5061a 0x620e6c6031021) (w 0x17dc62383eb0a6a 0xee409f80e505da 0x16c0f28387027f 0x219445a404b8096)) (q (w 0x16e02585ef0306 0x12c0f3cdd10955 0x86c65183a88437 0x1a5c3e5421b80b6) (w 0x86e02d821b0f9a 0xdf426884390031 0x258c2938a4d0c46 0xaac119801e8503)))) (q (q (q (w 0x169c311868b00b2 0x86c08985ef0306 0x3ec00c401f8096 0x293202cc5ef11f6) (w 0x197c2a2863d0a12 0x171c02c84ab09ca 0x182c1f58ebd083a 0x7942f781f916d2)) (q (w 0x7c00e801f0096 0x23ec00c401d8096 0x6aa00fc09500c2 0x390a02cc07300ee) (w 0x3ee126828f0306 0xe4200ec04b003a 0x34c66341ab999e 0xcc4179833f166a))) (q (q (w 0x4b440889650596 0x169c0c2880706f6 0x60c3e4893301fe 0x20143ee880b06ee) (w 0x16c401804b0bde 0x84c4ac401d803a 0x14bc4e68899174a 0x7402dc9630bde)) (q (w 0x7602580fb0096 0x12e1998d830661 0x3fe12f85e308c9 0x86e161864313a5) (w 0x120212fc14b0a85 0x138c1b2429587fe 0x212c12384631a8e 0x266a001c0030892))))) (q (q (q (q (w 0x118a0a4c1491b6e 0xacc25542ab86ca 0x2d543a9883a8567 0x2112161c01d0b6a) (w 0xace15982db0382 0x2b1441d89ab0b0d 0x118c0a1831b06ba 0x7fc2248d110696)) (q (w 0x2c0406780430d7a 0x39c0768c33031e 0x4b454a82c71606 0x19e4318820b19aa) (w 0xc8c222817905e6 0x139c04e420b803a 0x19c0ee81570d9e 0x22d40b981a1033a))) (q (q (w 0x1df425587fb049a 0x2a542b48b030572 0x742228005025a 0x2054213882e85b7) (w 0xb6c2d982b285db 0x7410582ed000a 0x112105c44505e6 0x2112159c4450756)) (q (w 0x16cc16181c1046e 0x8fc3ec4237803a 0xe8c569823e8587 0x111410580450e32) (w 0x2092105c01d0cf2 0x3574105423f8382 0xbb653f801885b7 0x209218cc5b3151d)))) (q (q (q (w 0x16cc2da88270172 0xcfe4f7820a8637 0xd1e1bb81c10f9d 0xd963d6878b0995) (w 0x16d405e83470fa1 0x1ac0ab437d8b66 0x6740d08be703ba 0x1f0c3e8856902e6)) (q (w 0x38437681f7000a 0x11f400e867906ca 0x1b2416d837d070f 0x7433c82fd0df2) (w 0x82c272833f05e6 0xb6c34b804485b7 0x10440a42db867e 0x7e441385b3000e))) (q (q (w 0x195c19f82db0f9a 0x282105c01d0416 0x186558809500c2 0x2562728e251979) (w 0x1192050cdb708c9 0x65627281950a86 0x198c33084ef05f1 0xbf63118a7e85b7)) (q (w 0xcc0b980350505 0x17bc00c884505fa 0x1a4431386510bca 0x18c430285270d1e) (w 0x82c1798c55003a 0xd610583b70646 0xbf619a89df0cc5 0x173c32f84d51891)))))) (q (q (q (q (q (w 0x9c0ab86d10e7a 0x2c040ff819d0342 0x19e417e82cb057e 0xd40898179003a) (w 0x6421c83d70c7a 0x3154293868f0ca2 0x2a3a19fc20b05e6 0xafc58081ff1802)) (q (w 0x195c089817905fa 0x17bc00c833f0872 0x1a4431e86510bca 0x315433c85270d1e) (w 0xcfe01a82f30416 0x10e431e83c905f9 0xbcc29783a118f6 0xcfc191820b0226))) (q (q (w 0xadc4c14035806a 0xade21d85ef1c3e 0x1f3a19fc36b0fb1 0x64311836b14fe) (w 0x149c62a868f0ca2 0xd4089804505e6 0x5b43e8437d8416 0x48c0ff834b1802)) (q (w 0x13cc33182b9053e 0x5e400e867906fa 0xcfc347863d0bca 0x181429386910bde) (w 0xd4089804505e6 0x194417640358416 0xa043478b550c46 0x48e62a801d0a4e)))) (q (q (q (w 0x16cc09182b70f55 0x149c5464123803a 0xd40ea837482db 0xd6179820b0246) (w 0xb0c41741ff8e06 0x166a105cac5003a 0x185c30d83e112e6 0xd2c0d0846108ca)) (q (w 0x212c0a4821b1252 0x168c04e414989ca 0xe1c3e186cf02e6 0x19e40a480a101c2) (w 0x1f140038179003a 0x2cd45c7414989ca 0x1f340a487d10bde 0xd920a4c1ff0416))) (q (q (w 0x52402084e51aba 0x14ec0ff820b0cae 0x86e02087cc8293 0xaca140c30d0fb1) (w 0xc7c0a4429f8616 0x11440688148293 0x52600380350292 0xcbc167880d01e9)) (q (w 0x52401a801d0646 0xa7e14f820a806b 0x3972159c007008a 0x51415984e505aa) (w 0x195c1054145803a 0x1143e683170082 0x7745f34041800e 0x1f443e18173033a))))) (q (q (q (q (w 0xd940fb80e10dda 0x514272801d0cf2 0x1c02280410566 0xc7c0a481d5006a) (w 0x198c0f1865e806b 0x333c23882fa8083 0x2ac419f41458a4e 0xe7462441498a4e)) (q (w 0xa040a441e38a4e 0x78e6ae814983c6 0x284425861b1c35 0x1f442798a031612) (w 0x7540a481790f8a 0x1a442f785e502da 0x7400380450a4e 0x78c3d6803503fe))) (q (q (w 0x1c0ff80450a4e 0x20ea01ac31f006a 0x742da81c11ba2 0x2f46ae82368143) (w 0x16cc1a387d1061a 0x209a0b6c01d0b6a 0x11400e85b30d2e 0x1e043e641e382da)) (q (w 0x5b4022844506ee 0xd40ff816d83c6 0xd418f812283ef 0x3354580403583ee) (w 0x87410c81790cf2 0x39c50c80ec8247 0x12c35187090006 0x5e407a8123025a)))) (q (q (q (w 0x7401a8323000e 0x254c27782ae8007 0xc10e82190ad2 0x29aa001c01d006a) (w 0x151c55483fb097a 0x47c58181870a96 0x15a4003817900c2 0x7419180f50006)) (q (w 0x18dc4e44003863e 0x1c8439b80950656 0x139458386e30d3e 0xe0f080028097) (w 0x740908b030329 0xa7c272856915e6 0x195c10d80350006 0x303a001c003053e))) (q (q (w 0x1f7c30e824506be 0x12030c14b1ad6 0x1c00e80f51b5a 0x2560f083230006) (w 0x1c00e8d5d0009 0x25414f86570436 0x142426740038006 0x1142558dad014a)) (q (w 0x15a40b54095800e 0x86410e80950096 0xc02288150442 0xd400e800702f2) (w 0x350c02588448007 0x86410e8767087e 0x78c413883f0442 0xc2d985b516aa)))))))) (q (q (q (q (q (q (q (w 0x25601a8217003a 0x1df400f85f70e3d 0x88410c804a803f 0x79a025c4e515e6) (w 0xc04a80a18142 0x2940498094814b 0x24c41a804a8127 0x7401a80030b6a)) (q (w 0x12e001816d014a 0x205418d89d70889 0x12c0fc823f0f9a 0x25400185b50332) (w 0x1e2001c035003a 0x13540b4404b9116 0x2c7441d404b8096 0x12e00185270096))) (q (q (w 0x1dbc2eb84410c25 0xc10b84cf1076 0x12c01a801d0442 0x12e00185270dae) (w 0x12c40b802d0955 0x182025c0030226 0x87a030c2190592 0x133c2518c4909aa)) (q (w 0xd400e832300c2 0xedc00185270096 0x524022404b8006 0x222a030c0030226) (w 0x21143d58833073a 0x12c2d985b50142 0x12e001801d00c2 0x33bc001406183c2)))) (q (q (q (w 0x2c0c22486a68127 0x135457587cf1612 0x321462489eb0236 0xdac0ea87c50fa2) (w 0xd410b81790dae 0x18402285270096 0x24c00e80030226 0xc8c58e80548007)) (q (w 0xa6a01ac003100a 0x4b454a85df0432 0x196c40340458596 0x742a384d51116) (w 0x142409380031022 0x47c56588688097 0xc7c4da804b0bee 0x270c28480031022))) (q (q (w 0xc40280350a12 0xc6da8810806b 0x24ec486404b806a 0x198c21c84d505fa) (w 0x31ec18f863d0742 0xd402582cb0a5e 0x133a025c003003a 0x1d7a02ac1ab0a42)) (q (w 0xaa40b78663080e 0x741918c7b0c7a 0xd402580551022 0x11440840358006) (w 0x1f7440580b91ba2 0x16d440381c11006 0x7401a85b31012 0x200400c40458006))))) (q (q (q (q (w 0x2012025c5ef12c6 0x37a41c4804b008a 0x16cc2da8809100e 0xd6001801d006a) (w 0x26bc3918ab30ebd 0x7401a87c9039a 0x42c379401d8006 0x201400e87ad0996)) (q (w 0x7600180350f92 0x74022c36b0f91 0x62001c003006a 0xb4402f401d89f6) (w 0x18c0d84035824e 0x30ec417404b842e 0x17e542800280ab 0xa62030c4e71025))) (q (q (w 0x5f454040938616 0x2861a8832c812b 0x2152052c1df16b9 0xa1207ac0a509da) (w 0x48e72481d304a6 0x29407a8275030d 0x127c18e8b3e814b 0x11ca07ac44f15fe)) (q (w 0x5424f88390a4a 0x135422780f51086 0x174c05d40a5814a 0x29459d40f58aca) (w 0x19b440740a58b82 0x1704052882d09e6 0x294251882c824f 0x154400c41498b82)))) (q (q (q (w 0x21520b4c5ad07aa 0x14a40a48169024e 0x13542e080a5105a 0x49e18e8474814b) (w 0x6ea049c2930125 0x2541a0414980ee 0x52204ac2930512 0x5f404d81d302b6)) (q (w 0x2ae4144825504a6 0x79407080930616 0x1dc17040938526 0x2cb44e288548137) (w 0x1f5c09680e115ca 0x5240d2880e8293 0x5263eb82c9014a 0x2152049c093105a))) (q (q (w 0x56e4168ae50c06 0xae45d18d651071 0x21543eb80a5034a 0x56c40780931aba) (w 0x24c19181488127 0x4c43b54093905a 0xa8c00c404f809e 0x288a098c4a310e6)) (q (w 0x8403b81bb167a 0x24c19e87d68293 0x215405285bc82b7 0x203c04987d7006e) (w 0x10f4042415b82b6 0x58c01f83b50b16 0x2c7a01fc07706e2 0x4c429489390c52)))))) (q (q (q (q (q (w 0xfc04984a301be 0x24c33680cb0946 0x2bd44e08306807f 0xfb2042c4a307aa) (w 0x14a4065cc4911c2 0x128c336843b007e 0x294485403f8126 0xe9442b40df82b6)) (q (w 0xfc21d885501be 0x242c42a41638126 0xfe052815b007e 0x524098827d0135) (w 0x350411986b30042 0x147c1f6838f0dae 0x58c01f88570a4e 0x24c33684a30876))) (q (q (w 0x82419d85fe807f 0x10ec6a283f311da 0x24c04dc4a3028a 0x2960ad803f0736) (w 0x29605280df10a9 0x72c0c680e1106d 0x149c10086d7116e 0x24c25180a510ae)) (q (w 0x56c191803f031e 0x24e27e8018807f 0x45a01fc5c1007d 0xef2045c27d0116) (w 0x80c08440a58dc2 0xc206fc51510ba 0x95c12a829300b2 0x5740d440318cf2)))) (q (q (q (w 0x2560f2809480b3 0x207a0adc24318d5 0x12a4046415d8276 0x1dc0c5408d8876) (w 0x254540801302fa 0x2a4a04ac7d70616 0x1fbc3ab82270216 0x26ec42b8e95129e)) (q (w 0x25442a82ef09da 0xfc40f83210682 0x1f5c14981e50616 0x1a5c40740958242) (w 0x10fc4cb804e82c7 0x13c559876c809f 0x1f5c393812110aa 0x58c00a8839012a))) (q (q (w 0x231a027c03f103e 0x25617484a917da 0x254407803f02b9 0x1f5c027882d1112) (w 0x3e0078856809f 0x145c38d84f50209 0xdca04ac2cb0a2a 0x1f404a40398072)) (q (w 0x1a46ca869b0786 0x34c07685170a2a 0x23c463407d81a2 0x1db409980a5010e) (w 0x288c48a836f00fa 0x3574672880f0952 0x215407680630876 0x1424288882d0072))))) (q (q (q (q (w 0x13c08f87f71092 0x3a9203ec03f103e 0x32a442b40878306 0x194413d408f80fa) (w 0x7c40f587ef004a 0xdb461486b30eb6 0x96729843b0466 0x1db411c89eb1dc5)) (q (w 0x3b4031802500da 0x9602782c91ca6 0x23c42a85cd105a 0x13c08f807d10ae) (w 0xb2416e407d8a12 0xdcc00a8839001e 0x34c08f88490fee 0xfc40f804f1882))) (q (q (w 0x3c4e18854801f 0x1b82007c04f00fa 0xdcc01cc0390322 0x1f6007882d007e) (w 0x203c00a88a11071 0x215c19882f71aba 0x1f442a88490fee 0xb2408f80e701a6)) (q (w 0x23e01f881f009e 0x47c047852f0049 0x1f4007882d009e 0x9603486a0801f) (w 0x62027c1db1041 0x1cc010407d8856 0x3544409407380ee 0xfc083800e80ef)))) (q (q (q (w 0xfc6ae804e811f 0x4ec027c00f011e 0x25675c8018811f 0x762082c1df001d) (w 0x278c0e841079a22 0x1f9a0aec19f136e 0xb2431a4163862a 0x5b64e8800e82d7)) (q (w 0xfc3e482e50889 0x3c29f804f02da 0x1f7440581188317 0x5b416988c10d9a) (w 0x414288818b025a 0x14fc75b418b809e 0x4620c5c18b001e 0x339406880d3023e))) (q (q (w 0x202c027818b020a 0x1112069c16d0fba 0x13c0698105987a 0x2ad4007404f8316) (w 0x13c19c40d3811e 0x2544309404f801e 0x6421a85d90592 0x34c09685eb19e6)) (q (w 0x180c255404f809e 0xfe0b6803f009e 0xfc0b689e71009 0x5d2007c08f001e) (w 0xb8c422403f81c2 0x23e01b87ca809f 0x2042069c3ff0a31 0x3a4413041198692))))))) (w 0x16d99a6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,17114497145),(2,1026874047126208553),(3,66527433515093),(4,139102516093015),(5,262463237818372264577114095620),(7,983093),(9,136349576364152),(10,1876181),(12,14631420108),(13,2150190453584401429969158661021700),(14,1139532216055480524),(15,1148557008570081332),(16,9798992004),(17,1134998373884960873),(18,14942159947176888836102),(20,46732801024005),(22,1139536614907363414),(23,68726725025845),(24,9408879934463071920168),(25,76170738909532131192266790),(26,68725986836545),(27,16980385985),(28,9335169517714042167416),(30,9298122889581065871412),(31,127008022994984),(32,68727664771117),(34,1013426472511766592),(35,544992186538917895),(36,450407795855368232),(37,6789149506826500636681),(38,32039153918680209994088487),(39,1035945570361876582),(41,38388006936217794929762357),(42,138553498501142),(43,4686031507602916499503),(44,77077470627147345047101480),(45,140203236532264),(46,109414159106183),(47,17114521721),(48,1144030862041161821),(50,58278545989685),(55,688374454119786135678038908934),(57,9799016488),(59,1144037464882528343),(60,138546787131445),(61,1117016417008885846),(62,119860794851473),(65,139654956851321),(66,139103322169520),(67,127005136961576),(69,569519520464859544133446017065),(70,15101239456),(71,1139534415144861760),(72,122060220809414),(73,1013431426824708302),(74,1013430877068918988),(75,802221719300356454291347898377),(76,54172004156271720790790975113199419424),(77,139103590686935),(78,14942277077604128309252),(79,8265114240753186111540),(80,38388006936199652786479150),(81,8228184702363708260488),(82,614086269680442223555658260600),(83,58280895062101),(84,139649050722388),(89,1139516820946296884),(90,74962108710752326002180216),(91,53332421566529),(92,15504023604),(93,1062975421308117045),(94,12953002036),(95,1139534965237276850),(96,968354193227153448),(97,117107988783156),(98,117107988668468),(99,57733181584610906826932264),(101,626466576952155204010175529168),(102,563007134804648013),(105,262472306053440099685920989250),(107,10134519894),(111,314474552821469166011654029356),(113,118206560108584),(114,106115557081140),(116,1252047976617017350),(119,15503909077),(120,35738289020960),(121,9298023808193461969043),(122,1139537714686369845),(123,4685950429614880342022),(124,130857387409543),(125,140203235115048),(126,123708011642932),(127,8707894577688815771698),(129,563005484933161020),(130,69824827531329),(131,21103644626026187005890030216103100448),(132,3910998008641085620268),(134,59927746158624),(135,1139536064412590180),(136,21103725760616665366321801553984733228),(137,123703179010133),(138,13503588686185123004494),(140,1013426472713093184),(145,101166748106902),(146,572014334193311791),(147,8117540287063797194805),(148,7121298999746991915048),(149,7084301905715446415400),(151,9335183030712484421782),(152,123709488201878),(155,3911124121526823665696),(157,712789),(158,127008761372807),(159,1148524020536574004),(160,4685941425715100115014),(162,1148557008301654231),(163,463926289976598566),(164,68010047175521831861927976),(167,20106622167613720132847410734847639558),(169,1148548762098589886),(170,10773348923201055662084),(171,10773348927599370608644),(172,95118829191208),(173,12013510709),(174,1121513967308472416),(175,90718635196456),(176,125905154768936),(177,21104029996749233944022164848253411334),(178,125905692565556),(179,572025879065534511),(180,9335065933273747882199),(181,314468810091766577252987740201),(182,262473513687838988925099376644),(183,68723839148049),(184,828753600968720424),(188,876630),(189,117656200593472),(190,11745419304),(191,140202833805457),(192,11208286248),(193,15503515688),(194,139103723774005),(195,138552692973661),(196,572025879065714767),(198,1035923583015108649),(200,139103322153165),(201,125906698272808),(207,138555176222816),(211,1144053407936053374),(214,1139528367697166352),(215,106115556081704),(217,828759099600830504),(218,119995037722297792964599849),(219,6973698020061322969128),(220,828759099600601128),(222,16644776003),(223,121508719140917),(226,16711950551),(227,8302021240249244057760),(228,14942254549158349291524),(231,1148519071996018854),(232,1139533865390080096),(233,12483674284),(235,468429893160804397),(237,139104932773974),(239,2039848),(240,8389304385),(242,12953460776),(244,122609976574048),(246,2576128489248662484062457617760260),(247,544992185599828009),(249,311992928832496105195600969769),(250,118209849376915),(257,69827377741871),(259,9335052419175995318471),(264,4095636603756207259692),(265,12483698728),(266,980486898419796451687397662752),(275,1148519071593185320),(276,11879702568),(277,123709488251087),(278,9150598488138068394000),(280,106114751766568),(281,11879686184),(282,69825498669118),(285,140202833780896),(286,127008492871825),(288,8486529200182671515712),(292,4612235524109293625421),(293,1013430876934627473),(294,1466420),(295,8052374134706729842408936521932806),(296,12013690932),(300,56631157776391),(301,1013432525932642388),(303,32945774473895789187080196),(305,103916265316404),(306,139104194699489),(307,262470492369526738817313480736),(308,1139477233024032821),(309,846777896962129972),(310,4381527900320891116878976013778996),(311,828760198978109492),(312,846774597487591476),(313,846777896022474804),(315,1040401339421220904),(316,8523368657784919425156),(319,68177841807427),(320,1148556456263385152),(326,2039860),(327,12415565864),(328,16711622708),(329,12953526312),(330,36574064790963392701128745),(331,8523224494210546327592),(336,68177841971287),(339,563005483121025065),(340,954868682508107837),(341,11953940566461274226692),(342,1040432680804614184),(344,855785090780201013),(346,35738154770449),(349,6308945939),(355,35737685041184),(365,309521885748574968614087933996),(367,139100906020916),(371,139100905906228),(372,123709823819969),(373,307042076697943412421349982249),(376,9298194958170220077161),(380,4021840609816753848364),(383,4501460462632102674469),(384,1062975417147424853),(385,1139533865389334624),(386,1040450275608535176),(388,9298118361792853803060),(391,495453140528439366),(392,20937795367649191050651043086161362988),(394,572025876515356719),(395,17114325164),(396,76170812682988828035096617),(397,8264686338307594289193),(403,9335065932723589333078),(404,69825632911422),(411,8302030245798761463872),(413,15101255887),(415,1135030809477980224),(417,1468225711097044998),(418,1139534415615680718),(421,4464566958540355608614),(422,32040223973969267557703684),(424,8389091381),(426,47834259382294),(427,4021840619162602684460),(428,172884213733463819398723349341585698930732),(429,572013784035155975),(433,1459212463857246212),(436,8486511197329034125408),(437,15101075577),(441,1139547059529613432),(443,17114652865),(444,8412688191693260423366),(447,139099831173160),(448,1468220762757849094),(449,1468229558850871302),(450,6612337908430164117279736797970438),(453,7896161332229927927872),(458,53882311630898),(459,123709487718493),(463,140201558638782),(467,990910679572701236),(472,6789140445202158518304),(476,139101174472756),(481,15053020595190753755202),(482,68725986992188),(484,963875881762865213),(487,4095636594410358423596),(489,1040422781911310423),(493,53332622811168),(496,68727664648261),(498,3689763192640899457056),(506,1026944425064693846),(508,468430991934496847),(519,1842020080779862048),(523,15101255873),(524,3689731665791421562884),(527,8389304380),(537,2576175538225075417860921794994220),(546,8322211925),(556,8449478081654073696308),(559,103910358917182),(565,123154966773793),(576,4464607518428148318249),(582,9408969986663806828596),(583,66498890031624430348828736),(584,1824005133320118278),(597,138552828133500),(604,69825498636373),(608,14429986868),(610,1148557009844371508),(621,846777896961876020),(622,32038895664267026686656528),(652,262472306053440099686055247938),(653,311992929976338370547801489474),(654,468400752277356551),(671,2040001),(689,4362444817),(691,15436906723),(695,1139534415480692820),(697,2147672071),(700,123709353992340),(712,123155436830816),(726,1139534415682797773),(736,2040023),(737,17114521772),(738,626473226450000462390811525308),(743,1639370194458083372),(751,562985690569449504),(757,2089179),(766,140203236565167),(769,8389402677),(794,314468810091766577252987797545),(809,16980304085),(810,104465953898548),(812,572010484829118496),(819,103366442385460),(820,3911164657772029132832),(821,12483698833),(822,15101255893),(829,12953526324),(836,314474552821518694062750154812),(842,15101075508),(845,1787965337157812228),(846,68725651243061),(848,1823994134176776196),(849,3318039),(851,164714279950016639465063052577125869699076),(853,3318025),(856,35737148137504),(858,3318029),(859,1819512527936528430),(860,3318031),(861,3186967),(862,3173137230899041058820),(863,262470492037476332793191841836),(869,3252517),(870,5838733331),(872,3350821),(874,3252519),(876,101165137297460),(877,1769972931565568044),(878,1787960941393371154),(879,1783483730447679532),(881,1819512527466643500),(882,1842030525603495980),(887,3350833),(889,140200685781044),(890,828760199582089268),(891,9298194966416557285481),(894,14647106643979600658450),(899,3252549),(900,3318085),(902,76169411045734638318420020),(905,3318087),(907,14942340130748496445506),(909,14610298737421724516418),(911,139100905914420),(912,3318097),(914,1040449724577095816),(915,68726255165481),(918,104465551245351),(921,1139533859148005463),(936,101166815035444),(941,1148556458747240655),(942,101166211055668),(948,1237089),(955,106115489988660),(959,572025879535558743),(962,59927410679853),(966,1148524020200898612),(970,486445941139087401),(975,140202162454580),(977,69827377405997),(981,8486515701484524347494),(982,140202632290356),(984,959351393092788276),(985,9371959417022582866041),(991,9335183005970116821044),(992,9297906693159586332724),(995,1139534415078260870),(1018,8449622213886458642565),(1030,53330676531248),(1045,463926291520200745),(1056,3837377666631099293701),(1061,6174711827),(1070,69827377741886),(1071,51682885672982),(1076,139102986289204),(1078,38387453524891683795820582),(1079,990909030103818292),(1080,1139548159443583028),(1085,959370087072161844),(1086,1067469668241670228),(1087,1134995625105686592),(1089,140200685658164),(1107,1148519071995133975),(1108,125909249400884),(1115,122060287959175),(1116,8486529217774857560160),(1119,46733271146501),(1120,47831507533831),(1121,139103590645948),(1124,495453140528291878),(1126,172881056634407381060016889311419118747680),(1129,140202833838293),(1131,8389361717),(1134,11140603957),(1137,4564074539116273034472543920554025),(1139,1031437027898433672),(1146,5704810547),(1150,3837386693622905561120),(1152,50583239565348),(1156,69827377725500),(1161,1135013217291935840),(1162,118761551667336),(1165,123709958037709),(1169,13960208573),(1172,2150190453584585897409895756611588),(1175,2150190453584401461496005454520324),(1179,12818817089),(1183,468429892288651341),(1186,9371981942711529709673),(1189,6644473924),(1193,68725651284021),(1195,572010485164728385),(1205,69827377856604),(1211,1237024),(1213,17282012711237326575327518455906025508),(1221,563007134804615245),(1228,139103590695076),(1232,69825297104947),(1238,140203706245310),(1240,1013430876934627488),(1246,563017030409134125),(1249,68725987065921),(1253,137454121820307),(1255,1040437078246555688),(1256,2040021),(1265,16711950520),(1267,2040033),(1271,8389140528),(1280,936844940499099784),(1281,8389304402),(1287,118761685827731),(1295,1139536064413335652),(1296,314470321470415540720478142508),(1297,123709555245192),(1301,69827377766487),(1302,9150598488138068787264),(1314,139105000005820),(1329,495453140528439334),(1331,101167016493119),(1340,4686036001857030864941),(1341,572025878663061551),(1343,15369781453),(1348,69827377872958),(1349,1040455223477338247),(1351,1135033556780195901),(1356,125908041441425),(1357,15053034108739421585474),(1361,16711950549),(1364,6510256196),(1367,46733808074805),(1369,6509895697),(1374,68726724984883),(1388,468429889805295621),(1391,35738289135648),(1393,1117015317564457080),(1405,16912310332),(1406,8389484636),(1408,4649056922773817245740),(1409,2751725573),(1412,8389361723),(1413,69827176046639),(1416,486445391383175204),(1417,571992889958408224),(1429,32039854998555396720312336),(1432,572025876515348512),(1436,14905446628855839596585),(1439,127008023158934),(1441,32038858743756181790359570),(1443,69825297129531),(1449,32040260876468462655946756),(1451,98531217857769513719308294),(1452,1148547662855405744),(1453,3837386691975785865248),(1459,2751725575),(1461,486445941273698372),(1465,127008962683044),(1466,118210252128422),(1468,50583239319571),(1471,4575283464424686755886),(1476,130857722839185),(1478,1319612968828518444),(1482,17114456236),(1486,15101255815),(1492,119688342092277903713206338),(1493,15503843494),(1502,68723839320096),(1507,69827377872990),(1509,88859885128367218314510342),(1513,544992186539229222),(1516,14227832899),(1530,139105000005852),(1536,544996034964398118),(1549,1148539963119648940),(1557,563003285842878496),(1560,123709958054048),(1561,696387),(1565,794646),(1566,69827377668161),(1569,69827377725505),(1575,140203236540623),(1576,544991084745760809),(1577,69825498636355),(1578,140202833731774),(1582,1040455223477985413),(1585,1736771),(1588,123153825849411),(1589,8389042226),(1590,436884902143926289),(1592,1148541614534819985),(1598,139102651064525),(1600,8389140542),(1607,139103590383803),(1613,69827377520690),(1618,6510329941),(1632,752158319288533062),(1637,1139548160517439581),(1642,4362559541),(1647,123314344747336099095494722),(1650,532502),(1651,105007723020320),(1653,121504558719036),(1658,101166815166614),(1660,468430988847120391),(1665,1126026365982359730),(1669,5839044627),(1672,3557064723),(1673,123709958095061),(1678,10773348927599706152964),(1680,110016824845891427021455428),(1683,69826371084375),(1684,69827377856572),(1685,2576128491667288936085707345477676),(1692,32038674249289998237229062),(1695,262474421489161483201370275844),(1696,122060287959187),(1698,139103590686896),(1699,55528894382121),(1706,119687567288493311217205314),(1710,8389304373),(1714,454914145603985449),(1722,8389402704),(1724,68723436593188),(1725,572024229798355023),(1731,3837377684775725506565),(1732,4464575992130506661895),(1734,69826370871355),(1736,27808467073959402814881796),(1738,1842020080779714564),(1741,8389402718),(1744,14905541226988472623148),(1746,554003234286264358),(1751,5838807047),(1760,906210194384828244073138995238),(1762,51130847756321),(1768,17114833127),(1769,68726725025851),(1777,139105067131052),(1783,76473265944723366846775390),(1792,722988418703555085364703068164),(1795,139103590449316),(1797,1139531116745236676),(1798,105561505751093),(1806,3557138473),(1813,1319609671501783044),(1820,104465954029703),(1821,69827377356839),(1828,1564844),(1842,76170812890164860013027398),(1854,138548599619708),(1863,88255274473445787856863236),(1869,116011228922022),(1871,1842020080779788305),(1888,4362412049),(1889,15503843504),(1898,3689713644246086500356),(1901,335889),(1902,125353990062121),(1926,38387305919405099762327593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755963 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1362ca804d0b2d 0x2162047c08f1041 0x5d623e87b30012 0x2a220c5cabd04b9) (w 0x63e084885d0422 0x656423805f1031 0x66642c805f1041 0x3c23e8277009d)) (q (w 0xb542e58d28834b 0x1d0c5d481148353 0x6c663180648357 0x6ee3d18351031d) (w 0x209c0c1815b0505 0x56e185829314f6 0x7062dc877f1051 0x72e1918e0d00c9))) (q (q (w 0x72c3f6818311b9 0x1f6c02f87ca8397 0x7666ae8812839b 0x78e40a805f1061) (w 0x13fc0b441e78c06 0xbdc40641eb893a 0x5e403241f1824a 0x1f8433687dc83ef)) (q (w 0x7fe3f28c3303f3 0x19440d805f10a1 0x1f8402f87fe8403 0x82e399882e8413) (w 0x62e16a87850315 0xd2a09ec13d0041 0x18fc0078b0b1c76 0x76281801c8437)))) (q (q (q (w 0x91c000802701d1 0x6130825d02aa 0x9e12282c104b9 0x2052074c57301cd) (w 0x464402408f811e 0x17c01b8830843f 0x1ca01bc199011e 0x14a424983b308ae)) (q (w 0x8de1c684a30876 0x39c07680e900dd 0x211404187d080df 0x8fe00786790473) (w 0x3bc129c0830f95 0x95611f800f0cf2 0x954401803f0f91 0x1da459f4255847e))) (q (q (w 0x8fc12a88211022 0x212c0158ed4847f 0x2aa407489010a96 0xae09080a709ce) (w 0x105c413423f847e 0xfc3e642558fa2 0x23c11c803f846e 0x8fe0078679047e)) (q (w 0x2cfc24f801d024d 0xac409401d889e 0x79401b8ec3003a 0x5ec0cc81cd00be) (w 0x76007823f032a 0x30c2015c977167d 0x19400e41278a52 0xc143ee401d82f2))))) (q (q (q (q (w 0xe345078c3300e6 0x18c43f681bd0fc2 0x1f2200ec01d001e 0xa46c841bd8106) (w 0x30ec076804309ce 0x17c041423f8242 0x8fc0de4257801e 0x118c2788e2a84eb)) (q (w 0x3444058884b02aa 0x3b402180290d7a 0xcfc105415581ce 0xa84032800f034a) (w 0x2dca0d2c00f04fe 0x3a6c2b285fd00b2 0xa040c182930062 0x69442c84ab0fb2))) (q (q (w 0x74134847d009e 0x17ec0a94059801e 0x19402c4153989e 0x3c00e82a104fe) (w 0x3c02f8238803b 0x6967248b7480b3 0x5e43f6806500b1 0x11f413a405988fa)) (q (w 0x8e60078c6300be 0xde203ec43700f9 0x128c07a843b0b5a 0x87c12b87cd0a52) (w 0x3be1c680ef0472 0x192015c12d0055 0x19b401580f58fca 0x3bc0d8847d02f2)))) (q (q (q (w 0xae23e817900b2 0x15202cc0830f9d 0x15659f866d019e 0x15440887fb047d) (w 0x2114007891308fa 0x2134032802b0fb2 0x94a015c02b0ff6 0x13c0c280558cf2)) (q (w 0x1f84032800f0056 0xac02781851036 0x374441140ef801e 0xac02780ef030a) (w 0x7ec26e40ef801e 0x351c1a582451342 0x541e9883b02e6 0x3c255884d1566))) (q (q (w 0x13c00e88210a22 0x76077800f0056 0x1f6400e836b0415 0x3c01580ef1042) (w 0x3bc42687fb00ca 0xac1bb804e803b 0x1f6400e8859001e 0x21fc11d401d81de)) (q (w 0x2134032801c8057 0x1f1200ec0ef0ff6 0xae466540ef8106 0x2ec311825d01fe) (w 0x318c02f827481ff 0x205a0c2c00f0ca6 0x1540074239802a 0x1560c2817b030a)))))) (q (q (q (q (q (w 0x111400480030379 0x5e202ac00f00aa 0x2d6c04c41858542 0x1a41238e8f0ac2) (w 0x1b2c36a806f01aa 0x1b7c35586a30e26 0x39c07680e90dc6 0x4b40078cd5058e)) (q (w 0x61432981b080d3 0x1a2037c00f00aa 0x1a6007800903e2 0x2403485af0471) (w 0x7402a81b1001e 0x1a6007818500de 0x26603282a11035 0xc0d340d5801e))) (q (q (w 0x243f080d4834f 0x3c0378069034e 0x16cc083406980aa 0x61403240d5801e) (w 0xd7447a80fe820f 0x5470385d31006 0x3540a1814b021e 0x3c0c2812d02d6)) (q (w 0x35413f87e081ab 0x15400e800f00de 0x11f4100406980d2 0x1be0078099001e) (w 0x1a4037827f0411 0x39a02ac00f00aa 0xeb4705807d08d6 0x36403980c106de)))) (q (q (q (w 0x81c45b8499019e 0x19b463e849f03d2 0x15c069868680d3 0x554531830f1a72) (w 0x137c27881dd1442 0x91c688884b04ba 0x3a407380270d7a 0xa600780ed0052)) (q (w 0x46c04181270f99 0x11f433c802900af 0xa60078069043e 0x188c52281bf17e9) (w 0x16bc02c85d30176 0x87c33c8029001e 0xa623e817900d2 0x23c08980090231))) (q (q (w 0x30cc10f40598606 0x3c02c80690052 0x19b404187cc8053 0x1672034c00f0cf2) (w 0x13c4510834d10da 0x2c4425846309be 0x1b8c2f4859680df 0x1bc20c86a10c36)) (q (w 0x3b40748b030036 0x16cc0138e1d01ce 0x61433c8057001e 0xa402c8069043e) (w 0x1a9c1a5401b801e 0x351c6888dc5125e 0x52c2b08d871aca 0x61470e80270036))))) (q (q (q (q (w 0x16cc02c8069043e 0x19e4077800f0052 0xdc0e6401b801e 0x3c02c847d0036) (w 0x2f2c2f383808037 0x1b4c3718713009a 0x34401240298db6 0x9607380ed01d2)) (q (w 0x3c02a81070035 0xda4402401b803a 0x3c13f81fe806f 0x5c200dc0550036) (w 0x125c031837b1982 0x30ec09080cf01da 0x1bdc41d85610526 0x742c687d9002a))) (q (q (w 0x204424f844f001e 0x494175404d8036 0x344458883e3029e 0x20ec0a5882b19f2) (w 0x1e402685b3002a 0x2044007801d0ff6 0x1fec07b404d8036 0x134410835b109a)) (q (w 0x8fa026c01d0036 0x6c3fd804d0972 0x1f64489800e809b 0x13442687fb00ca) (w 0x8c41a0404d8036 0xa4c15882270572 0x216461d831f019e 0x1e400d804d0fb2)))) (q (q (q (w 0xac00140558036 0x194015c82f001e 0x216442687fb00aa 0xd2a02ac01b009a) (w 0xcc36f883b03fa 0x2c0c49486fd002a 0x30ec090802701a2 0x3c42687fb1c3a)) (q (w 0x15442c800f0006 0x3c0268199003a 0x1e4015401d8036 0x6c0268859003a) (w 0xc00a80308037 0x9e0018812803b 0x144402980a110b9 0x150462981c114f6))) (q (q (w 0x143c1fc85488057 0xce301801a8063 0x1cf435d86d10001 0x2062000c5cf0e6e) (w 0x1ec3e5404d84aa 0x13401f8053902a 0xfe00780330c62 0x1363f2866d18c5)) (q (w 0x13d400085af06b1 0xb5c4848d2909c2 0x13400783510316 0x6007863100a6) (w 0x17c0e684171061 0x3c31880530002 0x6019801b007e 0x209c3e6801d1061))))))) (q (q (q (q (q (q (w 0x56c3e6401d801e 0x34a474f8a9a807f 0x4cc16b87591212 0x12a419b85550236) (w 0x1f144e78a2d1756 0xfc21d836b0fa2 0x6ec10185090a2e 0xfe007847d0c62)) (q (w 0xdac3e8805b0fb5 0x6c007803f003a 0x235a00ec0010066 0x54412835909ea) (w 0x16340078805006e 0xd4406f813b0fca 0xd643e740378316 0x541b582410f8a))) (q (q (w 0x17245b5403f8b1a 0xfc12087cf07c2 0x44c022801506d6 0x62c1a880df006e) (w 0xde31f858d001e 0x229c1aa851b0909 0x90c30f84e109ea 0x20c41498c6b11ae)) (q (w 0x1f6a026c7e50f9a 0x1354026836b11a6 0x4ec16b80270d3a 0x400e8037001e) (w 0x206a000c0330036 0x202a00ec7d3082e 0x4d400e8113011a 0x3c00087d31052)))) (q (q (q (w 0x8dc3e540018066 0x19b43e4401d8fa2 0x6c0e58000806f 0x145412c800a809b) (w 0x345e5400b877e 0x16bc00586bf1a7e 0x187412381510da6 0x97413086db05f2)) (q (w 0xc8c7068cd50316 0x34a41f3818902ce 0x2e00782cb1212 0xd3c1dd85af0621) (w 0x33540c580650092 0x2c00783231c1a 0x2e00d8001009a 0x9842b8831502d9))) (q (q (w 0x62c0bc802f155e 0x24a006c2cb117e 0x7e40fb402f89ee 0x4005800d0093) (w 0x20a407a400d8036 0x60008033001a 0x54689875b005d 0x208c00d86570a5e)) (q (w 0x3c01981e30cda 0x762005c00b0002 0x6c007800b0006 0xa9c11c40018002) (w 0x4d4046400b8cda 0x400587cb001b 0x122005c66d0036 0x105c401402f9aba))))) (q (q (q (q (w 0x2aba017c02f0f92 0x98469488bf04be 0xb5c00d40338316 0x4005802f0066) (w 0x1c9c412400b8036 0x2012017c0150c06 0x4301802f1aba 0xd62005c00b0036)) (q (w 0x35e40c780df0b92 0xa9c10d81a90f2a 0xbe007814b0b6a 0x1f3a019c2cb02c5) (w 0xbc032801506d6 0x543f4402f801e 0xbe017800f18a2 0x383457e84d505d1))) (q (q (w 0x62c019402f805e 0x19402240339b5e 0x3c089880b18c6 0x6c000800b005e) (w 0x17241ac818e805f 0x62c2da821b0f2a 0x2012022c00f06a2 0x209400a80498276)) (q (w 0xcc06f80450056 0x31a40e0818b06a2 0x400d800b005e 0x246c62a80188017) (w 0xae29785eb063e 0x12a44118c710ec1 0x254a017c43b0cda 0xc3d98771072e)))) (q (q (q (w 0xbe0078ec1005e 0xbc0e6841702f5 0x3c00580010036 0x2c00d800f03ce) (w 0x20f40bf8edc805f 0x9c39380150952 0x400d800f0226 0x6a019c00b005e)) (q (w 0x2092000c0010e4e 0x6c00a80010c06 0xc03b40018066 0xbc0198001001e) (w 0x38409840018016 0x2a2c1b780208017 0x3e25480731446 0x6e00082df191d))) (q (q (w 0x3f2017c0010519 0x30c13740338002 0x25aa022c00104a2 0x43417c404d89ea) (w 0x14e4848d2909ea 0x10658480410211 0x47c4f7804b01d9 0x27a025c001051e)) (q (w 0x156000849f0cda 0x15e48483571a51 0xc0202dc0010d29 0x2664311845f1996) (w 0x18a405a40658ba6 0x1be2e9899900d3 0x215403bc2d10789 0xc5c5ca839e80f3)))))) (q (q (q (q (q (w 0x1ee0008a7f1152 0x8203ec513026d 0x9aa038c07100ea 0x413740758002) (w 0x23600086548107 0x9c2047c0010cf5 0x413940938002 0x27e00080c28133)) (q (w 0x942050c0010189 0x412640b18002 0x2ee0008156816b 0x98a060c00102c9) (w 0x41dc40c38002 0x34e00082e6818b 0x1b6206ac0010ccd 0x407240d98002))) (q (q (w 0x3be00086f281cb 0x1c3207ac0010de9 0x438f40f78002 0x3fe000875081fb) (w 0x1232083c0010981 0x436e41098002 0x4960008776821b 0x1eb2093c0011685)) (q (w 0x400241358002 0x4de000878c800b 0x1e7a0a5c00109b5 0x43d8414f8002) (w 0x5560008d1c82a3 0x38020abc0010f7d 0x43e0415b8002 0x59600084c482c7)))) (q (q (q (w 0x21c20b5c00110d1 0x41d3416d8002 0x62e000887a82f7 0x2e20c7c0011105) (w 0x43ae40b98002 0xf6000803c834f 0x21ba05ec0010179 0x418441a98002)) (q (w 0x2ce00080b28363 0xa420ddc00108b1 0x40b041bd8002 0x57e000815e82c3) (w 0x5620dfc001051d 0x40c941598002 0x4a600081288327 0xdfa09fc001027d))) (q (q (w 0x413641c18002 0x38e00080e28397 0x7a0d7c001035d 0x418d401f8002) (w 0x600080fa839b 0x2a2415f82cf0421 0x203a07dc68910ba 0x78401341d9987a)) (q (w 0x175c03441e7802a 0x1a62e1807b0182 0x1f2403dc2930065 0x7c64648a0283d3) (w 0x203a0cfc19f10a9 0x78c4164027804e 0x207c001882283ef 0x3f40be81b683f3))))) (q (q (q (q (w 0x7f60708122836f 0x64c15c81610761 0x6ca0ffc11f037e 0x1f240f280e502fa) (w 0x64c0df8161002a 0x6dc3ec40e583fe 0x6fc0b080b5035e 0x107a0b0c1ff0326)) (q (w 0x58407281930572 0xec05580c881cb 0x3a40358e070d7a 0x2d404980ed01ce) (w 0x5407287dd08fa 0x35ec2488b388077 0x17946d28d8d0b3a 0x8843af843f0c1a))) (q (q (w 0x6940b9819d042e 0x2d40a180c119f2 0x3942d9847d02f2 0x24e05c80151012) (w 0x8141078b890ebd 0x34c07e82b5034a 0x2014049803b0572 0x7c409811f016a)) (q (w 0x8aa01dc01501ca 0x230c33883450c4a 0x4cc04540938076 0x3840d2875f01fe) (w 0xcc4179825b056a 0x24c15c80d301fa 0x47c07280b50076 0x15a443e80b908fa)))) (q (q (q (w 0x203a01dc0151022 0xee00a803b005e 0x15a42ef82d100ad 0xec0138b311626) (w 0x170400a80e5023e 0x1a0c0b98da48077 0x184454c85e5034a 0x31b410b876f087e)) (q (w 0x3942d980b5101a 0x36946bd8cde8117 0x184403385e5013a 0x1dbc365843f02b6) (w 0x88459c86e50dbe 0x3942b48217043a 0x1fec01d847d02f2 0x7745c680ba8127))) (q (q (w 0x24c055c335033a 0xbcc17a8b7502e6 0x5e405a85690116 0x47c5818b1308fa) (w 0x22e41780e50b66 0x183408b843f0271 0x74c2f28509041a 0xc8c14e8d8d168e)) (q (w 0x392405a81a501c2 0x139c5ec809c8127 0x30467c80931672 0x203403282170286) (w 0x2c0c23e8179002a 0x3942d9811f0076 0x112415540938ba6 0x1c2404e86a109c6)))))))) (q (q (q (q (q (q (q (w 0xd3c1a9859a8193 0x1b2c033815a81a7 0x87459c86df0192 0x11f40bc80e50ad2) (w 0x3246d041178076 0x6840ce806703ba 0x34c09cc117066a 0xbcc17a8b7502e6)) (q (w 0x11f40bc80b50ad2 0x47c01d8b031626 0x3220b0c0e50b66 0x15a459c811702ee) (w 0xec23e817901ca 0x22c0b0809282ef 0x1a1c30a82948127 0x18342f286830222))) (q (q (w 0x85c1108763087e 0x16cc589833301e2 0x16741a186808223 0x183403385e51b4a) (w 0x1c4c365843f02b6 0x88459c86df0ec6 0x3942b48217043a 0x2dd40b980ab02f2)) (q (w 0x15a408882f305ea 0x2c4c23e8179016a 0x3942d9811f1606 0x22e04580930ba6) (w 0x5cc2f28d8d022d 0x30421f81a50c1a 0x31b403282170ece 0x2c0c58980b5101a)))) (q (q (q (w 0x1fb408f80e50076 0x4e2032c5d30172 0xbcc17a8b7502e6 0x5e405a856900ca) (w 0xec5818b1308fa 0x2e43f6811f01ca 0x24e0cd80ec80cb 0x2ae072811f101a)) (q (w 0x24e08f809301c9 0x15a46d08b670191 0x394581847d02f2 0xcd4166811f0076) (w 0x47c03280ab0126 0x2e442288270fda 0x139c6c840658116 0x19c0358c3b0117))) (q (q (w 0x4bc2e2406b81ca 0x239c2bf8ae3017e 0x30c2e98015075e 0x392407080b5050a) (w 0x24e21f806f0182 0x634117820f0c19 0x1db421f8093071e 0x39405c806300da)) (q (w 0x1bc06081a50ba6 0x215408f80ed016a 0xaf41f2406580ca 0x15a410c817700c2) (w 0x11f40ca85b30412 0x5400180b91606 0x18608f80e50076 0x77405d80c90d9d))))) (q (q (q (q (w 0x5cc0d0819d00ce 0x203419a82f316ea 0x82405a856900c2 0x2c0c23e81950b66) (w 0x47c072803b0172 0x18623e806503ee 0x18442a801f10ad 0x3504010401f80ca)) (q (w 0x3842948b9d0fea 0x7e00f84a30676 0x27422484ef0555 0x3ea030c5690d42) (w 0x18467c851d064a 0x1b2c05d87070dc6 0x2c0c23e81790dbe 0x177c31f856905b6))) (q (q (w 0x47c01d8b131662 0x43464d406581ca 0x2c4c36f80650022 0x39408f8b310bbe) (w 0xb6c18c847d02f2 0x2c4c31f86570ad2 0xec59880b90bbe 0x7c0f380e5023e)) (q (w 0x7c279803a80cb 0x215a00fc01f1886 0x1704032801f00d2 0x211c0f78856803f) (w 0x5401380e50172 0x3240aa8cf88077 0x363436f86e30d96 0x1d8421f860d0bca)))) (q (q (q (w 0x15a410b821d0442 0x5e45818b130b66 0x39405c88190fc2 0x5440181f9103e) (w 0x22a032c01f023e 0xa2c0b981a100ce 0x1f8458180b5019e 0xbcc05c88190b66)) (q (w 0xb40e880650666 0x5440184ab0ba6 0x7c40f80e5023e 0x33e4030402d99ca) (w 0x1b8c36587070176 0xb42ef8b310dbe 0x7e42d98b131606 0x200c08f8569103e))) (q (q (w 0x20643f08179002a 0xbc072801f0172 0x196405b88cc805b 0x1b40d640618a22) (w 0x50c10b866b0346 0x193c2f289990c1a 0x5433a8def0c46 0xae431a406581ca)) (q (w 0x152426a841d00ca 0x1f74405851112ae 0x20242d9801f023e 0x19607280b9002a) (w 0x363411680250dc5 0x6c2f2866b0d62 0x19440282651a8a 0x1f7440584ab10fa)))))) (q (q (q (q (q (w 0x203c0138b130ad2 0x47c0168015003e 0xaa402b401b81ca 0x2c4c00d8b310bbe) (w 0xc8c00a8569004e 0xb409d80e5023e 0x16cc1c5401b805e 0x200a00fc7d10fae)) (q (w 0x6c00a87c9020e 0x48403580ec805b 0x1f3400d87c5005a 0x26c3ec40578036) (w 0xdec24040658036 0x111c1f080911442 0xb6423284430c36 0x107c2798a03058a))) (q (q (w 0x1f1401680650c7e 0x14a407280b90fa2 0x2f400d87cb00ae 0x15e083881e805b) (w 0x208a032c01b0fae 0xc01687db020e 0xb600d801500ca 0x39405c8015003d)) (q (w 0x7e016847d0036 0x12e44164065817a 0x7c047802d0066 0x1a600a8065101e) (w 0x229c42f85091835 0x19440780690076 0xb400f808f0376 0xbc00d80b5002a)))) (q (q (q (w 0x6e03981b8802b 0x7e0c5814b0041 0xb604f80a10041 0x140df80e301b2) (w 0x19600a803b81c2 0x48c0e080351021 0x1f7400281bf01fe 0x19600a80e100ca)) (q (w 0x1a6050815f0105 0x5f40c080fd003d 0x2d40e08e490512 0xd4410401f837e) (w 0x6fc03480d7003e 0x19440187e1000a 0x362032c015016a 0x1a4010809f01b6))) (q (q (w 0x1ae05a81bf01c6 0x19440280551029 0x1f3401d87ca80ab 0xee00a80550f92) (w 0x61c2a3807d0a95 0x3841428e490382 0x2d422e8005037e 0x5408f803b02f2)) (q (w 0x158415e802880ab 0x209c19888fd01e2 0xa140c182f31172 0x3b40678043034e) (w 0x5e405a81bf01ce 0xa600a8825023e 0x112405782ff08c5 0x674033869b01ce))))) (q (q (q (q (w 0xca42ba40438342 0x2d1c5bf8197064a 0x3004212838480cb 0xa2c0b980430cfa) (w 0x404032833305e6 0x137c278871700fe 0x1c8404e80ad0112 0x1af435a86b90e26)) (q (w 0x2d45a386e30dbe 0x1ac45898b0302f2 0x3a40768ec103c2 0x10e08f80e7019e) (w 0xffc0a08725104d 0x118c278835d0a32 0x10c35e84491096 0x3b4074876300c6))) (q (q (w 0x7345818ec101ce 0x15441287e50052 0x5401d8179023e 0x107c21981f08053) (w 0x7042a587d9127e 0x39243e8824103aa 0x69c1428173139e 0x139c652850d01c2)) (q (w 0x1f3400281bf0242 0xec01487cf0f8a 0x1e2014c015016a 0x3841428e490382) (w 0x1f5c4168005037e 0x5401d80b50052 0x206c05388148053 0x5401d8029102e)))) (q (q (q (w 0x2840af80988053 0x27c0e5403b8042 0xee0c5803a8087 0x1561b0894b1b0d) (w 0xa402b80bd0051 0x19600281df0053 0x2052014c5c10051 0xa600a802900ca)) (q (w 0x1960df817d19e9 0x2dc03085631655 0xc447e83db0a92 0x1f6441d8031825a) (w 0x9fc288800905e2 0x38e2030c0150b1a 0xc2033c1bf0302 0x12ac50f87c90b5e))) (q (q (w 0x1114288847d00c2 0x13a018c01504fe 0x6140df8031052e 0xea018c51108fa) (w 0x6fc0be818101fa 0x11f400f837280c3 0x2d403480130052 0xa423e8373037e)) (q (w 0xc6014803110aa 0xc4036ca2b0051 0x51c093403183be 0x349c1ca84830b26) (w 0x1584288844b046a 0xf6c37e871a80df 0x210434d4073825a 0x349c03781ab079e))))))) (q (q (q (q (q (q (w 0x255c1ed80730c8a 0x230415d8b470cb2 0x21343fd85b51626 0x4b428888551076) (w 0x4b4358406f802a 0xbdc17a86de80e7 0x4b456f821480f3 0x6d4039807900e6)) (q (w 0xa403780091092 0x1f5c00487d880df 0xc4014806f00e7 0x202c3ee8f0c80df) (w 0xc4222806f0f92 0xe2a018c06d0052 0x543e787d70b6a 0xc6017803080df))) (q (q (w 0x49201ec03d10a9 0x23c01e80c50166 0x1b4014803108fa 0x20ea018c0310a7e) (w 0x1b600a8839021e 0x20b423e81bd02b9 0x1e601880290416 0xb4419882f30119)) (q (w 0x2d40df80690b22 0xc43e68079023e 0x1884225897a80fb 0x1a84086814d15b2) (w 0x1f942b081890d9a 0x1b7c37188c1039a 0x209431f89bd1626 0x1f3408f8b311052)))) (q (q (q (w 0x1fe00a80290062 0x113468583550705 0x1bf4044c8c101a2 0x1b8c36f871300fe) (w 0x47c598807d1626 0x20a43f28825137a 0xc43e680790c7e 0x20b203cc0150052)) (q (w 0xc403c807d93a2 0xc405e882c80f3 0x12403c853f00f2 0x32a014c0310052) (w 0x540f584a30876 0xd141fa81688063 0x205c01484a30676 0x12600a883b002a))) (q (q (w 0x11f40368aa3143d 0x54014883b0092 0x2cc416880528093 0xb4418a8049023e) (w 0x16c3e740498092 0x12600a80290092 0x204412d85ad0015 0x2e01484a30cda)) (q (w 0x7d413c837b1cc9 0x52400b8457141e 0x128c04281bf01c6 0x6fc0fe40178876) (w 0xa400b82330452 0x2d4c1cb876e802f 0x211476d80470282 0x2c0c24c837b071a))))) (q (q (q (q (w 0x128c08f852901c2 0x14a401840538052 0x2c00b805300f3 0x340a005c1790052) (w 0x36c0fa81570306 0x7040a5802108ae 0x5405a81bf01c6 0x6940be80fc802f)) (q (w 0x14e05a81c1002e 0x1bda005c00b0091 0x14c00a80230306 0x2e024800b0b6a) (w 0x6fc07089370119 0xb4447140238016 0x4f2029c0290cda 0xe3413c8a0f0c52))) (q (q (w 0x1fe21d84a318ba 0x2c01181e100a5 0x105c01887d88017 0x8e014800b0a52) (w 0x2c08380370051 0x2c2422383588063 0x158453c84f31406 0x5e4014807f0fa2)) (q (w 0x8c00587c5019a 0xa2011c0310092 0x72011c023082e 0x8c2d785b506d6) (w 0x2e02480290016 0x19a200ec02d0f8d 0x2f4c26a8a630802 0x1940b9816d1032)))) (q (q (q (w 0x33c0b88157010e 0x200c07680e700c6 0x6fc7248067003a 0xa408f881b0382) (w 0x6442548094803b 0x8e401856f09fe 0x2de450084d502d5 0x1d8435e80630266)) (q (w 0x15407380ed01d2 0x1f8400e80231db6 0xa421d8821023e 0x248c1938672803b) (w 0x60c6f182831756 0x16d402781c1037e 0x2d421d801d0b5e 0x2c02480291042))) (q (q (w 0x5ec0338020803b 0x12a403482f309aa 0xb4440183311212 0x2d401481bf03c2) (w 0x1c448a4023823e 0x92c0bd81c70032 0x1d8426a84a90266 0x7840b789091006)) (q (w 0x1f2c00e80230792 0x2e014843b0016 0xccc03182170559 0xa1c067811f01d6) (w 0x6fc0c1828305e6 0x16c005401d816a 0x1e40cf400b8052 0x8e00580290a82)))))) (q (q (q (q (q (w 0x67c01181db103d 0x8e00580290a82 0x41c33681d90fad 0x2c01481c50052) (w 0x279c40f40238046 0x2e01180290016 0x1c240768143012d 0x47c15c86b701aa)) (q (w 0x9411140238b5e 0x75c36d86e30dd2 0x2c198833505ea 0x44c01180258092) (w 0x47c47e85610052 0x13c024800b0b5e 0x11f4150827f003a 0x43431040238016))) (q (q (w 0x34ac36f844b0576 0x9469c80d28063 0x59c02382d115f6 0x18fc4de86570ac2) (w 0x82012c0491662 0xbcc03384a902f6 0x1fb4484868909aa 0x1a40128a8f107e)) (q (w 0xa405a811f003a 0x522012c0230cae 0xbcc10b817b00ce 0x2424198833509aa) (w 0x47c00e8a8f0952 0x12401480250b5e 0xd62012c0230cae 0x16bc12481670062)))) (q (q (q (w 0x7459887ab0ac2 0x9440587dd023e 0x11f4011863f137a 0x12400580290226) (w 0x16401e80728047 0x44c23e85410232 0xc62e4804c804b 0x13540bd812b0035)) (q (w 0x1a414e8b090426 0x37c01f401b816a 0x2c01484a90036 0x15841248a790fa6) (w 0xa4019863f0092 0x374016401b8046 0x273c141828701ee 0x8c05a801b0fa2))) (q (q (w 0x6e01480330cae 0x3c05884530085 0xcc00d82410952 0x5431f80230052) (w 0x6fc011802503d2 0x3e00580290226 0x2d40348013003d 0xa42a0819f06e6)) (q (w 0x3cc0a8401b88fa 0xec016802101ea 0x339c033401f80d2 0x1a41688013003e) (w 0xc8c32b80b5023e 0x2c00781bf0036 0x3c0df801b03b2 0x1ec3eb40138016))))) (q (q (q (q (w 0x3e014800f0026 0x2c0c15e86cd0d4d 0xa8419880f10666 0x3682009c11f04fe) (w 0x4c3588b030392 0x47c460827f0542 0x1a82009c00b0092 0x7b435b87130112)) (q (w 0x9fc15080131606 0x2c08f8b131182 0x440938c9a8027 0x32045818afb03da) (w 0x2c4c460865705a2 0x12431f89bd023e 0x4600780130016 0x4400580250051))) (q (q (w 0x158453c83588027 0x3600687d28037 0x138442e82030081 0x1424127401f8a2a) (w 0x46c08e8555044a 0x2c24377840f09aa 0x6c1e1871b0386 0x6246c480310052)) (q (w 0x16d4005856114f2 0x2c2406f401b8092 0x158453c801b09c2 0x6e00580490b6a) (w 0x1d642aa823d066d 0x45408d811d0a12 0xf0c38b8747081e 0x12a421d87c50016)))) (q (q (q (w 0x3e2011c7d10052 0x2f1c01682f30bca 0x145c19b848f10ba 0x9601484a907ee) (w 0x1f44012801f0045 0x10ec25480310036 0xa41b5800d0f8a 0x36005863f0092)) (q (w 0x4c006805b00dd 0x2c23e80290022 0x174016400d801e 0x1c42bc8367075a) (w 0x33ac05a817b014a 0x2ef4179816f0eda 0x12a401c885505a2 0x3c005847d0876))) (q (q (w 0xa402d87d7023e 0x414407400f801a 0x3402d87d7001e 0xa44f3800b0052) (w 0x360d7803a8017 0x3e0058dc11801 0x460058077004d 0x272a009c50f1385)) (q (w 0x73a00dc0210212 0x66441181c100c2 0x7e00581bf016a 0xa1c06c81810361) (w 0x2473e81bf016a 0x6fc034806b003e 0xb400d401f816a 0xb40c0804a8037))))))))) (q (q (q (q (q (w 0x6fc05a80a90106 0xa1a011c00b08ba 0x8c00d818112ee 0x159c1918069003e) (w 0x47c0df80b50b1a 0x5f4533401f802a 0x5c15c80fd0662 0x5e08f81bf016a)) (q (w 0x208c00b81e110b1 0x9c0018945000e 0x54005858d003e 0x56406380d4802f) (w 0xa1c1418051062e 0x2d4034801b0302 0x53c0fc401b837e 0x159c42b801b037e))) (q (q (w 0x2c00b83230b1a 0x6c013813b002a 0x16342b3801710ae 0x5e00a800b0646) (w 0x159c423801b0005 0x5c00e80150016 0x144063401d8646 0x2d402280750042)) (q (w 0x4421401f837e 0x2c00b801d10ae 0x2c4f188308003 0x60ef8000802f) (w 0x43ed80bd10ad 0xc4c094401d8016 0x7a010c1e5027e 0xa0c143831702b2)))) (q (q (q (w 0x6fc05a80690306 0x6c0c7800c803f 0x9c0df801f0ace 0x360058015003a) (w 0x117400180210fad 0x77c00e8001001a 0x216401a87da8003 0x1ffc0028009017a)) (q (w 0x3600a80010016 0x2c00689d110ad 0x280404081d2801b 0x155403880190146) (w 0x71c26a817b1362 0x2c04099829d1612 0x27bc0fd8771042e 0x47c2ef8bbd02de))) (q (q (w 0x21440ba836b0fb6 0x19b4411843b0952 0x5a00dc0010016 0x20c400d8857037a) (w 0x99a006c00b001a 0x366c4c583fb0a16 0x23f400740179aea 0x2d5a007c0010b6a)) (q (w 0x35541b185491a42 0x26b40a9801907ae 0x5cc00788450bde 0x1c2c38a873d0e92) (w 0x36540b186fd063e 0x61446080cf01a2 0x16d4002812d1606 0x4318805f00da))))) (q (q (q (q (w 0x3407380150016 0x40028009025a 0x2ef2004c035002a 0x13b458489ef03e6) (w 0x243f8827f0bbe 0x40058005025a 0x48400b4009802a 0x1cc3e787d30b6a)) (q (w 0x2f431880090f8a 0x2600a8001000a 0x34fc2c8872d17a5 0x1884221844d0352) (w 0x171c5ac88270ac2 0x374c26a84e109ea 0x2c0432182a51612 0x85c10c8763087e))) (q (q (w 0x2c0c4f7816f05e6 0x1f3408f85df177a 0x209441481e30416 0x2d400680bd0012) (w 0x2600a80010016 0x3e4e8816510a9 0x13b400981030e35 0x34437e82d11856)) (q (w 0x1441c87f71092 0x54000812d13a2 0x34007812d01ce 0x42c09b400f8012) (w 0x1f5c04780ef026a 0x3c03e401393a2 0x2600680090026 0x26004802b0019)))) (q (q (q (w 0x2c004802f004d 0x2c00281f68013 0x22002c001002a 0x1c002400d88ba) (w 0x2442b883d0b6a 0x3e00a80010016 0x66409885290b59 0x128c67281e1019e)) (q (w 0x2c41e85b5000e 0x3c00a80010012 0x215c2da800703f2 0x24000883d0fb6) (w 0x3e00a800b001a 0x1422280111059 0x2400780030fae 0x5bc3b64005801a))) (q (q (w 0xc0a2819f02fe 0x3400084a30a82 0x3c00180050fae 0x4ec0fc4005801a) (w 0x140058009001a 0xc41c4005805e 0x2c00a800d107a 0x1c08381f8801f)) (q (w 0x2400788570b6a 0x34002800b0002 0x400180568003 0x2409d800d000a) (w 0x50a7e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h10 h12 h14 h15 h28 h44 h58 h59 h64 h76 h78 h79 h81 h91 h100 h116 h120 h122 h123 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4102,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1142 21),(R u37 Z1970 37),(R u120 Z2888 120)⟩,⟨Z289,(R u91 Z1384 91),Z2188,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R u14 (R Z692 u10 10) 14) u142 142),(R (R Z1579 u15 15) u27 27),Z2369,Z3613⟩,⟨(R u91 Z970 91),(R Z1787 u36 36),Z2586,Z3999⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4131,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1199,Z2026,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z401,(R u21 Z1452 21),Z2252,Z3325⟩,⟨(R u14 (R u12 Z790 12) 14),(R u79 Z1599 79),Z2411,Z3670⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z1851 100),Z2636,Z4028⟩⟩,⟨⟨⟨Z88,Z4149,Z88,Z88⟩,Z1229,(R u120 Z2057 120),(R u57 Z3111 57)⟩,⟨Z455,(R u14 Z1506 14),(R Z2299 u173 173),Z3445⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1654 u128 128),Z2435,Z3820⟩,⟨(R u21 Z1049 21),(R u37 Z1885 37),(R u101 (R u85 Z2742 85) 101),Z4048⟩⟩,⟨⟨Z139,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u91 (R u79 Z557 79) 91),Z1537,(R u14 Z2339 14),Z3522⟩,⟨Z924,Z1732,(R u57 Z2490 57),Z3908⟩,⟨(R u21 Z1083 21),(R u37 Z1910 37),Z2797,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4117,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1159 85),(R Z1983 u167 167),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨(R (R Z321 u5 5) u15 15),(R (R u91 Z1392 91) u123 123),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u79 Z755 79),(R u91 Z1584 91),Z2382,Z3639⟩,⟨(R u91 Z980 91),(R u100 Z1797 100),(R Z2592 u122 122),Z4011⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4135,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u120 Z1215 120),(R u120 (R u100 Z2043 100) 120),(R u121 Z2942 121)⟩,⟨Z405,(R u85 Z1475 85),(R u100 Z2260 100),Z3352⟩,⟨(R u12 Z794 12),Z1614,(R u79 Z2415 79),Z3692⟩,⟨Z1020,(R u100 Z1862 100),(R (R Z2644 u116 116) u123 123),Z4033⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4156,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1254 57),(R u57 Z2074 57),Z3129⟩,⟨(R (R Z507 u76 76) u78 78),(R u14 Z1512 14),(R u101 Z2311 101),Z3489⟩,⟨Z897,(R Z1658 u128 128),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3825⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1892 101),Z2770,Z4068⟩⟩,⟨⟨(R u12 Z152 12),Z1331,Z2147,Z3193⟩,⟨(R (R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44) u140 140),(R Z1547 u78 78),Z2343,Z3546⟩,⟨(R Z930 u81 81),(R u100 Z1750 100),Z2541,Z3912⟩,⟨(R u85 Z1105 85),(R u101 Z1933 101),Z2824,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4122,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1169 85),(R u101 Z1995 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨(R u79 Z343 79),(R u91 Z1424 91),Z2214,(R (R Z3262 u123 123) u128 128)⟩,⟨(R u79 Z772 79),Z1588,Z2388,Z3645⟩,⟨Z990,(R u100 Z1801 100),Z2606,Z4019⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4140,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1219,(R u120 Z2047 120),Z3052⟩,⟨(R u1 Z421 1),(R u85 Z1488 85),(R Z2272 u76 76),Z3373⟩,⟨(R u79 Z811 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2420,Z3756⟩,⟨Z1036,(R (R u100 Z1868 100) u116 116),Z2651,Z4039⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4160,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1271 121),(R u121 Z2096 121),(R u121 Z3143 121)⟩,⟨(R u12 Z516 12),(R u14 Z1516 14),(R u101 Z2320 101),Z3496⟩,⟨Z903,(R u37 (R u1 Z1677 1) 37),Z2474,Z3870⟩,⟨(R u85 Z1066 85),(R u101 Z1898 101),(R Z2777 u56 56),Z4072⟩⟩,⟨⟨(R u100 Z174 100),(R Z1339 u122 122),Z2161,(R (R Z3206 u122 122) u128 128)⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1552 u78 78),(R u14 Z2347 14),Z3555⟩,⟨(R Z934 u81 81),(R u100 Z1754 100),Z2560,Z3917⟩,⟨(R u85 Z1109 85),(R u101 Z1939 101),(R u120 Z2838 120),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4126,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1187,(R u101 Z2000 101),(R u57 Z2925 57)⟩,⟨Z372,Z1431,(R Z2221 u123 123),Z3319⟩,⟨(R u79 Z776 79),(R u79 Z1595 79),(R Z2404 u15 15),Z3663⟩,⟨Z1002,Z1817,(R Z2617 u179 179),Z4024⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4145,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u120 Z1224 120),(R u120 Z2051 120),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨(R u65 Z441 65),Z1500,(R u37 Z2284 37),Z3388⟩,⟨(R (R Z829 u76 76) u78 78),Z1640,(R u79 Z2426 79),Z3811⟩,⟨(R Z1040 u116 116),(R u37 Z1876 37),(R u37 (R u21 Z2716 21) 37),Z4043⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4167,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1293,(R u121 Z2109 121),Z3166⟩,⟨(R u79 Z551 79),(R u14 Z1520 14),Z2332,Z3506⟩,⟨Z920,(R u101 (R u65 Z1703 65) 101),(R Z2485 u128 128),Z3903⟩,⟨(R u21 Z1078 21),(R u37 Z1906 37),(R u120 Z2793 120),Z4077⟩⟩,⟨⟨(R u100 Z186 100),(R u91 Z1370 91),(R Z2168 u122 122),Z3211⟩,⟨(R u14 Z674 14),(R (R Z1574 u15 15) u27 27),Z2358,Z3608⟩,⟨(R Z957 u27 27),Z1763,(R (R Z2566 u58 58) u178 178),Z3989⟩,⟨(R u21 Z1130 21),(R u37 Z1959 37),(R u120 Z2842 120),Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4114,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1144 21),(R u37 Z1971 37),(R u120 Z2889 120)⟩,⟨(R (R Z294 u69 69) u78 78),(R (R u91 Z1389 91) u123 123),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R u14 (R Z693 u10 10) 14) u142 142),(R u91 Z1580 91),Z2372,Z3632⟩,⟨(R u91 Z971 91),(R Z1788 u36 36),(R (R Z2588 u116 116) u122 122),Z4001⟩⟩,⟨⟨⟨Z35,Z4132,Z35,Z35⟩,(R Z1205 u56 56),(R (R Z2034 u36 36) u56 56),(R u121 Z2939 121)⟩,⟨Z402,(R u21 Z1456 21),(R u100 Z2254 100),Z3326⟩,⟨(R u14 Z791 14),Z1606,(R u79 Z2412 79),Z3689⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z1853 100),Z2639,Z4029⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4151,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1235,Z2064,(R u57 Z3112 57)⟩,⟨Z495,Z1507,(R u101 Z2304 101),Z3446⟩,⟨Z883,(R Z1655 u128 128),Z2439,Z3821⟩,⟨(R u21 Z1050 21),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101),Z4049⟩⟩,⟨⟨Z141,Z1325,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z558 91),Z1539,Z2340,Z3524⟩,⟨Z925,(R Z1734 u36 36),Z2511,Z3909⟩,⟨(R u21 Z1085 21),(R u37 Z1911 37),Z2804,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4118,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1166 85),(R u101 Z1985 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨(R u79 Z331 79),(R (R u91 Z1393 91) u123 123),Z2198,(R (R Z3258 u123 123) u128 128)⟩,⟨(R u79 Z757 79),(R u91 (R u79 Z1585 79) 91),Z2383,Z3641⟩,⟨(R u91 Z982 91),(R u100 Z1798 100),(R (R Z2593 u116 116) u122 122),Z4013⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4136,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1216,(R u100 Z2044 100),(R u121 Z2943 121)⟩,⟨Z406,(R u85 Z1478 85),Z2261,Z3357⟩,⟨(R u12 Z795 12),Z1620,Z2416,Z3694⟩,⟨Z1023,(R (R u100 Z1865 100) u116 116),(R (R Z2645 u116 116) u123 123),Z4035⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4157,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1256 u27 27),(R u57 Z2076 57),(R u121 Z3132 121)⟩,⟨(R (R Z508 u76 76) u78 78),Z1513,(R u101 Z2313 101),Z3491⟩,⟨Z898,Z1659,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u85 Z1060 85),(R u101 Z1894 101),Z2771,Z4069⟩⟩,⟨⟨(R u12 Z155 12),(R Z1336 u122 122),Z2150,Z3194⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R Z1549 u78 78),(R u14 Z2344 14),Z3547⟩,⟨(R Z931 u81 81),(R u100 Z1751 100),Z2547,Z3913⟩,⟨(R u85 Z1106 85),(R u101 Z1934 101),(R Z2829 u56 56),Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4123,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1170 85),(R u101 Z1996 101),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨(R u79 Z346 79),(R u91 Z1425 91),(R Z2217 u123 123),(R Z3263 u123 123)⟩,⟨(R u79 Z773 79),(R u79 Z1589 79),Z2390,Z3649⟩,⟨Z992,Z1808,Z2613,Z4020⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4141,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u120 Z1221 120),(R u100 Z2048 100),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨(R (R Z429 u10 10) u137 137),(R u85 Z1490 85),Z2276,Z3375⟩,⟨(R u79 Z812 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2421 79),Z3757⟩,⟨(R Z1037 u116 116),(R (R u100 Z1869 100) u116 116),Z2656,Z4040⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4161,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 (R u91 Z1274 91) 121),(R u121 Z2100 121),(R u121 Z3144 121)⟩,⟨(R u12 Z521 12),(R u14 Z1517 14),Z2325,Z3500⟩,⟨Z904,(R u37 (R u1 Z1678 1) 37),(R Z2482 u128 128),Z3898⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1901 101),(R u120 Z2790 120),Z4073⟩⟩,⟨⟨(R u100 Z177 100),(R Z1340 u122 122),(R Z2164 u122 122),(R (R Z3207 u122 122) u128 128)⟩,⟨(R u79 Z656 79),Z1553,(R u14 Z2348 14),Z3557⟩,⟨Z936,Z1755,(R (R Z2562 u58 58) u178 178),Z3981⟩,⟨(R u85 Z1111 85),(R u101 Z1941 101),(R u120 Z2839 120),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4127,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1190,Z2009,(R u57 Z2926 57)⟩,⟨Z393,(R Z1446 u76 76),(R Z2222 u123 123),Z3321⟩,⟨Z777,(R u91 (R u79 Z1596 79) 91),(R Z2406 u15 15),Z3665⟩,⟨Z1008,(R u100 Z1845 100),(R (R Z2618 u59 59) u179 179),Z4025⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4146,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u120 Z1226 120),(R u120 (R u100 Z2054 100) 120),(R (R (R Z3103 u116 116) u123 123) u128 128)⟩,⟨(R u65 Z443 65),Z1501,(R u37 Z2285 37),Z3422⟩,⟨(R u21 (R u1 Z836 1) 21),Z1643,(R u79 Z2427 79),Z3816⟩,⟨(R Z1041 u116 116),(R u37 Z1878 37),(R u37 (R u21 Z2719 21) 37),Z4044⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2112,Z3168⟩,⟨(R u91 Z554 91),Z1527,(R u14 Z2333 14),Z3517⟩,⟨Z921,(R u101 (R u65 Z1704 65) 101),(R Z2486 u128 128),Z3904⟩,⟨(R u21 Z1080 21),(R u37 Z1907 37),(R u120 Z2794 120),Z4078⟩⟩,⟨⟨(R Z188 u76 76),(R u91 Z1372 91),(R Z2169 u122 122),Z3225⟩,⟨(R u14 Z681 14),(R Z1575 u27 27),Z2361,Z3610⟩,⟨(R Z962 u27 27),Z1765,(R (R Z2567 u58 58) u178 178),Z3990⟩,⟨(R u21 Z1131 21),(R u37 Z1960 37),Z2849,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4115,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1156 85),(R u37 Z1972 37),(R u120 Z2895 120)⟩,⟨(R (R Z297 u69 69) u78 78),(R (R u91 Z1390 91) u123 123),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R u14 (R Z697 u10 10) 14) u142 142),(R u79 Z1582 79),(R Z2377 u78 78),Z3633⟩,⟨Z972,(R Z1789 u36 36),(R (R Z2589 u116 116) u122 122),Z4003⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4133,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1206 u56 56),(R (R Z2037 u36 36) u56 56),(R u121 Z2940 121)⟩,⟨Z403,(R u21 Z1458 21),Z2255,Z3327⟩,⟨(R u14 Z792 14),Z1608,Z2413,Z3690⟩,⟨Z1017,(R u100 Z1855 100),(R (R Z2641 u116 116) u123 123),Z4031⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4152,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 Z1242 57),(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨Z505,(R u14 Z1510 14),(R u101 Z2307 101),Z3447⟩,⟨Z894,(R Z1656 u128 128),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3823⟩,⟨(R u21 Z1052 21),(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101),Z4065⟩⟩,⟨⟨(R u12 Z146 12),Z1326,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z570 12),Z1541,Z2341,Z3525⟩,⟨Z927,(R Z1735 u36 36),(R u121 Z2516 121),Z3910⟩,⟨(R u85 Z1103 85),(R u37 Z1912 37),Z2806,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4119,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1167 85),(R u101 Z1986 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨(R u79 Z334 79),(R u91 Z1421 91),Z2201,(R (R Z3259 u123 123) u128 128)⟩,⟨(R u79 Z759 79),(R u91 Z1586 91),Z2385,Z3642⟩,⟨(R Z985 u81 81),(R u100 Z1799 100),Z2594,Z4015⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4138,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u120 Z1217 120),(R u120 Z2045 120),(R u121 Z2944 121)⟩,⟨(R u1 Z417 1),(R u85 Z1481 85),(R u100 Z2263 100),Z3359⟩,⟨(R u12 Z796 12),(R (R Z1627 u28 28) u160 160),(R u79 Z2417 79),Z3696⟩,⟨Z1027,(R u100 Z1866 100),(R Z2646 u123 123),Z4036⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4158,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 (R u91 Z1265 91) 121),(R u57 Z2080 57),(R u121 Z3137 121)⟩,⟨(R (R Z511 u76 76) u78 78),(R u14 Z1514 14),(R u101 Z2316 101),Z3493⟩,⟨Z899,(R u37 (R u1 Z1666 1) 37),Z2462,Z3866⟩,⟨(R u85 Z1062 85),(R u101 Z1895 101),Z2773,Z4070⟩⟩,⟨⟨(R u12 Z158 12),(R Z1337 u122 122),Z2154,Z3204⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44) u140 140),(R Z1550 u78 78),(R u14 Z2345 14),Z3550⟩,⟨(R Z932 u81 81),(R u100 Z1752 100),Z2551,Z3915⟩,⟨(R u85 Z1107 85),(R u101 Z1936 101),(R Z2830 u56 56),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4124,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1180,(R u101 Z1998 101),(R u57 Z2923 57)⟩,⟨Z353,(R u91 Z1427 91),(R Z2219 u123 123),Z3317⟩,⟨(R u79 Z774 79),(R u91 (R u79 Z1591 79) 91),Z2394,Z3651⟩,⟨Z995,Z1809,(R (R Z2615 u59 59) u179 179),Z4021⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4142,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1222,(R u120 (R u100 Z2049 100) 120),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨(R u65 Z434 65),(R u85 Z1493 85),(R u37 Z2278 37),Z3378⟩,⟨(R u79 Z813 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u79 Z2424 79),Z3773⟩,⟨(R Z1038 u116 116),(R (R u100 Z1870 100) u116 116),Z2662,Z4041⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4165,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 (R u91 Z1277 91) 121),(R u121 Z2102 121),(R u121 Z3150 121)⟩,⟨(R (R Z538 u15 15) u27 27),Z1518,Z2329,Z3501⟩,⟨Z906,(R u101 (R u65 Z1692 65) 101),Z2483,Z3900⟩,⟨Z1076,(R u101 (R Z1904 u69 69) 101),(R u120 Z2791 120),Z4074⟩⟩,⟨⟨(R u100 Z180 100),(R u91 Z1368 91),(R Z2166 u122 122),(R Z3209 u122 122)⟩,⟨(R u79 Z660 79),Z1557,(R u14 Z2349 14),Z3559⟩,⟨Z943,Z1757,(R (R Z2563 u58 58) u178 178),Z3983⟩,⟨(R u85 Z1112 85),Z1957,(R u120 Z2840 120),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4128,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1193,Z2011,(R u57 Z2927 57)⟩,⟨Z396,Z1447,Z2250,Z3322⟩,⟨(R u14 (R u12 Z788 12) 14),(R u91 Z1597 91),(R Z2408 u15 15),Z3666⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1846 100),(R (R Z2619 u59 59) u179 179),Z4026⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4147,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u120 Z1227 120),(R u100 Z2055 100),Z3105⟩,⟨(R u65 Z447 65),(R u14 Z1503 14),(R u37 Z2287 37),Z3427⟩,⟨(R u21 (R u1 Z842 1) 21),Z1646,(R u79 Z2428 79),Z3817⟩,⟨(R u21 Z1046 21),(R u37 Z1880 37),(R u37 (R u21 Z2720 21) 37),Z4045⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2117,Z3178⟩,⟨(R u91 (R u79 Z555 79) 91),Z1530,Z2335,Z3519⟩,⟨Z922,Z1712,(R Z2487 u128 128),Z3905⟩,⟨(R u21 Z1081 21),(R u37 Z1908 37),(R u120 Z2795 120),Z4081⟩⟩,⟨⟨(R u14 Z262 14),(R u91 Z1375 91),Z2170,Z3226⟩,⟨(R u14 Z687 14),(R (R Z1576 u15 15) u27 27),Z2366,Z3611⟩,⟨(R u91 Z967 91),Z1782,Z2574,Z3995⟩,⟨(R u21 Z1133 21),(R u37 Z1961 37),Z2850,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4116,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1157 85),(R u37 Z1974 37),(R u120 Z2901 120)⟩,⟨(R (R Z298 u69 69) u78 78),(R (R u91 Z1391 91) u123 123),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z751 79),Z1583,(R Z2379 u78 78),Z3635⟩,⟨(R u91 Z979 91),(R u100 Z1796 100),(R (R Z2591 u116 116) u122 122),Z4006⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4134,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1213,(R u100 Z2042 100),(R u121 Z2941 121)⟩,⟨Z404,(R u21 Z1461 21),(R u100 Z2257 100),Z3328⟩,⟨(R u14 Z793 14),Z1609,Z2414,Z3691⟩,⟨Z1018,(R u100 Z1857 100),(R (R Z2642 u116 116) u123 123),Z4032⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4153,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1245 57),(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨(R (R Z506 u76 76) u78 78),Z1511,(R u101 Z2310 101),Z3488⟩,⟨Z896,(R Z1657 u128 128),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3824⟩,⟨(R u21 Z1057 21),(R u101 Z1890 101),Z2753,Z4066⟩⟩,⟨⟨(R u12 Z149 12),Z1328,Z2144,Z3192⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44) u140 140),Z1544,(R u14 Z2342 14),Z3545⟩,⟨Z929,(R u100 Z1749 100),(R Z2537 u81 81),Z3911⟩,⟨(R u85 Z1104 85),(R u37 Z1913 37),Z2823,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4121,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1168 85),(R u101 Z1987 101),(R (R u120 Z2909 120) u128 128)⟩,⟨(R u79 Z335 79),(R u91 Z1422 91),Z2211,(R (R Z3260 u123 123) u128 128)⟩,⟨(R u79 Z771 79),(R u79 Z1587 79),Z2387,Z3644⟩,⟨Z989,(R u100 Z1800 100),Z2600,Z4017⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4139,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u120 Z1218 120),Z2046,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u1 Z420 1),(R u85 Z1482 85),(R u100 Z2266 100),Z3372⟩,⟨Z797,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u79 Z2418 79),Z3752⟩,⟨Z1029,(R (R u100 Z1867 100) u116 116),Z2649,Z4037⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4159,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u121 Z1268 121),(R u121 Z2093 121),(R u121 Z3138 121)⟩,⟨Z512,Z1515,(R u101 Z2317 101),Z3495⟩,⟨Z901,(R u37 (R u1 Z1672 1) 37),Z2465,Z3868⟩,⟨(R u85 Z1064 85),(R u101 Z1896 101),(R Z2776 u56 56),Z4071⟩⟩,⟨⟨(R Z164 u36 36),(R Z1338 u122 122),Z2156,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u14 Z625 14),(R Z1551 u78 78),Z2346,Z3551⟩,⟨(R Z933 u81 81),(R u100 Z1753 100),Z2557,Z3916⟩,⟨(R u85 Z1108 85),(R u101 Z1937 101),(R u120 Z2837 120),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4125,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,(R u101 Z1999 101),(R u57 Z2924 57)⟩,⟨Z365,(R u91 Z1429 91),(R Z2220 u123 123),Z3318⟩,⟨(R u79 Z775 79),(R u91 Z1592 91),Z2399,Z3661⟩,⟨Z1001,Z1811,(R (R Z2616 u59 59) u179 179),Z4023⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4143,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u120 Z1223 120),(R u100 Z2050 100),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨(R u65 Z437 65),Z1496,(R u37 Z2281 37),Z3380⟩,⟨Z823,Z1635,Z2425,Z3810⟩,⟨(R Z1039 u116 116),(R u37 Z1874 37),(R u37 (R u21 Z2710 21) 37),Z4042⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4166,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1288,(R u121 Z2106 121),Z3158⟩,⟨(R u91 (R u79 Z550 79) 91),(R u14 Z1519 14),Z2330,Z3503⟩,⟨Z908,(R u101 (R u65 Z1698 65) 101),(R Z2484 u128 128),Z3901⟩,⟨(R u21 Z1077 21),Z1905,(R u120 Z2792 120),Z4076⟩⟩,⟨⟨(R u100 Z183 100),(R u91 Z1369 91),(R Z2167 u122 122),(R (R Z3210 u122 122) u128 128)⟩,⟨(R (R Z669 u69 69) u78 78),Z1562,Z2356,Z3560⟩,⟨Z946,Z1758,(R (R Z2565 u58 58) u178 178),Z3987⟩,⟨Z1129,Z1958,(R u120 Z2841 120),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4130,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1196,Z2020,(R u57 Z2928 57)⟩,⟨Z400,(R u21 Z1449 21),(R u100 Z2251 100),Z3323⟩,⟨(R u14 (R u12 Z789 12) 14),(R u91 (R u79 Z1598 79) 91),Z2409,Z3668⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z1849 100),(R (R Z2620 u59 59) u179 179),Z4027⟩⟩,⟨⟨⟨Z87,Z4148,Z87,Z87⟩,(R u120 Z1228 120),(R u120 (R u100 Z2056 100) 120),(R u57 Z3106 57)⟩,⟨(R u65 Z450 65),Z1504,(R u37 Z2291 37),Z3428⟩,⟨(R u21 (R u1 Z847 1) 21),Z1653,Z2429,Z3818⟩,⟨(R u21 Z1048 21),(R u37 Z1882 37),(R u101 (R u85 Z2736 85) 101),Z4047⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z556 79),Z1533,(R u14 Z2336 14),Z3521⟩,⟨Z923,Z1729,Z2488,Z3907⟩,⟨(R u21 Z1082 21),(R u37 Z1909 37),Z2796,Z4082⟩⟩,⟨⟨(R Z270 u5 5),(R u91 Z1381 91),Z2183,Z3231⟩,⟨(R u14 Z691 14),(R (R Z1578 u15 15) u27 27),Z2367,Z3612⟩,⟨Z969,Z1785,Z2577,Z3997⟩,⟨(R u21 Z1140 21),(R u37 Z1969 37),Z2858,Z4101⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
