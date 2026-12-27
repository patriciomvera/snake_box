import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2750367 : Store4 := (node (node (node (node (node (lf 57349) (lf 4094074909) (lf 202317522370608) (lf 57349)) (node (lf 3556941843) (lf 22012280900) (lf 1153061709118554334) (lf 3556941843)) (node (lf 125905692598437) (lf 990910679573217428) (lf 3375425) (lf 125905692598437)) (node (lf 12819226791) (lf 194620404039779) (lf 3408249) (lf 12819226791))) (node (node (lf 13221666949) (lf 1135011022429913260) (lf 137454121795762) (lf 13221666949)) (node (lf 99516339626117) (lf 15906513101) (lf 3350935) (lf 99516339626117)) (node (lf 127005338443943) (lf 972895731106496662) (lf 3293515) (lf 127005338443943)) (node (lf 434227) (lf 1062977070777794724) (lf 3383707) (lf 434227))) (node (node (lf 73735) (lf 175926021685296) (lf 8389615707) (lf 73735)) (node (lf 1286173) (lf 14027448463) (lf 3178789) (lf 1286173)) (node (lf 8560081976655523119240) (lf 51133398294557) (lf 3244381) (lf 8560081976655523119240)) (node (lf 103916265447573) (lf 128108608659625) (lf 125355600674856) (lf 103916265447573))) (node (node (lf 13892968591) (lf 116561924366468) (lf 141304224768189) (lf 13892968591)) (node (lf 999887088542466190) (lf 14430150867) (lf 3260715) (lf 999887088542466190)) (node (lf 15906250925) (lf 1135028616763637916) (lf 3457383) (lf 15906250925)) (node (lf 4228358203) (lf 138554371571884) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 1204357) (lf 8389107741) (lf 1007699) (lf 1204357)) (node (lf 3557007381) (lf 22012264456) (lf 1148555359906676926) (lf 3557007381)) (node (lf 99517413499013) (lf 1761367) (lf 3522881) (lf 99517413499013)) (node (lf 16040452239) (lf 59930162274341) (lf 3506553) (lf 16040452239))) (node (node (lf 4764803079) (lf 8523341883) (lf 3080313) (lf 4764803079)) (node (lf 810733704834072708) (lf 13758931085) (lf 3514795) (lf 810733704834072708)) (node (lf 126455515504774) (lf 14564376788) (lf 3391829) (lf 126455515504774)) (node (lf 417811) (lf 1612349146651181094) (lf 3539327) (lf 417811))) (node (node (lf 335881) (lf 5704884293) (lf 17114833147) (lf 335881)) (node (lf 8117288054694580748428) (lf 16040845519) (lf 3227943) (lf 8117288054694580748428)) (node (lf 163831125229612) (lf 12839352759550854397980) (lf 3277151) (lf 163831125229612)) (node (lf 828761849185206420) (lf 1941613) (lf 136353669906516) (lf 828761849185206420))) (node (node (lf 7674638256168252850316) (lf 6912860231) (lf 1153060609606910172) (lf 7674638256168252850316)) (node (lf 10805813393) (lf 14430134419) (lf 3391797) (lf 10805813393)) (node (lf 15906349229) (lf 1576312102422495310) (lf 3260783) (lf 15906349229)) (node (lf 16845873339) (lf 7449927727) (lf 16845873339) (lf 16845873339)))) (node (node (node (lf 2483101701) (lf 103916399665309) (lf 679987) (lf 2483101701)) (node (lf 5704687637) (lf 1794253) (lf 17249042680) (lf 5704687637)) (node (lf 1026915284316102788) (lf 188022327492678) (lf 3424585) (lf 1026915284316102788)) (node (lf 401455) (lf 1603340847750348836) (lf 3375485) (lf 401455))) (node (node (lf 11208351879) (lf 8523341883) (lf 141303956054201) (lf 11208351879)) (node (lf 2293780) (lf 6375989319) (lf 3277077) (lf 2293780)) (node (lf 1333091880732508168) (lf 6376087635) (lf 3539285) (lf 1333091880732508168)) (node (lf 102266662445202) (lf 127008828350631) (lf 117657408552976) (lf 102266662445202))) (node (node (lf 95117487743109) (lf 5704818693) (lf 17114816699) (lf 95117487743109)) (node (lf 8117414157133615890572) (lf 14027440272) (lf 3408169) (lf 8117414157133615890572)) (node (lf 12483674284) (lf 139103053766869) (lf 3309923) (lf 12483674284)) (node (lf 170428463464486) (lf 8389501005) (lf 1867876) (lf 170428463464486))) (node (node (lf 10134659219) (lf 56630687948871) (lf 1153060608667254972) (lf 10134659219)) (node (lf 55528894308389) (lf 1531270608053633044) (lf 3522869) (lf 55528894308389)) (node (lf 3288719399) (lf 17114587355) (lf 3441009) (lf 3288719399)) (node (lf 16845856923) (lf 13503584176538181550126) (lf 16845856923) (lf 16845856923)))) (node (node (node (lf 13221568645) (lf 139100905971885) (lf 2056371) (lf 13221568645)) (node (lf 83418980840616371454885892) (lf 6241755205) (lf 3227907) (lf 83418980840616371454885892)) (node (lf 6912548903) (lf 119311441649815) (lf 3162443) (lf 6912548903)) (node (lf 401425) (lf 1062977070778040516) (lf 3473789) (lf 401425))) (node (node (lf 13356032135) (lf 4228358193) (lf 140754200232120) (lf 13356032135)) (node (lf 1270064576834273307) (lf 7449731087) (lf 3473689) (lf 1270064576834273307)) (node (lf 101716168335497) (lf 16846151899) (lf 3473751) (lf 101716168335497)) (node (lf 1387141674136125460) (lf 1044962122311188646) (lf 117658213859356) (lf 1387141674136125460))) (node (node (lf 112711552966797) (lf 125908377247941) (lf 1711436586065690684) (lf 112711552966797)) (node (lf 12819112087) (lf 6107603027) (lf 3522857) (lf 12819112087)) (node (lf 7315267629) (lf 121510330736797) (lf 3457381) (lf 7315267629)) (node (lf 136901614280873) (lf 139104127590573) (lf 2080894) (lf 136901614280873))) (node (node (lf 12013723795) (lf 127008023044231) (lf 1720444884831944766) (lf 12013723795)) (node (lf 10773132750418941878276) (lf 121510599237781) (lf 3473719) (lf 10773132750418941878276)) (node (lf 7449468967) (lf 17114587343) (lf 3539313) (lf 7449468967)) (node (lf 4094124061) (lf 140203773255855) (lf 4094124061) (lf 4094124061))))) (node (node (node (node (lf 155655) (lf 8389107765) (lf 24696963120) (lf 155655)) (node (lf 5704425491) (lf 180324605132808) (lf 1153061709118554302) (lf 5704425491)) (node (lf 99517145063557) (lf 972894631594852500) (lf 3408193) (lf 99517145063557)) (node (lf 16040452263) (lf 15504023779) (lf 3424633) (lf 16040452263))) (node (node (lf 13221798021) (lf 1135011022429847708) (lf 2039929) (lf 13221798021)) (node (lf 117108525670533) (lf 14027432077) (lf 3416479) (lf 117108525670533)) (node (lf 127004935774343) (lf 999917878962077846) (lf 3342667) (lf 127004935774343)) (node (lf 3959857203) (lf 1892455) (lf 3408255) (lf 3959857203))) (node (node (lf 2751537157) (lf 21475344432) (lf 8389615675) (lf 2751537157)) (node (lf 121508719730843) (lf 14966972615) (lf 3227941) (lf 121508719730843)) (node (lf 8560118005452542083208) (lf 68725718556749) (lf 3277149) (lf 8560118005452542083208)) (node (lf 101716973625493) (lf 136904835915945) (lf 139649252048936) (lf 101716973625493))) (node (node (lf 6493974569610265067656) (lf 125358017388676) (lf 141304224653533) (lf 6493974569610265067656)) (node (lf 999903581619568782) (lf 14698586323) (lf 3309867) (lf 999903581619568782)) (node (lf 12684992677) (lf 1826911) (lf 3506535) (lf 12684992677)) (node (lf 4094124083) (lf 1957999) (lf 4094124083) (lf 4094124083)))) (node (node (node (lf 1204359) (lf 68723570810925) (lf 1007667) (lf 1204359)) (node (lf 5704491029) (lf 745549) (lf 141304359002361) (lf 5704491029)) (node (lf 125906229502117) (lf 52232641470535) (lf 3547567) (lf 125906229502117)) (node (lf 8781505959783715618958) (lf 1603340847750594628) (lf 3539321) (lf 8781505959783715618958))) (node (node (lf 4765048839) (lf 516143) (lf 3080313) (lf 4765048839)) (node (lf 954862087049461892) (lf 15906611405) (lf 3547567) (lf 954862087049461892)) (node (lf 1384489) (lf 16644776150) (lf 3424597) (lf 1384489)) (node (lf 12550840499) (lf 1612345298024710182) (lf 92368640737296) (lf 12550840499))) (node (node (lf 92918464454791) (lf 6778626117) (lf 16980599003) (lf 92918464454791)) (node (lf 8117414157133615939732) (lf 16040714383) (lf 3309863) (lf 8117414157133615939732)) (node (lf 1433773) (lf 12839492372788973043740) (lf 3318163) (lf 1433773)) (node (lf 846776247694688404) (lf 8389501029) (lf 139652204838996) (lf 846776247694688404))) (node (node (lf 7674638256168252850312) (lf 6912925767) (lf 1153060609606910140) (lf 7674638256168252850312)) (node (lf 1351717) (lf 1744981) (lf 3424565) (lf 1351717)) (node (lf 15906218125) (lf 1576329145188302926) (lf 3285391) (lf 15906218125)) (node (lf 12819325107) (lf 8523735119) (lf 12819325107) (lf 12819325107)))) (node (node (node (lf 2483200005) (lf 139100906021045) (lf 1666398938913718322) (lf 2483200005)) (node (lf 46731190509573) (lf 1794255) (lf 3162371) (lf 46731190509573)) (node (lf 1368103) (lf 188022797295686) (lf 3457353) (lf 1368103)) (node (lf 3288703017) (lf 130307766132933) (lf 3391869) (lf 3288703017))) (node (node (lf 13355835527) (lf 8523341871) (lf 136904835801273) (lf 13355835527)) (node (lf 18790645768) (lf 7449731143) (lf 3375385) (lf 18790645768)) (node (lf 1333091880732491784) (lf 6376087579) (lf 3359063) (lf 1333091880732491784)) (node (lf 1482805) (lf 131407143297191) (lf 1179664) (lf 1482805))) (node (node (lf 95118293082253) (lf 6778560517) (lf 1144052860663316666) (lf 95118293082253)) (node (lf 12819112091) (lf 14027423888) (lf 3424553) (lf 12819112091)) (node (lf 1417261) (lf 121510733455517) (lf 3375461) (lf 1417261)) (node (lf 20804255794) (lf 8389500973) (lf 1884262) (lf 20804255794))) (node (node (lf 10403094675) (lf 56630687883271) (lf 2089087) (lf 10403094675)) (node (lf 55528088969221) (lf 1531274456545656852) (lf 3359031) (lf 55528088969221)) (node (lf 4228259887) (lf 140202699579599) (lf 3457393) (lf 4228259887)) (node (lf 9224227824150620029082) (lf 140203773452495) (lf 9224227824150620029082) (lf 9224227824150620029082)))) (node (node (node (lf 11074117765) (lf 139100905971869) (lf 1859795) (lf 11074117765)) (node (lf 99516339626131) (lf 7315497029) (lf 3252619) (lf 99516339626131)) (node (lf 6912598055) (lf 118211661586583) (lf 3195211) (lf 6912598055)) (node (lf 97318524493969) (lf 1062977070778040484) (lf 3506557) (lf 97318524493969))) (node (node (lf 7305658333200028598407) (lf 175926021685296) (lf 136904768684216) (lf 7305658333200028598407)) (node (lf 10537361555) (lf 12322920488879339913230) (lf 3490073) (lf 10537361555)) (node (lf 128105521160329) (lf 9224371956933029675162) (lf 3490135) (lf 128105521160329)) (node (lf 1387137825643986964) (lf 1071984270166769830) (lf 1277980) (lf 1387137825643986964))) (node (node (lf 9731956871) (lf 117111747289221) (lf 1711436586065559612) (lf 9731956871)) (node (lf 12819062935) (lf 5704933395) (lf 3162411) (lf 12819062935)) (node (lf 4094009381) (lf 139103053717661) (lf 3359079) (lf 4094009381)) (node (lf 12416614568) (lf 130307497500845) (lf 139653278580836) (lf 12416614568))) (node (node (lf 7748434236364146507923) (lf 117661570228358) (lf 1720444884026638398) (lf 7748434236364146507923)) (node (lf 10773348923201055662084) (lf 119311307415701) (lf 3506487) (lf 10773348923201055662084)) (node (lf 11879702695) (lf 1144036915530088654) (lf 3359091) (lf 11879702695)) (node (lf 8389107771) (lf 131407076245678) (lf 8389107771) (lf 8389107771))))) (node (node (node (node (lf 141838207991812) (lf 4094009373) (lf 24696946736) (lf 141838207991812)) (node (lf 46731190509587) (lf 180324605132808) (lf 1153061709118423230) (lf 46731190509587)) (node (lf 125906229469349) (lf 990909030104334484) (lf 3440961) (lf 125906229469349)) (node (lf 12819226767) (lf 1876069) (lf 3449251) (lf 12819226767))) (node (node (lf 1105927) (lf 1564735) (lf 3080313) (lf 1105927)) (node (lf 117110136348821) (lf 14832738501) (lf 3449251) (lf 117110136348821)) (node (lf 127005338427527) (lf 999917328870719638) (lf 3359055) (lf 127005338427527)) (node (lf 3557187603) (lf 61029808136231) (lf 3441023) (lf 3557187603))) (node (node (lf 73733) (lf 21475328048) (lf 8523833435) (lf 73733)) (node (lf 121508719763613) (lf 16040714439) (lf 3309861) (lf 121508719763613)) (node (lf 8560118009301034123400) (lf 51132995575837) (lf 3293533) (lf 8560118009301034123400)) (node (lf 846777897163571364) (lf 136904835899561) (lf 1474612) (lf 846777897163571364))) (node (node (lf 7674566190327676371080) (lf 1630279) (lf 141304224653501) (lf 7674566190327676371080)) (node (lf 999903581619536014) (lf 14295916691) (lf 3326251) (lf 999903581619536014)) (node (lf 11611185293) (lf 69825364451415) (lf 3539303) (lf 11611185293)) (node (lf 12819341499) (lf 8523735143) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 9798992004) (lf 68723570810909) (lf 811091) (lf 9798992004)) (node (lf 3556941829) (lf 181425459019852) (lf 17249059068) (lf 3556941829)) (node (lf 125906229436549) (lf 1540282755446358086) (lf 3375433) (lf 125906229436549)) (node (lf 1450033) (lf 1603340847750594596) (lf 3187075) (lf 1450033))) (node (node (lf 11208302727) (lf 1040447) (lf 3080313) (lf 11208302727)) (node (lf 14429642899) (lf 15906480269) (lf 3383707) (lf 14429642899)) (node (lf 1333091880732508196) (lf 16644776148) (lf 3473749) (lf 1333091880732508196)) (node (lf 12148170899) (lf 1612349146650951718) (lf 98965710602256) (lf 12148170899))) (node (node (lf 92918464454789) (lf 5167947781) (lf 16980598971) (lf 92918464454789)) (node (lf 8117414157133615939724) (lf 8781650092566125265038) (lf 3326247) (lf 8117414157133615939724)) (node (lf 1532077) (lf 12839492372788972978204) (lf 3342687) (lf 1532077)) (node (lf 846777897163456660) (lf 7315693645) (lf 1753174) (lf 846777897163456660))) (node (node (lf 7674638256168252833928) (lf 5839052807) (lf 1153060609606779068) (lf 7674638256168252833928)) (node (lf 29140078370853) (lf 1531274456545771588) (lf 3473717) (lf 29140078370853)) (node (lf 8707709976289488437388) (lf 140202699612375) (lf 3375473) (lf 8707709976289488437388)) (node (lf 16845889723) (lf 8523735087) (lf 16845889723) (lf 16845889723)))) (node (node (node (lf 4630683653) (lf 139100906021021) (lf 2056419) (lf 4630683653)) (node (lf 46732801187861) (lf 14631420108) (lf 3187075) (lf 46732801187861)) (node (lf 3154452519) (lf 122610110881991) (lf 3490121) (lf 3154452519)) (node (lf 401453) (lf 128108474179749) (lf 3416479) (lf 401453))) (node (node (lf 11208417415) (lf 17114325179) (lf 140754200363224) (lf 11208417415)) (node (lf 2293768) (lf 5302181903) (lf 3408153) (lf 2293768)) (node (lf 101716168335525) (lf 14967087323) (lf 3408215) (lf 101716168335525)) (node (lf 33538661720085) (lf 1071984270166999238) (lf 98966515908636) (lf 33538661720085))) (node (node (lf 112710479126669) (lf 46734412128261) (lf 2072701) (lf 112710479126669)) (node (lf 14966595739) (lf 1728595) (lf 3457321) (lf 14966595739)) (node (lf 3288703013) (lf 139103053766813) (lf 3391845) (lf 3288703013)) (node (lf 20804157478) (lf 13429788191944442740780) (lf 2031736) (lf 20804157478))) (node (node (lf 12013707411) (lf 127008023109831) (lf 1720444884832075870) (lf 12013707411)) (node (lf 55528894341157) (lf 121510330785989) (lf 3408183) (lf 55528894341157)) (node (lf 7449485359) (lf 14967038159) (lf 3482023) (lf 7449485359)) (node (lf 1548349) (lf 140203773452463) (lf 1548349) (lf 1548349)))) (node (node (node (lf 13221601413) (lf 139100905906333) (lf 1859763) (lf 13221601413)) (node (lf 117108525670547) (lf 7315628109) (lf 3293443) (lf 117108525670547)) (node (lf 6912532487) (lf 999917878962176198) (lf 3244363) (lf 6912532487)) (node (lf 97318390276241) (lf 1044961022799544484) (lf 3539325) (lf 97318390276241))) (node (node (lf 1122313) (lf 175926021685296) (lf 2056315) (lf 1122313)) (node (lf 12550643867) (lf 14027448519) (lf 3522841) (lf 12550643867)) (node (lf 6789194545579406164104) (lf 1810525) (lf 3539287) (lf 6789194545579406164104)) (node (lf 1387141674136010772) (lf 1071983720075411622) (lf 139648446742556) (lf 1387141674136010772))) (node (node (lf 11745239183) (lf 125907840311429) (lf 1711436585126035516) (lf 11745239183)) (node (lf 12819030159) (lf 6107619411) (lf 3195179) (lf 12819030159)) (node (lf 7315234853) (lf 139103053652125) (lf 3408231) (lf 7315234853)) (node (lf 16644513960) (lf 139104127393965) (lf 139653412798566) (lf 16644513960))) (node (node (lf 1220629) (lf 126457663250566) (lf 141304358985967) (lf 1220629)) (node (lf 99517413531813) (lf 121510330671253) (lf 3522871) (lf 99517413531813)) (node (lf 12819243183) (lf 1859683) (lf 3252619) (lf 12819243183)) (node (lf 68723570860085) (lf 139654017433774) (lf 68723570860085) (lf 68723570860085))))) (node (node (node (node (lf 1106053) (lf 8389107757) (lf 1007715) (lf 1106053)) (node (lf 1946329093) (lf 22012280840) (lf 1153061708313116862) (lf 1946329093)) (node (lf 125905424130181) (lf 990910679573102740) (lf 3506497) (lf 125905424130181)) (node (lf 16040583343) (lf 55531981545509) (lf 3473785) (lf 16040583343))) (node (node (lf 2617319431) (lf 516155) (lf 3080313) (lf 2617319431)) (node (lf 117110136283269) (lf 15906480325) (lf 3482023) (lf 117110136283269)) (node (lf 95668787273862) (lf 136903762043093) (lf 3375445) (lf 95668787273862)) (node (lf 483379) (lf 1612349146651181126) (lf 3473791) (lf 483379))) (node (node (lf 139273) (lf 1613893) (lf 8523833403) (lf 139273)) (node (lf 6936696433977169445004) (lf 13893165199) (lf 3211559) (lf 6936696433977169445004)) (node (lf 8560118009301034107016) (lf 68725718556701) (lf 3211615) (lf 8560118009301034107016)) (node (lf 846777897163571348) (lf 128108541542568) (lf 1736788) (lf 846777897163571348))) (node (node (lf 7674638247921714299016) (lf 5839118407) (lf 141304224522429) (lf 7674638247921714299016)) (node (lf 999903581216882830) (lf 14698602707) (lf 3375413) (lf 999903581216882830)) (node (lf 15906218149) (lf 69825364418639) (lf 3178861) (lf 15906218149)) (node (lf 12685107355) (lf 7449927759) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 1409359877) (lf 68723570745373) (lf 811059) (lf 1409359877)) (node (lf 5704425477) (lf 1695949) (lf 17249059064) (lf 5704425477)) (node (lf 810742502202318980) (lf 188022797295698) (lf 3408201) (lf 810742502202318980)) (node (lf 3288719401) (lf 1603336999258325028) (lf 3219847) (lf 3288719401))) (node (node (lf 13355786375) (lf 8523341871) (lf 141303956185273) (lf 13355786375)) (node (lf 14429642887) (lf 1695823) (lf 3358995) (lf 14429642887)) (node (lf 1333088032240467976) (lf 6376104027) (lf 3490133) (lf 1333088032240467976)) (node (lf 12550824083) (lf 128108608413863) (lf 116557896908816) (lf 12550824083))) (node (node (lf 86321394720901) (lf 6778691653) (lf 17114816731) (lf 86321394720901)) (node (lf 8117414155484147122316) (lf 14027440332) (lf 3375401) (lf 8117414155484147122316)) (node (lf 1532079) (lf 12839492372788570325020) (lf 3514795) (lf 1532079)) (node (lf 4228276263) (lf 7315693613) (lf 126458199326806) (lf 4228276263))) (node (node (lf 10109185075051814354963) (lf 6912794631) (lf 1139548160517701820) (lf 10109185075051814354963)) (node (lf 29139809902597) (lf 1531274456545771540) (lf 3506485) (lf 29139809902597)) (node (lf 1433647) (lf 14967070935) (lf 3408241) (lf 1433647)) (node (lf 12550824091) (lf 69826438291503) (lf 12550824091) (lf 12550824091)))) (node (node (node (lf 4630814725) (lf 103915996946589) (lf 2056403) (lf 4630814725)) (node (lf 46732801122309) (lf 1679437) (lf 3195139) (lf 46732801122309)) (node (lf 2751782919) (lf 122610110881943) (lf 3539273) (lf 2751782919)) (node (lf 401449) (lf 130307497435301) (lf 3441021) (lf 401449))) (node (node (lf 13355901063) (lf 17114325167) (lf 140754200363192) (lf 13355901063)) (node (lf 18790645768) (lf 7449862223) (lf 3424537) (lf 18790645768)) (node (lf 101716705222823) (lf 16846135515) (lf 3424599) (lf 101716705222823)) (node (lf 1387141674136125476) (lf 1071984270166999206) (lf 116558702215196) (lf 1387141674136125476))) (node (node (lf 95118293049477) (lf 55531042021381) (lf 1711436586065690716) (lf 95118293049477)) (node (lf 10805764239) (lf 5839167571) (lf 3506473) (lf 10805764239)) (node (lf 4094042157) (lf 139103053717709) (lf 3424613) (lf 4094042157)) (node (lf 20804255782) (lf 139104127590605) (lf 2064508) (lf 20804255782))) (node (node (lf 14161191059) (lf 118211393151111) (lf 1720444884832075838) (lf 14161191059)) (node (lf 55528894275589) (lf 117112149942421) (lf 3424567) (lf 55528894275589)) (node (lf 4228243495) (lf 17114587351) (lf 3506545) (lf 4228243495)) (node (lf 4094124085) (lf 131407143362735) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 11074183301) (lf 851282596235411612) (lf 1728691) (lf 11074183301)) (node (lf 117110136283283) (lf 14027432133) (lf 3326211) (lf 117110136283283)) (node (lf 10847144907794660253702) (lf 999917878962176150) (lf 3260747) (lf 10847144907794660253702)) (node (lf 1466419) (lf 1062975421309026468) (lf 3359103) (lf 1466419))) (node (node (lf 2751537159) (lf 21475344444) (lf 8523849851) (lf 2751537159)) (node (lf 14698127515) (lf 16040730831) (lf 3293467) (lf 14698127515)) (node (lf 8560118009301034123428) (lf 68725718605909) (lf 3178845) (lf 8560118009301034123428)) (node (lf 101716973740181) (lf 136904835916005) (lf 1376296) (lf 101716973740181))) (node (node (lf 13892722831) (lf 125908377182341) (lf 141304224768237) (lf 13892722831)) (node (lf 855771900466610318) (lf 5839151123) (lf 3244331) (lf 855771900466610318)) (node (lf 12685025453) (lf 995415378645057692) (lf 3424615) (lf 12685025453)) (node (lf 1531963) (lf 130307430383788) (lf 1531963) (lf 1531963))) (node (node (lf 1946329107) (lf 4765294601) (lf 141304358887647) (lf 1946329107)) (node (lf 95119098552453) (lf 990910679573217476) (lf 3350935) (lf 95119098552453)) (node (lf 16040468655) (lf 6913040483) (lf 3375481) (lf 16040468655)) (node (lf 4094074925) (lf 24696963180) (lf 4094074925) (lf 4094074925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x177e05081030399 0xc3a2f0c43f08f1 0x102417645e385ae 0x16542aa45e588ae) (w 0xc4a2f4c56f0bcf 0x2d425984ad0a66 0x17b604881b88bd7 0xdcc18e45ef8342)) (q (w 0x17ce2d085328be3 0x103c0ea45f58a1a 0x12a42b084fb0756 0xc4c29c853b094e) (w 0x13ca253c26b0232 0x17e625985f78b42 0x17ee0d080b103a6 0x16542c945fd8122))) (q (q (w 0x18061f284768bff 0x72c08280fd07bd 0x180e20f82f7054e 0x12ca302c4170901) (w 0x102c0e946078be6 0x169427d860988f2 0x14dc29d84a50952 0x1836208830e8c17)) (q (w 0x84307c09d0019 0xc02308c2ff0602 0x74a309c469082e 0x112423446158342) (w 0x18662d0859e8c2f 0x17fc2b7461b8b22 0x187e04481b88c3b 0x185a310c4110402)))) (q (q (q (w 0xdfc1d346238916 0x167c2d0857e8c4b 0x165428146278852 0x18ae2c7851a8c53) (w 0x104a316c44908d9 0x10d2209c4ad0af6 0x1614275457b8916 0x15842ba85388c5f)) (q (w 0x18ce206838e8c63 0x13a231ac5950a51 0x8ee11d86378c52 0x11d231cc5850a55) (w 0x11aa31dc30d0812 0x8b423c463d8892 0x18fe091803a88f3 0x744320c5f70a01))) (q (q (w 0x3f40a846438486 0x191e0d081ba8c8b 0x156c324c5a10ad9 0x138c2a585208c97) (w 0x71a290c149051a 0x193e04f864d835a 0x18ea328c09f0019 0x139215ac2b50572)) (q (w 0x160215cc1490942 0x10a4272c4e90b2a 0x11b2329c6470c77 0xd6c18046558436) (w 0x19661ac82948caf 0x1654274465b86a6 0x197e2a784ee8cbb 0x198617881bb0a5e))))) (q (q (q (q (w 0x198e2ac85750a59 0x71a332c38f05e2 0x153c29746678436 0x19ae24584368cd3) (w 0x160a336c1d9086d 0x109c2c1c5050b0a 0x156a338c2430cdf 0x1044178455b8b42)) (q (w 0x138e27181488ce7 0x5122cfc6490b3d 0x190411f46498246 0x12b427981d48c83) (w 0x18be31785968ceb 0x196c30846778372 0x19e62c285968c23 0x1942317c62f08b5))) (q (q (w 0x65c1224651814e 0x19f602780628cf7 0x164233fc18d0489 0x8b422d81d10bee) (w 0x8b40e84681887e 0x8b432081d08d07 0x18a631485928d0b 0x16142824687847e)) (q (w 0xa9c1f0468989a6 0x4b6075812c8d17 0xe413d82e10c21 0x14de2c285368c23) (w 0x1442186c30d0b4a 0x1124240468d8b0a 0x16942c284f68d1f 0x1a462be849889ef)))) (q (q (q (w 0xf82349c00509be 0x1a561cc839d02ce 0xe7423282fb0399 0x54234bc1050736) (w 0x161426942198432 0x866109821889a7 0xa3400286910a39 0x1a6632281c88d23)) (q (w 0xe3234dc1a1036d 0x1654287469d880e 0x8b4321469f8a52 0x2fc1aa833a8c87) (w 0x1a8e0d581508d43 0xe6a352c22d0485 0x103c0e846a787ae 0x1aae0d081d08d53))) (q (q (w 0x85610a821d02a1 0x1a2a24fc4a1093d 0xe6c0a3839d02c2 0xe2a250c1d9020a) (w 0x1554176868b881a 0x1642294c4a30a52 0x153c29d45558be6 0x1932356c4fb0a77)) (q (w 0x177c006864d8136 0x1ac621f84568d5f 0x1082359c22d0d55 0x80c0dc46b58896) (w 0x1a1e343845a8d6f 0x18de0dc8637047d 0x1ae604881a10406 0x10d235dc3150901)))))) (q (q (q (q (q (w 0x10d235ec487062a 0x13cc35546bf864e 0x80c11f8501095a 0x16d402980668d57) (w 0x8fc02382090b5a 0x12b42598501016a 0x16b635581d709e6 0x49a355c2c304f5)) (q (w 0x121a09bc17b026e 0x11440a8417b8d56 0x1b0631484588d57 0x4c2361c203048a) (w 0x145425484d7032e 0x1ab40ea46c5850e 0x1b260d083130d8f 0x1b2e10183d308b1))) (q (q (w 0x12f228ac54f0a29 0x1b3605b84bd8956 0x12408982650d89 0x65c1e586c28d8b) (w 0x1b3e12782f28d87 0x165a2dac08b0b69 0x102417746398c72 0x165c29786d188b6)) (q (w 0x13ac27784a50952 0x12275c5ef0953 0xbba24cc49b0932 0x165c20884a50a56) (w 0x80c254845b0372 0x14be02480b68937 0xa12369c3cb0715 0x24424d46d58092)))) (q (q (q (w 0x1b5e14d84568937 0x13f226cc4ab09b1 0x6b400644fd8956 0x1b6e0e385df0db3) (w 0x191a36ec12102a1 0x12ac27846df8122 0x1a4e349814889e3 0x64370c2a704c1)) (q (w 0x414250839b073a 0x102c25481b88dc7 0x126e24d82030122 0x522254c41103a9) (w 0x89424444df89be 0x115c205843d03a2 0x12b425284f30b2e 0xe2a252c5270a56))) (q (q (w 0x147414644ad880e 0x85c10881508a3b 0x14ae0ec86db0423 0x7340e381030db1) (w 0x10640f486988db3 0x15ce2ba857283d3 0x10d234cc24f0501 0xcea35dc4490d76)) (q (w 0x1b6e2278371017e 0xa540a883db0735 0x49c2278451026a 0x1af418a81810902) (w 0x4d601c8435086e 0x165627485950969 0x15e2372c6730375 0x12ae28484050956))))) (q (q (q (q (w 0x6ea373c163038d 0x15d428946e98122 0x16d2375c4b90a27 0x1bac05b45b58122) (w 0x17f611685fc8ddb 0x90a377c69f05e1 0x2f40f946f18a0a 0x12402385aa83e7)) (q (w 0x12437682868b57 0x1bce1ec839a8ddb 0x17e60eb85f90169 0x1237ac6350969) (w 0x1aba249c4950926 0xca421d449583b2 0x1bde2ba84d48d5f 0x181c18846f98972))) (q (q (w 0xc4237ec0b10df7 0x1c060d086ff8d8e 0xbbc381c6f50161 0x1c1e0ec86ae8e0b) (w 0x12da295c52b024d 0x1c2628284b78b0a 0x1c36121870b8162 0x75a387c4490905)) (q (w 0x16540dd4711844a 0x1c5602280b68e27 0x3238bc1a103a9 0x107c0d683050032) (w 0x3f40af81c9028e 0x3238cc6510db2 0x724210810305ca 0xd8438c86a30ca2)))) (q (q (q (w 0x9ec14782930a56 0x1b6421d81e9064e 0xec41d7812103b2 0x49a0f4c0390ca2) (w 0x12a4188452b8072 0x194612f839c8953 0x13ce27985330951 0x14ce12287090169)) (q (w 0x1a1e21f822d0d0d 0x125609082110929 0x1b66251859308ad 0x2da38cc20308b1) (w 0x2ec065471b811a 0x1c7e01c827a8e3b 0x116a390c05300d1 0x13a42c981b90816))) (q (q (w 0xc9c30844a38946 0x197c0dc44e98e3e 0x2242c9c0b10976 0x1bac05a46118402) (w 0x18c15182ce8cbf 0x2fc065471f80d6 0x1ce03980e0817f 0x7be0f881ef0841)) (q (w 0x7c6146862b0a8d 0xc42110c1e70441 0x10fc23c462b8d5a 0x60435e817a88f3) (w 0x17420bdc039024e 0x11641e483cb0736 0x80c27985a10b22 0x16b2356c5cd0b8a))))))) (q (q (q (q (q (q (w 0xaf41638487044a 0x1aac2eb827b0586 0x16b601c81130892 0xd8c2e686c90b89) (w 0x99408985ad0902 0x4843368039026e 0xebc1d9817b0272 0x16b633b84588273)) (q (w 0xf2c0d080910406 0x17142e385d70ba2 0xddc240843d026a 0x4e413a86bb0d7e) (w 0xec41d7817b0cda 0x17641d784370766 0x15d425c80b6826b 0xe6a09cc13109aa))) (q (q (w 0x13a42e3417b854e 0x135604480910b76 0xc0a274c70b0489 0x824122467785c2) (w 0x102407586ac8d77 0x80c0d08701036e 0x13cc2d084e70b8a 0x7a438344f38b9a)) (q (w 0xebc132811309e6 0x16fc24585d70762 0x13ce09a85d90d8a 0xf2c12784a505e5) (w 0x17440458347062a 0x1b8c2e385bb0876 0x44c0f4849503b2 0xecc1d883af0072)))) (q (q (q (w 0x1b142df848b0bae 0x7a609a85d909e6 0x80c0d084d50b25 0x122c2eb81e90b8a) (w 0x4d42ec84f304ea 0x7a6193843a826b 0xca209cc0490271 0x12409843af84ea)) (q (w 0xc4420683a68763 0x18603080e28767 0x169223ac3e508e9 0xe0c1dc44958b0a) (w 0x14c06844a5877e 0x13ce1fa815089ab 0x155a2c9c69f0511 0x18cc17846798cf2))) (q (q (w 0x91c1cf46ad849e 0xeb431883108d7b 0x1b1607581cc875b 0xeaa364c2c507f9) (w 0x16142b846e3881a 0x1c1e2f484008e03 0x155a385c407074d 0x198c1c545578b0a)) (q (w 0x125624a855e8cc7 0x11622b0c5750ac1 0x15d42ac47238796 0x144638085108ab3) (w 0x15fa2bac6e30621 0x109418786e38be6 0x91c1c7470185ae 0x1c9e1f183b48e4b))))) (q (q (q (q (w 0x32a362c07d0d89 0xbc1dc4729817a 0x115c30e84048e57 0x1cb620e81c48c3b) (w 0x12397c41d0391 0x10fc30e449f893e 0x1cc60a782228c3b 0x722399c37f0751)) (q (w 0x1bbc14246e78dce 0x1cd61f184888ddf 0x904284c50b0a11 0x9ac1bf83aa8483) (w 0x1cde21f845a8a17 0xeb61f2826b0759 0x157a39cc49508f5 0x5841cd455f8b0a))) (q (q (w 0x54411a84848b0b 0x594088473b8d56 0xd9c15a401b8036 0xad624e800482cb) (w 0x1ba002c4970009 0x136c0a4406f895e 0x127626e8148892f 0xa320a4c4e10291)) (q (w 0x146c14644af8a32 0x137628f828c89b7 0xaea146c5230519 0x15441c042bb8a4a) (w 0x1be2d0806e8703 0x12ea15dc5a10575 0x163424b44bb8a9e 0x12be2c684ae892f)))) (q (q (q (w 0x1272002c58f0009 0x163c26d449d8b1e 0x130e2be84c289b7 0x15a2264c57d0991) (w 0x15ac0a444e18ad6 0x13762b584dc8293 0x151225fc54b097d 0x152c15a45198a96)) (q (w 0x133627f84cc856b 0x912250c3c50941 0x68c34944ff8cde 0x179c1c641a5834a) (w 0x1b0c12284070a06 0x74a28dc0f10796 0x11b228fc5a909fa 0x14961ef852382d2))) (q (q (w 0x68421384e50371 0x10a42c1823e89cb 0x6641e584048a8b 0xb7c13684988a97) (w 0x176a2a7c30f0626 0x6643384551849e 0x149629284688ad3 0x146a2b5c60b0bc5)) (q (w 0x18a28dc1970406 0x1a3a0bec17d030a 0x12ac122418586ee 0x15f60cb83cb0957) (w 0x160e16d82d90d21 0xe3a2c6c08b05e5 0x10340e6858f81d6 0x168617982ed00fa)))))) (q (q (q (q (q (w 0xd740b3c16707bd 0x18d42f385a08cdf 0x18d433981b88b43 0xc9c21c46738cba) (w 0x1cf622484848d87 0xf7c39fc41908dd 0x6c02980550396 0x464399474181a2)) (q (w 0x7ce0d581f28e67 0x1d0e1f183630901 0x112c1b782e70d41 0x1d1625e85788d43) (w 0x6b417480ad00f5 0x2d203dc09b0176 0x6a40e94747897a 0x10b437b85868e93))) (q (q (w 0x1d361bb873c8e97 0x1d1a3a7c41103a5 0x113423647478092 0xa9c01182628ea3) (w 0x1d5608c83aa8ea7 0xd6c3abc0a50601 0x1d6e155846c8eb3 0xc023aec5110511)) (q (w 0x1fc15a475f814e 0xdfc1f283a680ff 0x1d8e20581d08ec3 0x1d96024824f0511) (w 0x18a3b3c11703a9 0x1864304476980a6 0x1dae21f87228c13 0xc14154801d04c5)))) (q (q (q (w 0x11da3b6c0a501a2 0x1d8c3b7c17302ea 0x2da0b8c17302e2 0x162a021c043011e) (w 0x1dce05a8771897a 0xdfc1c547758856 0x72c20c846c8eef 0x1dee14e838a8ef3)) (q (w 0x162a3b8c7710859 0x11623a3c42d0e8e 0x8c00644ad895a 0x1dfe01f80b48efb) (w 0x4ca3c0c4910909 0x4ca3c1c0b70df2 0x294182474b8e96 0x111c23b478585c2))) (q (q (w 0x63c0c984e2888f 0x90c34481308327 0x1e1e284823e8d13 0x2da3c4c2d905d9) (w 0x113423747098e12 0x18262fb86088f17 0x1e3625c85130511 0x19a33cc6790715)) (q (w 0x98a06bc06d01ae 0x1e3e1808303054a 0xa123c8c009013e 0x18cc1764793848e) (w 0x1e5627e85648c67 0xbc2360c6c1047d 0xc9c18047978c6a 0x16a423d479985c2))))) (q (q (q (q (w 0x1e76245863c8f37 0x4c437cc6f90169 0x1e86245873c8f3f 0x11b41e4833d0a51) (w 0x722294c4490f3a 0x179c1c547a38832 0x14042fb81d28f4b 0x182611686088f4f)) (q (w 0xee41da8183024d 0x1eae25b86f08f53 0xfea3d6c1190d11 0x1cf434787af830e) (w 0x1d6e3ad879c8f63 0x3423d9c2e90019 0x8440e3405580aa 0x16c03147b5814a))) (q (q (w 0x6c20f81ca8f6f 0x1ee602382888037 0x7423ddc2a704c5 0x7520e8c22b0236) (w 0x138c15a87bd823a 0x1f061b6831c8f7f 0xeda07cc15d01f1 0x11cc1da87c3826a)) (q (w 0x1f1e162827c8f8b 0x152a1c9c3930a49 0xf2c256475d8eba 0x1cae016872a8f93) (w 0x80c1e5867908b9 0xc7c161827c8cf3 0xf9c13483a68f97 0x1f3e1f2847a8f9b)))) (q (q (q (w 0x4460e486e70221 0x1b9e1df83830731 0x16323e8c2e10641 0x634200458d849e) (w 0x1f561df84368fa7 0xfac13381650575 0xe9a0b2c6190be6 0x1b4a15dc3130c62)) (q (w 0x18c41d546d386fe 0xd7e147835e8faf 0xeca2cfc59f07fd 0xa1a1d9c5f30ab6) (w 0x125423b47d98a1a 0xeb616b83ac8fb7 0xe32345c68b05e1 0xcc417747dd86fe))) (q (q (w 0x1b8c2144331865e 0x10a42fb857e8dc7 0xe0c21047df83a6 0x1f8e0d081b88fc3) (w 0x1f9617f80210601 0x1df23f3c63505d9 0xc140e681c7035a 0x10a43d285808efb)) (q (w 0x1b8e37183108f4b 0x1f9e21487e70b01 0xc1204ac0950371 0xd6c23747e9872e) (w 0x1fb630380b08fd7 0xc0a3f7c327063d 0xe3a3f8c301054a 0x8fa3f9c4ed0ab2)))))))) (q (q (q (q (q (q (q (w 0x8b423b47a78f4e 0x1fde1df84348feb 0x1fe611685090485 0x90c28284d30761) (w 0xc7401b831e8ff7 0x1ffe17083270ffb 0xc82400c0af0649 0x17a41ff4803806a)) (q (w 0x17d418845e98716 0x201602485f5850a 0x684403c22d03a5 0x202e02380b49013) (w 0x1ebe24087af0909 0x1a0e2b284fd0d05 0xc923efc40b0fbd 0x105c3fe480d84ee))) (q (q (w 0x20461728300901f 0xe72409c16b07c1 0x83430f48158706 0x187e0cc8402841b) (w 0x1ff240bc16907c1 0xf0c21d481985ce 0x2076101845c9037 0x7323cdc4fd0f35)) (q (w 0x1a9c13084650042 0x4140f4839d0736 0x1bd4059481f83b2 0x208613e831c8deb) (w 0x10e2411c2e7063d 0xbec1ce48258916 0x209e101823e85f7 0x752414c0910161)))) (q (q (q (w 0x8d40f9482b8c1a 0xc7c13c87b283e7 0x16c31f47b38646 0x5fc1fe463f84f2) (w 0x20b616b86e282ff 0x20be14e832f0519 0x8c611882330a41 0x1e92119c023021d)) (q (w 0xa6414047a58796 0x54410a878a9063 0x1ce03880728f17 0x17cc2fb860d03a5) (w 0x5a40f281509067 0x6e241ac46d08d2 0xb9c3e041a5834a 0xe7e1ed839e8f83))) (q (q (w 0xad4261876701f5 0xfea1edc4e309be 0x2c241bc1890596 0x18c418947718ee2) (w 0x10da285c26b0a16 0x107c0e44631891a 0x18fe025863e9073 0x98a39cc7390751)) (q (w 0x65c1d8483b800e 0x20fe162827a907b 0x5ac1ef4841876e 0x18ec0db4843855a) (w 0x211e14e8404908b 0x2126123807d0605 0x204a425c02304c1 0xb843f74813855a))))) (q (q (q (q (w 0x18fe057863e8fdf 0x5923adc4490eb5 0xf1440f416586ce 0x14a62458528903f) (w 0xb46169828f05a1 0x1d6a169c2e50f21 0x21c03f475b8916 0x1de420b87e880ff)) (q (w 0x86c1ad846d08e2 0x1d4c1824087814a 0x19543bc8471082e 0x1d4e1ad80a50436) (w 0x6ea3bcc84301a1 0x164c176479181ee 0x1fa616b824f0b27 0x112e22583550ca9))) (q (q (w 0x20aa238c2a708e1 0x2ca415c5f70be6 0x210e024826b0df6 0x213613582df0621) (w 0x178a3f9c7f30375 0xea2303c0b10c0e 0xe5413146a98d52 0x9ac1d343958046)) (q (w 0x174c39985be909f 0x214e1bf884e90a3 0x215626d854706d5 0x75242bc26b0621) (w 0x1b5c17648598352 0x1b5e2ff86350686 0x108242dc3f50775 0x4142e8447d88fa)))) (q (q (q (w 0x1a7634e872290bb 0xef242fc3e30315 0x122c34744f389e6 0x218e103845a90c3) (w 0x11da030c23700c1 0xd9c29047df8fbe 0x9042ce486586ca 0x17b60d185ec8483)) (q (w 0x47a433c41b0609 0x16a2265c2b50996 0xf9439c47878f0e 0xad4262473986fe) (w 0x89c0c9486981f6 0xea20c9c23f048a 0x21ae2ad81d5081e 0x21b62c5857f09fa))) (q (q (w 0x35606780d501a1 0x16da238c2a508e1 0x5a4068486f8112 0x4c434416b82d6) (w 0xffa009c1b70372 0xfae2c3857307d6 0x21c60a5814f043d 0x21ce09182790771)) (q (w 0x1a4204ac2010129 0x212c1cd48758492 0x200613c88009097 0x2ca43bc43f0c01) (w 0xb8441048798122 0xf4c29048218ffe 0x21ee207884e87a7 0xe6243ec26b0501)))))) (q (q (q (q (q (w 0xc42119c39b0466 0x162c27e887f8e9e 0xbca440c57f0be6 0x9cc2ba4883836a) (w 0x130e26184de8aeb 0x2216220833f08ad 0x215a443c0490265 0xe440148898be6)) (q (w 0x6d60da82448073 0x1852320c6410c29 0x8b443b85a909fa 0xeb608c83ac9007) (w 0x1c8c20082390c01 0x15842ff856d0b4e 0xf941e5855d0ab6 0x1c241224239887e))) (q (q (w 0x182c306851e8b4f 0x11d223cc22d08f2 0x157c427430d861a 0x11d418685a5081a) (w 0x1eb2186c26b07ca 0x904391460b845a 0xce019827c8483 0x1efa306c24f05e1)) (q (w 0x7d40dc47098102 0xe3c07c838a8f5b 0x68e0d181b681f3 0x19ce048824f0ce5) (w 0x2ca3c4c33f0f11 0x8a422348778106 0x222e0248288888f 0x45e26f81170931)))) (q (q (q (w 0x1162446c1970809 0x11d2447c44303fa 0x65411e4475887e 0x5641ff4891840e) (w 0x8b42a248938806 0xa401384a8912b 0x225e24e84c68953 0x8a42714899823e)) (q (w 0x1c2c3004229845e 0xb5c36b422f87ca 0x1c2e20383a88daf 0xbb22bac11d0ae9) (w 0xadc201489b84fe 0x127c1398310913b 0x13742a1834c913f 0xc44015812e89bb))) (q (q (w 0x12f4297403f807e 0xc4413f80b2825f 0x75a13fc2d705e2 0x10122a1c7df074a) (w 0x4bc2c548a18332 0x2442e2412f8856 0x10fc36b828c9147 0x6f236bc36506ce)) (q (w 0x1832452c1ff01ea 0x8dc38748a78122 0x99c34848a987ea 0xd1434848ab84a2) (w 0xffa049c0930682 0x16c01d42b38566 0x14fc13384ae8077 0xf521a6c299069a))))) (q (q (q (q (w 0xcfc28e43d5853a 0x7f40d1451d8686 0x92413688aa8347 0xcbc42384dc8d23) (w 0x2140494847913a 0x24e1ec810e810b 0xfc2087c1a70825 0x110c087417582ea)) (q (w 0xfc611584e2821f 0xbc2118c23110a9 0x5ac1ef4085810a 0x86c068846f055a) (w 0xa6c1ff42ad8892 0x104e11b81508537 0x226a44ec40b036d 0x2d416b83110c6a))) (q (q (w 0x15fc2f9858b097a 0x205244dc4250b02 0x7fc27148158782 0x9b418848ab83ee) (w 0x5d60ba83fe915b 0x1b8a457c3550529 0x1b8e16b88550562 0x22c644d8343065e)) (q (w 0x138444f8175108d 0xa741b585490a9a 0x23c041832f09ba 0x18d42f9857305e2) (w 0x16042bf85870532 0x20b4158842b09ba 0x226c19782d71162 0x5d41a286e282eb)))) (q (q (q (w 0xe420bac89b065e 0x41440a429d8796 0xe4602e8062868b 0x32c02980bd02a1) (w 0x3ea065c21501a2 0xf8c31244e18982 0xdc41bc82948a93 0x99c34880848a9b)) (q (w 0x1c02042c34105ae 0x7fc434417582ea 0x6443384341802e 0x54240ac22b0dc7) (w 0x47a394c2150e52 0x21643a4882d82ee 0x2140ca884690b3 0x127436b825505da))) (q (q (w 0x131c26684db000a 0x5e40d3802b023e 0x1f7c0e981d7074a 0x21d2042c2d70622) (w 0x1d1c042411f84a2 0x18642f985810c6a 0xd942c385730afe 0x13f4116874906ce)) (q (w 0x1c040ba84250b16 0x5d61f68400810b 0x6ec0dc815b01f5 0xf0c42083b881f7) (w 0xee436483b682b7 0x6ee04585ba82f3 0x137212ac3c50875 0x11c3ae43678532))))))) (q (q (q (q (q (q (w 0x15c06344cd849e 0x136e245862c80af 0xbc226ec1010de5 0x1aac0f9462d8dea) (w 0x1c0c17841f382a2 0x2142ea46ab85ae 0x1bce3eb83108daf 0x1f62355c24f0d55)) (q (w 0x1f120b2c16504ce 0x7ca37ac3c307ea 0x222428641f38422 0xe6a286c26b0502) (w 0xf7c3ce47018dc2 0x66c09f43df8eb6 0x12f405847038242 0x14b42ac87c88faf))) (q (q (w 0x93c17886690b36 0x5d63b781748b37 0x11dc02283ed0995 0x1b36366853c87db) (w 0xca440d850d0ba5 0xb5c18482eb049e 0x101c15d450d8dae 0xc361f2826b061a)) (q (w 0x1b82286c50d0ba1 0x861ce839b0042 0xbac28683c50d5d 0x11da286c6d70612) (w 0x13f430c81d30816 0x1b86245866c8d5f 0x71c0e681ab0c89 0xad23b7c2110c8b)))) (q (q (q (w 0x2d23e4c00d004a 0x46c1d447d98952 0xf441e943a987d2 0xfa633182ec87a7) (w 0x143628681d90dad 0x664331c7ab0169 0xfe424447ab808e 0x1e363c680b48fbf)) (q (w 0x1712420c2610d29 0x93c1f4450d8a1a 0x158443d81d287d3 0x215c29e853909fa) (w 0x218411283e310d3 0x10405948758f42 0x21ee048850c8167 0x222607288370911))) (q (q (w 0x161608085850281 0x17cc25d866904fd 0x2442f784e709de 0xbc213fc50d0406) (w 0x6642d34387870e 0x9fc2eb45a7808e 0x125624a87ce84ff 0xbc4177834d0621)) (q (w 0x197431a853b012a 0xb5c0e984f509f6 0xd04374434d8342 0x10121a0c0910372) (w 0x24430344058322 0x101620284e29137 0xd321f8c22707e1 0x18f21a6c365045a))))) (q (q (q (q (w 0xac41b3489f87b2 0x2542ca882886cf 0x2441a640958342 0x122c2ec84550a1a) (w 0x143444d86d704fe 0xb5c3f688569053 0x14341a6889a8fdb 0xd3643d827f08aa)) (q (w 0xc4243dc21508d9 0xbc4177833106ce 0x13d427d86350a76 0x176439e82250c2a) (w 0x24444d809506c6 0x115428682d7069a 0xc3a04ac82904fe 0x93c330427f8d8e))) (q (q (w 0xb2439e433181e2 0x1ea21a6c4490906 0x15cc2014367907e 0xcc420786648a77) (w 0x178e36685e28663 0x198613281130949 0xcc6078824f0661 0x8dc10c889f0e75)) (q (w 0x24c1ce46658e7a 0xd41dc40938732 0x1b741fa83b68d8f 0xd5423646cd82a2) (w 0x20fe2ac87dc9053 0x1c3a11ac2350825 0x1c1c3ee43fb87f6 0xf5c1ae84688827)))) (q (q (q (w 0xd9e00383668e0f 0xfea3eec3290fed 0x79410f43fb869a 0x24e130809283cb) (w 0x44c1d8489b800e 0x14c413284d9094a 0x1bbe02482f10dde 0x1e0a05cc3330171)) (q (w 0x1bbc123839d01d6 0xe0c1df81970092 0xcc616b83310ba2 0x24419887ed0ba5) (w 0xcce0c888aa8663 0xcc62e283310b7d 0x6da316c0490c59 0xcc42ea46ef81da))) (q (q (w 0x8b411d81b88f07 0xde4030423b8342 0x1fb6193882080c3 0x1932410c00310b1) (w 0x1c3dd464d8436 0x107c18283970efa 0xd6c0e3841908de 0x1df610d80a5039a)) (q (w 0x1c12043c0870ea5 0xb5c2368705867a 0x13a23a9c48b0892 0x1c1441a485983ea) (w 0xb5c2a8862c8e0b 0x1294089883c8aa3 0x17cc37b831104ca 0x154429784b30972)))))) (q (q (q (q (q (w 0x21643a9455185ae 0x17022a8c551032e 0x170c24586ab0fba 0x154618482eb0aa2) (w 0xb5c2ee88430b85 0x1cf40c387048b83 0xb5c303836310c2 0x19922e1c48b0892)) (q (w 0x170c2e0460786c6 0x1a4417845518aa2 0x17dc2f987490622 0x12d425983650c6a) (w 0x124116852f0bc6 0xfc08f45c185ae 0x13f426c85f30e92 0x223416b85790ada))) (q (q (w 0xe641ce83c901d6 0x1e5c281403f848e 0x15442e085be8af3 0x170602380b68aa3) (w 0x13b204ac0950aa1 0x105423744ed907e 0xeae3ca83aa8aa3 0x17522e1c6750965)) (q (w 0x118c1cd4095812a 0x111622285208bc7 0x1486379840f0dfd 0x17443a0833d0fd1) (w 0x16fc10d804900fa 0x15dc42382ec8ccb 0x222c28785150c6a 0x19941df8383007e)))) (q (q (q (w 0xd942d985d301d2 0x1eac0cb83ad02ca 0x22c024822d0ad6 0xcc40dd85bf0bb2) (w 0x175404a82d708aa 0x124127878c807f 0xcc6245860682cb 0x112432a866f0c79)) (q (w 0x8dc3ef43ad8436 0x4b40e5456b86f2 0x9fc415819f099e 0xf8c1f98850825b) (w 0xde427c88610ac2 0xd340cf822503a6 0xeb43ad82950396 0x1f40dd821b0896))) (q (q (w 0x175404a85d10916 0x1f1213fc03f0f06 0xeb61c183bf07e6 0x174c08c83310259) (w 0x112c3838295075a 0x1f416b81bb0436 0x9fc0cb848b0892 0x17542df80950f06)) (q (w 0xd8c430403f807e 0x17cc25b87d8825b 0x9fe28085050bee 0x8b41f7879b03a1) (w 0x244286803e8663 0x864322403f812a 0xfe042803e812b 0xfbe10c875102a1))))) (q (q (q (q (w 0x22940de80f70349 0x112e1328792834b 0x14361a883570529 0x15de04e82e50cad) (w 0x185a303c01f060d 0x90a291c4490a46 0x342199c23f0666 0x194230bc04f0146)) (q (w 0x69231ec383020e 0x81427141a59156 0x27438e41f983f2 0x19462fb8808840b) (w 0x1752332c0b10966 0x1eb43ad466f8ee2 0x1e841a68371052a 0x684348c5d90916))) (q (q (w 0x17dc3378615044a 0x2c425a84b30cba 0x1a42332c5c50cca 0x17dc30a8809044a) (w 0x68425a84b30cba 0x7fc0ca823a8cdf 0xad426488208477 0xf0c0ed44c989be)) (q (w 0x1aae1ad887a8d23 0xa520dac1b50265 0x9b42f546f384b2 0x3b41ed45eb8082) (w 0x1be409940ed81e2 0x185c10287c887b7 0x190407481f51156 0x16cc07480cb02de)))) (q (q (q (w 0x204046807d0f56 0x8b404485bb06b6 0xfc2e3416f8cca 0x20a414a416f82de) (w 0x5be0b785c48c83 0x132a076c1a101d9 0x75405a822b0092 0x12f42f988ad0c2a)) (q (w 0x162c2bf82d509fa 0x175419584250cae 0x1f41d183090b76 0x1994040808d0112) (w 0x195e01f85c70342 0x1aae22488a90d55 0x6d628484d90369 0x16ea26cc16f0bb1))) (q (q (w 0xde443046ab8d56 0x122c35546f787e6 0x195c33284d90112 0x8543ad864089b3) (w 0x122c22488a90dee 0xfc26c85cb0b6e 0x195c332808902de 0xc3a26cc5c502df)) (q (w 0x32a1b2c36505ba 0x16c03240cb81d2 0x19061e486bc8b6f 0x195e05885950fc5) (w 0x1082332c86d0855 0x1eec17f46ab85c6 0x2d235ec4690fca 0x197c14346f7896a))))))))) (q (q (q (q (q (q (q (q (w 0x18460d08610850f 0x1bfc0ea840d0755 0xd8c20888748757 0x9ac08c84a70756) (w 0x148420883aa894f 0x3cc129838e8757 0x94e08c83aa81e7 0xe3e08c826b0755)) (q (w 0xfba290c0710151 0x19bc05843ef9152 0x1c4c297465f8112 0xfcc09688328cdf) (w 0x129c05a85d30966 0x252096c5bf0092 0x76441282f90ad6 0x4b4224865f0b8a))) (q (q (w 0xd6c2dd834d044a 0x7e40c9412d8a1a 0xf9408c86648327 0x8fc0ca83f085f3) (w 0x6c0684245848a 0x9c4312401b8eda 0x63c338427187ce 0x162c28481930456)) (q (w 0x7e4122418f8852 0x129e08987108327 0xd6c3ac8603060d 0xe9a301c32b014a) (w 0xe62185c40d0616 0xe9e16782a1053e 0x1b6a312c07f03f1 0x150c440465f85c6)))) (q (q (q (w 0x18642c584fd045a 0x1fc0c945438afe 0x11414246658162 0x21542a38005049a) (w 0xc4c16e82b706d6 0x156c2ba83110766 0x9362f9884d04d6 0x10b42c485150afe)) (q (w 0x174c2a1c42d0a86 0x63c3bf807e8aeb 0x7743be85bb0162 0x15d426c85bf0846) (w 0x63e213858b097a 0x19920eec4d90ae9 0x142405a88150952 0x17cc2c584bd09fa))) (q (q (w 0x11ba2bac4270afe 0xc242ec84490c06 0x16ec10d835b0846 0x63e0c781dd0aea) (w 0x21c0c78473091d 0x108c0ee85750b76 0x11bc0b381ca831f 0x1fc38a82b482cf)) (q (w 0xe5e1cb81ca83bb 0x74a247c18d09d1 0xc2e208830b0f2a 0x174c13582530b7d) (w 0x1404259866484a7 0x15d60c785d489d3 0xfba0fcc1f9047d 0x13642ec812d0a46))))) (q (q (q (q (w 0x198a096c2530aea 0x94e0cb8049045a 0x4b609683ef8b7e 0x4b424583ef0bb1) (w 0xa9c0b3412d8aea 0xc1c20b841f0fd6 0x1df410d84310eb2 0x14ca0b3c35b014a)) (q (w 0x45408b43ef832e 0x20404681d5022f 0x14ac1da45338342 0x104332452b876e) (w 0x11c2d74575816a 0x198e2f387768c07 0x197a338c24f0eed 0x9d41da465f86a6))) (q (q (w 0x3c05846db87e6 0x9cc1d5400f816a 0x7ec4324273823a 0x3c24f46ff840e) (w 0x14142fb84b70e92 0x640a0449f8a02 0xed225bc107073a 0x1bba382c383077e)) (q (w 0x79c11146ef8416 0x9c34941e78186 0x75c00780b5034e 0x1d2425e86e303a6) (w 0x3e214858b09fa 0x9020b8c62702e1 0xe72111c22d087e 0x11041e94241877e)))) (q (q (q (w 0x1d0c18946278886 0x215a349c5f30766 0x12cc32e85f30c42 0x188604480b1096a) (w 0x1b8e01f818f0b8d 0xfea388c2031089 0x7c41b447138916 0xda60cb822283e3)) (q (w 0xe24183833d08b9 0x9a41404389848e 0x11bc1eb87788e2b 0xaf413e471d86ba) (w 0x124422484888e7b 0xf442f24741890e 0x155c33842498492 0x122c35f45578b2e))) (q (q (w 0x17961e884568b2f 0x3a3a1c0910ee1 0x9223a8c243032a 0x23c15a42498686) (w 0x60c1fe47538106 0xc0a3acc3b9076a 0x12443c476d864e 0x82c07a889c8eef)) (q (w 0x102418846cb8d96 0x1aae22786aa8ef3 0xae41e9820f08b1 0x43e16e810e841f) (w 0x115c204840707d1 0x16040800487d3 0x82422e86290cf5 0x1fc41ca830288af)))))) (q (q (q (q (q (w 0x10d222ec1cd072b 0x184c20b82a70726 0x71a1c9c301060e 0x18ca230c41908c2) (w 0x1922309c6350bce 0x65c1ed46298096 0x68433746338092 0x181e01186068c93)) (q (w 0xb0603682c100c5 0x10408e85c30169 0x2b4057800c8b87 0x8c00f876c8cdf) (w 0xdd414a467b85c2 0xcd416186f28edb 0xb0e17087b30642 0x1dfe1da82c90639))) (q (q (w 0x1e0e16282c90645 0x1dd2363c6c70f51 0x225c416478d8082 0x68438847938456) (w 0x32411080d08e23 0x9061c182408443 0xc023cac36f0de5 0x27c180479786a6)) (q (w 0x1f0c382479b85ca 0x22431b47ad8706 0x20942eb40898342 0xa3c14983608f77) (w 0x1f0e3ed873286c3 0x1f0a39cc22d0e71 0x159427e81190ec6 0x2b400647338e66)))) (q (q (q (w 0x19be33787b28ec7 0x1aa2054c0070151 0x22322afc4fd0abe 0x11414445118a22) (w 0x16a42af85a48d53 0x2f4063455f88ee 0xc7c19c8420818f 0x108219cc07100ea)) (q (w 0xc0c19b82c300f2 0xe0c17083390602 0x1f0440c827c80f3 0xc9c170831c84fb) (w 0xcde20487f48587 0xce61c183c110e5 0x15ba190c2790641 0x198e2a583cb0cc6))) (q (q (w 0x1ffc3f780710019 0x1f06057832080e3 0x2c05447c385c2 0x22540ab82428017) (w 0x162c284822d001e 0x113c3d7400f885a 0x20d40c3868e8153 0x1e620abc449090a)) (q (w 0xb8419387e500e2 0x1f66057880c8f93 0x12b62f385ff0959 0x13720c3c18707f9) (w 0x98226ec3830782 0x1a2a00ec01d0552 0x179c31a824f0796 0x1604680048d17))))) (q (q (q (q (w 0x1f6e04680110ca5 0xa2c1a547dd8e36 0x5a40e5428b869e 0x1ad20b4c10b0736) (w 0x1241f7434b85ce 0xe7e085839e869f 0x1aae1f986ab0529 0x26e04d80a10019)) (q (w 0x12a235ac6f30731 0x15fc2f9858b09fa 0xa3c148837a8953 0x1eb61df87ac86f7) (w 0x1f7e0e984111159 0x1fa60e9882d03a9 0x124c3a982db0c19 0x10402284c1098a))) (q (q (w 0x8f40ac84588927 0x18ac0eb4159840e 0xf0431e423d85ae 0x131613a877e8983) (w 0x184a315c4490e39 0x29400d4613849e 0x204c0b582208037 0x121c25383b682d7)) (q (w 0xd140828700894f 0xd24358463d8706 0xa3421f83d3041e 0x1cc2107c4af0a7e) (w 0xcbc22d44af8296 0x7840e9432f8882 0xe3c2e941e183c6 0x14fe116855e83c7)))) (q (q (q (w 0x1ac611687870fe9 0x8c204ec09d1021 0xc4430a830f0562 0x7ca118c5f70be6) (w 0x76440d42b187ea 0x73c0ac8116861f 0x45e0d481a70816 0x75a0acc2990bc9)) (q (w 0x45e11681d3022e 0xc34116830b10d1 0x147c3fa41a987ca 0x73e11684110812) (w 0x1fd214cc5110ec9 0x1cca185c3b707c6 0x179c356430d87ca 0xefc3d445118c6a))) (q (q (w 0x7fc261451f8836 0x1c42040fb81f6 0xe0c3ac87a9051e 0x12e428987648987) (w 0x113c1b884848bcb 0x74080822086e3 0xe0c0b586e70736 0xb6416d811e82d7)) (q (w 0x1e1208fc2f305de 0x179405b422186b6 0x69c3d342d98092 0x8f404c41a783f6) (w 0x2d405880270052 0x1f7a000c0010006 0x425985f70be6 0x64410481490962))))))) (q (q (q (q (q (q (w 0x9fc4488243047e 0x17cc43f4001834e 0x112c12040278bee 0x221c08980eb094a) (w 0x12434684d30262 0x26613287588053 0x3e20a4c55707d1 0x18340228493081a)) (q (w 0x8ac24b423d816e 0x4a6016812884ff 0xca054c2930151 0xbec0e64033858e) (w 0x18ec2f742c78e5a 0x2fe1a980be85f7 0x183a054c36d0151 0xdb4411444b8146))) (q (q (w 0x12c627e874e889f 0x134e2e285b510dd 0xc8613c86c70641 0x8ca0d8c1b10695) (w 0xf84130839b021a 0x49413d828f0d2a 0x14ac1db83b50296 0x1a7c179427b8706)) (q (w 0x17960fb85ec8aaf 0xa52306c2bf059d 0x102c38c425d84ba 0x136626c85cc8c1f) (w 0x4fa31dc03f0b99 0x216a0b1c15f02c6 0x814006468d8242 0x18e41f442058c2e)))) (q (q (q (w 0x86c2ef800c87d3 0x18322efc1d90c9a 0x81c15c42a38546 0x104420485ac8573) (w 0x183c0dc44118406 0x244208859a8373 0x1632208c3cb0406 0xfa61e5834707d2)) (q (w 0x1a722c6c35b0f31 0x166e1e585e70bfe 0x16b601f812d0b8d 0x1f92307c5e70e49) (w 0xf2c14c46178cb6 0x18e601f85d70533 0x6c234ec1a10d6d 0xa3c44d40098012))) (q (q (w 0xe0c36483fd0f52 0x207c00c84a08363 0xe0c336863d068a 0x80c32b4345877e) (w 0x9d41ba82c28943 0xb8419382fe8587 0x1a7e104834e8c7b 0x2943b7872f0de9)) (q (w 0x1ade30b878e8d5b 0x33a364c82f08b5 0xd6402c80d101a6 0x34602f8768819f) (w 0x1dbc0e3841d0de9 0x69a069c1d9014a 0x13241f841a7844e 0x12bc20e81c68993))))) (q (q (q (q (w 0x7641e186e10dea 0x15dc051800c8e03 0x19ba2bbc7c10b1a 0x1864185458d86ee) (w 0x1cdc34085910226 0x13dc404430b887e 0x8b418e836308f6 0xd2c0f587a088f7)) (q (w 0x6bc3f0434b86da 0xcdc17641af889a 0x13d427e86350b52 0x18ec2e342ed8d66) (w 0x13de1fe852a866f 0x16461e5824f0959 0xefc1d683f70361 0xfde17187968363))) (q (q (w 0x166a31dc56b0421 0x17fc1e584ad0712 0x1f141f986b68713 0x11f2337c41d083e) (w 0x902340c3f50d46 0x122c0ab417b82f6 0x55e1bb81568d47 0x1ade02e823701c5)) (q (w 0x140238cc0bb01cd 0x45437f471d804e 0x115e1e584568dff 0x91c2df88050b99) (w 0xb5417083070e4b 0x994006875f014e 0x49a398c79b061e 0xfcc24183bd0302)))) (q (q (q (w 0x17441b485d6824f 0xe4c09385d90b7e 0x96c0fa842f052a 0xc1c0e588390f52) (w 0x107c20d82e30a3e 0x1d7c0538607082e 0x1e6c0068731061e 0x175c34f85ba824f)) (q (w 0xc1c05281818b7e 0x1c18782630a4a 0xb8e20b83bf024e 0x1fec23c86ff0445) (w 0x8b42d681970bae 0xefc2df85cd0ba2 0xc3c17082e3052e 0xdec07342238bb2))) (q (q (w 0xef401c80350062 0x53c0f781ed07fa 0xa3c148847108a6 0x6fc0e082630842) (w 0x1c111878f05fe 0xc621c83bf024e 0x294131875b0301 0xc3c3c782ff0382)) (q (w 0x10e41df8127000e 0x57c27940358062 0x1a400d802d017a 0x16c07485b70192) (w 0xa7c154875d0b66 0x294183824704c6 0x16b42eb869f0b76 0x16fc2e685d10092)))))) (q (q (q (q (q (w 0xefc0938007061e 0x6e01a82e10062 0xb606780d50909 0xc63c7841f0221) (w 0x16ec2d6869f0bad 0xd618785bf0b9a 0x10bc3e18031014a 0x49c003830f0036)) (q (w 0x1f0401a401b877e 0x6c20d878f014a 0x6e1df8127000e 0x106c1dc81130f3d) (w 0x1a7c2dd80a50f1e 0x175c0248007032e 0xc3c2df85cd0b5a 0x49c3e1801b024e))) (q (q (w 0xe6c22f848c800f 0x6fc0e1847d0fc2 0xe0c21d84350602 0x107c17b8396806b) (w 0xc1c0e182408073 0x84c01c846e80b7 0x5a43558151091a 0x107c02d82f704b2)) (q (w 0x12940928035082e 0x10d400383830e0a 0x1e093801b0876 0x9e4132830f0e49) (w 0x6e093800705aa 0x16fc2e686fb0a5d 0xb5400d830700fa 0x1c13c8265061e)))) (q (q (q (w 0x1bac36a401b824e 0x99418785bf0a5e 0x1f417f8247000e 0x1e2e2801b0602) (w 0x6e17a82fd08b9 0x17442dd84570bad 0xb0c14a40358b7e 0x4b41a883570b9a)) (q (w 0xd6187833d006a 0xf6c2eb80eb0bc5 0x16ec02481970d3e 0xd43fb83bf0706) (w 0x1714003830f0b7e 0x12341d686f2806b 0xe0c1df87f70d2a 0x8c31d81ca8073))) (q (q (w 0x105420d878f0606 0x123433783f30f8a 0x18ea02dc0a5086a 0xc4011801b0f46) (w 0xe414a805b085e 0xd4c1ac848d061e 0x1ed200dc35b014a 0xc0c20b841f0ad6)) (q (w 0x16c217848d0036 0xd4c1ac8039052a 0x18200dc35b014a 0xe540e580c3018a) (w 0x16c2b584170832 0xd640528039052a 0x72a011c35b06a6 0x12043028419072a))))) (q (q (q (q (w 0x16c011821106f2 0xe414a801b07e6 0xd6c1a98359014a 0x65c1e5861c8037) (w 0x17642df85d10bae 0xd4c1ac80390036 0x1c19e803506b6 0xb62003c5c5061e)) (q (w 0x1fe428b401b8116 0x16fc2e381970eca 0x1742011c5d1000e 0x16fc2e383bf02ca) (w 0xc62e2830f000e 0x20c24c851d0b25 0x9b43168049011e 0xb5c02485f504ce))) (q (q (w 0x143c1598280806b 0xd9c42040398ade 0xac202dc38304f6 0xe0c13d805b073e) (w 0xd412385d10b76 0x175c31c869f0b8a 0xc42df8435091a 0x171c2e2830f000e)) (q (w 0x1c19b85cd000e 0x16e3638322806b 0x1ecc086825d0481 0xa0a030c3ad089e) (w 0x16ac05a84b90a26 0x584123801901ae 0xe6c120800d1026 0x1a0423e810b035a)))) (q (q (q (w 0x18413282790636 0x1f141d3847f00b6 0xe0c21a830f075a 0x16fa02dc435091a) (w 0x1862e885c70532 0xd4187805b0bae 0x1e2e280070062 0x17642e2830f0045)) (q (w 0x8e01880070af6 0x8c0cb80290de1 0x1c2bd85d9045a 0x171418785bf0062) (w 0x8e15b81f0800f 0x14dc0eb86610621 0x1fd42d485a509fa 0x12c42d44031845a))) (q (q (w 0xc611687f50062 0xd61df838302f5 0x1a02dc1970d11 0x10fc01840698652) (w 0x8b4089805a8063 0xefc1c187ad076e 0x17141a285bf0092 0x99415884c280b7)) (q (w 0x221c26b8515050a 0xe6c12380eb0216 0x10042dd83c90dce 0xa428285710d76) (w 0xefc1c185c5032e 0xf8c2eb85bf0092 0x16e2e2834500b6 0x145431180990509)))))))) (q (q (q (q (q (q (q (w 0x98426b828f054a 0x91c075810d0266 0xe0c2e286e70736 0x1eb2041c049077e) (w 0xf2420083e30d4a 0xa428285710106 0xd142df805b032e 0x1762014c5c500d2)) (q (w 0x143c28485290d4a 0x86c0cb824f0a2e 0x171c2df801b0b76 0x1d942e280290ba2) (w 0xa42e885c70b7e 0x10401585f88037 0xf0c37085d9045a 0x1c9c3fa405b8b8a))) (q (q (w 0x124c07c840706fa 0x179c2d48289008a 0x93c0eb84f509fa 0x6ea041c265045a) (w 0x73c178807d0cce 0xee41dd841d07c6 0x4ac12780830226 0xf0c37085d903b2)) (q (w 0xfb2041c2650b8a 0x75c0e982890816 0x149c27e86190e92 0x93c1d180830a62) (w 0x1b842ec822d0256 0x16e02d85c50786 0x12f412781bb0479 0x143c2f386350a2e)))) (q (q (q (w 0xdf42c7872c8107 0x20c10d85df10e6 0x4ac127850f0bce 0x20e2e281d90786) (w 0x6c041805b0d31 0x6e01485d10b8e 0x343b781030e05 0x76403d863f0136)) (q (w 0x13342d985c50786 0x175c1f485bb00c2 0xa42e385d10036 0x7d4362401b80d2) (w 0x179c2c8868b053a 0xdcc3474029849e 0x103c079405b87e6 0x179c2ff81d3022e))) (q (q (w 0x16a42d1850909fa 0x10fc01887f50ba2 0x7640964031845a 0x6c19385cd0b8a) (w 0x4b42e64061800e 0x1a6003801b064e 0x5e2041c3830d2d 0x27c396800d0246)) (q (w 0x1c0c04a8219014e 0x1c3403e8094811f 0x140a04ac18d0336 0x8fc433837d0c1e) (w 0x11840fa84670842 0x6b4172809f0c9e 0x40c04a8629001a 0x20c2e8808f01d6))))) (q (q (q (q (w 0x176411687ab0b66 0x1a41e1866d0dc2 0x1c00d85c500c2 0x1b0413386c880c3) (w 0x102c01388330bfe 0x1e9c2808503093e 0x61048001047e 0x3ac01e859b0ded)) (q (w 0x129409f81450ba2 0x1c8c42e40698786 0x7540cf840b0392 0x12d425985ff0bee) (w 0x23e2cd85d08107 0x199407581050a06 0x2d401e8041028e 0x171403481130106))) (q (q (w 0x1842eb82090786 0x82406985ba80d3 0x1664391408383ea 0xe3429a85590ef2) (w 0xdf413283cb0b36 0x41437a868d0ba2 0x1734356876f01d6 0x19b42468083064e)) (q (w 0x1c03085d70786 0x15d204ac5c50036 0x23a04cc503096a 0x1a2061c0eb020a) (w 0x1a040b1815f026a 0x30c39788390f8a 0x4322822b0132 0x173404a85bb0e02)))) (q (q (q (w 0x12340418473064e 0x1842eb83c30cda 0x62e2801b000e 0x342d9848f0c51) (w 0x1f4053809f0b4e 0x19b424680830002 0x175c00d85c50786 0xd3c2df400180c2)) (q (w 0x3ac1ed40698002 0x29403481f5039a 0x1240cb869f0b76 0x6c2e280010b7e) (w 0xb2000c0610bae 0xa540f9835900b2 0xc42ec865f07ea 0xee41db82c507c6))) (q (q (w 0x107437c83b10226 0x18cc07581cb0832 0x124219843103ea 0x1a7c2dd80a5032e) (w 0x173400081d90b7e 0x1c03085d7064e 0x1241f785c50036 0x171400081d90b7e)) (q (w 0x1df421880868003 0x5441fa85d8800f 0x6e1f181df088e 0x1d6c23683350529) (w 0x24a016c4490916 0x80404440098012 0x6cc0b785cc8063 0x212c37340598002)))))) (q (q (q (q (q (w 0xa52030c3bf0706 0x16ea034c35506ba 0xc54018800d0e32 0x62411684b70632) (w 0x17640bf81870eb2 0x1b3436e8151076e 0xefc1c184dd0672 0xa52041c00100b2)) (q (w 0x188c27b40098012 0x1b9c11982a50296 0x6cc041800907ae 0xe0c02c83270002) (w 0xd2c14a4009877e 0x8cc29583d707fa 0xefc1c180010366 0x16ea041c14f029a))) (q (q (w 0xcec034822d0062 0x7bc2ec8759062a 0xe0c00082e70696 0x164004844d077e) (w 0x3417481ae8113 0x22414a8035020e 0x16400480830672 0x11b421881468013)) (q (w 0x1a1432181f5031a 0x60c0a8844d0342 0x64147806107b2 0xba400681070482) (w 0x176425281130672 0xe0c1d783b50362 0x6cc02c8327077e 0x20e00483ad0002)))) (q (q (q (w 0xbb432181990b5d 0x118c3ea813700ce 0x7400c8083067a 0x340838241048e) (w 0xa3c03081a105d2 0x129408983ad0bb2 0xce416582bf07c6 0xe0c1d783b50362)) (q (w 0x40d98327077e 0x180a00cc0590012 0x2d404884d301d2 0x38c27d84bb0162) (w 0x7bc3f081eb03aa 0xb2c0a8844d0032 0xf6408981830592 0xebc03084a5076a))) (q (q (w 0xe0c1df8009051e 0xc9c00081a10366 0xc9c2e3400980b2 0x16543c8401980b2) (w 0x200ec0450e36 0x16ea00cc0190bfa 0x8043ad846d115e 0x186224848b03ea)) (q (w 0x19a4179833d02ad 0x93c03085ef09de 0x122c02d80090ba2 0x24402c80190bb2) (w 0x16419385c70002 0x66046801c8013 0x6cc21a86910871 0x16ea00ec0090002))))) (q (q (q (q (w 0xb8411680310aee 0x7424584d90bb2 0x2400081b30b8e 0x122c2fe85d88013) (w 0x260048001003a 0x185a00ec6110001 0xc617083270586 0x3403c86590139)) (q (w 0x1ad4155863c80b3 0x3403c86f3052a 0xc9c17084c1098a 0x16e19c83bf0706) (w 0x1ae2030c0310b19 0xf0c35f4067845a 0x104428d85c70b7e 0x242eb8001091a))) (q (q (w 0x10442e840798ba2 0x20e00485d70002 0x20c2e3832700c1 0x162030c5bb00f2) (w 0xb84018805b0642 0x1661df8383064e 0x6cc0b581070041 0xefc1c180090002)) (q (w 0x13bc25d877680b7 0x1cea03cc2030bde 0x1dc03a810108fa 0x5ac02d800d0042) (w 0xddc03c85bf0672 0x13ac2d9833d01d2 0x1642e380910b4e 0x6cc1d687c507ea)))) (q (q (q (w 0x16ec03083bf0706 0x242eb80010406 0x76c19c800c80b3 0xc9c01881e9013a) (w 0xc2c19e80670b8e 0x16ec10180590bb2 0x242eb81a10366 0x1841df83830002)) (q (w 0xac33a401d803a 0x10405a82870966 0x1b2c44784048057 0x13e432e85ff0ae6) (w 0x1732018c3cb09ea 0x80c000401d803a 0x131c01887e880b3 0x2c40208005056a))) (q (q (w 0x68400c8031816a 0x1024220823080b7 0x12b436587230496 0x12d4259865d0bfe) (w 0x20402d40618796 0x16e28d80610162 0x12cc2fb879303a9 0xc04085fb0162)) (q (w 0xac26540038342 0x17dc30a81d502ee 0x146c0d080190966 0x82c0fe80030062) (w 0xe8c00c851b00b6 0xe000801d0342 0x1f8c00d820b0939 0x12d4259865d0c32))))))) (q (q (q (q (q (q (w 0x161426380050162 0xedc012872b0fd2 0x754089817702b6 0x40d083a30c2a) (w 0xe0c1e1801d0612 0xd41f0839a8033 0x4c34d815301d6 0x2c4020808100b2)) (q (w 0x13ec32e84bb016a 0x240d0801909ea 0x400185bf0786 0x4e00185d10706) (w 0x153c16f80b900dd 0x12fc32480ef01da 0x17cc26f84e30a66 0x6842fb81d5022a))) (q (q (w 0xe0408783488033 0x20424c82b50a82 0x195c077845b07a2 0x68c22185ed111e) (w 0x1bbc3b3801903fa 0x19742ff85f7041a 0x12405a84b50966 0x6841d180030026)) (q (w 0x242eb8001003a 0xe0ec85c48003 0x2623a861b0ed5 0xc7a009c37f0cf1) (w 0x18da00cc2e9015a 0x104a00dc1a1045a 0x760ca83cf01ea 0x8ba012c22704fd)))) (q (q (q (w 0x1fca015c5a90aca 0x18f2018c25701ee 0x1a3a01ac50d0de6 0x1661b985f1058a) (w 0x103c20683870dd1 0x160431a858b09e2 0xbc39e405b8122 0xcc029872100c6)) (q (w 0x162c357857e805f 0x2942e24033845a 0xa4c1b6827c80c3 0x1be0d685c480cf) (w 0x1b4203ac71d047d 0x171203bc5310b3a 0x4242e24079842e 0x22607e85c48107))) (q (q (w 0x1712049c1c50b89 0x71c2e240958392 0x2960e585c4813b 0x2aa05cc1cd0b89) (w 0x2842e240ab8366 0x27e04f85c48143 0x1712053c0a70b89 0x6cc10f40c38206)) (q (w 0x33e0d585c48193 0x1712069c1050b89 0x19542e240d58436 0x38e10885c481af) (w 0x1712073c72d0b89 0x1ec2e240ed8e5e 0x3be2d085c480f7 0x1712079c7850b89))))) (q (q (q (q (w 0x21c2e240f585a6 0x3e60d98870810f 0x16d207ec1b31145 0x7cc2e241038366) (w 0x42615685c4820b 0x792085c64d0b89 0x6cc290410d8366 0x4460b385c4821f)) (q (w 0x171208ac64f0b89 0x6cc005409b8136 0x45e11085c48017 0x1712092c2c70b89) (w 0x1c2e240298052 0x49e3ab85c4800f 0x8b4352817103f1 0x11dc01185e0825b))) (q (q (w 0x33c2104023887e 0x1354082413388a2 0x3b41ce413581c6 0x5160fd82b8826f) (w 0x53632e85ff0371 0x47a01fc03f0bad 0x102c358411f84d2 0xc320abc22d0f4e)) (q (w 0x93c2f4415b845a 0x1c2a0b0c3e506fe 0x58e2af840b0d06 0x13e42af85610e15) (w 0x59611686b307ca 0x5220b3c1190a7d 0x9427041498796 0x1a42b58214804b)))) (q (q (q (w 0x5a6224846908d6 0x2920b5c583114d 0x1db2041c0790106 0xd6402a416f86de) (w 0xd602c803480ab 0x6540db815d0801 0x2442e0415d83fe 0x91c07586e482e3)) (q (w 0x5de04883990736 0x187a096c1dd0259 0x1f5c03b41798e8a 0x18d4441861280ef) (w 0x1ec41af86a282f7 0x2a6000848b0152 0x5aa045c08b0479 0x16c07b817b0ef6))) (q (q (w 0x16042f38635049e 0x12f43a4812c80b7 0x162c3c6850909fa 0x199207bc425045a) (w 0xaa096c78d102a 0x16a0b5c80909fa 0x93c33986df0e2a 0x162428a84f10b02)) (q (w 0x6842c584fd0f7a 0xfec07c846c80b7 0x1b642c040f98892 0x5ee3f384290812) (w 0x12e20bfc0850b99 0x4e405b83a50a76 0x2de0cb80490dda 0xb414a87070191)))))) (q (q (q (q (q (w 0x1e841b8814b029e 0x11240008713069a 0x167c23b402d8916 0x4e60a385be8193) (w 0x272069c0d30b7d 0x9542df41478832 0x50e0a185be829f 0x6061b683730529)) (q (w 0x21a0c1c0010fd9 0x43c040878222 0x61e07482048223 0x1d02018c0970061) (w 0x80c0a641898002 0x4d60748134829b 0x16fa0cec19d0b7d 0x2242df40ff81fe))) (q (q (w 0x68e1e285be8113 0x16fa0d5c3c10b7d 0x1342df419b8336 0x12e02585be809b) (w 0x16fa061c0c30b7d 0x4842df413b8276 0x48e09185be8243 0x16fa080c1010b7d)) (q (w 0xc2df4107820e 0x4fe09f85be8007 0x16fa09ec13d0b7d 0x4ac1e341418282) (w 0x6b6069839c8257 0x20a0d7c2030d0d 0x622041c4190142 0x15a0d8c23707ea)))) (q (q (q (w 0x36411a80db00f2 0xf9c1ff40578142 0x2861bb87ee80f3 0x1742038c0a300e1) (w 0x2b4006825f0026 0xcf40388677048e 0x174c1bb87fd0f92 0x1c605082e10002)) (q (w 0x79c2d980c50d6d 0x20c33180a5020a 0x15c33d84890832 0x2842e983850f1e) (w 0x18433b824708aa 0xa542f882c506e6 0xb84038812706b2 0x1d8a02bc00100ce))) (q (q (w 0x28402b85d104be 0x17c413b80610cee 0x1c40938359052a 0xb842ea800100ce) (w 0xd6412c830680af 0xd6170803480e3 0x15f2050c7cb0fa1 0x12543b040a38412)) (q (w 0x1f443f7826506c6 0x28617080a0818b 0x191a01bc03708f5 0x1eda00ac017002a) (w 0x4640b240178096 0x1ac151806281b7 0xf8c41b8403031a 0x14c0ce816c824f))))) (q (q (q (q (w 0x4041cd41b38202 0xad4199410187b2 0x194c0088288836f 0x162c2788097002a) (w 0x4621385890a2a 0x25e1f1861f0b65 0x3ea0dbc749036d 0xbec2f2805b0022)) (q (w 0x171c2e980fd03a2 0x6842c584fd09e2 0xbc11a4011884e 0xbe1bb83231112) (w 0x340cf80c30149 0x1ec05781d30136 0x13c306806480b7 0x26c006803d0c56))) (q (q (w 0x222441b80af0eea 0x1ec06a84490912 0x16a032c0e906ee 0x1ebc1fc878301c6) (w 0x6ec05840a58902 0x1224032809681f7 0xba032c44906ee 0x16c2d9818d01d2)) (q (w 0x19411285690486 0xc72017c44901aa 0x121c20b880f0f8e 0x203c006405b890a) (w 0x89411a80a50106 0x1ec017849100b6 0x1734211837701f6 0x12f427e8509010a)))) (q (q (q (w 0x10ac2c385730b16 0x108c19680110b8e 0xfc43a987708023 0x1f341e9402f8f1a) (w 0x543ed828880b7 0x89c0ca8708802b 0x13f42a284ff09ca 0x12f43ee88150342)) (q (w 0x1dc2032c4270b16 0x6ca041c7bf0102 0xa84167409787b2 0x14c03682c102da) (w 0x5ea07dc19d014b 0xe6c1ce83c9048e 0x4120b6c38301a6 0x6c4061804d01f6))) (q (q (w 0xddc06a80e90b1a 0x1ee404585b30b76 0x162c25e85d1049e 0x179c2c485150c6a) (w 0x6ac045c4250b02 0x6c40a8417b8bae 0xa541b682e70266 0x34c08086db0d4e)) (q (w 0xcb40bd808b0706 0x175c00887430846 0x14c0ce806c8117 0x6ac0b6406d81d2) (w 0x16cc0a581348203 0xd1c45083e10b76 0x6b41e482a7067a 0x34c1cd80210202)))))))))) (q (q (q (q (w 0x1d0c00883830356 0x161c2b9808b08aa 0xbc0e940118852 0x93c1c58207081e) (w 0x442e883cb0b22 0x179c2c584fd0116 0x460bf84290b02 0x48c02580af0075)) (q (w 0x674068402f84f2 0x4600885c68117 0x8dc02e819b0315 0x2212068c3f50242) (w 0x17fc31a87890c82 0x39e07380208203 0x20a008c7470021 0x89c24483e302ba))) (q (q (w 0x1f743c681b7044a 0x15cc27884bd0a12 0x162c27e81d10b0e 0x61a041c1a10852) (w 0xb842b582150fb2 0x174a090c35b0892 0x20e1bb84490106 0x12241f188930991)) (q (w 0x48e11282270456 0x1fac15383f90529 0x18406a81350cbe 0x4ce1ad8449022e) (w 0x4cc09ac6650b75 0x1124112822b0912 0x1bcc084413386ee 0xd6c32f80e90242)))) (q (q (w 0x64c2dd811700c2 0x1d2412182b50322 0x10402285b30266 0x13f42848773008e) (w 0x441bb858b097a 0x108c2488083085a 0x12c026800c8083 0x49c0748134808b)) (q (w 0x12f42848773007a 0xf8c30f85b30b16 0x121c21685870ae6 0x1e3440a8377044a) (w 0x162c28480410ea2 0x22407d4041885a 0x11e11b823501c6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2040039),(1,136901613223976),(2,216057591799814),(3,9335174016915555459124),(4,4686036001307275018300),(5,85771907293237),(7,1040505),(8,17114497145),(9,4612149944720518840373),(10,1477350010688806917),(11,6493974569610130808872),(12,122060287959187),(13,69823015329812),(14,495452590638014509),(16,8560320698774942154901),(17,115457101809191245627097150),(18,3689632565710375133188),(19,227054990180414),(20,15385413288531457646644),(21,1945624864925204542),(22,9408979025202163204149),(23,1040449721154461736),(24,3726683702385613094917),(25,25301082222),(26,5192928284428608773088873471992021),(27,534855084482401193801865347125),(28,228705666981956),(29,7305658333200229924999),(31,8322211925),(32,140203169341561),(33,153937332477957),(34,80274080735272),(35,631407152147095787193919504424),(38,79723788017704),(42,64382863906313925882445969),(43,77076990962263480823947384),(44,77380661434343326463181007),(45,886402851082049366701893959726),(48,117108525670452),(50,66527366185013),(51,1148544363515281623),(52,139103053660317),(54,7674624743720103247912),(55,12013690932),(56,8449581680390233628820),(57,999887088206897294),(58,47833453936700),(59,563000536660934676),(60,202317388111951),(61,118208037281844),(63,222653050953734),(66,8120885333),(67,9335174022962869411892),(68,95118829191208),(69,62568294459168825069862952),(71,1878126397328162852),(73,846777896962129972),(74,828760198978109492),(75,76473007546182902513541160),(76,27917664285),(77,86321663098932),(78,846777896961998900),(79,117107988783156),(80,8486475169637701173382),(81,68726255067165),(82,465518653890678154859618902152),(83,117107988668468),(84,77078356174452274356715676),(85,954845044417790005),(89,18790645767),(91,6912548884),(92,846777896022474804),(95,8080633274370245238932),(97,90718635196456),(98,5050854846393859012713110408306750),(99,6936818032816577216652),(100,572024230268207166),(101,9335043388883103547537),(103,12550823988),(104,1148544910317723688),(105,125905154768936),(106,139100905775156),(107,9445872513898733871156),(109,69825901010985),(113,103915527053364),(115,574473397053855650222317936692),(118,1022418281489924148),(119,1032498819066385770107799896116),(121,8117535783463230349364),(122,1026939476591665204),(123,8523816989),(124,633902378470203583528598470709),(125,465517746864254034512383639592),(126,5704687637),(127,95118829854760),(128,126038966321514534566322261),(129,85767611654165),(130,1148513574035103796),(131,125905155432488),(133,1139511871331786804),(134,860291444220592181),(135,702644564997996597),(136,9408974522152426127550),(138,959370087072161844),(143,102762495110900563744817158),(145,61150775984508248261490173469100392452),(146,574473397238435683150463270964),(148,126455515504777),(149,128108541542441),(150,175940651917341),(151,8120508436),(155,70126147029240944149037108),(156,8560118009300698333224),(157,128105520898088),(158,6789194543930004275240),(159,8560118009300832780328),(160,8560081975006121230376),(161,8560118003803140194344),(162,224858516987950),(163,1130506872912248884),(164,563006585048891477),(166,1878069771338424340),(167,1121522215793655848),(171,8523726908),(172,1711436586065436741),(173,69825901404201),(176,572016533216993365),(177,572017632728301606),(178,69825901010982),(179,572024230268166185),(180,1153061709319864477),(181,572013782223011893),(183,14967038156),(184,153937332576273),(186,14094969866804146307119),(187,841892322710077077191563845685),(188,18858491921),(190,7047444454062500708488),(192,140202699579596),(193,1121518367436087502),(194,1153061709319880919),(196,1148548762367148222),(199,139102516093015),(205,97318524297256),(206,97318390079528),(209,136904835899432),(210,122112871430319654238846982),(211,1024059),(212,8523669591),(213,128108608659496),(215,69827377725493),(216,140203236507823),(218,15975119085003753037832),(219,11807312357147015168004),(221,10469679125),(232,170431214927919),(240,20804247611),(241,15435751465),(263,7707630123939865902925464048451630),(266,139100905914525),(276,222109872152620),(282,17114325164),(284,1616862093603823717),(285,69822545502228),(290,27114602556),(292,1711554783766814797),(294,1860166974467530839),(297,1040425),(312,1612345298226176079),(313,6912925703),(323,573448),(325,1567320846287667228),(326,224306412503116),(333,202317522116677),(346,222652312633348),(349,4058747620860099223622),(360,1712272),(380,69827109380137),(407,1711436584253612092),(408,572013783833526319),(411,16980295892),(416,6247229771624791122842045827399686),(432,138553297854620),(434,188025011920983),(452,126038486647613026869223484),(455,6912925737),(456,6494042131851214160008),(468,196819494387759),(469,56630687875110),(472,162730942472230),(473,1860047126156468294),(490,13429788191944442880044),(495,9408979025202096079020),(500,68726255427613),(501,207266465546319),(507,986407079945412756),(546,38387933023129165116063788),(547,210015244632123),(549,117108525670534),(573,65289927305006452464009269),(587,213858904293420),(588,218254266122244),(589,68725651447861),(592,8389042196),(593,15385147558008749203476),(595,767600205018302568566676537566),(596,207263780380679),(597,7248248880),(599,138551150108828),(605,3514649),(606,3547417),(614,68726255427601),(621,1148557009912299708),(625,222105241501740),(628,226502482567174),(630,1391671665398423588),(632,3547445),(638,3547447),(639,8120664112),(644,3547457),(645,463926293265309734),(646,139103053717710),(648,1878056575655247892),(650,3514697),(652,3318109),(654,1783494178157273166),(657,1153061709319733421),(673,8121016407),(676,1612420065151197254),(677,202318528946193),(678,17114587340),(680,1139540463332327612),(682,3121495),(683,1481734860644581396),(684,3481957),(685,3383655),(688,3481959),(692,8120680465),(693,140204511453359),(697,3481969),(700,1445702215133593620),(701,1148557009912398040),(715,9408979025202364735701),(717,1878069770868719652),(723,4026695697),(737,6912622599),(754,169330495414325),(757,6308945927),(759,169330495422517),(761,3383639),(763,3383607),(767,3416445),(768,1720444884832018494),(772,27717001310),(773,572013780746444808),(780,3383679),(784,56630687735837),(785,1148557009912430812),(786,274744867983368198),(787,563017580701925422),(791,1391681012522254396),(792,1144052860529213624),(794,3416405),(798,1121517267924459716),(805,3023207),(808,27717001269),(811,4026966036),(813,121510330744989),(815,140202431127709),(818,1441305815473692678),(821,1148557009912398008),(824,1603340847884836949),(830,53198639728292136364343429),(831,21476286524),(841,124831036756731552424714310),(845,169328817643556),(846,169333179719700),(848,139102919516317),(849,1148557009912316124),(852,22012264453),(856,69827176546364),(862,633901773896604304574244364498),(865,1153058408234655928),(871,1531279404817883156),(873,1603350193733673028),(875,16643711061),(879,169330495365156),(881,16979533911),(885,2695449),(894,47834259308564),(899,9445872513899338244253),(903,1153061709319880894),(904,68727597342756),(907,20804182054),(911,7600851279873414643848),(913,1711436586065633340),(916,76472675441738631404036244),(922,1148555358832672879),(924,572013784303648806),(925,1153061707238981804),(927,1139540462862303411),(930,3023129),(931,991273),(932,20804255763),(933,544961945942654984),(934,1153061709319692478),(938,1612345298024710185),(941,1148557009912176828),(946,180326685646889),(949,1711437685778587708),(965,9335115471767049961629),(966,991239),(970,8449613206687674122437),(972,1121517267924459668),(974,1148557009912430780),(975,26391030841352),(976,1148557009912316094),(978,563016480653590596),(984,9445881522747927675086),(988,22012264465),(989,1148554808674156668),(991,767553956336838364962102591492),(996,1121518367771648213),(998,196819494387791),(999,1720444883556876350),(1001,202322018680940),(1004,999917328870793351),(1009,169328817643540),(1010,990910679573217413),(1018,210015244730478),(1021,34088082022438),(1023,1121518367436087431),(1024,1040453574143393927),(1025,69827377815605),(1027,20804788274),(1029,2293777),(1034,991279),(1035,138554371571901),(1038,1711436585126035509),(1042,1148557009912266936),(1043,175930249560117),(1048,180326148710470),(1053,125358017388679),(1060,972894631593811989),(1063,1612349146651181143),(1065,1612349146651205719),(1066,567505785891438668),(1067,188023401275474),(1071,7010555477762455486575),(1073,1711436586065559597),(1077,1860157077789138982),(1083,153937332297736),(1086,180326819881028),(1100,30829748429675369062522886),(1109,222105442885678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2750367,get4 s2750367 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2750367 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x7d407580d3011d 0x27c0378115012a 0x1e3409181b68097 0x161c2b984fd0a12) (w 0x13c42c48515002a 0x11241d1842d0b16 0x10f439140158082 0x209c1128111004a)) (q (w 0x2340d8873b02a6 0x175c38882030d3a 0x160428484f10bfe 0x1244020842d0b16) (w 0xa5200ac423002a 0x196c079800d04b6 0x16ea012c07b0cbe 0x162c25e8509025a))) (q (q (w 0xb844008025085a 0x5600880150082 0x134028819d00c5 0x2b4166800d05a2) (w 0x1f6406c80dd046a 0x62413a832507e6 0xb84020801507e6 0x4ba00ac7470022)) (q (w 0x52012c049036a 0xddc351401586ee 0x3e41ee810c8083 0x1a8c26d848b0302) (w 0x282026c0010c46 0x1e643f2810f0016 0x1e52005c2e1064e 0x24405b405186ea)))) (q (q (q (w 0x122c383818080c7 0x1af4037c4490d46 0xc9c17084490916 0x2e000800a8107) (w 0x23e07884ed0379 0x31204fc0510ba1 0xf9400e8229006e 0x20c02885d10bb2)) (q (w 0x18f419387990896 0x42e982e10f92 0x115414585190b8e 0x176200ec0c1067a) (w 0x2404f403780ae 0x42e980570bb2 0xd8c19385d70406 0x742e387c90c7a))) (q (q (w 0x5e40b84009867a 0x406d85d2803b 0x7d404785d080a3 0x188c26d806f0792) (w 0x42e980510bb2 0x1542028c0fd067a 0x18d42f7817703ea 0xf5c2d485a309e2)) (q (w 0x1be1b1816f0f9e 0x159c0a083d50fa5 0x179436f849701d6 0x11432884e70ada) (w 0x5942d981130236 0x1bc00c83e5003a 0x3f422a822d0476 0x68c00085d3067a))))) (q (q (q (q (w 0x25a00cc0510ba2 0x8940374083843a 0x1c7c02280bb01be 0xf5c3c5819b00ba) (w 0xc5c074816f06ea 0xf9400e85b30106 0xaf401d800c80df 0x5f438f806b009e)) (q (w 0x38407280bb008a 0xee02e819b01d2 0x11400681070281 0x66c01d80ad015e) (w 0x1cc055406b8346 0xa54066805f009e 0x1e2c0a883d7017a 0x3a403582150e52))) (q (q (w 0x1bc0b281130d42 0x6400e85b30106 0x14417585d10346 0x42e9833d07ca) (w 0x13f43a482b48033 0x47427385a9034a 0x194401883310f9e 0xd8c0d0822d02ca)) (q (w 0x42e9837f01fa 0x3400f80a48063 0x33400b80bb008a 0x8740a580e90196) (w 0x3200bc053033a 0x2b405780450cfa 0x1e2c0cd805d0076 0x5940b081130792)))) (q (q (q (w 0x16cc01880e9002e 0x174c1f28019003a 0x5e028833d0002 0xcf400b80410bb1) (w 0x3f425040178012 0x2600480170bae 0x176200bc00b0b8d 0x8042eb804d0036)) (q (w 0x40c19e85bb068e 0x26004833d002e 0x5e0b886eb0f71 0x175200cc4090c01) (w 0x66c1c840098012 0x761f280c88037 0x1f8a00fc2510d51 0x155c00f40318c5e))) (q (q (w 0x64177401f84a2 0x12d425986350c32 0x1af402c850c8033 0x85406381508077) (w 0x3fc05240418036 0x6c0208215033a 0x17943df401b809e 0x68427e84f10e92)) (q (w 0x14c408f802a8083 0x8ec08e811b0082 0x171c048822d02ca 0x7c00085d3064e) (w 0x2419385c70122 0x175a00fc5d90baa 0xf640b4402b8936 0x1d341bb82350152)))))) (q (q (q (q (q (w 0x7d42f740418916 0x156433883c90f3a 0xbcc298852d09e2 0x174c02085d1049e) (w 0xc9c2e380fd0002 0xc9c00485c70056 0x10d200fc01f0baa 0x8b400e402b8346)) (q (w 0x1124170803a803b 0xd624580348077 0x9940b5404180ce 0x176411683e508f6) (w 0x13617080010ba6 0x19c24580350075 0xd0201dc001009a 0x149c17982ef05b6))) (q (q (w 0x6432880b309ce 0x171c0d0822d01fa 0x41c285d30bb2 0x171c07e86ce809b) (w 0x176432885270ba2 0x7c004803b009a 0xafc036404d8baa 0x8d42d980a90f62)) (q (w 0x5c1bb874d030a 0x42e385d1049e 0x2094015813b0916 0xec026848b0af6) (w 0x207200bc01f0baa 0x16740e887cd0c4e 0x13c420384f50aba 0x68434e80310946)))) (q (q (q (w 0x123401540318406 0xc442480128057 0x40d785dd0bb6 0x4e2eb802b05c2) (w 0x2c1b083770305 0x2e2ea85d700ae 0x2400f80170026 0x126c2e340138baa)) (q (w 0x5c2eb80130057 0x36c2ec40138012 0x4c2ea80010ba6 0xd403185c6802f) (w 0x174c033857b0256 0x5c00580358002 0xac2ea801f0026 0x175400480350bae))) (q (q (w 0x2600b8013003e 0x2e09f81290271 0x14542b6829b10f9 0x912009c5630ab6) (w 0x5e15a853d0a12 0xb74197855510ad 0x5342878830803f 0x151c1e880050062)) (q (w 0x80c00f836b10aa 0x174a002c26b04e6 0x17342dd80010c42 0x174a015c5d50012) (w 0xd60d480318002 0x158438785490ba1 0xc4c29c8235005a 0x122c351852306c6))))) (q (q (q (q (w 0xd6c01a85d904d6 0x17542e6802b0062 0x78a015c5d70012 0x171a016c5cd0002) (w 0x242e6803f0056 0xad428082448057 0xf9c04680810766 0x200c002865704e6)) (q (w 0x42e9826b0406 0x9c43258078800b 0x1734002802a8063 0x5a002c5d50012) (w 0x195c189808d0102 0x1413582030bd6 0xac2ea80010ba6 0x217a002c0090b9a))) (q (q (w 0x9ac28582bb0226 0x226438b400986fe 0x5cc113878d002f 0x13fc34d823f02aa) (w 0x162c27884fd0a12 0x5a015c0050852 0x7fc0fb878d102a 0x10a42c584fd0056)) (q (w 0x22ac0324017800a 0x23404085c3056a 0x13f40d080b103a2 0x14214858b097a) (w 0x65c0124017802e 0x1400b842b0b16 0x177400a85ce800b 0x173400a85d8802f)))) (q (q (q (w 0xae37185d6804b 0xd62de80150b71 0xa5201dc0110b95 0xca026c0bf00aa) (w 0x3c2ec403387ca 0x63c2e6404f802a 0x53a027c04f0bae 0xc9c028c0050006)) (q (w 0x16602785d500a7 0x1e7a020c0010081 0x17e0cb80490232 0x182a027c04f0ba9) (w 0x17642e98049032e 0x13c00083270082 0x50a020c0590bae 0xeac1438113007a))) (q (q (w 0xe3c06980030346 0x1042e6800504d6 0x13c00085d3009e 0x1061f28166807b) (w 0x129a027c00f0049 0x174c1c181ab07e6 0x3c2ec824d0a9a 0x1841fb8071052a)) (q (w 0x13f42bf85890a2a 0x16600284290b16 0x8243c6807f0489 0x124402c85bb0162) (w 0x13c184832b08aa 0x10a42c58509097a 0x1162027c5d5007a 0x103416e855b00b6))))))) (q (q (q (q (q (q (w 0x2c437e84b30812 0x166104826b034e 0x13e2ea8747009d 0x14c000805f0ba5) (w 0x96440b4053809e 0x144027405b8736 0x4dc076805a80a3 0x16e002803d08aa)) (q (w 0x19fa029c0530b99 0x12bc25d800b0a0e 0x16c03e80610162 0x7d4000803d08aa) (w 0x68c02880d3024a 0xe3c002804f0006 0x17dc435400b80a6 0x400585d2807b))) (q (q (w 0x6c006400b809e 0x2c07380b88037 0x34c00181a3000a 0x11409c404f800a) (w 0x38c194819b00f6 0xc0d1804f0876 0x146002800b01a6 0x2a2029c03f0b99)) (q (w 0x14049405b86ee 0x18e002809480bf 0x2e2032c0050139 0x140304067800a) (w 0x1ae00280a680c3 0x352036c005019d 0x1406b406f800a 0x1ce00280e280e3)))) (q (q (q (w 0x1ea03cc00501d9 0x14077407b800a 0x20600280f480ff 0x42a041c0050209) (w 0x14043408d800a 0x23e0028114810f 0x26a003c005000d 0x140144091800a)) (q (w 0xe00280028053 0x51a049c00501a5 0x140614095800a 0x2260028088812f) (w 0x12a023c005008d 0x8400d4005800a 0xe0c0d5802f008a 0x16ec2e9807b01d2))) (q (q (w 0x15a407b80330b66 0x8b4049800b0852 0x91c20485788037 0x6ec1d086b1047e) (w 0x7d4037846507ca 0x68c00184370ba6 0x6c2ea8001009e 0x24c00585c7045a)) (q (w 0x18c200dc5d704a6 0x3c2ea81a30006 0x6c22a802188e6 0x1d2c0758100805f) (w 0x186411681970046 0x15fc17c85d30706 0x17fc12480490612 0xbc21485810c6a))))) (q (q (q (q (w 0x8e00d800b0b8e 0x175400080410ba5 0x10fc01780230067 0xcdc010401b8036) (w 0xca010c00b0036 0x175c21f8021010a 0x171c00d83370b9a 0x1474431401b8016)) (q (w 0x8615a849909c6 0x1752011c03b0b91 0xbe00d8025804a 0x2c00d86d70045) (w 0x1e41cd4023805e 0x169c255807d0792 0x1da017c5b30332 0x1442dd81bb068e))) (q (q (w 0x24c02781f5005e 0x6c2ec866b0bae 0x171c01180030346 0x9bc010402f8016) (w 0x103c3d087550bae 0x8ac11383e70816 0xf40ea8043044a 0x156c25d88770ff6)) (q (w 0x133c26b85ff0bee 0x171c02483b109a2 0x42e981190016 0x6c2ec83770046) (w 0x8a005c02f032e 0x2e017800b005a 0x19a007c00f0ba9 0x86006801b812e)))) (q (q (q (w 0x36006806b0035 0x3200dc0910041 0x10fc00e400d811e 0x5842e3401d8796) (w 0x175c24683cb0d86 0x11cc2e885cd0ba6 0x2c00780030002 0x1f24233800c8043)) (q (w 0x8e00186c30ffe 0x1f407585110b45 0x10f404a805f0c02 0x1fd2016c46f0e7e) (w 0xabc2d18447088a 0xb419e806900fe 0xf241e683cf0236 0x93c116816102c6))) (q (q (w 0x1744043806f0b8e 0xc00085d307ca 0x46c274402f8016 0xd8c39c8609023a) (w 0x174400085d30046 0x8e005802f0b76 0x1fc00c85030cc9 0x55c0fa802d067a)) (q (w 0x58c1e4811d0236 0x93c1f2822d02c2 0x16ec01185c70376 0x17342e885d3005e) (w 0x3c00180010042 0xd840c140198016 0x56c00c40218f92 0x3c00085d30ba2)))))) (q (q (q (q (q (w 0x1894058400f8016 0x1d413984b30236 0x6613580270756 0x16ec00085d3045a) (w 0xac2ea85d7010e 0x201a011c00b001e 0x83c0ac87a5081e 0xfac175836503c2)) (q (w 0x1dac2f9858b09fa 0x18640ba85810bfe 0x161c2b983cb0afe 0x10fc2e8800f084a) (w 0x1742013c00b0046 0x175400085d3003a 0x760058023004e 0xf9401f823910a5))) (q (q (w 0x2142ea80010ba6 0x1744007801d0b8e 0x150c012800f8016 0x3c2ec401d8baa) (w 0x1cc04480fa8047 0x3a402280d10106 0xcac040880b0b62 0x7400b8011006a)) (q (w 0x4b4007800b002a 0x109c2c58509097a 0x22c04140178046 0x3a402280d1009a) (w 0x1841c485b303ea 0x16ec2e8880b0102 0x12f42c0832b0056 0x5c00a84290b16)))) (q (q (q (w 0x174c00580230022 0x12a43324011803a 0x142400880b5102a 0x5c214858b097a) (w 0x152c3a2880a8023 0x4600885d4802b 0x544182856b0cb5 0x194044841f00da)) (q (w 0x5e001809500ce 0x1b40af819b02a1 0xc0318067027a 0x1a4c11584e8803b) (w 0x16ec13582730032 0x112424585cd0ba6 0x1eec2eb8327000e 0x4400180230002))) (q (q (w 0x20ec00b40078b8e 0x184001800d00aa 0x82006c00b01d2 0x108c193805706ee) (w 0x4c42a401788aa 0x241f1801f109e 0x8dc02e819b0316 0xdfc00681f500e6)) (q (w 0x42e983cb0062 0x26005800f0ba2 0x114075807d0039 0x17fc002859b00b2) (w 0x242dd82090132 0xeac2d981130236 0x5c2e6826b002a 0x8c00085d30ba2))))) (q (q (q (q (w 0x2c00380110006 0x107c3ec40058b8e 0x1a4044818100be 0x1c41ef875b0036) (w 0x1124001806f011a 0x16c00580110916 0x4402985d70bb2 0x1e007800505d6)) (q (w 0x1cd2004c00b0ba1 0x11641ff8047087a 0x3a403d8145008a 0x1564146859906ee) (w 0x1b4c1d4833f0686 0x16cc2dd837f0292 0x15741f484cd0ba6 0x93c01480390ade))) (q (q (w 0x401180090796 0x1400380110006 0x154c12685cc801b 0x174c007824f0da6) (w 0x24014850f001a 0x400280070006 0x17543a380038022 0x17342cb85d6800b)) (q (w 0x1c0f18002800f 0x14000812b0046 0xda003c00b0006 0x28c2e685bb064e) (w 0x42e885d3071e 0x2c001800f0846 0x1e2e38007000a 0x4c426b85150ec9)))) (q (w 0x174c0cb80490232 0x2c00380030ba2 0x50002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h11 h12 h16 h27 h28 h32 h33 h36 h40 h44 h48 h52 h56 h58 h59 h64 h79 h100 h112 h122 h123
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have good : Claims4 f s2750367 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1512 32),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R u1 Z3 1)⟩,⟨(R u12 Z462 12),(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),(R Z3258 u123 123),(R u12 Z462 12)⟩,⟨Z922,(R Z2166 u122 122),Z3614,Z922⟩,⟨(R u85 Z1166 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3859,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1548 u96 96),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u65 Z70 65)⟩,⟨Z502,(R u101 Z1934 101),Z3328,Z502⟩,⟨Z969,(R Z2220 u123 123),Z3668,Z969⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2593 u122 122),Z3881,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u57 Z3111 57),(R u36 (R u12 Z150 12) 36)⟩,⟨Z671,(R u101 Z1988 101),Z3488,Z671⟩,⟨Z1038,Z2336,Z3745,Z1038⟩,⟨Z1326,Z2677,Z4026,Z1326⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1760 u97 97) u100 100),Z3188,(R u79 Z346 79)⟩,⟨(R u79 Z772 79),(R u121 Z2093 121),Z3522,(R u79 Z772 79)⟩,⟨(R u85 Z1106 85),(R Z2379 u112 112),Z3789,(R u85 Z1106 85)⟩,⟨(R u21 Z1449 21),(R (R Z2803 u117 117) u120 120),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1516 32),(R u57 Z2924 57),(R u65 Z21 65)⟩,⟨(R u12 Z471 12),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R Z3263 u123 123),(R u12 Z471 12)⟩,⟨Z926,Z2170,Z3619,Z926⟩,⟨(R u85 Z1171 85),Z2560,Z3863,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1557 32),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u1 Z92 1)⟩,⟨(R Z506 u76 76),(R u101 Z1938 101),Z3337,(R Z506 u76 76)⟩,⟨(R (R Z988 u81 81) u91 91),(R (R (R Z2271 u76 76) u100 100) u112 112),Z3708,(R (R Z988 u81 81) u91 91)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z2616 u52 52) u59 59),Z3886,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u36 Z1723 36),(R u121 Z3132 121),(R u36 (R u12 Z161 12) 36)⟩,⟨Z719,(R u101 Z1998 101),Z3501,Z719⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2351 u48 48),Z3754,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1338 u122 122),Z2753,Z4121,(R Z1338 u122 122)⟩⟩,⟨⟨Z403,(R u36 Z1771 36),(R Z3205 u122 122),Z403⟩,⟨(R u79 Z805 79),(R u121 Z2106 121),Z3564,(R u79 Z805 79)⟩,⟨(R u85 Z1111 85),(R (R Z2404 u15 15) u48 48),Z3822,(R u85 Z1111 85)⟩,⟨(R u85 Z1482 85),(R u56 Z2813 56),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1532,(R u57 Z2928 57),(R u1 Z38 1)⟩,⟨(R u12 Z475 12),(R u101 Z1891 101),(R (R (R Z3316 u96 96) u112 112) u120 120),(R u12 Z475 12)⟩,⟨(R Z932 u81 81),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3654,(R Z932 u81 81)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R Z2567 u52 52) u58 58),Z3873,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u65 Z126 65),(R u27 Z1566 27),Z3097,(R u65 Z126 65)⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R u37 Z1969 37),Z3417,(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z2287 37),Z3715,(R (R Z1014 u28 28) u52 52)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2636,Z3908,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨Z285,(R u36 Z1727 36),(R u121 Z3144 121),Z285⟩,⟨Z723,(R (R (R Z2062 u100 100) u112 112) u120 120),Z3509,Z723⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2361,Z3773,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u56 Z2767 56),(R (R Z4133 u48 48) u112 112),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z434 65),Z1782,(R Z3210 u122 122),(R u65 Z434 65)⟩,⟨Z898,(R (R Z2141 u44 44) u58 58),Z3570,Z898⟩,⟨(R u21 Z1130 21),(R u79 Z2424 79),Z3828,(R u21 Z1130 21)⟩,⟨(R u85 Z1493 85),(R Z2832 u53 53),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1544,(R u121 Z2941 121),(R u65 Z65 65)⟩,⟨Z484,(R u37 Z1910 37),Z3321,Z484⟩,⟨(R u27 Z945 27),Z2205,Z3661,(R u27 Z945 27)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R Z2588 u122 122),Z3877,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1608 32),(R (R Z3101 u122 122) u123 123),(R u65 Z130 65)⟩,⟨(R (R Z642 u5 5) u15 15),(R u37 Z1974 37),Z3436,(R (R Z642 u5 5) u15 15)⟩,⟨Z1023,(R u101 Z2316 101),Z3721,Z1023⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2644 u123 123),Z3951,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z293,Z1755,(R (R Z3180 u58 58) u64 64),Z293⟩,⟨(R u79 Z756 79),(R u57 Z2070 57),Z3515,(R u79 Z756 79)⟩,⟨(R u21 Z1080 21),Z2373,Z3780,(R u21 Z1080 21)⟩,⟨Z1435,Z2797,(R (R Z4140 u48 48) u112 112),Z1435⟩⟩,⟨⟨(R u65 Z446 65),Z1811,(R (R Z3234 u59 59) u64 64),(R u65 Z446 65)⟩,⟨(R Z904 u17 17),Z2156,Z3577,(R Z904 u17 17)⟩,⟨(R u21 Z1142 21),(R u79 Z2428 79),Z3832,(R u21 Z1142 21)⟩,⟨(R u32 Z1503 32),Z2852,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1513 32),(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),(R u1 Z9 1)⟩,⟨(R u12 Z463 12),(R (R (R u36 Z1840 36) u40 40) u44 44),(R Z3259 u123 123),(R u12 Z463 12)⟩,⟨Z923,(R Z2167 u122 122),Z3615,Z923⟩,⟨(R u85 Z1168 85),(R u121 Z2516 121),Z3860,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1550 u96 96),Z3052,(R u65 Z71 65)⟩,⟨Z503,(R u101 Z1935 101),Z3331,Z503⟩,⟨Z972,(R Z2221 u123 123),Z3670,Z972⟩,⟨(R u57 Z1242 57),Z2594,Z3882,(R u57 Z1242 57)⟩⟩,⟨⟨(R u12 Z155 12),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u57 Z3112 57),(R u12 Z155 12)⟩,⟨Z707,(R u101 Z1995 101),Z3491,Z707⟩,⟨Z1039,Z2346,Z3746,Z1039⟩,⟨Z1328,Z2682,Z4033,Z1328⟩⟩,⟨⟨Z400,(R (R Z1761 u97 97) u100 100),Z3198,Z400⟩,⟨(R u79 Z774 79),(R u121 Z2096 121),Z3524,(R u79 Z774 79)⟩,⟨(R u85 Z1107 85),Z2382,Z3791,(R u85 Z1107 85)⟩,⟨(R u21 Z1452 21),Z2806,(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1518,(R u57 Z2925 57),(R u65 Z25 65)⟩,⟨(R u12 Z472 12),(R u37 Z1875 37),Z3291,(R u12 Z472 12)⟩,⟨Z927,Z2181,Z3620,Z927⟩,⟨Z1180,(R (R Z2562 u52 52) u58 58),Z3864,Z1180⟩⟩,⟨⟨(R u1 Z104 1),(R u32 (R u27 Z1558 27) 32),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u1 Z104 1)⟩,⟨(R Z509 u76 76),(R u101 Z1939 101),Z3339,(R Z509 u76 76)⟩,⟨Z989,(R (R (R Z2274 u76 76) u100 100) u112 112),Z3710,Z989⟩,⟨(R u121 Z1268 121),(R (R Z2618 u52 52) u59 59),Z3900,(R u121 Z1268 121)⟩⟩,⟨⟨Z173,(R u36 Z1724 36),(R u121 Z3137 121),Z173⟩,⟨Z720,(R u101 Z2000 101),Z3505,Z720⟩,⟨(R u85 Z1060 85),(R Z2352 u48 48),Z3756,(R u85 Z1060 85)⟩,⟨(R Z1339 u122 122),(R u56 Z2764 56),Z4123,(R Z1339 u122 122)⟩⟩,⟨⟨Z404,(R u36 Z1773 36),(R Z3206 u122 122),Z404⟩,⟨Z883,Z2117,Z3566,Z883⟩,⟨(R u85 Z1112 85),(R (R Z2406 u15 15) u48 48),Z3823,(R u85 Z1112 85)⟩,⟨(R u85 Z1484 85),(R u56 Z2814 56),(R u85 Z1484 85),(R u85 Z1484 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1533,(R (R (R u57 Z2929 57) u58 58) u59 59),(R u1 Z43 1)⟩,⟨Z477,(R u101 Z1895 101),Z3317,Z477⟩,⟨Z936,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3656,Z936⟩,⟨(R u32 Z1193 32),Z2579,Z3874,(R u32 Z1193 32)⟩⟩,⟨⟨(R u65 Z127 65),(R u27 Z1571 27),Z3098,(R u65 Z127 65)⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R u37 Z1970 37),Z3432,(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z2291 37),Z3716,(R (R Z1015 u28 28) u52 52)⟩,⟨Z1288,Z2639,(R (R Z3909 u48 48) u112 112),Z1288⟩⟩,⟨⟨Z287,(R u36 Z1728 36),(R Z3155 u117 117),Z287⟩,⟨(R u79 Z753 79),(R (R (R Z2063 u100 100) u112 112) u120 120),Z3510,(R u79 Z753 79)⟩,⟨Z1076,Z2362,Z3775,Z1076⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R u56 Z2768 56),(R (R Z4134 u48 48) u112 112),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z437 65),Z1785,Z3211,(R u65 Z437 65)⟩,⟨Z899,(R (R Z2143 u44 44) u58 58),Z3572,Z899⟩,⟨(R u21 Z1131 21),Z2425,Z3829,(R u21 Z1131 21)⟩,⟨Z1496,Z2849,Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1545,(R u121 Z2942 121),(R u65 Z67 65)⟩,⟨Z491,(R u37 Z1911 37),Z3322,Z491⟩,⟨(R u27 Z954 27),Z2211,Z3663,(R u27 Z954 27)⟩,⟨Z1214,(R Z2589 u122 122),Z3878,Z1214⟩⟩,⟨⟨Z139,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R Z3102 u122 122) u123 123),Z139⟩,⟨(R u79 Z645 79),(R Z1983 u40 40),Z3437,(R u79 Z645 79)⟩,⟨Z1035,Z2325,Z3722,Z1035⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2645 u123 123),(R (R Z3952 u48 48) u112 112),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u79 Z331 79),Z1756,(R (R Z3181 u58 58) u64 64),(R u79 Z331 79)⟩,⟨(R u79 Z762 79),(R u57 Z2074 57),Z3517,(R u79 Z762 79)⟩,⟨(R u21 Z1081 21),Z2374,Z3784,(R u21 Z1081 21)⟩,⟨(R (R (R Z1441 u76 76) u91 91) u96 96),Z2798,Z4147,(R (R (R Z1441 u76 76) u91 91) u96 96)⟩⟩,⟨⟨Z455,(R (R Z1813 u97 97) u100 100),(R (R Z3236 u59 59) u64 64),Z455⟩,⟨(R Z906 u17 17),Z2158,Z3578,(R Z906 u17 17)⟩,⟨(R u85 Z1156 85),(R Z2429 u112 112),Z3833,(R u85 Z1156 85)⟩,⟨(R u32 Z1504 32),(R (R Z2855 u117 117) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u32 Z1514 32),(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z466,(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z3260 u123 123),Z466⟩,⟨Z924,(R Z2168 u122 122),Z3616,Z924⟩,⟨(R u85 Z1169 85),Z2541,Z3861,(R u85 Z1169 85)⟩⟩,⟨⟨Z88,Z1553,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z88⟩,⟨Z504,(R u101 Z1936 101),Z3333,Z504⟩,⟨Z981,(R Z2222 u123 123),Z3680,Z981⟩,⟨(R u57 Z1245 57),Z2613,Z3883,(R u57 Z1245 57)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u57 Z3117 57),(R u36 (R u12 Z156 12) 36)⟩,⟨Z713,(R u101 Z1996 101),Z3495,Z713⟩,⟨Z1040,Z2347,Z3747,Z1040⟩,⟨(R Z1336 u122 122),Z2688,(R (R Z4041 u48 48) u112 112),(R Z1336 u122 122)⟩⟩,⟨⟨Z401,Z1765,Z3199,Z401⟩,⟨(R u79 Z775 79),(R u121 Z2100 121),Z3525,(R u79 Z775 79)⟩,⟨(R u85 Z1108 85),Z2394,Z3792,(R u85 Z1108 85)⟩,⟨(R u85 Z1475 85),(R u56 Z2811 56),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1519,(R u57 Z2926 57),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u12 Z473 12),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z3314 u96 96) u112 112) u120 120),(R u12 Z473 12)⟩,⟨Z929,(R (R Z2191 u44 44) u59 59),Z3652,Z929⟩,⟨Z1182,(R (R Z2563 u52 52) u58 58),Z3866,Z1182⟩⟩,⟨⟨(R u65 Z117 65),(R u32 (R u27 Z1560 27) 32),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u65 Z117 65)⟩,⟨(R u79 Z551 79),(R u101 Z1941 101),Z3341,(R u79 Z551 79)⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R (R Z2275 u76 76) u100 100) u112 112),Z3712,(R (R Z1011 u28 28) u52 52)⟩,⟨(R u121 Z1271 121),(R (R Z2619 u52 52) u59 59),Z3901,(R u121 Z1271 121)⟩⟩,⟨⟨Z179,(R u36 Z1725 36),(R u121 Z3138 121),Z179⟩,⟨Z721,Z2009,Z3506,Z721⟩,⟨(R u85 Z1062 85),(R Z2353 u48 48),Z3757,(R u85 Z1062 85)⟩,⟨(R Z1340 u122 122),(R u56 Z2765 56),(R (R Z4124 u48 48) u112 112),(R Z1340 u122 122)⟩⟩,⟨⟨Z405,(R u36 Z1774 36),(R Z3207 u122 122),Z405⟩,⟨Z894,(R (R Z2138 u44 44) u58 58),Z3568,Z894⟩,⟨Z1128,Z2420,Z3826,Z1128⟩,⟨(R u85 Z1488 85),(R u56 Z2815 56),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1536,(R u121 Z2939 121),(R u1 Z44 1)⟩,⟨Z478,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3318,Z478⟩,⟨(R u27 Z941 27),Z2201,Z3658,(R u27 Z941 27)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2583,Z3875,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u65 Z128 65),(R u79 Z1595 79),(R (R Z3099 u122 122) u123 123),(R u65 Z128 65)⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R u37 Z1971 37),Z3433,(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44)⟩,⟨Z1017,(R u101 Z2304 101),Z3718,Z1017⟩,⟨Z1305,(R Z2641 u123 123),Z3944,Z1305⟩⟩,⟨⟨Z288,Z1730,Z3158,Z288⟩,⟨(R u79 Z754 79),Z2064,Z3512,(R u79 Z754 79)⟩,⟨(R u21 Z1077 21),Z2365,Z3776,(R u21 Z1077 21)⟩,⟨(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R Z2778 u53 53),(R (R Z4138 u48 48) u112 112),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z440 65),Z1808,(R (R Z3232 u59 59) u64 64),(R u65 Z440 65)⟩,⟨Z901,Z2148,Z3574,Z901⟩,⟨(R u21 Z1133 21),(R u79 Z2426 79),Z3830,(R u21 Z1133 21)⟩,⟨Z1500,Z2850,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1546,(R u121 Z2943 121),(R u65 Z68 65)⟩,⟨Z492,(R u37 Z1913 37),Z3325,Z492⟩,⟨(R u27 Z956 27),(R Z2217 u123 123),Z3665,(R u27 Z956 27)⟩,⟨Z1220,(R Z2591 u122 122),Z3879,Z1220⟩⟩,⟨⟨Z141,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3105,Z141⟩,⟨(R u79 Z647 79),(R u101 Z1985 101),Z3439,(R u79 Z647 79)⟩,⟨Z1036,Z2329,Z3724,Z1036⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z2646 u123 123),Z3960,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u79 Z334 79),Z1757,(R (R Z3184 u58 58) u64 64),(R u79 Z334 79)⟩,⟨(R u79 Z767 79),(R u57 Z2076 57),Z3519,(R u79 Z767 79)⟩,⟨(R u21 Z1083 21),Z2375,Z3786,(R u21 Z1083 21)⟩,⟨(R (R (R Z1445 u76 76) u91 91) u96 96),Z2799,Z4153,(R (R (R Z1445 u76 76) u91 91) u96 96)⟩⟩,⟨⟨Z459,(R (R Z1814 u97 97) u100 100),Z3239,Z459⟩,⟨Z920,Z2161,Z3579,Z920⟩,⟨(R u85 Z1157 85),Z2488,Z3854,(R u85 Z1157 85)⟩,⟨Z1507,(R (R Z2856 u117 117) u120 120),Z1507,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1515 32),(R u57 Z2923 57),(R u65 Z19 65)⟩,⟨(R u12 Z470 12),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R Z3262 u123 123),(R u12 Z470 12)⟩,⟨Z925,(R Z2169 u122 122),Z3618,Z925⟩,⟨(R u85 Z1170 85),Z2551,Z3862,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u32 (R u27 Z1554 27) 32),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R u1 Z91 1)⟩,⟨Z505,(R u101 Z1937 101),Z3335,Z505⟩,⟨(R (R Z983 u81 81) u91 91),Z2252,Z3707,(R (R Z983 u81 81) u91 91)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z2615 u52 52) u59 59),Z3884,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1712,(R u57 Z3118 57),(R u36 (R u12 Z159 12) 36)⟩,⟨Z718,(R u101 Z1997 101),Z3500,Z718⟩,⟨Z1041,Z2348,Z3752,Z1041⟩,⟨(R Z1337 u122 122),(R (R Z2696 u100 100) u120 120),(R (R Z4115 u48 48) u112 112),(R Z1337 u122 122)⟩⟩,⟨⟨Z402,(R u36 Z1770 36),Z3200,Z402⟩,⟨(R u79 Z776 79),(R u121 Z2102 121),Z3563,(R u79 Z776 79)⟩,⟨(R u85 Z1109 85),Z2399,Z3810,(R u85 Z1109 85)⟩,⟨(R u85 Z1481 85),(R u56 Z2812 56),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1520,(R u57 Z2927 57),(R u1 Z37 1)⟩,⟨(R u12 Z474 12),(R u101 Z1889 101),(R (R (R Z3315 u96 96) u112 112) u120 120),(R u12 Z474 12)⟩,⟨(R Z930 u81 81),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3653,(R Z930 u81 81)⟩,⟨(R u32 Z1187 32),(R (R Z2565 u52 52) u58 58),Z3868,(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1562 32),Z3096,(R u65 Z118 65)⟩,⟨(R u79 Z556 79),Z1958,Z3401,(R u79 Z556 79)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z2278 37),Z3713,(R (R Z1013 u28 28) u52 52)⟩,⟨(R u121 Z1280 121),Z2630,Z3907,(R u121 Z1280 121)⟩⟩,⟨⟨Z284,(R u36 Z1726 36),(R u121 Z3143 121),Z284⟩,⟨Z722,(R (R (R Z2058 u100 100) u112 112) u120 120),Z3508,Z722⟩,⟨(R u85 Z1066 85),(R Z2355 u48 48),Z3763,(R u85 Z1066 85)⟩,⟨(R u27 Z1352 27),(R u56 Z2766 56),Z4126,(R u27 Z1352 27)⟩⟩,⟨⟨(R Z429 u11 11),(R u36 Z1775 36),(R Z3209 u122 122),(R Z429 u11 11)⟩,⟨Z897,(R (R Z2140 u44 44) u58 58),Z3569,Z897⟩,⟨Z1129,(R u79 Z2421 79),Z3827,Z1129⟩,⟨(R u85 Z1490 85),Z2824,(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1543,(R u121 Z2940 121),(R u1 Z45 1)⟩,⟨Z479,Z1905,Z3319,Z479⟩,⟨(R u27 Z944 27),Z2203,Z3660,(R u27 Z944 27)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2586,Z3876,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u65 Z129 65),(R u79 Z1599 79),(R (R Z3100 u122 122) u123 123),(R u65 Z129 65)⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u37 Z1972 37),Z3434,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z1020,(R u101 Z2310 101),Z3719,Z1020⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2642 u123 123),Z3950,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z290,Z1732,(R (R Z3179 u58 58) u64 64),Z290⟩,⟨(R u79 Z755 79),(R u57 Z2067 57),Z3514,(R u79 Z755 79)⟩,⟨(R u21 Z1078 21),Z2372,Z3778,(R u21 Z1078 21)⟩,⟨(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2796,(R (R Z4139 u48 48) u112 112),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z441 65),Z1809,(R (R Z3233 u59 59) u64 64),(R u65 Z441 65)⟩,⟨Z903,Z2152,Z3575,Z903⟩,⟨(R u21 Z1140 21),(R u79 Z2427 79),Z3831,(R u21 Z1140 21)⟩,⟨(R u32 Z1501 32),Z2851,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1547 u96 96),(R u121 Z2944 121),(R u65 Z69 65)⟩,⟨Z495,(R u101 Z1932 101),Z3327,Z495⟩,⟨(R Z959 u17 17),(R Z2219 u123 123),Z3666,(R Z959 u17 17)⟩,⟨Z1235,(R Z2592 u122 122),Z3880,Z1235⟩⟩,⟨⟨(R u12 Z149 12),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u57 Z3106 57),(R u12 Z149 12)⟩,⟨(R u79 Z648 79),(R u101 Z1987 101),Z3447,(R u79 Z648 79)⟩,⟨Z1037,Z2335,Z3742,Z1037⟩,⟨Z1317,Z2675,(R (R Z4025 u48 48) u112 112),Z1317⟩⟩,⟨⟨(R u79 Z335 79),Z1758,Z3186,(R u79 Z335 79)⟩,⟨(R u79 Z771 79),(R u57 Z2080 57),Z3521,(R u79 Z771 79)⟩,⟨(R u85 Z1104 85),(R Z2377 u112 112),Z3787,(R u85 Z1104 85)⟩,⟨Z1447,(R (R Z2802 u117 117) u120 120),Z1447,Z1447⟩⟩,⟨⟨(R u12 Z460 12),(R u36 Z1822 36),Z3245,(R u12 Z460 12)⟩,⟨Z921,(R Z2164 u122 122),Z3613,Z921⟩,⟨(R u85 Z1159 85),(R u57 Z2490 57),Z3858,(R u85 Z1159 85)⟩,⟨(R u32 Z1511 32),(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
