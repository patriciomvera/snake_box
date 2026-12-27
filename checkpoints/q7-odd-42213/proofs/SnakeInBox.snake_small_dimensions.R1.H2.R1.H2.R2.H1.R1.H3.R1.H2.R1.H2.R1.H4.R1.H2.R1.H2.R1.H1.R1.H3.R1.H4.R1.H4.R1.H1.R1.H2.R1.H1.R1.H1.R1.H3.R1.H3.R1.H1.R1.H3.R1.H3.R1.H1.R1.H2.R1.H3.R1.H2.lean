import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2741805 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879702697) (lf 16980353243) (lf 3162371)) (node (lf 360305563516649484) (lf 1564859) (lf 8634112179769926238370) (lf 3293511)) (node (lf 14966841499) (lf 5436448837) (lf 139104127590573) (lf 15301640227)) (node (lf 128104984289447) (lf 1728595) (lf 2023603) (lf 138554572243056))) (node (node (lf 4630683653) (lf 1466419) (lf 69825498701903) (lf 3195157)) (node (lf 12013756563) (lf 1614019) (lf 1044961022799544484) (lf 3244383)) (node (lf 1859747) (lf 15906480269) (lf 140203907735783) (lf 125355600674856)) (node (lf 1925293) (lf 118761350267028) (lf 8523833403) (lf 1925293))) (node (node (lf 10134560903) (lf 32988905898004) (lf 14967070935) (lf 3211559)) (node (lf 188423) (lf 5839052807) (lf 9076870068535266164902) (lf 3211631)) (node (lf 125905424130181) (lf 14966972615) (lf 62129722499121) (lf 15033983072)) (node (lf 11611185293) (lf 8191327264458147414166) (lf 68727664771132) (lf 11611185293))) (node (node (lf 11611021453) (lf 4094124083) (lf 123710025212121) (lf 3178813)) (node (lf 1532059) (lf 655428) (lf 62129722662957) (lf 125353990062096)) (node (lf 6912598055) (lf 7584096337) (lf 9445818464107210014928) (lf 15772418144)) (node (lf 11879702671) (lf 16846135515) (lf 9445881521099734106302) (lf 11879702671)))) (node (node (node (lf 1161947396767268868) (lf 16174686383) (lf 139103322218701) (lf 3252619)) (node (lf 936845489248256140) (lf 2089151) (lf 59930162274341) (lf 3244363)) (node (lf 122058542629006) (lf 7315497029) (lf 1957999) (lf 1925155)) (node (lf 101716168319113) (lf 1522266157846519826) (lf 1859795) (lf 101716168319113))) (node (node (lf 13221568645) (lf 483379) (lf 12913288357932669026382) (lf 3244315)) (node (lf 3556941829) (lf 1613893) (lf 61029808365639) (lf 3342687)) (node (lf 29139809902597) (lf 6376005711) (lf 140203907735727) (lf 138549740404776)) (node (lf 1532067) (lf 52232641470535) (lf 16980599003) (lf 1532067))) (node (node (lf 13355835527) (lf 101167217803412) (lf 17114587351) (lf 3162411)) (node (lf 5838659591) (lf 12027736550504854511622) (lf 132506789404841) (lf 3309935)) (node (lf 6641602578041397330052) (lf 14966972559) (lf 62129789599792) (lf 16107724912)) (node (lf 1433647) (lf 9076798001593970114710) (lf 140754468946156) (lf 1433647))) (node (node (lf 1216014781417381894) (lf 4501284810151336230938) (lf 141302345474257) (lf 3326269)) (node (lf 12550627475) (lf 181425459019852) (lf 68726792429645) (lf 138548129792016)) (node (lf 127004935774343) (lf 132506252353743) (lf 9445818464106941382832) (lf 126459138850916)) (node (lf 16040452263) (lf 14698569883) (lf 9408965512754617893054) (lf 16040452263)))) (node (node (node (lf 1597573) (lf 132503030833321) (lf 1810637) (lf 3350935)) (node (lf 1543675923) (lf 17248542905) (lf 486444291670442020) (lf 3162451)) (node (lf 1335331) (lf 14832771277) (lf 69826572574799) (lf 16912449571)) (node (lf 8560118009301034123428) (lf 14698602707) (lf 17114783975) (lf 8560118009301034123428))) (node (node (lf 13221666949) (lf 12550824083) (lf 15101321435) (lf 3277089)) (node (lf 12147925139) (lf 15369609413) (lf 60480052543558) (lf 3309923)) (node (lf 55528894275589) (lf 5302181903) (lf 140203773255855) (lf 123157382692916)) (node (lf 3288703013) (lf 51682885648406) (lf 16846119099) (lf 3288703013))) (node (node (lf 7305658333200028598407) (lf 4161159206) (lf 53332690051153) (lf 3309867)) (node (lf 2214780949) (lf 127008023044231) (lf 131957033566376) (lf 3219847)) (node (lf 8412526040113556504708) (lf 6510223439) (lf 141303419363537) (lf 125358687682646)) (node (lf 4228243495) (lf 6376104027) (lf 2089087) (lf 4228243495))) (node (node (lf 13892722831) (lf 68723570860085) (lf 1153045214564942040) (lf 3350935)) (node (lf 120956615032972) (lf 1925325) (lf 13429788191944442740780) (lf 12080021539)) (node (lf 26940786663461) (lf 123709085556881) (lf 1007667) (lf 139653278580836)) (node (lf 1450033) (lf 68725987057741) (lf 141304358904033) (lf 1450033)))) (node (node (node (lf 1597587) (lf 11879653521) (lf 53332690034775) (lf 3260685)) (node (lf 10134659219) (lf 17181425848) (lf 128108474179749) (lf 3178845)) (node (lf 811043) (lf 15906480325) (lf 13503584177088541540430) (lf 98967321215016)) (node (lf 483375) (lf 14564237461) (lf 8523849851) (lf 483375))) (node (node (lf 2617434119) (lf 33538661720085) (lf 140202833862863) (lf 3195173)) (node (lf 12147925125) (lf 1630279) (lf 9076870068535266394310) (lf 3244397)) (node (lf 99517413531813) (lf 14027448519) (lf 1974385) (lf 131953475846196)) (node (lf 7315234853) (lf 122610110881943) (lf 68727732019261) (lf 7315234853))) (node (node (lf 92368171745412) (lf 12416622761) (lf 53332622934096) (lf 3244337)) (node (lf 262164) (lf 5369282628) (lf 2056427) (lf 98965710602256)) (node (lf 2751782919) (lf 6510223437) (lf 141303419347153) (lf 138552827412566)) (node (lf 7449600047) (lf 6376087635) (lf 69827176546366) (lf 7449600047))) (node (node (lf 927837190414786694) (lf 1564735) (lf 1859683) (lf 3342661)) (node (lf 14765162636) (lf 1794243) (lf 139104396091597) (lf 14362001443)) (node (lf 3221561380) (lf 1008921229322190992) (lf 67076786634802) (lf 139653412798566)) (node (lf 62125695639569) (lf 139103322218715) (lf 17249050865) (lf 62125695639569))))) (node (node (node (node (lf 155653) (lf 97318524493969) (lf 15101305037) (lf 3187075)) (node (lf 97316511015053) (lf 17114325179) (lf 1876069) (lf 3342663)) (node (lf 104463940632718) (lf 6241787981) (lf 139104127393965) (lf 15302156388)) (node (lf 128105521160359) (lf 6107619411) (lf 2056419) (lf 139654083887216))) (node (node (lf 4630814725) (lf 434227) (lf 69825364451415) (lf 3227925)) (node (lf 7748434236364146507923) (lf 1630403) (lf 1062975421309026468) (lf 3277151)) (node (lf 1351717) (lf 8707854109071898083468) (lf 132507192058063) (lf 126455112319016)) (node (lf 1433763) (lf 120960373522580) (lf 8255135803) (lf 1433763))) (node (node (lf 11208302727) (lf 101167217918116) (lf 17114587355) (lf 3227943)) (node (lf 5838659591) (lf 6912794631) (lf 9076870067985174806694) (lf 3244399)) (node (lf 99517413499013) (lf 16040714439) (lf 62129789829200) (lf 15302418532)) (node (lf 15906218149) (lf 9076798002144061571222) (lf 68726725247036) (lf 15906218149))) (node (node (lf 13758505101) (lf 8254890043) (lf 123710025179345) (lf 3244349)) (node (lf 1794203) (lf 647245) (lf 68727060930637) (lf 126453501706256)) (node (lf 6912532487) (lf 6510223377) (lf 9445818464107210014896) (lf 131956428636256)) (node (lf 16040468655) (lf 14832853147) (lf 9445881521099733975230) (lf 16040468655)))) (node (node (node (lf 1106053) (lf 132503030849681) (lf 15101305037) (lf 3260675)) (node (lf 936845489248256136) (lf 17114325179) (lf 59380406698052) (lf 3260747)) (node (lf 122058542596238) (lf 7315628109) (lf 69826572574823) (lf 1925283)) (node (lf 128104447385737) (lf 1761491) (lf 1859763) (lf 128104447385737))) (node (node (lf 11074117765) (lf 417811) (lf 12913288357382577635406) (lf 3178785)) (node (lf 1243022085866012676) (lf 6778626117) (lf 61029808365607) (lf 3162467)) (node (lf 55528894308389) (lf 7449747535) (lf 140203773452495) (lf 139649252048936)) (node (lf 1925307) (lf 52232641470487) (lf 16980598971) (lf 1925307))) (node (node (lf 11208417415) (lf 4228276247) (lf 17114587343) (lf 3195179)) (node (lf 14429642899) (lf 127008023109831) (lf 132506789388457) (lf 3342703)) (node (lf 8412526040113757855906) (lf 16040714383) (lf 62129655382064) (lf 16913031292)) (node (lf 3288719399) (lf 15101272279) (lf 140754468946140) (lf 3288719399))) (node (node (lf 1216014783430647814) (lf 12550824091) (lf 141302345441489) (lf 3211583)) (node (lf 14832328853) (lf 1695949) (lf 68726792429613) (lf 139647641436176)) (node (lf 127005338427527) (lf 123709085573265) (lf 9445818463007429755056) (lf 15772450916)) (node (lf 16040583343) (lf 9224371956933029675162) (lf 141304359002353) (lf 16040583343)))) (node (node (node (lf 1335431) (lf 11879686289) (lf 2072797) (lf 3178765)) (node (lf 1812111379) (lf 17248542897) (lf 59380406452260) (lf 3227987)) (node (lf 303139) (lf 15906513101) (lf 69826572574767) (lf 16912769148)) (node (lf 8560081976655523119240) (lf 14430134419) (lf 17114783959) (lf 8560081976655523119240))) (node (node (lf 13221798021) (lf 837768498751226002) (lf 123710025162959) (lf 3293473)) (node (lf 12147925125) (lf 13758931077) (lf 60480052543526) (lf 3342691)) (node (lf 88253503491431971867082756) (lf 7449862223) (lf 8855513644349823500462) (lf 125356405981236)) (node (lf 4094042157) (lf 47834259308566) (lf 9372081034554964132026) (lf 4094042157))) (node (node (lf 92918464454791) (lf 4161159190) (lf 53332690051105) (lf 3326251)) (node (lf 2147663892) (lf 963883583311200390) (lf 1941739) (lf 3342715)) (node (lf 1368103) (lf 7583965263) (lf 141303419347177) (lf 126458199326806)) (node (lf 3154436111) (lf 6241869907) (lf 69827243532351) (lf 3154436111))) (node (node (lf 11745222791) (lf 68723570810925) (lf 1153045214564942032) (lf 3178821)) (node (lf 14765211796) (lf 1695939) (lf 139104396091621) (lf 12080930868)) (node (lf 26391030841380) (lf 132505178579089) (lf 811091) (lf 15772467302)) (node (lf 62125695688745) (lf 1567305453124927564) (lf 17249067249) (lf 62125695688745)))) (node (node (node (lf 873787397950718084) (lf 16174686377) (lf 69825498701915) (lf 3211535)) (node (lf 12013707411) (lf 17181425840) (lf 130307497435301) (lf 3293533)) (node (lf 1351843) (lf 13758931085) (lf 13503521126143398363182) (lf 13087604776)) (node (lf 1342104577880981538) (lf 14832672917) (lf 8389615707) (lf 1342104577880981538))) (node (node (lf 4764917767) (lf 32988906012708) (lf 15101321423) (lf 3227941)) (node (lf 1237015) (lf 5839118407) (lf 9076870068535266394278) (lf 3309933)) (node (lf 125905692598437) (lf 14966989007) (lf 62129856946257) (lf 138550545711156)) (node (lf 7315365933) (lf 119311441649815) (lf 68726792364093) (lf 7315365933))) (node (node (lf 1207006484530069517) (lf 12416614568) (lf 53332622934048) (lf 3260721)) (node (lf 1269787) (lf 5369282628) (lf 1941613) (lf 13087408144)) (node (lf 6912548903) (lf 7583965261) (lf 141303419314385) (lf 139652339056726)) (node (lf 4058562945784431820814) (lf 8255168603) (lf 69827176415294) (lf 4058562945784431820814))) (node (node (lf 1187857) (lf 8523341883) (lf 6913040483) (lf 3162439)) (node (lf 10403111055) (lf 1925339) (lf 139104396091565) (lf 14362632278)) (node (lf 97318121824421) (lf 1080978823360118928) (lf 2056439) (lf 16108052592)) (node (lf 11215841098488869093392) (lf 15101305051) (lf 17249050849) (lf 11215841098488869093392))))) (node (node (node (node (lf 155655) (lf 132503030849705) (lf 16980386013) (lf 3195139)) (node (lf 792713258540826760) (lf 1564847) (lf 59930162520133) (lf 3162443)) (node (lf 122056126677134) (lf 7315529805) (lf 8855504637150434525356) (lf 15435874339)) (node (lf 101716705222821) (lf 5839151123) (lf 2056403) (lf 139654889193596))) (node (node (lf 306264567212769285) (lf 3959857203) (lf 69825364418639) (lf 3277077)) (node (lf 1220629) (lf 1728707) (lf 1062977070777794724) (lf 3293535)) (node (lf 29140078370853) (lf 1695823) (lf 132507192058031) (lf 15771959336)) (node (lf 1532079) (lf 120960776175764) (lf 13946306041455445753914) (lf 1532079))) (node (node (lf 13355786375) (lf 101167217918100) (lf 140202699579599) (lf 3309863)) (node (lf 712727) (lf 56630687948871) (lf 132506789404901) (lf 3260783)) (node (lf 125906229502117) (lf 13893165199) (lf 62129789829168) (lf 15436636262)) (node (lf 15906218125) (lf 9076770979996205891734) (lf 141304224768237) (lf 15906218125))) (node (node (lf 13758472325) (lf 4228341811) (lf 123709890961617) (lf 3277117)) (node (lf 14698111123) (lf 745549) (lf 68727060930605) (lf 15771762704)) (node (lf 88859811084653856798556166) (lf 7583965201) (lf 8892402629997261095088) (lf 138553498501216)) (node (lf 12819226791) (lf 16846151899) (lf 9445881521099197104318) (lf 12819226791)))) (node (node (node (lf 1204357) (lf 11879686313) (lf 16980386013) (lf 3293443)) (node (lf 936845489248239752) (lf 17114325167) (lf 59380406698020) (lf 3293515)) (node (lf 6509830161) (lf 6241755149) (lf 62129856897103) (lf 16107044899)) (node (lf 128105521225897) (lf 1794259) (lf 1728691) (lf 128105521225897))) (node (node (lf 13221601413) (lf 12550840499) (lf 123710025195735) (lf 3211553)) (node (lf 12147925139) (lf 6778560517) (lf 56631493189671) (lf 3195235)) (node (lf 55528088969221) (lf 6375989319) (lf 140203773452463) (lf 13087703092)) (node (lf 1053944579064430754) (lf 52232641372183) (lf 17114816731) (lf 1053944579064430754))) (node (node (lf 13355901063) (lf 3422871575) (lf 9371954918371161194702) (lf 3244331)) (node (lf 14429642887) (lf 118211393151111) (lf 128108541542568) (lf 3252619)) (node (lf 8412490009117514285188) (lf 8781650092566125265038) (lf 141303419363565) (lf 17047249022)) (node (lf 4228259887) (lf 15034163414) (lf 139105000063196) (lf 4228259887))) (node (node (lf 9731956871) (lf 16845856923) (lf 9445746397716005191888) (lf 3277119)) (node (lf 14832328845) (lf 1679555) (lf 13429734148748914294828) (lf 11274616867)) (node (lf 783718705347707014) (lf 132505178595473) (lf 1007715) (lf 131956697071716)) (node (lf 16040452239) (lf 1810525) (lf 141304359002337) (lf 16040452239)))) (node (node (node (lf 1597575) (lf 16174686381) (lf 16980353229) (lf 3195149)) (node (lf 5570207763) (lf 17248493745) (lf 128108474425509) (lf 3277139)) (node (lf 319523) (lf 14027432077) (lf 69826438291535) (lf 17046683683)) (node (lf 483373) (lf 14698569875) (lf 16577781975) (lf 483373))) (node (node (lf 1105927) (lf 1482805) (lf 140202833862871) (lf 3326241)) (node (lf 1220741) (lf 15369543813) (lf 56631426072614) (lf 3178861)) (node (lf 88255274378863047984037892) (lf 7449731087) (lf 9372026984762365821102) (lf 126455917625396)) (node (lf 7315267629) (lf 51682885550102) (lf 2072701) (lf 7315267629))) (node (node (lf 92918464454789) (lf 3355754518) (lf 53332689952801) (lf 3178801)) (node (lf 180244) (lf 1035941177349128326) (lf 1958123) (lf 10939924496)) (node (lf 3154452519) (lf 62128917192783) (lf 132507057856721) (lf 15772336214)) (node (lf 7449468967) (lf 8255152219) (lf 69826438225983) (lf 7449468967))) (node (node (lf 13892706439) (lf 1423171021246464044) (lf 1153045214564909264) (lf 3227973)) (node (lf 14765211788) (lf 1794255) (lf 132507057823949) (lf 1597475)) (node (lf 2751774756) (lf 132506252353681) (lf 811059) (lf 131956831289446)) (node (lf 26941055115281) (lf 1567320846287716428) (lf 17249067233) (lf 26941055115281)))) (node (node (node (lf 1089541) (lf 132503030800529) (lf 53332690001999) (lf 3244303)) (node (lf 10403111059) (lf 140750240546992) (lf 1062977070778040516) (lf 3342685)) (node (lf 1368227) (lf 15906611405) (lf 13503584177088541343790) (lf 117659019165736)) (node (lf 1433773) (lf 120960776290500) (lf 8389615675) (lf 1433773))) (node (node (lf 4765048839) (lf 32988906012692) (lf 17114603743) (lf 3309861)) (node (lf 188435) (lf 6912860231) (lf 8781695141208057757862) (lf 3342701)) (node (lf 99517145063557) (lf 16040730831) (lf 62129856946225) (lf 139650057355316)) (node (lf 11879686309) (lf 135804250415255) (lf 68727664902236) (lf 11879686309))) (node (node (lf 1207006484530044932) (lf 1531963) (lf 53332622835744) (lf 3309873)) (node (lf 155037179535378) (lf 573508) (lf 68727060930661) (lf 117657408552976)) (node (lf 56627600613383) (lf 5436448785) (lf 141303419314353) (lf 125359358771296)) (node (lf 11879702695) (lf 4501428942933745877018) (lf 69826371108926) (lf 11879702695))) (node (node (lf 44533509529617) (lf 8523341871) (lf 1594330349893869602) (lf 3211591)) (node (lf 12819062927) (lf 1053962173398220994) (lf 132507057627309) (lf 15033172003)) (node (lf 101716168335525) (lf 1080987069898670224) (lf 2023651) (lf 16913358972)) (node (lf 11216124826914795126800) (lf 16980353243) (lf 17248952545) (lf 11216124826914795126800))))) (node (node (node (node (lf 286739) (lf 11879702673) (lf 1843421) (lf 3227907)) (node (lf 936828446616682632) (lf 17114325167) (lf 59930162520101) (lf 3195211)) (node (lf 122058542629014) (lf 6241755205) (lf 9298240007368015970476) (lf 15436374118)) (node (lf 128104984289445) (lf 6107586579) (lf 2056371) (lf 128104984289445))) (node (node (lf 11074084997) (lf 3557187603) (lf 12913153249393756520526) (lf 3195163)) (node (lf 3556941843) (lf 1859779) (lf 1892455) (lf 3318163)) (node (lf 55528357437477) (lf 5436465223) (lf 140203907735759) (lf 131952670539816)) (node (lf 1925295) (lf 1761367) (lf 17114833147) (lf 1925295))) (node (node (lf 11208351879) (lf 99517749035156) (lf 14967038159) (lf 3326247)) (node (lf 5838659603) (lf 56630687883271) (lf 128108608659625) (lf 3285391)) (node (lf 125906229436549) (lf 16040845519) (lf 508967238280806448) (lf 1925315)) (node (lf 1062946280693858444) (lf 9076798002144061472918) (lf 1153060609606910172) (lf 1062946280693858444))) (node (node (lf 918828891648401540) (lf 8254906427) (lf 141302345474265) (lf 3309885)) (node (lf 14698373275) (lf 745551) (lf 62129722466349) (lf 131951059927056)) (node (lf 127005338443943) (lf 62128917192721) (lf 9445818464107209818288) (lf 139653010145376)) (node (lf 11745419407) (lf 14967070875) (lf 9445881518900173848766) (lf 11745419407)))) (node (node (node (lf 1335429) (lf 97318390276241) (lf 16980353229) (lf 3326211)) (node (lf 1204243) (lf 12819308721) (lf 55531914428452) (lf 3342667)) (node (lf 158336117121040) (lf 14027432133) (lf 62129856897071) (lf 16107462768)) (node (lf 128105521160329) (lf 1728659) (lf 1126035161941164210) (lf 128105521160329))) (node (node (lf 11074183301) (lf 12148170899) (lf 140202833862875) (lf 3244321)) (node (lf 1220755) (lf 1459221259950268420) (lf 61029808136231) (lf 3228003)) (node (lf 55528894341157) (lf 7449731143) (lf 131407143362735) (lf 117659824472116)) (node (lf 1417261) (lf 51682885648454) (lf 17114816699) (lf 1417261))) (node (node (lf 13356032135) (lf 4228177943) (lf 1843297) (lf 3260715)) (node (lf 117657878806662) (lf 127007486173319) (lf 131957033582760) (lf 3187075)) (node (lf 8412526037914533249156) (lf 1712209) (lf 132507192107217) (lf 123159664394326)) (node (lf 7449485359) (lf 1794139) (lf 140754468831452) (lf 7449485359))) (node (node (lf 11745239183) (lf 1126004372998078618) (lf 1013431976714764496) (lf 3309887)) (node (lf 10335977612) (lf 1794253) (lf 13429788193594314162220) (lf 11275624488)) (node (lf 1384489) (lf 132506252353741) (lf 1007699) (lf 138553766936676)) (node (lf 8781505959783715618958) (lf 68725987057755) (lf 17249067261) (lf 8781505959783715618958)))) (node (node (node (lf 1335443) (lf 132503030833297) (lf 1826911) (lf 3244301)) (node (lf 5570224147) (lf 12752191664) (lf 130307766132901) (lf 3342675)) (node (lf 417827) (lf 14832738501) (lf 69826438291503) (lf 17046986878)) (node (lf 385059) (lf 14832836805) (lf 2056315) (lf 385059))) (node (node (lf 1543626759) (lf 29140480991253) (lf 15101321431) (lf 3178789)) (node (lf 1482901) (lf 1026932878448541828) (lf 60480052314150) (lf 3195245)) (node (lf 88255274414894044026257412) (lf 4058707078566841466894) (lf 9372022478413690945710) (lf 15772057652)) (node (lf 4094009381) (lf 122610110881991) (lf 68727732019293) (lf 4094009381))) (node (node (lf 79174032212100) (lf 4161060886) (lf 53332555735073) (lf 3211569)) (node (lf 262166) (lf 5436399685) (lf 1925347) (lf 92368640737296)) (node (lf 56628003282983) (lf 53331750412305) (lf 132507057856689) (lf 131955757547606)) (node (lf 4228243471) (lf 6241869851) (lf 69827176546398) (lf 4228243471))) (node (node (lf 13892968591) (lf 1423205656064114732) (lf 1153045214430691536) (lf 3293509)) (node (lf 120956615032972) (lf 1925327) (lf 132507057823917) (lf 1597603)) (node (lf 3221561382) (lf 1080987069898670284) (lf 679987) (lf 138553901154406)) (node (lf 62125695672361) (lf 15101305051) (lf 141304224686305) (lf 62125695672361)))) (node (node (node (lf 2483200005) (lf 16174686353) (lf 69825498701911) (lf 3178773)) (node (lf 12013723795) (lf 17181376688) (lf 1062977070778040484) (lf 3211615)) (node (lf 1466531) (lf 14832738445) (lf 13503584176538181550126) (lf 123156577386536)) (node (lf 1417379) (lf 120960776290452) (lf 8523833435) (lf 1417379))) (node (node (lf 9597689991) (lf 29140413874196) (lf 140202699612375) (lf 3326245)) (node (lf 5838659603) (lf 6912925767) (lf 9076843046387410583718) (lf 3162479)) (node (lf 125906229469349) (lf 14027448463) (lf 62129856716849) (lf 14362894422)) (node (lf 15906250925) (lf 9076798002144061571270) (lf 68727664902204) (lf 15906250925))) (node (node (lf 9731940485) (lf 4228358203) (lf 53332488618016) (lf 3326257)) (node (lf 1269907) (lf 655430) (lf 62129722662989) (lf 123154966773776)) (node (lf 3154436103) (lf 62128917192781) (lf 132506789224625) (lf 126458870415456)) (node (lf 12819243183) (lf 14967087323) (lf 9445881521099734106334) (lf 12819243183))) (node (node (lf 216190375440793612) (lf 1432213954964701230) (lf 15504023779) (lf 3227975)) (node (lf 14966546575) (lf 1679437) (lf 139104127590605) (lf 15033720928)) (node (lf 92919941079177) (lf 1080987069898653840) (lf 2023635) (lf 17047576702)) (node (lf 11216124826914660876304) (lf 1810651) (lf 1157564759124345056) (lf 11216124826914660876304))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9223c3c2bf075d 0x176a09ec0b3027a 0x70407747898b32 0xa0c14381ac8f17) (w 0x1e362b785da850f 0x19a3c7c5f508ed 0x11141df47918636 0x15d412a47938b26)) (q (w 0xafc1da4795896a 0x9f40aa82508f2f 0x18dc32681350336 0x180430386030c12) (w 0x162c25d47998012 0x314069479b8b02 0x15fc2c285de8f3b 0x1e862b882528f3f))) (q (q (w 0x1e8e21d843105f9 0x94a3d2c5770761 0x169c2e347a78446 0x1eae2cc85c08f53) (w 0xf061e0857f078d 0x1ce439d84f30e65 0x1eb62bd85c6878f 0x1ebe14082850359)) (q (w 0x172a3d8c47b0961 0x1a1a3d9c5a70bde 0x169c2e547b58da2 0x10f42fa84708f6f) (w 0x1ede2f687b68f73 0x8fa3ddc5990bad 0x10dc1e147bd8446 0x1f062b785d68f7f)))) (q (q (q (w 0x16642ec47c3875e 0x1f1e2d385c88f8b 0x4e409f876b0359 0x1b4431347c98236) (w 0x1f2e10681ac8c4f 0x74e0eb81d304a1 0x173a0ebc21b053d 0x161c2e447cd89e6)) (q (w 0x1944353868c8f9f 0x1f0a3e8c19b05d2 0x922198c331066a 0x184432943358272) (w 0xe2c1cf46538336 0x1f4e144810a8f87 0x6b23eac575091d 0x104c1cf47d78b56))) (q (q (w 0x1f6e20b845c8fb3 0x1f7620a84f90b9d 0x123a3efc0df0035 0x136c2e747e188f6) (w 0x1f962cf85da8fc7 0x66a3f3c40908d9 0x10143db46518ca2 0x1fa628585dc8f6f)) (q (w 0xfaa3f5c40d0b95 0x12c21cac39501ca 0x1f4a3f6c47b0a16 0xf9c22647d3887a) (w 0x113608581030682 0x1b023f7c5b10b1d 0x146c3f8c2e90f6a 0x1fd615482d88fe7))))) (q (q (q (q (w 0x181a3fbc5a70bbd 0x2432687f98d9a 0x12840e185068ff7 0xfb41d147fd893a) (w 0x243fc86888fff 0x161c2f447f985d2 0x200e111823a9003 0xeba402c56d0919)) (q (w 0x10041f54807883e 0x88c128480981c6 0x183e308860e9017 0x16f2308c09d019d) (w 0x16a42c7480d8b32 0x2046095848e901f 0x6b2409c36108bd 0x3141da48158b5e))) (q (q (w 0x206605d80d6902f 0x2240dc36708b9 0xa6a303c6090c0e 0x1fba0eec1e503ba) (w 0x194c36541e58722 0x1fbe18485bc8c13 0x6b240ec34f0ac9 0xd8416f481f82ce)) (q (w 0x208e07080f49043 0x117a3fdc7fb0335 0xaa4250482586c6 0x8c42c748278246) (w 0x19340cd48298b5e 0x20ae2ba82508c9b 0xba2416c56d0915 0x161c12346898d12)))) (q (q (q (w 0x20c607183ea905f 0x162419c5ad0886 0x2841194835804e 0x20de11082468143) (w 0x2241cc5710bb5 0x41a300c6030c02 0x7c414b460381be 0x205626c88149077)) (q (w 0x35a41ec4430bd1 0x38c17e483f8182 0x210e2d385e09083 0xe7a422c22304a9) (w 0x1282423c0a507da 0x13742de4849856a 0x213605480d89097 0x3ca427c12b02e9))) (q (q (w 0x184044485181be 0x21562b885c090a7 0x3e4079805f0fbd 0xe923efc399072e) (w 0x2ec0854857856a 0x8f405283a290b3 0x1c7420f872a90b7 0x424308810a90bb)) (q (w 0x217e14585e88c23 0x214045806306ed 0x218e07180f290c3 0x163a432c38b0785) (w 0x16fa136c26d04d6 0x1a7a433c4e504e6 0x10ac3dac2e90f6a 0x217e2d7885e90d3)))))) (q (q (q (q (q (w 0x2102435c5130bad 0x1e8c0858107068a 0xc6424f48418546 0xaa41d2486d8942) (w 0x21c626d849e90df 0x1232439c38b0741 0x12c243ac23f0aea 0xa1a43bc3b30ae6)) (q (w 0x21e614c829f0426 0x17242c381bd0485 0xd9416f487b837e 0x21fe28585d690fb) (w 0x6b2440c06101f1 0x10cc1df48838a5a 0xe4421683be910b 0x222621e85e2910f))) (q (q (w 0x12ca445c2a90945 0xd0c29a488d88f6 0x145428b87d0911f 0x224e2b984b49123) (w 0x12c244ac50b0965 0x1cdc3d148978ada 0x8543d747a38e5a 0x11d244cc299053e)) (q (w 0x10cc23a489b886e 0x13742df489d86d2 0x228615c84c2913f 0xb82451c3ed0749) (w 0x84c3d748a586ca 0x12d2453c299053e 0xeca454c47b057e 0xfb43d548ab9126)))) (q (q (q (w 0x1fae2fd87ea915b 0x2192457c0e104dd 0x38407948658796 0xafc44983ae9163) (w 0x22ce27985c89127 0xeca45ac2bf0ead 0xae416f48b7857e 0x1e2245dc4c31173)) (q (w 0x142c3dd48bd882e 0x230615482e0917f 0x22461c31308ed 0x164425d460f8c1e) (w 0x13142ca84be918b 0x9e414c48c788fe 0x232e1b2854a9193 0x23363c181f90dd5))) (q (q (w 0x1512467c2bf096d 0xac07c48d18a16 0x235623d84b491a7 0x235e26d85970b99) (w 0x178246cc0710699 0x7e43c048db902a 0x11c04248dd8dd2 0x10141cf48df8086)) (q (w 0x238e23f84b891c3 0x179c2f185291029 0x94c13c85e28a53 0x178a472c5710b2e) (w 0x239e40a81ad0516 0x17962f2857b0bcd 0x179e01581c10299 0x179a3c8c02d0f21))))) (q (q (q (q (w 0x47c11945e78236 0x16ce26c85b28467 0x14ca29bc4d50a6d 0xa8c16a453389aa) (w 0x1206153848085ab 0xada169c2a305a5 0x4740b642b78542 0x14d626a853482db)) (q (w 0x141a282c4d30a09 0x46c0a6450789a6 0x52608d8148829b 0x5420a7c11b029d) (w 0x46c0a541518236 0x28613580a08297 0x592135c4d5111d 0x44c0994165822a))) (q (q (w 0x4d608981348267 0xcc209bc113026d 0xa843ef4331884a 0x1e6608987988fbf) (w 0x22306c60d0011 0x182c00446058c0a 0x182e324819a8013 0x66a324c64b0335)) (q (w 0x1a14174419b8c9e 0x193e34382e88c97 0xba2342c68b05d1 0x1a3c17446878d1a) (w 0x1a2e349838885d3 0xe22346c6950711 0x1a441c4468f8d2e 0x1a46357847c8713)))) (q (q (q (w 0x11f2349c6b308f9 0x1ac423e46958d5a 0x11f6355847c8d2f 0x19ea2d2c6d30b49) (w 0x1b3c35f467b8d9e 0x182e367860a8d57 0xe22325c6cf0c95 0x1b3c23e43898d9e)) (q (w 0x1856368861488fb 0x18e2310c6d10c41 0x1b4435b46398da2 0x181636886048d5b) (w 0x193a324c6d10c91 0x1b4434a464f8da2 0x188e36686228d2b 0x190a31dc6cd0c75))) (q (q (w 0x1b3433a46438d9a 0x19fe366867e8ceb 0x1a42345c6cd0d15 0x1b1c36246918d9a) (w 0x186636386188d5f 0x2232dc6c70cb5 0x1b1c0cd40098d8e 0x1a1636386848337)) (q (w 0x19da319c6a70c65 0x1a9c34046778d4e 0x1a6e353869a8d03 0x1832352c6a70d49) (w 0x1a9c343460d8d4e 0x18fe338863e8d0f 0x19a2323c6710c8d 0x19c431a46698ce2))))))) (q (q (q (q (q (q (w 0x197e338865e8c6b 0x6a338c7470035 0xa9400d42f385e6 0xa86150801a854b) (w 0x6a353c6f50035 0xa9c00d42a38546 0xbb6176801a854f 0x6a17cc2f90035)) (q (w 0x1d0c00d46b18e36 0x1ade3a5801a8d67 0x6a35fc74d0035 0x1cfc00d46c58e92) (w 0x1b363a2801a8d8f 0x6a367c7410035 0x1b6c00d46d18e5a 0x6600c82fc8037))) (q (q (w 0xbf2369c6f705f9 0x5417e40118022 0xbf638586d2802b 0x1202338c70b0ce1) (w 0x47c05044818242 0x1a9e08886a68143 0x1a4a153c121054d 0x46434b46938232)) (q (w 0x11f608c847c8d2f 0x1a4234ac1190d29 0x1bbc35846918232 0x1ace38186b28d63) (w 0x1afa35bc7130d6d 0x1c3c36246bf8e2e 0x1b1e37d86c68d8b 0x1b3a366c7070d99)))) (q (q (q (w 0x1bcc36846cf8dfe 0x6e36a801a8da3 0x128a369c12b10e9 0x16242e186d589b6) (w 0x1b6e1d283a107da 0x8ea37ac12b0925 0x8f237bc12b0faa 0x1374465471b8446)) (q (w 0x6d418487d08e5b 0x1cd239fc48d091e 0xb043034741857e 0x1d0e1d883b5070a) (w 0x1d1639c850b0e69 0xa623a3c36908d9 0x7e40bc47498512 0x1d36095823a8e97))) (q (q (w 0x1d3243ac2a90745 0x94a447c89f0ae2 0x15b42de48e98442 0xd8417048eb891a) (w 0x172c0df87d691db 0x15c411e47d78b9e 0x5743fd48ef8b82 0x169c2f148f182ae)) (q (w 0x84c10381ac91e7 0x23de05e860691eb 0x1cfa47cc279052d 0x12ca47dc5750452) (w 0x23f623d850b02b6 0xba23f2c41b0fc9 0x175a47fc35506be 0x115429f88ff0b3e))))) (q (q (q (q (w 0x14142c385cc9203 0x179c0308063048e 0x137c2a1490381f2 0x106c2ea8687120b) (w 0x194448084590842 0x194a480c27b0ca6 0x2232483c5d90b42 0x8b4457490982b6)) (q (w 0x23d4486c5ab1217 0x93c0bb490f8536 0x2f43fc491181ae 0x1fee11487fa8ff3) (w 0x244e2a485d508b9 0x5ce08a811302e5 0x16a422083911011 0xe4c06580a29013))) (q (q (w 0x245605680df045e 0xb8248bc05f0d66 0x23a412349198912 0x13c248dc0a501a2) (w 0xba2278c6870d76 0x2f4129491d8a22 0x554329860f0452 0x5dc096812702b2)) (q (w 0x8ac129491f82f2 0x23ca491c0bd1243 0x15dc12949258b26 0x24a622485e8924f) (w 0x1e42495c06d0215 0x3e41d18903038a 0x24b620980b70b9a 0xe2c29c816f0b0e)))) (q (q (q (w 0x3e42f38246925f 0x24bc498c413016e 0x2dc481492f82de 0x24c2499c4131207) (w 0x1b72496c92d0b0e 0xa2449249319266 0x24c249ac5ef0892 0x5bc0868937925e)) (q (w 0x2431249398a72 0x7c49dc0ab0182 0x36406b81791246 0xe2c496493d9222) (w 0x192c34c83f4925b 0x250601982b6927f 0xe8c2c38319048e 0x104c05b85cb0b9e))) (q (q (w 0x104c2e649438716 0x251e0ad84b4928b 0x14e40b783671261 0xf4448f82e89263) (w 0x1524489830b0666 0x5cc22f845d0a96 0x1d4449c875b1262 0x105c14485e49227)) (q (w 0xfb42a2845b0a12 0x169c3e385cb09b6 0x244e49c89130bde 0x244a498c12302f1) (w 0x2dc1cf4913925e 0x152a49cc413125f 0xd8417081790912 0x150c46b85d69293)))))) (q (q (q (q (q (w 0x252e2b8825091af 0x95c129817111f5 0x105c21083c90176 0x454089817491f7) (w 0x253e0ac8254929b 0x1afa3fdc1590ff5 0x25463bf8011002a 0x150a4a9c5ef11e5)) (q (w 0xa2414d495589b6 0x2566066892a92af 0x256e03680610109 0x44c08c848d0e01) (w 0x23de06088f692bb 0x2ac06a495f84aa 0x257c125822b12c3 0x257e3118175025a))) (q (q (w 0xaa43ffc0a50ffd 0xd8417080d908be 0x2596285854292c7 0x7e429c816f126d) (w 0x137424549139226 0x259e2cc889e926f 0x182c4b4c66104e9 0x170c2de826312d7)) (q (w 0x21407d80ee92db 0x50c18e81c692df 0x6b400880b301f2 0x38c07086b3122e) (w 0x41c036807100de 0x24543b587030216 0x19344af82508287 0x15b42ce848d02e2)))) (q (q (q (w 0x192c4b449718ae2 0x3ec013808492e7 0x245c05980ef048e 0x161c0a180cd0d66) (w 0x1c0c42f85e911ea 0x11242c989150ed6 0x66c33641438512 0x152248bc25f04fe)) (q (w 0x241c174497586c2 0x14f4210841b1202 0x14ac260490189be 0x54c1ff86b70022) (w 0xe8c0ba80cd0822 0xae415484890792 0x1e14268882105c2 0x24243bb85951202))) (q (q (w 0x7cc1c5816f0a7a 0x1df4388876f03ee 0x105c48a80b70a72 0x11ec3bb490188b2) (w 0xae409184b9091a 0x160c2c38821048e 0x164c14485e909a2 0x2dc3b7853902de)) (q (w 0x25de15c8820920f 0x17543bb859511f6 0x241c3c288fd0836 0x105c48085430a12) (w 0x1dbc0f9838b08b2 0x18c15b48fb8e22 0xfb407c83a300be 0xe2c05b836111f6))))) (q (q (q (q (w 0xe2c4b1853911ba 0x2dc46083a291bb 0x9e414d48fb8716 0xc6c01682b69203) (w 0x241e05b80f90746 0x115c47d49798716 0x25744b688fb87da 0x8d40f981f709ba)) (q (w 0x25ee1c5896311ba 0x1eac2e0859b10d1 0x194412f85d892fb 0x1fea4bfc68710d2) (w 0x35412982570042 0x164c49183c90176 0x25fc20d8771122e 0xae4196897d0b72))) (q (q (w 0x116420b882105c2 0x25b427185410a7a 0x7dc0f9838b046a 0xfb448347fb8e02) (w 0x23744bd838b0ff6 0x25243b747fb9226 0x25ee114857891bb 0x248c34b86510d1a)) (q (w 0x106c2ea86850d0e 0x16e43b8850b0a26 0x1424199897d0286 0x152422c84e309ca) (w 0xfb408686e10a96 0x50e1c5890706c2 0x17a24c0c59d0b81 0x50c4b149838b26)))) (q (q (q (w 0x1fec0b988dd1292 0x241a0a1c9130716 0x3e42f382470b1a 0xfb446ec0b70ff7) (w 0x7cc0fb896d12c7 0x137437c816f046a 0x1d443ac89490ea2 0x17620a1c9130286)) (q (w 0x1772489c1cd039e 0x1f1a4a4c1cd039e 0x14242b349858bde 0x262605280d8930f) (w 0x262e06b803902e9 0x195a4c6c5f312ad 0x1ab60fe84ef0d5a 0x13ba4c7c1b5060a))) (q (q (w 0xa6a4c8c64b0d6a 0x17e44a149938f5e 0x5bc4cbc92d132b 0x26460da89909333) (w 0x7340e5894b1225 0x11ec01e82c89297 0x6540d8873f02ea 0x195c33e894b03fa)) (q (w 0x266e196841b0c9e 0x115417082df0556 0x267e28d85d6933b 0x6c439f856d08f6) (w 0x195c36081fd032a 0x182c32a473f8c9e 0x8424949a183fa 0x1b0404986051347)))))))) (q (q (q (q (q (q (q (w 0x15cc28d80d507ba 0x12340ad8159049e 0x9ec4d081b102ea 0x1cfc2cf87e50bae) (w 0x11641ac8351131e 0x26343c2894b133a 0x4344cc87810e22 0x942049c1f10286)) (q (w 0x2aa1eec22904f6 0x3624ccc6010c3e 0xab416e499d8042 0xba44cd860f134b) (w 0x36406b80910182 0x266e1ac841b0652 0xd8c4a5898f12ba 0x5d4096860e934f))) (q (q (w 0x13bc0cb81cb0d7a 0x20da4d4c1b5131e 0x20de24685790246 0x1a0a4d5c2ad1331) (w 0xb7409682c90c1e 0x20dc23d89ab0926 0x257443483d907b6 0x29404880c11352)) (q (w 0xca411a80d901ae 0x117c4d3836306b2 0xab4302483788b6 0x24c0a18836934f) (w 0x20de1b1899a8127 0x12d24cdc51b0bb1 0x197c17449a98aea 0x244c0d984e903fa)))) (q (q (q (w 0x1eac20d84210b7a 0x72c12b49ab8b32 0x9430349ad839a 0x121424380d10182) (w 0x18542bc825300b6 0x248c32b865904c2 0x6d448b81fd1342 0x240968174935f)) (q (w 0x248c12b86650182 0x6640e681cb04ea 0x25f42cd83d9135e 0x25340da84e910d2) (w 0x5c40e6825092fb 0x23ac0d9857112e2 0xe224b8c5c30b7a 0x17044d789171246))) (q (q (w 0x7f44d086550b3a 0x198a4d8c4e9036a 0x170409682750c0e 0x944060857102ea) (w 0x7340e5892304ae 0xb9c4d886638332 0x25344b881b512fa 0x25c611a810d1356)) (q (w 0x8a428d847b0af1 0x1a1c36487d112fe 0x2444a686850d1a 0x6cc27480d901ae) (w 0x1eac20d85bd1226 0x117c19481430b32 0x25fe0d985c292fb 0x242416449b189d6))))) (q (q (q (q (w 0x2ac00082ad05ba 0x147406c80d70122 0x1954310867b0d56 0xca44d881fd0cae) (w 0xb2416e49b388be 0x304484860f0d06 0x5d405e812d0912 0x21a42cd85bd01ae)) (q (w 0x16f24dac45f0652 0x20b62748301105a 0x26cc0e781cb1369 0x25c422f882d046a) (w 0x117c4be8363129a 0x25c6049814312e2 0x252412f894d1341 0x198a4a4c7ab0f12))) (q (q (w 0x269c24746639362 0xe1c128817102b2 0x26bc32789170ae6 0x167411483510b82) (w 0x7f44b689a10cae 0x20b408689b10cc6 0x11640868949129a 0x24c4d8897108b6)) (q (w 0x12d2049c143046a 0x11ec24646638076 0xcb419984b092e3 0x26be16482de934f) (w 0x1e12331c0390cc5 0x250e14d82891286 0x264e38b877f1325 0x65e0cb898f12b9)))) (q (q (q (w 0x15a24d8c27904a1 0x11ec24549b38a42 0x268e09689a2936b 0x26de183830b0925) (w 0x26e61e980950711 0x5d2356c1b50d59 0x2f430249bb82a6 0x35c32b89bd8182)) (q (w 0x44c0d8812d03fa 0x26743fc80d6937f 0x26dc4c8895d0926 0xc3402e47f99316) (w 0x186c309806b0102 0x30405e86050c02 0x6c409689bf01ae 0xf4421087f90226))) (q (q (w 0x95a035c45308a2 0x7f432c817112be 0x7f432b89bd0362 0x26ba186c1b1025a) (w 0x184e28d86c90d02 0x184c30dc32f05bd 0x5d2309c25502b2 0x176c2eb8613049e)) (q (w 0x25c424685750ada 0x253418689b70d5a 0xc364a5810d08ae 0x175c361832b0a35) (w 0x2f42b6899d0c0e 0x25c424684931316 0x263c0cb89bf01ae 0xc3422e83631296)))))) (q (q (q (q (q (w 0x50c11a894b00d6 0x161c2e5406b8126 0x16842ed4197848e 0x17bc2fc8782861b) (w 0x195c4de82548c27 0x1a064d081fd0452 0x184c3c085f30f09 0x184c0f889428c27)) (q (w 0x122a035c14300d6 0x2f449d46ad8616 0x17923fcc0d701b2 0x11ec331493b8a42) (w 0x257e1c583a29287 0xe244dc809701a9 0x97c2df84870af2 0x1e2432a89a104ca))) (q (q (w 0xfbc086845303fa 0x25e0d885991226 0x2042288357133d 0x186432d805d03fa) (w 0x250c30f86250d56 0x2444cc80ab006e 0x4b404b80d701b2 0x166448983f10362)) (q (w 0x175c30d873e806f 0xfc4086845708a6 0x2062cc891307de 0x108422e832b0bad) (w 0x13ac0d985be812f 0x56c127899a86af 0x193c360817501ae 0x8d401b8081012e)))) (q (q (q (w 0x166448983ef07e2 0xe2c05b8874806f 0x2060898119091e 0x199413a89190b7d) (w 0x94406080090ae2 0x6640e689ad1246 0x8d408684570d02 0x5c40d883ed0102)) (q (w 0x121c2bc4619825a 0xd4416f44878b6e 0x187c01d864b0c37 0x36404880ab1332) (w 0xfc411a861901ae 0x4b41f6808107de 0x187e04889988c33 0x36232dc0330541))) (q (q (w 0x189c06e46658c3e 0x26840fe82690cae 0x93c2b681b50b76 0x123c24981cb049a) (w 0x2f4332899d02ea 0x19961b182e08c4f 0x189c06c861f133a 0xfbc11a898b01ae)) (q (w 0xd5a313c3ed0102 0x921abc4eb100a 0x1854302805b055a 0x5d40e581fd0cae) (w 0x9606880bd0182 0x15e42df848505c1 0x35412989b9122e 0x7f42ce82290caa))))) (q (q (q (q (w 0xd5c01289ad1342 0x1864313810d08ae 0x1ac1f88081006e 0x960a1809307da) (w 0xb2401bc15b02e9 0xec30f867f003e 0xd4406b80d90d12 0xaa417082dd08ae)) (q (w 0xfc41f780b712be 0xfb40128701046a 0x16c4ca876e80b7 0x16e0a180250eda) (w 0xd6416e899d055d 0x1ae1c583c90572 0xf22040c01f02e9 0x1acc3b482d10b2a))) (q (q (w 0x7c0ba891502b6 0x1c04307801d01b2 0x24e05e80bb107e 0x1dc420d835905d1) (w 0x24c33c806b0b26 0xca420b838b0176 0x1ae22d845f01ae 0x4400c80150d65)) (q (w 0xb8418482e88127 0x1154210841b0cbe 0x16f40d9894903fa 0x252c3b785990f56) (w 0x4344c68771132e 0x1db40f8816f00d6 0x96012814300b6 0x25fa02dc4ed0b79)))) (q (q (q (w 0x7440bb406b836a 0x1866154895e8c2b 0x187a313c12d02f1 0x5dc06b80d90072) (w 0x54c0bb465f82e6 0x8d4313865e8d03 0xe8a355c0250cbf 0x20161c5873f816e)) (q (w 0x196a47dc8fb0d55 0x105c1e0465b8236 0x245c2e049198572 0x193c324891f0b46) (w 0xd44164867d0d06 0x122427482dd05c2 0x56c0aa815912da 0x5e4093817702e6))) (q (q (w 0x97c30445a3846a 0x176c0ec84af0a36 0xb8422a83510bae 0x16642de848905ba) (w 0x5dc0b985a30f56 0x146a2d1c179024e 0x87c3c146098d86 0x16842ec46838dd6)) (q (w 0x25fe29387f69293 0xdb408280ed0111 0x3340368015088e 0x1c41b680889317) (w 0x148c165834c931f 0x2656223807106da 0x1ddc4c586b70022 0x104420989150efa))))))) (q (q (q (q (q (q (w 0x1ba24cbc21f07fe 0x24b43c0499b8826 0x4344cb899a925b 0x5dc2d1815b125a) (w 0x5bc47d89790d56 0xa6a2d1c0250286 0x17cc1448529042a 0x1c0411a893c8d57)) (q (w 0x1a1c35d84ec91f7 0x24f6365851a925b 0x10444c580110d65 0x25e44ca876b07fe) (w 0x87c0bb815b0ed2 0x23ec08686e1122a 0x50c01285a30eda 0x7c44c68756804b))) (q (q (w 0x1b1a2d1c7510cbe 0x1d5400c8011002a 0x258a47dc44b0dc3 0x9ec13a497982de) (w 0x1a1c1748667123e 0x25f441684eb123f 0x117c3d585bd0836 0x166404b897908b6)) (q (w 0x168c3ad86f9046a 0x25e601287510286 0x136c06c89a30ff1 0x1be411a83ed0b9e) (w 0x20da3fcc5f90ea2 0x1fe422d845f0df2 0x1d6c3a887570eb2 0x50c4bc865f0b46)))) (q (q (q (w 0x247a2d1c0250ea2 0x1eac210841b1356 0x16642de84eb09d2 0x9ec13e896a8cbf) (w 0x16f4275865f0f12 0x8d42cc89630f56 0x26343ad86f902de 0x1d5c08686dd043e)) (q (w 0xdb44c3465f8ea2 0x10042cb86e10bb2 0x13ec2e785c9082a 0x17e448782790f5e) (w 0x26343ad865f0eb2 0x168c08686dd043e 0x943ab87550df6 0x160c2f440258286))) (q (q (w 0x168e1c583c88287 0x236a32fc5ab0b99 0x17cc10a8209050e 0x20de09189ba8ff3) (w 0x22246dc21f0535 0xc5c15b490f80be 0xb7248fc39f0742 0x5432d49638552)) (q (w 0x25e600882b692d7 0x1a1a294c28d0a51 0x1a224bec4210836 0x25424c3c4210836) (w 0x152a4a8c77f0032 0xce41bb499789ba 0x85410481ac9337 0x267e1b1845c933b))))) (q (q (q (q (w 0x26ae08f811b0485 0xf224dcc67d0591 0x26f605d89bb8572 0xa7a4dfc24b0af1) (w 0x5436249c1843e 0x16f24e1c77b0032 0x111c1df49c58b36 0x47c40782fc938f)) (q (w 0x5b2407c2a70546 0x272625f84b903d2 0x14ca240c4d70901 0x249649287f703d6) (w 0x3e21c9c3930549 0x1bc04449cb80c6 0x2dc12249cd8416 0x27460368084939f))) (q (q (w 0x91a4e9c15b0a3d 0xcf429a439b8736 0x275e196845c93ab 0x276608a811704a9) (w 0x122a4edc0b7048d 0xada4eec2ab09d2 0x269c22e49df8632 0x278e0b1825493c3)) (q (w 0x1944326860d11ee 0xcac19384b093cb 0xb624f0c9e113cf 0x1b0428e49e98572) (w 0x17a428484b293d7 0x27b62e085970ada 0x267a4f7c34305a9 0x13742a2499f821a)))) (q (q (q (w 0x27ce27985c693e3 0x1fe62c885210ff1 0x152a4fac36108b9 0xd0416a49f786ce) (w 0x12c24fcc3c50786 0x27f628689fb857a 0x27fe01984990299 0x127a500c38d0745)) (q (w 0x1162501c4f7028a 0x11fc24f4a0586c2 0x282620987b2940f 0x175a505c0c50761) (w 0x30c3074a0d8a22 0x1a241748743017e 0xcc61988336941f 0xe7219bc5110576))) (q (q (w 0x23d414b4a118552 0x28561e587c29427 0x94250bc4050b9d 0xeca50cc115022e) (w 0x9640eb4a1b818a 0xe74018839e943b 0x914117865a8063 0x2dc50fc3a30492)) (q (w 0x164429085de9443 0x98e131897a9447 0x12ea512c34f08dd 0x10e42f24a2782f6) (w 0xf12515c5271453 0x70c0a44a2d8b2a 0x4fc12c8248945f 0x28ce24d83a29463)))))) (q (q (q (q (q (w 0x179251ac405142e 0x112c2f24a37887a 0x1f1a293c5271473 0x2ec3df4a3b8a02) (w 0xe7c18b83a08f7f 0xefc02683c2947b 0x290616683c0947f 0xf12521c0cd0791)) (q (w 0x13e415b4a458096 0x43440d4a4789e6 0x29260a982569037 0xa5a525c2cd0791) (w 0xf8c1cf4a4d8f5e 0x1d408543e387d2 0x15ec2c28a3e87d3 0x230e46185ce949f))) (q (q (w 0x11ca528c50b0f89 0x86c2b54a53887a 0x295e0e2850694ab 0x179252cc5fb0b95) (w 0x152252dc33b067a 0x18c0464a5d86ca 0xcf42b14a5f86e6 0x1284517849c94c3)) (q (w 0xd3c2394a2f8b12 0x13cc2f585c694c7 0x75428e4a658b4e 0x29a6202839c94cf) (w 0x1ea620285ed0f51 0x25fa535c4350bbd 0x3a4137497f8872 0x29b63d2825481d3)))) (q (q (q (w 0xe4a145c28b1215 0x16541e083c305a2 0x242e0f185348727 0x29be09f822d0485) (w 0x12e23e5c2010f95 0x16541694a718b22 0xba2539c4bb097a 0x130253ac30b07a2)) (q (w 0x1f4253bc5210b22 0x52253cc27b04fa 0x17d43a44a7b8066 0x197e32f81ac94fb) (w 0x31453fc7a504a5 0x1dec00889c29503 0x7c3078a749387 0x8ec2e0823d0b7e))) (q (q (w 0x2a1613985c09507 0x1f2a543c2d708b1 0x162c2c1829b115e 0x3244a781349513) (w 0x1944326860d0c76 0x2a360dc85c29517 0x2a3e0f6834b0a65 0x2a361398a8d0475)) (q (w 0x32412a803d0765 0x2a4e2cd85789523 0x2a5638084dd12b9 0xec254bc94d0dd9) (w 0x14142e447c18f82 0x643534a998812 0x2762353c011002a 0x7c414d49d9818a))))) (q (q (q (q (w 0x14842c888429537 0x2a7612c8a969087 0x1a3254fc30905b1 0x24343e54aa18d0a) (w 0x24363848111052e 0x2434376883b02e5 0x5ce54e8a1904f2 0x243628484170bc9)) (q (w 0x2a762f485850791 0x1c2422084470d4d 0x46408a88949547 0x166420f85d6912b) (w 0x2a9e2c885e2954b 0xf22554c21b052d 0x2a543884aab8176 0x23e450c417382e6))) (q (q (w 0x12f419c8a72955b 0x2ac654a870c955f 0x2ab2537c25914dd 0x44453787cb04b2) (w 0x2aa254bca970e12 0x253413c86ed04b2 0x2a5c0b9870d1432 0x2a5e284854282e7)) (q (w 0x2aa626484c71561 0x2ab619081c50a09 0x1bc40898117047d 0x104c2e54ab182e6) (w 0x2ad62c283a29567 0x11da437c0a510dd 0x15bc4034ab78676 0x1f62403c097064e)))) (q (q (q (w 0x1c243534ab9814a 0x2aee13c8a9a8d4f 0x2af6165852f0971 0x140427f81ad0d4e) (w 0x1c5444a87050b9e 0x160c2d385ab0b52 0x1be438481110af6 0x104c3e6870d13b2)) (q (w 0x124255fc4130b96 0x2941c583a30552 0x1be408c81131562 0x1c042e784db13b2) (w 0x15aa248c413157e 0x1c0255fc4f906de 0x2534376848f098e 0x294209895f0552))) (q (q (w 0x1be408c81131562 0x1a9a248c49113b2 0x177c18e843f088a 0x12cc28485cb0f8e) (w 0x1be42c98119022a 0x225438a85a713b2 0x124638684910e0a 0x2382204c4091185)) (q (w 0x2572353c38b0796 0x104c2e787cd09b6 0xada248c7110922 0x9e450c48e18636) (w 0x2534376821b0536 0x2b0e18e85069583 0x614070849f01e6 0xa6c0c687cb041a))))))))) (q (q (q (q (q (q (q (q (w 0x286413c8a890532 0x2944a686ed152a 0x16d438481111562 0x4462488ac10e1a) (w 0x16cc2c741858bf2 0x9b4050849181c6 0x3cc18f8aa28e13 0x2ec384810701de)) (q (w 0x11fc50c825504f2 0xe2c0b98117022a 0x28664ec86f90b2a 0x1c20d868b130d) (w 0x142440e4a8993b2 0x16ec54485d708b2 0x1c044ae89dd09b6 0x29411d8aa91432))) (q (q (w 0x86c37e8113047e 0x15e44ec86f90796 0x46408b87110b32 0x5cc378894d0dda) (w 0x16ec543481d8e2a 0x27744b8848f1512 0xb824aec1190226 0x11645448a198612)) (q (w 0x16f426d8565069e 0xfbc5504a878b32 0x1c042658a8707e2 0x12cc197850912ba) (w 0x15e440e8705096a 0x45438885990436 0x45c11d8119000e 0x1bb41e586fd0226)))) (q (q (q (w 0x1be40b986f1129a 0x17cc0c2871513b2 0x23b438640078222 0x34412a41858dfa) (w 0xaa44af83ed1026 0x276437c8115030a 0x44c08b823f014a 0x5cc378870d0dfa)) (q (w 0x5ce08688128227 0x44a0c2c8c112bd 0x276437c83cb000e 0x1bb6203839e800f) (w 0x45c08a87bf04a9 0x276437c838b000e 0x17fc55c8ab08de3 0x1c088838b0de2))) (q (q (w 0x225438285950ba2 0x1bc64ec86f90e1a 0x2a22380c1110bfa 0xfb422d845f06b2) (w 0x1c442cc8579073e 0x1bc406885f90716 0x46408b811504aa 0x1c08889d90df2)) (q (w 0x2ac405287010dfa 0x4562fa8110800f 0x1c5408885f30225 0x1c38a8115000e) (w 0x4461908a56800f 0x210a089c5ef1475 0x17e43ee41158bd6 0x46610f898c822f))))) (q (q (q (q (w 0xd5a190c5931249 0x109419b43578362 0xdfc175837c866f 0x12f42be84c086fb) (w 0x12f6181882c86ff 0x1ef219bc353066d 0x11ec40844c18256 0x9c413989a08de3)) (q (w 0x161451946f9800e 0x104c2e585cf032e 0x644b546fd816e 0xe8c01989de8e03) (w 0x172c0cb85cf0b0a 0x3e2382c413016e 0x1c462e7870d955a 0x15e238ac12b006d))) (q (q (w 0x4c411f47bf8d26 0x20460ae81748fbb 0x207627d82170ad5 0x173a416c15b04a9) (w 0xd3c16f43198632 0xe1405f83b29087 0x183c48e4895857e 0x15bc1c183850bae)) (q (w 0x984128491d800e 0x20ac259492584be 0x25760e781cd129b 0xcc4b5c499056d) (w 0xafc25849d9947a 0x21d251dc47b1467 0x295e1d782d90702 0x2a9a543c0c501a9)))) (q (q (q (w 0x24a544c5a70bde 0x13ec2e740938ed6 0x2a8e05f83b0952b 0x10a6327869f0851) (w 0x15cc15584df0915 0x31c1158254954f 0x2ab60ea851e9553 0x29b209bc1b1026d)) (q (w 0xd8c3734ab1818a 0x2b06396877a9573 0x164426184d51105 0x35401082e09107) (w 0x3141da82bb141e 0x6400d4ac5800e 0x2b1e37280150022 0x11ca55bcab708e1))) (q (q (w 0x1162564c36f0816 0x1522565c3d307b2 0x2832566c1cb03aa 0xf2c5344a0d8ade) (w 0x22261448888959f 0x150c2a481b509e1 0x2b4e1ec868c95a3 0x2b56025804f0781)) (q (w 0x3421b80cb0725 0x108c2eb4ad7802e 0x1e842ec4ad98b3e 0x108c21287d095b7) (w 0x16241d14add800e 0x1174181845a8b13 0x2246003889095bf 0x1802478c00711e1)))))) (q (q (q (q (q (w 0x1c0044601800e 0x181600386048013 0x181a307c0070c1d 0x1c3064607800e) (w 0x194600386508c1b 0x1932329c0070ca5 0x1c305464d800e 0x192600386488c17)) (q (w 0x1d0a0cdc0070335 0x1c4b64743800e 0x1f4600387d092db 0x26624d0c0071341) (w 0x1c30f4999800e 0x245e00389168c3f 0x279247bc00711ed 0x1c50749e5800e))) (q (q (w 0x29e60038a78941f 0x2a2a541c0071505 0x14543ba4007800e 0x19140b24a8b8a22) (w 0x18343284ae18c1a 0x2b961b186e895c7 0x2b9e09a860d0c79 0x6400880150d9d)) (q (w 0x183c1744ae98ec2 0x2bb60ad88a895d7 0x2bbe12a85750965 0x9f44054af182b6) (w 0xc5c18c4af382c2 0x2bd6095823e8633 0xfca40fc11d103d 0xf5c57bc64b0d32)))) (q (q (q (w 0x8f400f8ae687af 0x6fc14d4ae78476 0x175c194854295f3 0x4bc11d4afb8a22) (w 0x5a416884be95fb 0x10643444aff8b2a 0x54c4504b01883a 0x2c0e06282529143)) (q (w 0x54c2614b058446 0xb7c4508176960f 0x1e22584c4d709aa 0xa243bf8b0b883e) (w 0x87c3bd4b0d84f2 0x2c3e1b183610dca 0x2ec1e1841708b2 0xe2c2ca822304a6))) (q (q (w 0x2d405786709623 0x54c26182d1073e 0xe2c58883ed1016 0x135458686e10b2a) (w 0xbdc574827909ae 0x1722586c2fb05e2 0x1df2588c4d309b2 0x2c361498b11161a)) (q (w 0x8ca589c2791609 0xe2c2c781ab15ae 0x136458986e10b2a 0x135c17d82f705e2) (w 0x27a2586cb0d046a 0x54c24e837f0552 0x232c26e876b04a2 0x135c26984d50446))))) (q (q (q (q (w 0x1cb404949e986ca 0x9e40f889e9098e 0xbec17b8219158e 0x1cb610d877b05e2) (w 0x136439685c90ef9 0x2c422e4c29309a6 0x22f43bf472d8526 0xae43b0888308e6)) (q (w 0xb8416e834f06c2 0x1dac25182a9072e 0x54c0bc81230256 0x6ac38581a102ee) (w 0x22f613c84d709a6 0x1d524f4c4c50975 0x5e258ac3cb160a 0x13140498b178256))) (q (q (w 0x87c58a83790ac2 0x1cb43be88bd0ef6 0x7c458685c90e4a 0xbec17b82f109aa) (w 0x1726149827909a6 0x130c33882d10799 0x9242c0822f0172 0x5dc09181530486)) (q (w 0x22f626b84d502f2 0x48c12182211605 0x22f41e5875502f2 0x9e40f8821b0e4a) (w 0x22f62e48737051e 0x914586c0a501a9 0x1d5406282530442 0x131c24f4b158796)))) (q (q (q (w 0x1c9426e876b0f92 0x16541b08b090a96 0x6ac0d381f1079a 0x2c5457484d709a6) (w 0xbc417b8279051e 0x1dec2e4873705f6 0xa4c588877d117a 0x13540c38a268527)) (q (w 0x13c25c48bd89ae 0x22f44ff8a278976 0x163411783a10cb6 0x68412482450b02) (w 0xa4c05b84d709aa 0xa4e2e48737051e 0x2b1a2e4c18102d9 0x7c410c821b1582))) (q (q (w 0x22f617d82f705e2 0x130a4ffc2d11485 0x56c1284a4385a6 0x2c260ad81769583) (w 0x24a560c2231581 0x2c443be4b158256 0x2c6e0f88b089633 0x86c39282930ee6)) (q (w 0xa243bf8a510ef6 0x1df4149877304f2 0x43422f42938e5a 0x2c76091888a8e5b) (w 0x135c269817905c2 0x2c8658d8724963f 0x135c26984cf093d 0x2c9627287d09647))))))) (q (q (q (q (q (q (w 0x285a593c15b1561 0x7c40bc4b2989a6 0x2cb62ea82569657 0x2cbe3be85ef1621) (w 0x1d54598c0c50f2d 0x17842f28593082e 0x2cd626c84d51667 0x24a259bc2710e35)) (q (w 0x135426c89298b26 0x2cee06280d69673 0x105c2f485930eaa 0x2ba41b3810d08ba) (w 0x8645638b350bea 0x1dec17882fb05ee 0x13541498b210436 0x7c452e436789b2))) (q (q (w 0xbec17b8219158e 0x86c3bd850b05e2 0xd9e1b3877f1642 0x184252ec5910bc1) (w 0x69c0b6821900f2 0x42a308c29305ee 0x1844023c0470096 0xae41bf4611882e)) (q (w 0x1d5420f8ab09643 0xdfc25c81530b2a 0x1c9259ac4d709aa 0xe144cc4b3d82ee) (w 0x4ac59fca1b150e 0x129416880930eaa 0x48c01182a914e6 0x5e416e815302b2)))) (q (q (q (w 0x1b9410c872502ee 0xd3c2b0877b06ca 0xbdc17881f105be 0x1dcc26b84d305f6) (w 0x158615c84d506ce 0x1d54062861114d9 0xdfc25c81530b2a 0xd9c3b984d70ac2)) (q (w 0x11a2b0c4d50526 0x604536816d082e 0x31414981a702a6 0x18462c08246808f) (w 0x1e053827b000d 0xba41d1835d1181 0x29c054860f080e 0x25aa5a0ca87014a))) (q (q (w 0x26641d18611003a 0x2945a084070e6e 0xf42bf82f1150e 0xec41c2838314da) (w 0x184606283b50576 0x5e41ad801f1239 0x13443bd8b1f150e 0x1b9410c821f0e4a)) (q (w 0xed41d8803d0c22 0x29743bf81f114da 0x135414983670ee6 0x2c7a308c0c509b2) (w 0x1c94268840714c6 0x105c0f88219043e 0xdea48ec5610c22 0xbdc20384730abe))))) (q (q (q (q (w 0x184420b891d05e2 0x1dcc26b80470986 0x11e2b084d506ce 0x18460a981811679) (w 0x11c37085950986 0xd9c3b984d703e2 0xbdc17d856109aa 0x7c4308404785e2)) (q (w 0x130c2ca83cc8c23 0x1dcc26b80470c22 0x11e2b084d506ce 0x4ac1e58b3f0ea9) (w 0x189c0bb817902b2 0x86c26287250126 0xbec17b82f103e2 0xb7248ec3670ee6))) (q (q (w 0x25ae2688179163a 0xd9437282190e4a 0x1d8448e8a638ef6 0x11c15c82df161e) (w 0x158426b84d303e2 0x134c0f88a62808f 0x24762b082df09ae 0xfb4202880d0ef9)) (q (w 0x105c1d7875494c7 0xe7423683810716 0x5e4154848914c6 0x1314392809305ba) (w 0xb7c1a7891d0436 0x1dcc52e877f03e2 0x136426a829306ce 0xbc417b82fb0ac2)))) (q (q (q (w 0x2c7615c891d808e 0x29e432984e31279 0x1df43d587c10376 0x11dc531840507da) (w 0xec413d827d0706 0x3143bf84171502 0x2c7c2684a6388ea 0x157c1bd82190e4a)) (q (w 0x7c415d8a63069e 0x1dcc52e82f705e2 0x136426a829306ce 0x130c56a85c88abf) (w 0x157c3708595086e 0x135c0d38b1d123a 0x158426a83670ee6 0x11c17882f705f6))) (q (q (w 0xae458782de808f 0x135c26a85950986 0x1df22afc3670ee6 0x2b141f683f10b8e) (w 0xe0c2698b0f08b2 0x1dfc20f80c50762 0xa4c1b3877314ba 0x157c3aa84d909aa)) (q (w 0xbec0238ae90c22 0x11e2b082f105ee 0xbc410c887d158d 0x25aa149c2fb05ee) (w 0x157e39284d709a6 0x88c0928129000d 0x1d5439b8b05150e 0x16042ca877f0486)))))) (q (q (q (q (q (w 0x157c15c84c31106 0x54c0aa81790246 0x1c9426881770906 0x1c2c26a81a103e2) (w 0x157414a84d70356 0x1e02383670ee6 0x1d54574841f133d 0x1df42ca877f0bf6)) (q (w 0xae445e84c31106 0x6041498ac70126 0x1dec0038219098e 0x1c2c26a81a10aba) (w 0xbec02384d70356 0xd9c3b982f105ee 0x1cdc0628844800f 0x16042ca82430eaa))) (q (q (w 0xdfc25c815302f6 0x1dec1b282df0572 0x135410c821b158e 0x11c003829509ae) (w 0xbdc17d83670ee6 0x2c5439b417b85e2 0x48c3cd8243093e 0x1c940bb817902a6)) (q (w 0x134c26a81f102f6 0xbec023829509ae 0xd9c3b982f105ee 0x4ac39b4007800e) (w 0x9542bb8a1a808f 0x1272149c0c502f7 0x15e214ac49f14f6 0x174c2bc42fb812a)))) (q (q (q (w 0x1576203847286cf 0x69c3b587c9093d 0x69e26b84d30356 0x286a2b0c83904a1) (w 0x184606285c9924e 0xc23cdc38b159d 0xb623e4c4050716 0x17a245ec2bd13ce)) (q (w 0x247626a84d9086a 0xeba099c01f0265 0x6ec24649278706 0x164c535496b836e) (w 0x22aa531c4d509b2 0x1932455c2c70192 0x26a41284a7b8c76 0x160412149a982b6))) (q (q (w 0x29160278a44958f 0x1f42567c6530d95 0x4ac4b84ad58a1e 0x16642df4b0f89ba) (w 0x2c7615f82de962b 0x1c14e4b3d86c2 0x2d0612f87d0967f 0xd845a1c41f08b1)) (q (w 0x138426f87d0968b 0x2d2602482d4968f 0x17cc26c828914b9 0x1c14f4b4b89aa) (w 0x13641448b32969b 0x17cc5a5877309aa 0x11641f78ac49667 0xaac58c8025083e))))) (q (q (q (q (w 0x2c62562c76b05c2 0x8ec0bc81550df2 0x1cdc0958223109e 0xd3c599877f158a) (w 0x13143b584c90e4a 0xbdc1bc807b0ec2 0x1c2b182f10ace 0x2b163bd84d309aa)) (q (w 0x1d5421b83cb0781 0x246a58cc0bb018a 0xa6c07c82790bce 0x2c4c3aa4b4b814a) (w 0xf2c39b825b167e 0x29420383a51696 0xae458c80d501ae 0xd3c17082a905be))) (q (q (w 0x1c26984d50ace 0x158c26284c9158a 0x1c269877b09aa 0x2cfe12c8b4c958b) (w 0x202c3e284af05bd 0x2a405389e49697 0x1df44808b4a969b 0xd3c59f87371622)) (q (w 0x159c3b98b330efe 0x2c4600384d309aa 0x195c13d89230c09 0x25740fe80231342) (w 0x5d417082c30362 0x1c940ad82df02ee 0xbc41bc807b1622 0x1dcc2b3834f05ee)))) (q (q (q (w 0x1dfc26984d5000e 0x128a588c77b1666 0x56c0ba8b4f8246 0x135c59f8725099a) (w 0xd3c17082a90ee6 0x134c26a85670ac6 0x2b4c2eb4b3f800e 0x29c25785790012)) (q (w 0x1df406a82550b32 0x11ec156879b1632 0x1d5415482c30572 0x193258cc223057e) (w 0x7d413d812911ee 0x2b040ba825512ba 0x132c392815b1612 0x1cdc1118b190ed6))) (q (q (w 0x1dfc16f82e1167e 0x1dcc1a785631666 0x13542b383750dca 0x5220fac00709a6) (w 0x7d45884b19805e 0x210a0fac77b158a 0x107c40b4ac58572 0x135c269849c9623)) (q (w 0x15945628b34967f 0x1dfc26984d5000e 0x107c5984ac59666 0x1a241f784589663) (w 0x8ac17d4b35930e 0xab447b860701aa 0xb0c15e8b3505c2 0xb7c23d89dd0b32)))))))) (q (q (q (q (q (q (q (w 0x15941a781a705f7 0x1dfc26984d5000e 0x69e56287731666 0x27ea57ec27315f9) (w 0x9ec57e87d11122 0x15e44ee8acb1696 0x1664579822308f6 0x1dac4608b3e93f7)) (q (w 0xd3c0d3873713f6 0x134c26a80070aca 0x2b143b98b330efe 0x1dac0128046834f) (w 0x5d41548123094a 0x1c940ad8b3105c2 0x1dfc5628773034e 0x1c2b2834f1666))) (q (q (w 0x17f43b084d309aa 0x11e3bd85f90efa 0x1a3a0d3c007052d 0x29c1f7868f8c1e) (w 0x248a562c71b0f56 0x9c414b89e504f2 0xb5c2478131158a 0x27ec59880070586)) (q (w 0x88c2bc8afd15e6 0x2b1259ac47b0b32 0x1f92562c71b0152 0x9c414b87d104f2) (w 0x2cd446a8163158a 0x2bcc59889dd000e 0x15e457e89fb06a2 0x2b1623d85990446)))) (q (q (q (w 0x9ec4f280a90fb9 0x37c08384170f12 0x1b4338808f0196 0xa44046808b00be) (w 0x2bf43728ac5031e 0x88c579875506c6 0x1dfc0038b3113f6 0x25ac3e8408f8ee6)) (q (w 0x11442bc85c10452 0x1e2428b86890d16 0x9e449187c50fca 0x2cc417d8351052e) (w 0x2774047873704b2 0x132c3b9876b08f6 0x156c2cc80070992 0x2ccc3bf85f90efa))) (q (q (w 0x2baa047c5fd0ec2 0x2f43cc42fb814e 0x95409281290182 0x2b040ad827b02ea) (w 0x129c26684830446 0x23c3928b330efe 0x8ea2adc7370ef6 0x1be44d086e5844a)) (q (w 0x27ee33f82c88df3 0xaac20f89870076 0x267c16f809701ae 0x1be41b1810d0cca) (w 0x4ac0bc891306ae 0x156c3b984c50ed6 0x17e43be85990e6e 0x17f43b08b330efe))))) (q (q (q (q (w 0x1dec023808f0e4a 0x1be611482508ab7 0x19941eec3dd1341 0x48c0d884a30552) (w 0x56c584895d02ea 0x135c26984a7099a 0x1c943bd8b330efe 0x146c4ee87f0958b)) (q (w 0xaec2b9838315fb 0x3145888b318762 0x107c552878903b2 0x1dcc262876b004a) (w 0x23c392855b158a 0x1dfc2fc877d008e 0x1dec2fe87611666 0x8430f404783ea))) (q (q (w 0x183c33c82ae811f 0x10dc1e5846e83eb 0x1dee1ab8ae28ab7 0xeba562c4070ab5) (w 0x2cce15f83830846 0x235259ac60b0d69 0x117a59fc15d058e 0x2d2e1ac82e1060e)) (q (w 0xd6415586ad08bd 0x2ca62fd8b288d5b 0x1d525a8c23504b5 0x2bdc1e98ac51416) (w 0xd3c2cc85bd15f6 0x1df426e854b097a 0x2d4e02387611652 0x12f45a983d115ed)))) (q (q (q (w 0x13742de8afb0a96 0x1d84594877d0b32 0x18cc0874b53808e 0x97c5abc65116ab) (w 0x166444f878916b3 0x7e43b08b290efa 0x1c945a981f703e6 0x18d40874b5b808e)) (q (w 0x5c4415463585d2 0x18d418389b7126e 0x7e457d85430baa 0x166426e85bd07a2) (w 0x11c3b08b290efa 0x1f4412f87c49057 0xf4441584bd0a7e 0x2d4c0f981f716b6))) (q (q (w 0x13742de8afb113e 0x1d84594877d0b32 0x25c2415c725008e 0x23445a9c88d02e2) (w 0x6dc5ab4b5b8a16 0x16fc12f88cb02f2 0x175c2898b1f0a76 0x2ca43be85990f12)) (q (w 0x1dac39280470ec2 0x8ac2bc4b579056 0x1a1c174860f0d2e 0x2a1c21183a9003e) (w 0xf426185950eaa 0x48c24f855f0572 0x5dc1ad815302f2 0x1dcc5ab8b1f0652)))))) (q (q (q (q (q (w 0x14e426b84d309aa 0x1d84594877d0b32 0x20ac3b58725008e 0x129c4988b228abf) (w 0x1c9402385390abe 0xb7a2afc82b0ed6 0x101c1d14931865a 0x1d545abca87014a)) (q (w 0x54c261857f0b2a 0xaa4251812302ea 0x1dcc16f82e10572 0x1d8426b84d309aa) (w 0x48c01b4b5d8ed6 0x2d742538b230e4a 0x1c94415876b0a72 0x2d642df482b808e))) (q (q (w 0x20ac29f85410f8a 0x157c0fc81f303ee 0x1d84594877d0b32 0x152229fc725008e) (w 0x1daa2afc3290a22 0x11c26e853b163e 0x7c11c861e9057 0x35c06c81790072)) (q (w 0x175c41585bf02ee 0x1c94594877d0b32 0x20ac48887c4963f 0x1d8429f8b290efa) (w 0xc0c57b49118e4a 0x16f42a583d11647 0x166458f855f1222 0x11c3b08b290efa)))) (q (q (q (w 0xea416f453f8a7e 0x109c58e86970af2 0x193c3e8869f04ca 0x7cc3d583d10d0e) (w 0x1374271854103ee 0x14fc29e85d70f8a 0x1d84594877d0b32 0x9d2132c0470e4a)) (q (w 0x182c330825b046a 0x99412f82970abf 0x9e40fb81f3000e 0x1df429f853d0f8a) (w 0x1c9402387611652 0x14f42a085d71262 0x1d84594877d0b32 0x157a132c53f008e))) (q (q (w 0x1df42cc85bf04be 0x1e2413c82971652 0x1df40fb81f3000e 0x157e39280471652) (w 0xc1c34fc30305c1 0x16f42af83d115ee 0x166429f826515f6 0x1d840238b290efa)) (q (w 0x19340ac860684cb 0x134c26c89448a7f 0x20dc251455f8efa 0xb8415c82a90986) (w 0x142c3b9859505be 0x135c26984d50a86 0x24043e244d3808e 0x175c29e882a906f))))) (q (q (q (q (w 0x25d2488c599008e 0x1f12415c0471056 0x7cc29e87d104f6 0x244420d84211056) (w 0x14f602384e509c6 0x17fc00389010f11 0x14e422785d10b6a 0x134c483482b808e)) (q (w 0x7dc3e882710e6e 0x1d542a5838b03e6 0xfc4415841f08a2 0x2bec2df83ed07de) (w 0x157c2cc853d0b7a 0x996392804704ca 0x2472269c5f514c5 0x29743b9453d8b26))) (q (q (w 0x2a04536827902b6 0x17d45318755018a 0x1dfc39284d509b2 0x56c3b9482b84ca) (w 0x20ac3b0491184ae 0x24762fa85e49057 0x9943bf84d504f2 0x24c63b0882b082e)) (q (w 0x2c7e2cd83d10b79 0x24462c880c51221 0x17d453185df0eaa 0x1dfc26a84d91262) (w 0x1c94415841704ca 0x220c3b945df8ec2 0x29b415c815302b6 0x1c2c0d080c5076a)))) (q (q (q (w 0x9943bf84d70356 0x2cbc3bf482b8e4a 0x30c307493184ca 0xa2459c4a63817e) (w 0x1dfc4158755165f 0x2c243b9482b84ca 0x136413c85e90b22 0x1c94132877f09aa)) (q (w 0x17a259cc82b082e 0x135426c82891222 0xa242f44911882e 0x2d763aa8b598b26) (w 0x20ac20b8b391222 0x9943bf84d509b2 0x9c42df4b398e4a 0xfc43e84b5f8b3a))) (q (q (w 0x9542b882290b82 0x16443b980c502b6 0x244448b82790bd2 0x135426c841d0832) (w 0x24c45ae84170efe 0x7cc0fb882b082e 0x9943bf85df1672 0x11c26a84d90e4a)) (q (w 0x1df4594876084cb 0x1c962fd829a8bbf 0x1f423bec5130c99 0x2a9c3b5482b8366) (w 0xdfc32084c70c9e 0x21fc506877302ca 0x9940b7804709aa 0x1dca3b5c56f02a6))))))) (q (q (q (q (q (q (w 0x1dac3bf88830f2e 0x74401e82b90706 0x29b41da83b102a6 0x6ac38581a1018a) (w 0xc20d0ca8109ae 0x2b5c51f8671080e 0x165421b838b0796 0x1d842cc887f0ee6)) (q (w 0x177c02381a10eaa 0x1d8413c853d0efe 0x163a0d5c1a10eaa 0x219405d82530442) (w 0x14f626b84d90716 0x1e24269c4d30efd 0x6843aa85df0ec2 0x6d42a141ab8356))) (q (q (w 0x17fc14d45df8a92 0x113c29c80070ba2 0x11c0d5855f0b6a 0x24a43bf41ab84f2) (w 0x135426c82790356 0x1dfa0d5c1a10eaa 0x1d540d58789165e 0x181a0d0c55f0342)) (q (w 0x30c06b41ab8582 0x1c2e16082de8ce3 0x19023b5c3cd0fb1 0x1c47c49118c92) (w 0x23a613c88e89253 0x1c05b8297048a 0x1cdc1328259018a 0xc0c2a149318eaa)))) (q (q (q (w 0x29e256bc4e30b7a 0x2ca62ea8ad710ce 0x6842cc84250846 0x2cbe58280470abe) (w 0x9e4597891d0efd 0x68420b84d5160a 0x247649887550ec2 0x1dca498c32d05b1)) (q (w 0x14f6528853d0b2a 0x9640d084171252 0x157c3b0891d04ca 0x24743b084d3008e) (w 0x24c619489309253 0xe7a488c91102c9 0x211c11e4b2f814a 0xdea59cc55f0b82))) (q (q (w 0x152432a81fb00f6 0xbc413e85d50c16 0x9940b7853905ee 0x14f41a780470342) (w 0x2ce4138840708de 0xf2c1c588670446 0x157c0d084170b32 0x1cdc48e8761008e)) (q (w 0x1d8448e84d31252 0x17fc12c829e85e3 0x99429c80070ba2 0x157c178844f0b6a) (w 0x9640d34007808e 0x1c3bf828904ca 0x106c2108b28800f 0x11c2af81a10b32))))) (q (q (q (q (w 0x1c6c0538a82834f 0x74420e8867122e 0x314111825502c6 0x16443b985930eaa) (w 0x68420b82790bd2 0x69c3bf84d509b2 0x11c2af80070e6e 0xfc4546426585e2)) (q (w 0x9fc335864f0c92 0x9540e882650b3a 0x88c062841d0832 0x1dfc2f485930eaa) (w 0x135426c8279034e 0x157c17881a1082e 0x22ea0d3c0070e6e 0x16541b0880b02a6))) (q (q (w 0x107c52887550ee6 0x69c0d084d709aa 0x11c2af80070e6e 0x2c145ae404785e2) (w 0x1cdc0d380470efe 0x105c26a84d9000e 0x17ec50b40078342 0x68605a8856808f)) (q (w 0x3e20d3c4070749 0xfb45a24265805a 0xbde47c878885e3 0x21fc269c56d0965) (w 0x198413b44d58a16 0xd6422f44d78c16 0x7642a444d987e2 0x157e06486068a7b)))) (q (q (q (w 0x12ca335c1631155 0x152a39bc1d103b2 0xca42a447558376 0x2c7c21447618666) (w 0x183c16383b28ee7 0xf542bc477f94c6 0x215e19787ba87ab 0x2a22455c425075e)) (q (w 0x165c2eb48f98512 0x16742df491d8b9a 0x2a2654b85e89253 0x5da54bc1b30a95) (w 0x40a09bc175026e 0xb043074b2981c2 0x6cc26b4b3985d2 0x2d86114865096bb))) (q (q (w 0xa7a5b1c02302e9 0x7c0bc4b658bf6 0xc9c197854296cf 0x2dae0da817896d3) (w 0x1e62186c27b0619 0x2db60958223024a 0x176a028c06d00a1 0x151a5b7c5a104be)) (q (w 0x151e0f9817703aa 0x1314290847f14e1 0xdbc00a807894e3 0x11cc085836906ea) (w 0x1a1c34b4079800e 0x2dce15d82bf16e3 0x2dd60fb81f30c99 0x1b925bbc40d0eb9)))))) (q (q (q (w 0x76c32646e584e2 0x2de6114824b049a 0x2dee12882670af1 0x294a5bec5710b79) (w 0xc242a54a538bea 0x1d9a47fc8ff05d2 0x1efa5bfc5ef0bf6 0x954129815b0ba6)) (q (w 0x29762908a5c8f7f 0x164423f852113d1 0x2e060ad84b693d3 0x127231ec6770c79) (w 0x14245c04b838b06 0x2e162f287350e82 0x24825c3c4c50939 0x27a439c4921818e))) (q (w 0x2e26399873d0e6a 0x2d3a5c5c5010291 0x11fc5c34b4f89b6 0x1cd41e38739170f) (w 0x3c78e66 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,235),(4,220453289377796),(8,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(18,1026920227353051177),(24,120960776290437),(27,6912548900),(35,16980476129),(40,7305658333200229924999),(45,901258132033129809413424119852),(53,68725651152941),(60,5192893613644031880426393366282390),(64,22542538678277),(71,310776963134562310),(73,1026940575633997924),(75,572024229395554336),(80,12081062043),(116,1126004372998078611),(136,138554573168781),(137,140204712960173),(138,1148557009375518910),(139,16980517069),(140,17114734737),(153,10773132750418941878293),(154,10773348923201055662084),(155,10773348927599169290244),(158,101167217844357),(161,9408947493957323702462),(164,810742502202318980),(165,1026919682631073957),(166,1026915284316102788),(167,1026919682362613892),(168,1026919682631049348),(178,10847144907794660253702),(182,95668787273862),(185,62128917282833),(189,47833453740054),(194,120960708673616),(203,9445872497403442266260),(205,220455974060076),(208,125908847100037),(211,123709555245204),(213,1787976885586771972),(233,3355828239),(235,140753663099049),(238,17181302951),(242,9076816018191838306482),(250,3689691126247949647876),(281,102266662445202),(305,53881573187643),(306,120959500714117),(309,1144046262788087982),(310,1108009767241474203),(323,1148546560659128482),(325,140204511289525),(329,5839044646),(330,71335183677961894102401192),(336,887298196832829572),(337,896305396087570564),(338,950348591616016516),(339,124804368744580),(347,125358017388676),(361,117661570228358),(362,126457663250566),(372,224306412503116),(374,923326993851793540),(376,995365344221339735),(377,932334193106534532),(379,828759096983265374),(380,986377388634980484),(381,27203708975707365268570116),(382,119860593524899),(390,8523595835),(396,140754468577477),(400,633902378470248625024578281678),(408,38387453479846891496267846),(410,828761848849703060),(411,69826572378191),(427,68726255132717),(435,4685914399718014181426),(446,131956429430928),(447,1071984270166769830),(452,1751949738842415122),(457,69823657410009289765077124),(458,1126021967399051411),(461,995403831692378276),(480,999917878962077846),(483,59244006547491298290204724),(490,441403896880578610),(491,432396696753373211),(494,38387527064138660698177552),(497,120411020026004),(500,999912929481638023),(516,1153060607929024717),(532,4649011904371877331020),(550,76775054650753708889129102),(574,213861857525859),(576,15436906723),(579,37782953708079925550268453),(584,628949711360424914528851345563),(606,68726255394893),(608,55528894308372),(617,67627347927078),(618,572019281996005414),(619,558479892791279660),(620,68725986926624),(632,37480722248671019093557292),(642,1080994217999302828),(643,1135039063399170220),(659,1153061708514320574),(660,633902378211998707191070949538),(665,1080995317645164718),(666,1144046262788145326),(667,1144045712428351662),(670,508950742586228783),(671,17531121683047830522052612),(675,508966136889860137),(685,123709823836368),(686,140752589668560),(687,1787976882365546500),(688,69825297104934),(708,124809335308436),(721,1108007568553853078),(722,15053110685878018850874),(729,1144052860663316666),(740,47833453936662),(751,62129789599789),(754,1153061708313116862),(755,125355601207437),(768,213856219611140),(769,122058542596243),(770,216055242866692),(771,218254266122244),(772,14610325770565971460142),(773,213858904293420),(774,222652312633348),(775,224851335888900),(776,5839044670),(777,141295700902000),(778,34637837885481),(780,120960708673605),(781,6510207046),(783,234199826416320516),(784,3219733),(785,3252501),(787,55528558764037),(793,3318049),(794,3542180229004751282192),(796,3219749),(797,3252517),(798,2662693),(799,3350821),(801,3252519),(803,3350823),(804,216057927548972),(805,213861052039244),(806,217707194990636),(807,216060075294796),(808,222105241501740),(809,224854020571180),(813,108312969494662),(815,76473266007791356970631330),(817,56631425687559),(818,6510116881),(820,3350845),(821,6912925703),(824,5838733319),(826,3252549),(827,3318085),(829,3187015),(831,3252551),(832,11207573545),(833,1144011620587798544),(834,220458121805900),(835,222657145061452),(836,217709342736460),(837,1787978535861379090),(838,1801489334743490578),(839,3320801288466613714948),(840,218259904036963),(841,224307217989731),(842,216060880781411),(843,222108194734179),(845,3318109),(847,6241755204),(850,3318111),(851,139103322169492),(853,1148553161084747938),(854,454917444944371744),(855,3285359),(856,756685010740740136),(857,1026900988382969956),(859,1134987379439861884),(863,1143994578694602878),(866,1080944183911415920),(867,963850593599782998),(870,1035908187637710950),(871,1008886589873487968),(872,810728206269186100),(873,486444288650321940),(874,1031448572636463213),(877,69218973049173059629457468),(880,981902380337037398),(882,68723436593188),(886,123709555359892),(888,463926291520200745),(890,486444289657053225),(891,454900949786730537),(892,4161232934),(894,140754468774069),(896,8634058124478226407589),(898,140754468765877),(900,76776087812551869449273499),(901,5839126535),(902,1080994217999433876),(904,9445872508401713119380),(906,56631627259945),(909,4026966036),(914,139103321964720),(918,53332488618001),(923,56631426015279),(927,120960373522613),(928,1035926876180766772),(929,1787980734951243780),(930,8855473082259450224692),(931,77380144799411771899838671),(932,17181958328),(933,62125158727697),(934,454896551270432809),(938,508950742452011053),(944,62128782958640),(949,1139533865390063764),(953,38085775490320789081276492),(957,309515537338333352333466976260),(958,14610393325660497461292),(959,15089900570890291265540),(963,56631157776466),(964,69827377741886),(965,95118830026900),(966,69825297276990),(967,1148541614803321040),(968,108313439240333),(969,9408812373322977894598),(970,56629546762262),(971,56631157776406),(972,2576113625202888476894500503994372),(973,139103322169540),(974,5838733332),(975,1153061708313116883),(976,8254898198),(977,1013432525396541492),(978,51682885394454),(979,4161183766),(980,140204713017569),(981,69827377725500),(982,1153060609405583580),(983,128655679652002),(984,60480052568134),(985,17114833116),(986,192970331111500),(987,17114833121),(988,140202833838296),(989,69827377872990),(990,3557064724),(991,1010197459141419770583825326102),(992,572017632124526614),(993,120960776331412),(994,69827377872958),(995,140754603188460),(996,1139534415280136325),(997,1053944579265732770),(998,1153060609002873052),(999,140754468831411),(1000,3320765255823988736044),(1001,140202833264782),(1002,55529901023268),(1003,77380587561800835177758882),(1004,139102718148756),(1005,122602056712224),(1006,454892702778163205),(1007,977389431907557510),(1008,56631627382820),(1009,140754468700269),(1010,69825498669118),(1011,77380587521269540660576461),(1012,572019281996005438),(1013,16980590817),(1014,572019281996062790),(1015,563017029805252677),(1016,201766424133708),(1017,33854018585810625662386222),(1018,13221101638),(1019,9445881522749001547998),(1020,9408924973760431661218),(1021,1026941673467609236),(1022,623994323983129723818510745796),(1023,115461875015701),(1024,9408947493956987895987),(1025,4026966052),(1026,120960709066933),(1027,4685909891720273322016),(1028,16980336855),(1029,4161183782),(1030,69827377856604),(1031,5132058759699407531524040141357188),(1032,56627600588807),(1033,62128917282848),(1034,1148555905367113890),(1035,6308945990),(1036,1237024),(1037,62128917299217),(1038,77380587593332631719485585),(1039,8634116660276118233255),(1040,7584096326),(1041,14765482124),(1042,53332488224785),(1043,1044961022798503973),(1044,9408947487359112798355),(1045,27203708975711765798461486),(1046,56628204609558),(1047,138000857333908),(1048,1126021967399051474),(1049,140202498285778),(1050,92370050818182),(1051,1153018270153941102),(1052,69825297104947),(1053,12752191537),(1054,9408965512754617868478),(1055,262151),(1056,8634089648575770771606),(1057,1712198),(1058,3557081110),(1059,118761349423125),(1060,1044961022799282309),(1061,563017031214735452),(1062,3557031941),(1063,55528894308390),(1064,14765162643),(1065,936845491127328910),(1066,68725651243059),(1067,572025878461669447),(1068,122058542530583),(1069,8117513256110117003314),(1070,9371909852130196578344),(1071,1148553160883421371),(1072,72543814246061062355009672),(1073,14765744276),(1074,1108009218291196054),(1075,563017031214342189),(1076,4649007398023202455628),(1077,572024230469419055),(1078,1044961022799618212),(1079,120960775135253),(1080,1044961022799282285),(1081,118761685811348),(1082,120960373129285),(1083,495452589698629654),(1084,9445881512299479711889),(1085,9445872477612233072813),(1086,7583875089),(1087,572024230469492830),(1088,120957890101393),(1089,631419243840446821342454792354),(1090,74357239914028594649227462),(1091,9076811514592278274246),(1092,1153061709118619873),(1093,1062975421308764229),(1094,60480052568102),(1095,4612194980714644938793),(1096,38387490413869084560539692),(1097,56631157776422),(1098,6912925715),(1099,67627347927110),(1100,1153054011462975650),(1101,1153045214162247888),(1102,9445818456959042117839),(1103,563017031214735420),(1104,9076870067985173766183),(1105,118760410349661),(1106,7583858705),(1107,1153050159816654993),(1108,56631627538470),(1109,572025877991931983),(1110,121504558719036),(1111,137451705688242),(1112,14765482132),(1113,1153060609606951141),(1114,1080981565830127687),(1115,56630687973398),(1116,1630288),(1117,9076870067985174544464),(1118,56631426146372),(1119,572025879736934494),(1120,1613904),(1121,9445872500154839007437),(1122,9408911461862038323366),(1123,8892371100950437871782),(1124,17181376575),(1125,62129655119889),(1126,9372026932528314458153),(1127,60480052453414),(1128,572019282331623472),(1129,120957353230469),(1130,56631627399206),(1131,76472675230037009968644176),(1132,8781650092566125265041),(1133,140753663148177),(1134,125359090999464),(1135,792725353370058887),(1136,125357547167876),(1137,9076870068535266418886),(1138,9445881518899099295766),(1139,633902378211967181993612247202),(1140,12819259414),(1141,563009333827960868),(1142,7584096324),(1143,563000534983155732),(1144,31131979875570177766735876),(1145,9445881522749001416894),(1146,1053944579265675409),(1147,26642407428),(1148,140204712976606),(1149,9408843900169905340502),(1150,572019281996062761),(1151,123314603001751481291939888),(1152,17181311039),(1153,76473413554722349352550545),(1154,508967237811044429),(1155,125359091237045),(1156,60480052568105),(1157,1144046262788145329),(1158,1153061705090981983),(1159,936845489248256133),(1160,30829748429675369062522886),(1161,69827176046639),(1162,14429888659),(1163,567488191758975020),(1164,972895727079120967),(1165,815241696668557333),(1166,9335115471763895337054),(1167,1026939476390346884),(1168,5838979091),(1169,507923),(1170,4094124070),(1171,51683154124870),(1172,68726724984891),(1173,999903580948406407),(1174,33853944789827131569438764),(1175,120960776290485),(1176,6375989316),(1177,9335133490564075683985),(1178,17114833111),(1179,563012082607079492),(1180,139102718148789),(1181,9445881516150925017278),(1182,15053047628335000698926),(1183,558497487125069900),(1184,125358017388709),(1185,56631627014151),(1186,16980590828),(1187,56631426072617),(1188,69826370846779),(1189,8523227183),(1190,60480052248614),(1191,27490542338055),(1192,1144034165945630846),(1193,1148557009710989502),(1194,130299712094288),(1195,17181958320),(1196,999917327528108167),(1197,792728651904909447),(1198,56628137549862),(1199,120960709066900),(1200,1243022085933121540),(1201,1613894),(1202,572019282331623504),(1203,572025879736918076),(1204,1747430194417139756),(1205,55531914371117),(1206,4612172457768168833068),(1207,6493934038863087501448),(1208,59380540940324),(1209,27203708975711765798486060),(1210,62129789739056),(1211,13355589729),(1212,8634103167071704154309),(1213,67076786634811),(1214,1824027674583752780),(1215,77380661434359820882550991),(1216,68725651243067),(1217,9408965508355497582782),(1218,17114833132),(1219,1783495277937418316),(1220,1220640),(1221,4888640137219633412650421500125319),(1222,17114734768),(1223,1085481321462112396),(1224,37480832969667857997201457),(1225,1153061154396143742),(1226,1085494518219399313),(1227,563012082606932016),(1228,234198726703366148),(1229,1080987069898653895),(1230,1085496165540438178),(1231,6510329873),(1232,4132331908230449299472),(1233,486444287844851717),(1234,6778568709),(1235,56631426277455),(1236,56629546958889),(1237,12349513891),(1238,3288719382),(1239,12027736550504988786694),(1240,12818202662),(1241,77380661380308928101482672),(1242,59380540940356),(1243,55531578957860),(1244,14462706768234515324934),(1245,9076798001593969721415),(1246,9076798001593969074199),(1247,549493036112404503),(1248,140753663099025),(1249,1080983771162443888),(1250,68726725247067),(1251,9076770979996205965510),(1252,74357498236005667501834374),(1253,120960037585041),(1254,1085481871150817420),(1255,12349513906),(1256,792713258406576263),(1257,110621361574187586971574311),(1258,1144046262788169902),(1259,436893149622231072),(1260,8597155631330105794708),(1261,12148162724),(1262,68726255534157),(1263,130307430326404),(1264,463924644199129120),(1265,56628204453895),(1266,31131979902594524645572612),(1267,56631426162767),(1268,1148550411634647206),(1269,14462814868921438027822),(1270,5172623582532897679568312717508646),(1271,131407076188294),(1272,563012083211083824),(1273,9445872513900143747292),(1274,62128917299232),(1275,508966138030718993),(1276,74357424381469331744276614),(1277,14647174208971610841094),(1278,62129319985231),(1279,9076838537839242788999),(1280,120960977502356),(1281,8892375604550803300525),(1282,62128917299292),(1283,1062977070912282788),(1284,2089213),(1285,6308946002),(1286,572019281391935567),(1287,3468393257657849970692),(1288,120960776290373),(1289,8633932012692201291921),(1290,123709823836308),(1291,140754468831457),(1292,7315521613),(1293,5839142982),(1294,140753663074473),(1295,8117513249521168187526),(1296,990907379091939462),(1297,9445881521099398504670),(1298,1013431976714764369),(1299,9076870068535266394247),(1300,9445881514501254799550),(1301,9445881516150522241214),(1302,8523368657784919343254),(1303,70126147096801536703266948),(1304,125906229469332),(1305,60480052543575),(1306,77380587539285588034494612),(1307,1153061708313141438),(1308,1153061708312993982),(1309,60480052568151),(1310,118761350340756),(1311,9076798002144061571207),(1312,8191327264457945694343),(1313,609138438938087858917432672390),(1314,9076770979996205637767),(1315,1139543212782297220),(1316,11207688214),(1317,74357129229057803783684231),(1318,1053943479687020706),(1319,1130525566757953671),(1320,572025879736934462),(1321,140202833838288),(1322,9445818463007429755049),(1323,8117233976859939176518),(1324,139104999973084),(1325,1153061706366836926),(1326,9445881521099398504638),(1327,1085480221950484616),(1328,77380144848956864620781744),(1329,224855966539780),(1330,1148557009375502556),(1331,13503584177088541343783),(1332,1139534415280095428),(1333,77380661420849021799112919),(1334,51682885287958),(1335,125906632220841),(1336,1148550411634647238),(1337,71939646596776409689276550),(1338,1837528577726980174),(1339,9408924972660920205478),(1340,4685878361574743728172),(1341,161082346160172),(1342,17114603704),(1343,51682885484566),(1344,6308945982),(1345,2535603286540910613948541442342918),(1346,563017029805056045),(1347,712724),(1348,631424986976067842365536960592),(1349,1080990362929848399),(1350,563000534513369133),(1351,131957436235919),(1352,47834259144711),(1353,563003835598651442),(1354,1153060609002799277),(1355,508966136889974829),(1356,633901773896658352168423366828),(1357,17181425713),(1358,631423777755100336306609701014),(1359,59928753053766),(1360,3320801288470640820242),(1361,51682885648403),(1362,572025879535558743),(1363,62129185644621),(1364,5838782483),(1365,9076798001593970114583),(1366,13503584176538181550119),(1367,71939646596776409890603142),(1368,6308945958),(1369,17181942010),(1370,138003474841748),(1371,1153045214430691535),(1372,1080943082923106385),(1373,17180385329),(1374,74357498236005668643004591),(1375,77380587593332632860598448),(1376,56629010014249),(1377,1135039063399309484),(1378,15101255888),(1379,135802035544228),(1380,1153054010859307213),(1381,53332421533776),(1382,62127776063527),(1383,201764276387884),(1384,307043285955912527111399260236),(1385,1801492083522560018),(1386,279808000370424894123485380652),(1387,563017031214809165),(1388,69826371084375),(1389,69826370846742),(1390,38386900045993434027507756),(1391,53332622811168),(1392,30829305680793252013326340),(1393,2140029502323630850052),(1394,1134986279256858705),(1395,247606143699950350403966746630),(1396,1008926177124515936),(1397,3320765255821304053764),(1398,56631627538473),(1399,60480052051990),(1400,60480052076566),(1401,69825901010991),(1402,454892702778335252),(1403,432396697558696012),(1404,140753394712749),(1405,572024230469533775),(1406,2535578532576713813189424635822126),(1407,8560329705974398263431),(1408,1783478785128718412),(1409,5838979122),(1410,5838979125),(1411,9076870067985174806567),(1412,6912606249),(1413,572025878663061566),(1414,1220630),(1415,4612194981816908029993),(1416,69825498636358),(1417,12818505781),(1418,69827377856572),(1419,55528894365737),(1420,810742502202318997),(1421,11879112745),(1422,6912925776),(1423,68726725271643),(1424,1071984270166507591),(1425,432396697558720590),(1426,309519165997544756920166334510),(1427,56631157776425),(1428,104466155225230),(1429,11878604836),(1430,572018181947047958),(1431,120960776290325),(1432,20771459338868439557629750568408170518),(1433,69825901322327),(1434,200664764760108),(1435,68723436593172),(1436,27204041026120539034501124),(1437,712736),(1438,62129319977047),(1439,463926292795170823),(1440,27203708975712865511391276),(1441,572010485164728400),(1442,572019281593335895),(1443,34156176249234388490338350),(1444,126457663250575),(1445,6510190624),(1446,31131979916107522685370389),(1447,1031448572636012581),(1448,12416516149),(1449,4058770141607484596265),(1450,222657547345936),(1451,123709152591959),(1452,1148555359906676951),(1453,4685981960860659916841),(1454,558479892791304238),(1455,68726724976693),(1456,222104771739692),(1457,37935902932997),(1458,139103321915568),(1459,26391030702085),(1460,62129655373895),(1461,59926403948580),(1462,314454301358410541687518576644),(1463,69825297096763),(1464,3763586205431351590988),(1465,3689794720588882346055),(1466,1783487578738401321),(1467,1139536064882180192),(1468,119687714655254476625207310),(1469,441397847418880038),(1470,68726725247027),(1471,141304223744096),(1472,60480052314153),(1473,1130533264413204676),(1474,5192928277476289010463490554888233),(1475,1085497268072390852),(1476,54407786769205916978675764),(1477,76473302878739515617616004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2741805,get4 s2741805 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2741805 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b2143c007050d 0x1c3d741ad800e 0x1ff600387fc8f5f 0x2262420c0071081) (w 0x1c4534899800e 0x239e00388e6914f 0x21e2008c0070021 0x1c3eb4879800e)) (q (w 0x23d600388f48faf 0x6200ac0070029 0x1c4c54019800e 0x25e600389789317) (w 0x1fe24cec0071339 0x1c50947f9800e 0x1f2e00387ca9427 0x293232fc0070cbd))) (q (q (w 0x1c3804a4d800e 0x1e003881e8e03 0x2dea181c30305b1 0x23e439a481f8452) (w 0x27a438348f98e7a 0x47438187170e1e 0x150c2a3851e96f7 0x32416083b2971b)) (q (w 0x25ee2ce897a971f 0x25a25c8c0110da1 0x29e421449698c16 0x2e562b885be9727) (w 0x1d8a5cbc0190d6d 0x15a25ccc5f50be6 0x132453b4b9b8a12 0x2a461118a9094ef)))) (q (q (q (w 0x2e425cec21b1319 0x2e7e00c8b91802a 0x2e8609d84f7093d 0x2e8e3d787cb052d) (w 0x2e9600880190d61 0x1f5c53785ab1531 0x2874100887b0f96 0x15c411d487b96ca)) (q (w 0x4400a8b96943b 0x2a662448ae694df 0x17925b2ca1d0b81 0xa1c14e4b978a12) (w 0x81410881ac974f 0x2ea607081ac840b 0x2eae07c80f300c2 0x2eb6221844b15d1))) (q (q (w 0x29be1b5837114dd 0x15225d2c0151749 0x22c40d64baf8a1e 0x2ece0e881649763) (w 0x3cc5d1c0e11745 0xc7c10c8066976b 0x1ebc5da80ef052e 0x17ec43d431f9746)) (q (w 0x183a5d1c9ab10f7 0x144c2ec4bb5803a 0x2ee60e08150976f 0x11ca5ddc1b90475) (w 0x75a5dec5f706d2 0x13cc5c141d78bfa 0x1a225c1c9f30996 0x267414d4bbf8c86))))) (q (q (q (q (w 0x2f0e01088ec9783 0x7645e2c1bb12d1 0x4f419a831e978f 0xcd629284ba827b) (w 0xa2e0d688150515 0x225a4adc05312b5 0x14040d648978a16 0x2f2e3038b009793)) (q (w 0x92411681390359 0x83c4ad4bcd848a 0x143c0b084b292b7 0x2c962718b248a1f) (w 0x102e1fd840b0031 0x22a5e7cacd15c1 0x17a25e8c18f031a 0x103423845318a62))) (q (q (w 0x14a629488e697a7 0x2e42473c13f158d 0xdfa205c3fb0816 0xafc3f64b918a12) (w 0x2f5e0a9825497ab 0x9545ecc1d1122d 0x13b25eecb0517b7 0xdbc23b4b35966a)) (q (w 0x2f7e07180f088ef 0x245a5f0c273122d 0xb145754be3836e 0x58c5714be5858e) (w 0x2e4615c8b9097cf 0x1f5a53dca7b0269 0x6dc26b4be98402 0xb7a5f6c25f17d7)))) (q (q (q (w 0xb1c43b4bef86c6 0x1ebc14c42c78186 0x2db60948b6c97e3 0xb820efc1df0fad) (w 0xce42394bf386b2 0x44c1434bf58682 0x23ca5fbc5e30227 0x17862d385e1068e)) (q (w 0xa6a479c10d01ad 0x43406c4bf991ea 0x2ff63d7829a97f7 0x1eba3f1c7e30da5) (w 0x2e2c2504bff89f6 0x12c25f4b8b893a 0x300629684ba8097 0x30025f4cbe90535))) (q (q (w 0x30062c881ad000e 0x2542601c4f90ad5 0x6b2602c5210a46 0x39c1f544fb89f6) (w 0x16a420085cc81cf 0x10060a98b9087d7 0x1de25c8c15306fd 0x281a603c12b006e)) (q (w 0x7140774a07898a 0x2f262d58bc8838b 0x105627f84150b8d 0x171e2e385830529) (w 0x2f262e58bc90b9d 0x173a281c5030b9d 0x143456a4c098a02 0xc8e031832295ab)))))) (q (q (q (q (q (w 0x290a605c1250475 0x1de03b807303da 0x25fa0f6c3cb0f91 0x17d444445ed8bda) (w 0x22262fb8abe8f93 0x21ea1e3c5b5078d 0x9645d1487b84b2 0x26ae4d58bcc92ff)) (q (w 0x1da09ec2590279 0x5844ae407783ce 0x287c00589de83cf 0x17342c683a30936) (w 0x92420982450b0e 0x1bf4382495d816e 0x1c1619c84b88dfb 0x172c2e785ab09f5))) (q (q (w 0x287e0dd854489f7 0x41a521cacf0a3d 0x4a411f4abf81c6 0x112c14685308253) (w 0x2e8e1b584728a63 0x2f362fb84f3142d 0x48438b85211189 0x160c2e548c5823a)) (q (w 0x89e113823e981b 0x2e92061c0c30761 0x1f62607c3fd081e 0x23e2608c0af071e) (w 0x173a47cc417083e 0xbc1d24c138826 0xa6c10387d6982b 0x305e104829a8faf)))) (q (q (q (w 0x2ec06a4c1989f6 0x19840ec860a9837 0x2dbc13b8839123a 0x90411f84db09c2) (w 0x20e62da812b0da6 0x17ae2fb85eb0ecd 0x307602f80b501f1 0x10ec60fc0710215)) (q (w 0x42c19d808a9843 0xac42514c2380e2 0x6c42a54c2589fe 0x77c14f4c278372) (w 0x30a62fd81df8532 0xce42614c2b880a 0x1540424c2d93aa 0x11fc0a08848985f))) (q (q (w 0x1f7415687d49863 0x2a9c34447d58262 0x2a9e1d887430706 0x3062619c30f056d) (w 0x104c5ffcc1317fe 0x14261ac5f91833 0x2c843084c3780a6 0x29240628adb0a12)) (q (w 0xe145704a49818a 0x30e6504873c9643 0x29b461dc4010f81 0x2bc3684c3d9622) (w 0x21460578850987f 0x29b41d8827d1641 0x30f2590c0c51502 0x42261ec41f018a))))) (q (q (q (q (w 0xcf419d81ef1752 0x310601e83b49753 0x171a621c0c904aa 0xae416e4c099812) (w 0x4c1028888988b 0xe8c29182d312f2 0x16ac2d484bb097e 0x10142bd85830b0a)) (q (w 0x5416942058992 0xac425f84bb0686 0x16ac2d483a3000e 0x131c23f857b0b0a) (w 0x641504007880a 0xac4623c2fd002a 0xa941d14c49856a 0x5400889790032))) (q (q (w 0xaac59c497985fa 0x182259cc2e105be 0xed43e08743065e 0x312e15c834c8c13) (w 0x172c3888501000d 0xd6c4604007808e 0xe041c186890746 0x3441f683b10e86)) (q (w 0x2944fa8337168a 0xd844604743883e 0x1d0a626c3cd074a 0x19cc15747438152) (w 0x314618082dc989f 0x1f041d881d90f19 0xe3441846098c12 0x2662629c4130b52)))) (q (q (q (w 0x1fd41d14c5582b2 0x17ec2068473069e 0xe041da84170ed6 0x5bc5708a91007a) (w 0x88c0628255074e 0xa6262bcb0504fa 0x2db45954c598bf6 0x316438f829702b2)) (q (w 0x107c3a1860898b3 0x9ec62b825b18b2 0x294582825504f2 0x29c0548223018a) (w 0x104c2fd800698b3 0x2c8401e8b10800f 0x316e20f80c514da 0x81e14b82071755))) (q (q (w 0x317654384a718b1 0x3145368c411641 0x2941d380069643 0x129c5e18c5a9883) (w 0x1ce4620873102de 0x172c0b382049787 0x10142fc84fb179a 0x132461e8731040b)) (q (w 0x1bcc05283a71786 0x31063798c2a9787 0x9e4103c413040d 0x23e44798a810db2) (w 0x23e637980c5014a 0x96c47c8c410e61 0x2a1c2538c5d1786 0x2f0e17e82a291f3))))))) (q (q (q (q (q (q (w 0xa3e14788530f5d 0x30a2620c2850fad 0x1c5c0038c2984b6 0x1e50484130ece) (w 0x2a1c47c80a5074e 0x31762d38ab298b7 0xe9c38b82051851 0x2a1c62d8413014a)) (q (w 0x10bc4bc420591f2 0x288c2f68a6509f2 0x8142d385910f52 0x316c20985eb014a) (w 0x1d9a102c8f9150e 0x17ac10285ed98ba 0x3132102c8f918b6 0x104c22780a5074e))) (q (q (w 0x81454388f90f06 0x74457045eb9412 0xe043b547a99522 0x29961118bd68ed7) (w 0x113c1d3876b1521 0x96c10386ea8ed7 0x1dac570816f11e6 0x2c1412a827903a2)) (q (w 0x129c38b80c50446 0x29c05488f9014a 0x452102c205150e 0x4562f582050512) (w 0x30e2102cba906ed 0x21a08ac11511f2 0x21e15b802d0052 0x160c26181830971)))) (q (q (q (w 0xe0c1d842078af6 0x1df23b5c4230bd7 0xd6c2a5854909ce 0x2a8a273c68916ea) (w 0x554405477d870a 0x74432948f984fa 0x2aa4490877d0f7e 0x13045b68385018e)) (q (w 0x1ef438d81b70446 0x2486064894e8f7f 0x21d23dfc2230f7e 0x21bc1204875814a) (w 0x24f2437c12b0dee 0x1bfc60c493d8ca6 0xadc534494f8bf2 0x2aa605287109547))) (q (q (w 0x1c42445c4db1115 0x88c3a647118826 0x20b6111882c96eb 0x484261834105a5) (w 0x20b25d4c013023a 0x21d437a4bd7818a 0x30a606288f290eb 0x1cf21cdc39b0945)) (q (w 0xe342c74c398dfa 0x316e08f812105fa 0x312262fc1cb1341 0x27ce4f98b830b52) (w 0xe8c37ac2a90de9 0x285c2e5858509b6 0x31862c2839c9707 0x2c662518b190745))))) (q (q (q (q (w 0x2ffa631c42f1445 0xab42474c6585fa 0xa242934c67825a 0xff42078ae88a4f) (w 0x10145ff440f93e6 0x24064808b0493e7 0x46c08f82590485 0x10140188aa297ff)) (q (w 0x31a650487669547 0x239a51cc5091471 0xafc14948e784b2 0x2aa43f14c6b82b6) (w 0x1c6034aa98eda 0x101411a87e3014a 0x31b62d48ab2800f 0x31b44e184ff142d))) (q (q (w 0x1c3c12d8bf09387 0xa4a5f8ca170a02 0xa4e1d3815b116a 0x172c2c28a35032d) (w 0xb3c2614197880a 0x1dd245ac52f02d6 0x2c417988b50526 0x6b45f881970172)) (q (w 0x3034280857b0b56 0x1c9c3878a170b96 0x96c46440b9880a 0x1cf20cbc73d160a) (w 0x161c121429392fe 0x90e12c85cb027e 0x184443b8279172d 0x230c5514a35818a)))) (q (q (q (w 0x230e20285cb0b0a 0x105400a82fd0549 0x29a460881a10b0a 0x11d220ac4051892) (w 0xed2534c3690876 0x28d60628a35082e 0x24325cbc27b0ca1 0x93c3c6490d84f2)) (q (w 0x217444987970f0e 0x1c5438f83a70e56 0x4543838c1897e3 0x2fc65048bf1046a) (w 0x2fc65f887031831 0xf9e08183e70215 0x1bf460cc6f31831 0x13cc6094bf197e2))) (q (q (w 0x82c0d64bf197e2 0x14140df89568417 0x1f1c3d9831d037f 0x1c8c37e811498df) (w 0x1c9c2e5859710fe 0xe9c637885d0e56 0x21d43f14c6f8826 0x136c2c28c3910eb)) (q (w 0x1ecc2e785cb0ee2 0x2a1a61ccc6f0826 0x31c61d18c6f814a 0x9e457c85050632) (w 0x16142e7841f0bb6 0x2fc461c85cb0b2e 0x28e42a245058826 0x136c607895703e2)))))) (q (q (q (q (q (w 0x1cac08987c70f66 0x1baa3e3c6ef0e4e 0x23363c188cd13ee 0x136c28087af0fae) (w 0x317420987170b9e 0x1f1e2828bf10f8e 0x255e43f856f0f0d 0x176c13c87d71571)) (q (w 0x11741f685cb0b2e 0x1f1c20f870f08b6 0x1f1c20f89f517e2 0x104c6208bc893ef) (w 0x28e6387810d0dce 0x165c2a58abb0bb5 0xfb42e785cb09b6 0x2ae620f8361168a))) (q (q (w 0x28e257cc15b09a9 0x1f1c2828bf11572 0x133c2e3450593ee 0x171e25388d109b6) (w 0x2ac22f6c5050bd9 0x2aec2ec47c7965a 0x4543af850b0b8e 0x173c2e585010b2e)) (q (w 0x17b45f885050ec6 0x17b62858af08b8f 0x161443a85c70eb9 0x1bf455984db0e62) (w 0x141438f84131826 0x179c41789448a0b 0x171e05b80f90e1a 0x104c4ab8723022a)))) (q (q (q (w 0x17e4395885d0e4e 0x113c28283a70bde 0x21764db893e905f 0x113c43ac5f90a09) (w 0x27de2f78770936f 0x251251cc2ad11d9 0x1ec2386c4130e1a 0x2bc62868ab9858a)) (q (w 0x2bc43bc89030229 0xd5422e810d0dd6 0x240c39e4af18826 0x217426f812b119a) (w 0x137e20985b5127e 0x137c42ec3831415 0x16d43098a0515e2 0x14142f789b7105e))) (q (q (w 0x264424944df889e 0x283c156812d0c4e 0x201e403845c919b 0x4543ba8a8b1571) (w 0x201c08686e71266 0x1bc41848970900f 0x45439c87750256 0x2b7c08686e71266)) (q (w 0x2332481c9b7105e 0x16d4403890310ba 0x201e4db84df105e 0x2d122e3c4130b8d) (w 0x137c40385b5127e 0x16843058698919b 0x175c1fa81f303ee 0xd5428884590a92))))) (q (q (q (q (w 0x137c41785b5119a 0x1d0c41c4355900e 0x2b6408a87450826 0x26dc26f88070b8e) (w 0xc1c17044df905e 0x137c1aa835f08b2 0x2f5c3b44355900e 0xd542e381150e66)) (q (w 0x1cf21aac82f136e 0x17bc2e38115180e 0xd5441789b7083e 0x107c4fb844f0a0a) (w 0xd56227850506aa 0xeca26fc0a50da5 0x76428d4743870a 0x15bc3c688078bae))) (q (q (w 0x5e40fb8a78905f 0x1e3430788ed0046 0x133a3c6c2e9070a 0x48c25184a508fe) (w 0x152c0bc82a909b6 0xb7241cc1f905c2 0x1e1c15f83811422 0x24e41c08a0a919b)) (q (w 0x104c4668775022a 0xf342da8613083e 0x113c28285f9074e 0x240e05b8114919b) (w 0x133c0d080b7145d 0x3134154839d1206 0x17e422c83ed05c2 0xe9c1e6850506c2)))) (q (q (q (w 0x2c346264903889e 0x240c4108413075a 0x113c1d38355119a 0x23362fc872686ab) (w 0x2952481c2bb154d 0x31c2af49338bf2 0x157e6028568818f 0x27aa4c8cb9104a9)) (q (w 0x28ec454864f03aa 0x181c06387429153 0xb6415682ab1602 0x130a063c2bf0cd6) (w 0xafc51a466b8b06 0x2a4053860e8e87 0x193c0108bf2936f 0x2b840b28641150e))) (q (q (w 0x27ae01e82bf0576 0x1cf44fbc0b70279 0xe0c4f54a118e2e 0x1df41da83b103a2) (w 0xd540b78a8114da 0xc5410249eb818a 0x1f5c04580850bf2 0x14c4ad806d02a6)) (q (w 0x2c1435f825504f2 0x214410c8c1d0446 0x1c5c3758a110826 0x31408689eb083e) (w 0x28241aa844f1676 0xc5612c895c840b 0x29405480a718ad 0x27ae2fc8c1286ab)))))))) (q (q (q (q (q (q (q (w 0x7ac2b4836918c9 0x8242d488890536 0x101427d84050b96 0x1bf2444c5f917e2) (w 0x2bb43834a2f8bee 0x133444486ef0e06 0x29562fb8a169113 0x21d643a8bcd1111)) (q (w 0x2e02444c2bf05b9 0x1c7c2828b7f0a16 0x1d7c3b18205057e 0x1caa545c875040a) (w 0x1c9c3908a0917aa 0x2a9e2fd8a348e43 0x11cc1a789551811 0x1cac4ab850b082e))) (q (q (w 0xafc2fd8721154e 0x21d426787230e4e 0x1ce2390ca8b080a 0x1c3b84aa79552) (w 0x105c2394aa98e7a 0xd3c5538aa912ae 0xe9c15f8a0905be 0x1a4abc405040a)) (q (w 0x1da450487e318b2 0x8141d389570e6a 0x1c84545840510ea 0x2e605c89c2800f) (w 0x5741748bb51715 0xcdc51984b708f2 0x225416f82a90602 0x142c56c82bf1112)))) (q (q (q (w 0x2e650481970172 0x28243bc8c59150d 0x133c00380b90e6a 0x17ec3908a8b10ea) (w 0x2a2c2fd86fd1516 0x2e61c68832800f 0x1d8c3ae8bd518d1 0x8144a7415d840a)) (q (w 0x1c8638b8be8832f 0x101458282790f6e 0x20ce10d89008fc7 0x1bca43ac7411469) (w 0x1c41989f317fe 0x1f8a0cbc5f9032e 0x17543cb47e38bf6 0x31458287e31476))) (q (q (w 0x1c3c5ea87168fc7 0x21ec5ea87389067 0x1f8c50488330526 0x31443b415d82ba) (w 0x1db43b8850b057e 0xd9a0aeca0902ba 0x57400342938752 0x6c4468415d832e)) (q (w 0xd9e01082dc832f 0x1f8e43b824f096d 0x103a121c5fb0485 0x17e410d893314c2) (w 0xa4a207c4cb09e6 0x142c3f187c1095a 0x88c12a8a090ece 0x1d8c10280c5160a))))) (q (q (q (q (w 0x28c2149c205081e 0x814149873118de 0x28d413c87208527 0x10141028b7f160a) (w 0x175443b440f8526 0x31458287218f2e 0x103e15f840f057e 0x101450482430e79)) (q (w 0x1c0ae840f0526 0x314390861082bb 0x574149c2bf0487 0x5743db875e82bb) (w 0xd54543440f840a 0xd544bf873486ab 0x1d7c003840f0ef2 0x241a003c15d040a))) (q (q (w 0x4520aec70d0b0a 0x1c28285f90b8e 0x81418a8114840b 0x240c1da4205800e) (w 0x1e08a8006862b 0xd560038a2f0409 0x103e0d481a509f5 0x1c102840502b9)) (q (w 0x57600380b706aa 0x16342e6849b048d 0xf341cf83a50b0a 0x1c0ae83a70826) (w 0x1bf4003415d98de 0x81615a84a2800f 0x1e0ae85fb000d 0x19520aec1470409)))) (q (q (q (w 0xf2c1df42058c16 0x238a282c38b06ab 0x17f423945c78a46 0x1f8e05486068e43) (w 0x11ba29fc1550a7d 0x6b2419c43107ee 0x23dc12a487b842e 0x88c05380a90a7e)) (q (w 0x15ec2c088ae91c7 0x24ce2be87fc9207 0xb7a1fcc3f908e1 0x163a4a7c0d7137a) (w 0x1bea4abc11f0242 0x10c462949c3800e 0x230e1e588c293e7 0x4ac42781cb02f1))) (q (q (w 0x1d5c46586dc945f 0xce400a82d49463 0xfe621683f89467 0x28d621085110bb9) (w 0x178c19e855106ed 0xffc05c4a3b8bd2 0x139426e8ae68173 0x3a62d580e894c3)) (q (w 0x13e538804f13d1 0x2a2e62484030739 0xec2553c2731815 0x19341e98691137e) (w 0xc3428881d9164a 0x16643dd878910fe 0xeac12949bf89ca 0x1a44328822912f6)))))) (q (q (q (q (q (w 0x1a243438bb714a2 0x26fc21283d114f2 0xeae272830b0b32 0x35a4dfc3ef05d1) (w 0x2dc50a49439286 0xa8c15283be942b 0x2ae62128af69553 0x20e2576c3ed1009)) (q (w 0xd7c4824af186ca 0x16742cd8b2486bf 0x2c0656a8542920b 0x2e7a596c2591355) (w 0x1cba21fc445087e 0x13cc5034b7f800e 0x2e461c589569717 0xe725dac40708dd))) (q (q (w 0xf441d74bd7880e 0xc1c1814be98706 0x2e462d38b908607 0x316a3dac7b5084d) (w 0x101c07c4bf18b5a 0x48408d849e97e7 0x301e127879697ff 0x2e42604c2bd05b1)) (q (w 0xe4417e4b918b26 0x46c27984a29817 0xcb43e84c398242 0xd141a58a9c9883) (w 0x12da1a5c10b0b26 0xb5254ec1630586 0x46c4364c4d8672 0x21b624f85070242)))) (q (q (q (w 0x1b56090811b0da9 0x130c1658c0b101d 0x474009800f002e 0x2554251480f8242) (w 0x1c49b871292ab 0xec418a8573055a 0x46c0cf886c926f 0x222c5c6486d8242)) (q (w 0x131c358878d05c2 0xfc434386c910da 0xed422c82bb0582 0x1e5c1d887070706) (w 0x48408d85390b6a 0x4c00b800f06c2 0x1c4a3c6c9370e06 0x1e36062878d000e))) (q (q (w 0x18fc49281710269 0x19cc33c81cf0c16 0x1b54157854b0a86 0x23b415483070046) (w 0xd8438d87bd036e 0x2940c2463f8906 0x1b564ed86f2830b 0x11641f681850c7e)) (q (w 0x1b1c1b0811b023e 0x4c00b800f0f1a 0xae43fa84a28c7f 0x73c10281fa8feb) (w 0x1374138854b0a86 0x235c28984d6840b 0x1c4c5c88717061a 0x1c6c3de812f040a))))) (q (q (q (q (w 0x241c37942058982 0xe2c0868185040a 0x1acc4fa845907da 0x1e3436383610c7e) (w 0x8160098017001e 0x193c2cb83f11095 0xa242c886c10bd2 0x105c06387070a3e)) (q (w 0x8141998509163e 0xd842a58543039e 0x253a063c5d109ba 0x21a231fc41708a6) (w 0x18fc425856d13ba 0x31c363838b0b26 0x4c00780170ba2 0x150c1028333163e))) (q (q (w 0x18fa063c4dd06c2 0x1b1c383838b0b2a 0x1c5c20f880d0a16 0x4c0078017018e) (w 0x13741b08543040a 0x4c00780170d66 0x2d7c36a40c78e26 0x47c2de83f10fa2)) (q (w 0x138c434463f8236 0x16fc54b863e8dab 0x165c10283610daa 0x3c363838b12ae) (w 0x18fe3898013002e 0xc941998c4912a9 0x128a3c6c1210236 0x21b658f84db1182)))) (q (q (q (w 0x1744090811b0c7e 0xe2c4ab85ad0f1a 0x5c00786c70b26 0x81438980c70026) (w 0x46c436463f86c2 0x73c2a1486d8242 0x18fc43686d50a96 0x1c4c10283610f1a)) (q (w 0xe2c4ab85ad0ba2 0x5c00786c70b26 0x128a31fc0c70026 0x136c03886d59892) (w 0x43408585bd0036 0x4c007801708a6 0x1e3620b81210236 0x1e3422f88470f39))) (q (q (w 0x1e364ab85970b5a 0x150c29584db0da9 0x22dc28487070dab 0x16141c0838d0bd2) (w 0xf3406780c50f1a 0x48408d8013002e 0x31c20b8361089e 0x18fc1028289074e)) (q (w 0xbbc5f8478d8e26 0x142436a486d85ea 0x1b3236ac1210236 0x5c3c68591163a) (w 0x18fc1b08013001e 0x9f459285428c7f 0x1b3428587c504f6 0x1c4c009800f002e))))))) (q (q (q (q (q (q (w 0x1fd4261478d8e2e 0xbd417785350a0e 0x1e342ca89570b66 0x107c21086c70716) (w 0x31c31f87170836 0x3c00b819f0a72 0x48408e811b0026 0x8141b081a90346)) (q (w 0x104c0c280d4818f 0x203c13583c90176 0xd840d185390b2a 0x48408d8c25082e) (w 0x107c363838b018e 0x5c00782050e2e 0x28642a1419f8026 0x31c2da836115a2))) (q (q (w 0x814210841b0906 0x5c0cf86cd0a16 0x67e38b8013001e 0x25220d4cb911385) (w 0x150c5a382f584f6 0x1b3423d850b0a1e 0x1c5c210841b06c2 0x31c0d4819f0d66)) (q (w 0x4c0078017040a 0x9ec13e8b468b67 0x22ea31fc5d90a86 0x48408e863f0a12) (w 0x1acc210841b06c2 0x16544ab8597033e 0x107c363838b0b66 0x3c10281a90e2e)))) (q (q (q (w 0x31e0638013002e 0x27120cfc7a70da1 0x29c571420587de 0x2a9c0ac82710152) (w 0x28bc427880315ea 0x21922d9c2230256 0x313444d478d886a 0xc4423847f5877e)) (q (w 0x222e1fb8470901f 0x276a46bc4071429 0x30a49bc11b023e 0xfcc30683830846) (w 0x30e34d80a9014e 0x227c2e083ab0b7d 0x1c38987170b32 0x2556471864c8757))) (q (q (w 0x2b5a3dfc8f90f7e 0x2a45908add0baa 0x1efc5828a8704fa 0x9c413987170b32) (w 0x1c4c49b86d10756 0x3c00b8013000e 0x2b740e888ce8f7f 0x142c52888bf15ae)) (q (w 0xeac13982710f7e 0x24dc36887170b32 0x5c00780070e26 0x17d43a143ab8026) (w 0x31c37f83ab0e87 0x233e5fa82d28f7f 0x1374381886d0da9 0x142400387130a86))))) (q (q (q (q (w 0x17d420388cf0986 0x1efc3838591074e 0xeac00980c70dfe 0x157236ac11d0242) (w 0x17d436a834f087a 0xeae06386ff0756 0x1b5620183f705f9 0x17d421a85930fe9)) (q (w 0xb2c36a87b88f7f 0x14141c583cb0f7e 0xeac3638593086a 0x1bfc0098017001e) (w 0x15ec41847bf818e 0xae41b585051892 0xaa445282d90036 0xe2c1e58437073a))) (q (q (w 0x1b1c562834f080e 0x4c00b800f0756 0x22ea3fac0c70dfe 0x150c28587070b2a) (w 0x4743fa86b309ba 0x2b144ea834f0242 0x1b1c38b80c70dfe 0x4c00b800f0756)) (q (w 0x4863df85390346 0x1c0a3dfc4831185 0x1c4c2fd87bf0fea 0x1b1c06386ff0242) (w 0x4c00b800f0756 0x48608880f8818f 0x142c0a984c30d99 0x2ec56d82570a12)))) (q (q (q (w 0xa9415182a70792 0x165436643ab818e 0x16f2381c3ab14a2 0x27f43e847bf89c6) (w 0x7442b68267036a 0x13542a4887f0a86 0x5cc0fd42678a16 0x133c32b8a7502de)) (q (w 0x6d424e86490ca6 0x18fc2a1809309b6 0xa9c29c836112ea 0xbb417982a105f2) (w 0x106c366850b018e 0x9f413d80938842 0x2ba231fc5950ba6 0xbe4179863f0796))) (q (q (w 0x2ba231fc0c705da 0xa94150809317ae 0x9ec17682f905e6 0x18fc2e9859504fa) (w 0x1e6c5744093818e 0xbb417982a105f2 0xc2c22c463f8d6e 0x18fc1b0854304ce)) (q (w 0x24c45f887f0b3e 0x31c2ca86cd0a16 0x5cc2108a748127 0x2d8c47b4267933e) (w 0x7ec2f6815b05c2 0x1924329865704ce 0x25d42a181b50c9a 0x141231fc50b06c2)))))) (q (q (q (q (q (w 0x18fc3facae9086e 0xbb417c82f30546 0x9f413d8093018e 0xbcc15187f490db) (w 0x24c06382ed05f2 0x108459285bc8feb 0x116435b85d30836 0x3540c283ed0826)) (q (w 0x174e13e827b06c2 0x5d40fb80230f31 0x93c06080bd02ee 0x120c13d85d30496) (w 0xf2c1d045d391da 0x10dc1e44799814a 0x2ba43cc80d50176 0xa8426386b10ba6))) (q (q (w 0xbe417982a50546 0x174e04980c705da 0x12fc25c81e90a69 0x174c0b384d08f33) (w 0xbcc2e880930f32 0x14e415380c70546 0x60c0c082969177 0x24c3cc827902da)) (q (w 0x31c15182f30ba2 0x60645d8539054e 0x194c32b826703f5 0x25d42a181b50c92) (w 0x14240b787f506c2 0x60426185350392 0xbcc2e8809304f6 0x14e415380c70546)))) (q (q (q (w 0x14e43cc85d309a2 0x31c17982a3054e 0x212a049c0930ba2 0x21b436641818b32) (w 0x16541d540938126 0x105c38141b58d9a 0x99e04986b70f12 0x165c2ed84170755)) (q (w 0x99c3f580930af6 0x105c28581b484cf 0x6d604985db0bb2 0x1acc0918b4712e1) (w 0x1ac412c88e7158e 0x944366816102b6 0x28d420b83ab0b2a 0x16842b880930fca))) (q (q (w 0xbb41338ae9036a 0x6d606382f905e6 0x165426181530ac1 0x1fa42ee86cd0a12) (w 0x24c15182a7036a 0x18fc57441b5818e 0x15b428789490796 0x15c412980bb0782)) (q (w 0x1fa420b82a30bb2 0xbe417982ed0a16 0x24c2ca86cd018e 0x1586280894484cf) (w 0x142426181531015 0x1fa42ee86d10d9a 0xa8c1538417036a 0xeac063809304ce))))) (q (q (q (q (w 0x1afa049c09304ce 0x9d20dac0930892 0x19a44bd85c109ca 0xf642cd8b1f08fa) (w 0xabc43486730cf2 0x2e3435786a284cf 0x99c17284e30856 0x129c19680d50042)) (q (w 0x1ac426782e105be 0x2dc576813d08b2 0xe9c1508539046a 0xf2449a86b70176) (w 0xa9415181b506c2 0x24c35f8593018e 0x200c5a785c284cf 0xeae1118a8d122e))) (q (q (w 0x6143de8be30e35 0x9540e883ab07da 0x99c36882230f4e 0x24d435b87fd06c2) (w 0xbb415082a70a72 0xa8c0da83c90176 0x1afc2c980c7054a 0xa6a133c4830126)) (q (w 0x6a0c6c5f5031a 0x6343588af117f2 0xa243e485af0a72 0x99c57485f50e92) (w 0x31c17c82f305da 0x63604986bf0b26 0x14e40c689350ff9 0x31c17682a1054e)))) (q (q (q (w 0xd520c6c0930d7e 0x31c15282a3036a 0x99e04986bf0b26 0x227c5768917033d) (w 0xa242f485971096 0x152c28481cf06ae 0x2ec15083610a86 0x1adc26e826715d2)) (q (w 0xa9415183c9126a 0x24c35f81b50b26 0x31c17682f905e6 0x3ba049c18d0d66) (w 0x294451418d80c2 0x9cc0978a1c833f 0xfb439f41b590ce 0xa2460d810684cf))) (q (q (w 0x2d1422c86bf082e 0xe841f680eb014a 0x2ba41e68361073a 0x24c37082a50542) (w 0x31c17c82ed05e6 0x1b8415282a116ae 0xbe417682f30126 0x2c7c1d74093818e)) (q (w 0x106422c42ed8706 0x73c4b642f986c2 0xd562a1854b00d6 0x15bc1d943ab8b72) (w 0x35c04780d88b73 0x174e0538604811f 0x25422eec8550e99 0x171a31fc36b06e2))))))))) (q (q (q (q (q (q (q (q (w 0x27641d045c78596 0x1c0e0198c148d47 0x1cfe046833f0109 0x1afa3a4c41d0769) (w 0x14d23f5c0cb019a 0x2bc35f47f5833a 0x2943de873c90ab 0x3122436c0b70246)) (q (w 0xe4c1e283df0682 0xefa44fc5950716 0x22ee2ca84b9068e 0x1faa461c9f50f05) (w 0x21b41c583a10066 0x14e43418564919f 0xd0c1a383c091cf 0x1bac1b688e6926f))) (q (q (w 0xb6448c845892af 0x24dc1ff87009233 0xd3c1b0878311ce 0xaa451e86651232) (w 0x233c35183ed0936 0x21b41c583a1073e 0x233c2038766919f 0x233e436838b073e)) (q (w 0xaa42ca8c450791 0x1a24276820491cf 0x2a413986070d72 0x24663de8803014e) (w 0x4fc4ecc0370e55 0xd6416189190e7a 0x23b417082dd06a2 0xaa424181230f0a)))) (q (q (q (w 0xf2c3b388e70ef2 0x1eb2473c38b119e 0xb7415c83c90c26 0xe5c24d82a911da) (w 0xe2c46783cb0ece 0x255a3d6c8e70b6a 0x110438048e7868e 0x23b43c1470191ce)) (q (w 0xaa4332849b0e02 0xac41e587ad0ece 0x161c0514701919e 0x1162051c39501ca) (w 0x1f4435483590856 0x5e40e581b30ca6 0x1534625439582ea 0x1bac16f80710ab2))) (q (q (w 0x105c08684551326 0x117c1ac88688ab3 0x42a2acc3250ab2 0x1bac22380710f5e) (w 0x1cac10d8559133e 0xffc4a88325072a 0x16f42e1859b0b3a 0x136c0e184f30f0a)) (q (w 0xfb41d381230e2e 0x1d9c380886d12be 0x308a1cac8cf0796 0x1ebc10f89510312) (w 0x43437583ff063e 0xe406b431f8e2e 0x1aa605387e28ab3 0x147436185590f7a))))) (q (q (q (q (w 0xae425a84b103aa 0x116c20b89a70792 0x50409d873d063e 0xfb41c58123027e) (w 0x11e43bc89d90a72 0xe5424e8b870afa 0x1c04436895f0246 0x104446783cb0ece)) (q (w 0xc7e380886d12be 0x1c419c828f0215 0x24cc4a888a70792 0x104c20883ff0bfe) (w 0x5cc22c86eb082e 0xfb418f878306c2 0xe2c38b870112be 0x233c1e5876710da))) (q (q (w 0x16545608778851f 0x514384872b0e7a 0x41413c87af0276 0x254422380710216) (w 0x1bac209841107fe 0x1d9c1c58717021a 0x257c24a88cf0796 0xc7e436828f0932)) (q (w 0x1cac26588130f05 0x48c2ca8779006e 0xfb446783cb0ece 0x21b4147849912be) (w 0x2440fa4395863e 0x204416e80d70042 0xf2439582b901b2 0xd643c184170996)))) (q (q (q (w 0x48c22f881308b6 0xf2c3b384830716 0x12644af83ed119e 0xe5418f886d051e) (w 0x125620b894e83eb 0x13143c188c306c2 0x1c040fa87788e03 0xe2c147831f072a)) (q (w 0x7d646783cb0ece 0x50439e882d0e55 0x7d405d87eb028e 0x1cf453284be851f) (w 0xef405d813f098e 0x11fc46781f50776 0x272218fc28f0ef2 0x96c453404b8096))) (q (q (w 0x104c3f585ff028e 0x1c044af810d0dd6 0x1c5c0258499098a 0xc7c23f87670716) (w 0xef41dd828f0ef2 0x21b446783cb03ea 0x10441ff80108097 0x4341b1894e83eb)) (q (w 0x25bc375428f8716 0xb2c442428f851e 0x101c381431f8b2a 0x1baa1cac3cb0fd6) (w 0xffc4a888f30e7e 0x1e12380c0bb0822 0x6f438047098826 0xe543b385e70296)))))) (q (q (q (q (q (w 0xe9c0124701804e 0xef41dc828e8f5b 0x52c38081bd0e06 0x179c013802f0f5a) (w 0x6f61ca87670e56 0x6f4147c025029d 0x1cac1d383950ece 0xe563f08778837b)) (q (w 0x12c39583a7051d 0x26840868824851f 0x5e451784dd04e2 0x1c241f688eb16ca) (w 0x1cf40a581af12be 0xa3c019802f0f5a 0x12c39587710246 0xe2c01783a08297))) (q (q (w 0x10cc520428f8796 0xfdc05889510d7e 0x53c1ce83a10806 0x2c61e5838b051e) (w 0x10dc38b83930729 0xaa41e587710246 0x52c3b380b10066 0x247a058c04b037a)) (q (w 0x1e620a5c0330716 0x12fa0c3c187043a 0x61c046818b02fe 0x1bac3bc8595188a) (w 0x123c332847908f6 0xc3c3b382a90246 0xf2c15b82eb0636 0x52e01987710296)))) (q (q (q (w 0x21520bfc3950ee1 0x5fc2ca83c505a2 0xcc154838b0246 0x12c058814b0732) (w 0x1ef2019c0330fd6 0x21b41d0414b814a 0x11da019c0330716 0xfbc27741878806)) (q (w 0x1f6c4a7418b93ea 0xf4c22d41bd85ae 0x62c22d428f95a6 0x35c12684b48317) (w 0xf6c22f857905ae 0x1a24147818b14ea 0x278430380090c1e 0x34c0538a108317))) (q (q (w 0x1ab4156818b017a 0x11ec4b8894302fe 0x1d9c1d38123094e 0x2c43b880330796) (w 0x2cb20bfc6bb0096 0x29439e86510392 0x95406982230452 0xa3e1478a928317)) (q (w 0xd442bc85b708bd 0xe5614786890d1a 0xf442bc881f0b49 0x13bc4fa881315a6) (w 0x92c004860f072a 0x2ecc0c580bd11ee 0x62e35d864502de 0xe56046802b1771))))) (q (q (q (q (w 0x6240be8a730aa2 0x2bfc14d8297132a 0x1fc264821b0dd6 0x185c4ba805d0f06) (w 0x23dc0e981d9039a 0x8d4401884d122e 0x11ec3bc8b4b1422 0x35c125827908f2)) (q (w 0x62a02ec1230ee2 0x1ab4156860d02fe 0x2f402e848d091e 0x1d9c1d3812301ae) (w 0x2c4019883f0796 0xa3a02ec04b0ee2 0x7fc28c84ef16f2 0xd8c1b0868900d2))) (q (q (w 0x1ae432c861d06a2 0x123c0de82df0d86 0xe2c1d38123091a 0x23dc1e5876702de) (w 0x5fc3bc85950012 0x20fc02e89230c1a 0x12c3b880b10066 0xae424282dc80d3)) (q (w 0x11e42ca84c9097e 0x62412c839480ff 0x184c1f788ea82fb 0x1a24375817d114e) (w 0xb7c1a7835106c6 0x86c25f82b900fe 0x7544ba87830992 0x9440a98ae10396)))) (q (q (q (w 0x1c5c034857508f2 0xf2c3b3816f0246 0x5fc3bc859511ee 0x20fc02e89230c1a) (w 0x12c3b880b10066 0xb942158ade80bb 0x23dc350805d05c6 0xcc1e58767074e)) (q (w 0xcc4268a108067 0x3e2019c0d70162 0x9cc01587850826 0x284409e880302a2) (w 0xae0d781230e2e 0x2c401980d9014a 0xac5ec40338096 0x294068825304aa))) (q (q (w 0x28443de82231006 0x12c05881230066 0xce13c87a68057 0xa5c05b82011355) (w 0x4e438b87af04b2 0x200c0e88be08097 0x1cf41118b0504aa 0x1c3c281230096)) (q (w 0x12e015875b018a 0x2a402ec2710a7d 0x1ef44018aa7014e 0x1cf4034c22304aa) (w 0x31400387850246 0xfdc500407f8e56 0x264c2a6837e8163 0x16e412a82b902a6))))))) (q (q (q (q (q (q (w 0x2e1c26d85bd16fa 0x1fea09ec5390d06 0x5464798767080e 0xf344a8838d0741) (w 0x23419f837506e6 0xe3448f417d810a 0xdd41b983cd12a2 0x20d401f808906da)) (q (w 0x2502013c5e7004e 0x9c046817d06e6 0x9e2f381510dd6 0x9141f1829104dd) (w 0x15ec2c083cd035a 0x12fc2fe8525180a 0xd3c15c856b0aca 0xac424d82e105ba))) (q (q (w 0x11fc26281450552 0xe941f6813c807f 0x3140038785079a 0x157a09ec4c50eb6) (w 0x4f42fe80b106ea 0x2e1c27a84c50dd6 0x19c5f98766827b 0x13d409e807b11e6)) (q (w 0x5140a3803f170e 0x7c40528153004e 0x5e4543877902ea 0x314091871718d6) (w 0x9e3ad807f0e56 0xe3c35f88b51761 0x254438b83a30afe 0xc8a01fc4070162)))) (q (q (q (w 0xecc15c8799092e 0x100c1d1857f0702 0x2c431f803f05d6 0x11fc0a38145018a) (w 0x2c62ff8992807f 0x2bdc1c18b1f0761 0xc9c2a0835b12da 0xfc15482e105ba)) (q (w 0x8d40a280b1089e 0x31ac3bc874b0dd6 0x26b40f880070f0a 0x1e0c0bc81f7018a) (w 0x1fc54380a5004e 0x1d6c02581230e56 0xfb43fd403f8056 0xfc3b884dd11d6))) (q (q (w 0x1e140918a87014a 0x12c013878300fe 0x9e015875b000e 0xaba015cbdb04a5) (w 0x1104624403f8602 0x96410d81908097 0x2c61ff839e80ff 0x4f60d981b10481)) (q (w 0xf7c19d8311173d 0xdc41b58b9e82a3 0x5fe1b98c0282fb 0xe4c06680cb1551) (w 0xda41b78b9e8317 0x2b242058470837b 0x13745ad41ff913a 0xa3e284883684df))))) (q (q (q (q (w 0x25c2156c3451691 0xb8e27088d10362 0x14fa172c7f11719 0x112435543238452) (w 0xd162cd8a0e8677 0xe3e13d827d12d1 0x2e7a1c9c3610a85 0x7dc2a5439581c6)) (q (w 0x9b613684908767 0x7c43fc8b090e69 0x2a2c5cf43c58de6 0xf0c1f2858e87b7) (w 0x163a04cc0990136 0xe841f0889f013e 0x16541c58099073e 0x16542e3409988fe))) (q (q (w 0x312427a8b868137 0xf861ff8b9e87bf 0xe5c62484410145 0xe8a051c38b0732) (w 0x16642de83ed015e 0xf1c24e873b09b6 0x10ae4148c0087c7 0x8ca23bc00d0131)) (q (w 0x130c2c78535034a 0x28fc16883e5087e 0xbbc2ca838b148a 0x1b441ff803087cb) (w 0xe2c379847707ca 0x10441ce403188fe 0xe2c0188b9f1892 0xc416589c68063)))) (q (q (q (w 0x284a018c5950716 0x17fc295828910be 0xffc2088413173e 0x35412d8185114e) (w 0xd8437980bb0772 0xf2c39887390b2a 0x130c3fa8b188773 0x11fc04488df0626)) (q (w 0x242c583817687cb 0x1b4403683e503e2 0x18c1d180af016a 0x112422c8b9f07da) (w 0xf2420b8441088e 0x1b6415c82a90772 0x1c6441c882111da 0xd8423f85950716))) (q (q (w 0x1ce401883cb0e62 0xd1c224853487cb 0xedc25f84b902ce 0xd1e263847f0b2a) (w 0xf2415c88210e71 0xd1c065838b0b2a 0x30c436883cb0e62 0x131c23f803115fe)) (q (w 0x32c051403187ca 0x129c24183e30147 0x10ac39e809b0a72 0x30c4368838b0b2a) (w 0xc42628ba115fe 0xf8a1a3c6f308fe 0x120c1a380991892 0x1cf404d8539094e)))))) (q (q (q (q (q (w 0x1b441c585950856 0x13145d08aff1862 0x266379847f0062 0x2e7c051c0a308ed) (w 0xa540a484f50942 0x131404d847f0de6 0x3600680990062 0x13dc24e80a31891)) (q (w 0x26c23f86f3001a 0xb72006c031098a 0x54c15c8175104e 0x120c39e8b8914e2) (w 0x131429c847f094e 0xfb401783a28147 0x136c27b880d0292 0xf1c5c384a10e76))) (q (q (w 0x14e423f84a70906 0x252c3264295898a 0x5d417a867f0362 0x54c28482c902ee) (w 0xb8446384b9064e 0x1b4401a82d105ba 0xe9c14a82a9056a 0x11fc2ca84a70716)) (q (w 0x1c64051800d098a 0x2662006c0310132 0x56c12a80810456 0xb0c1e080bb01aa) (w 0xc615482dd0572 0xb4a04cc40d0e61 0x6f2027ca71009e 0x15439f40a387f6)))) (q (q (q (w 0xbcc10c805f052b 0xf2406680cb0772 0x266c1be838b077e 0xc440a886f306ee) (w 0x19045d943478b2a 0x102a1dbc25504a6 0xd1c232838b063e 0xa402c43478622)) (q (w 0x1cfc26183a111be 0x161407580ed040e 0x42450988f50b06 0x1644144885f1476) (w 0x2d1419e833f0e7a 0xddc4cd837d079a 0xd1c39784070e62 0xc440a883ed0de6))) (q (q (w 0x2bc439940eb8e72 0x5e4452854b0912 0x81e39c871903f2 0x3aa1a3c8f50109) (w 0x1cb436c40a38146 0x1cc41f6834f06da 0xc441f080eb0146 0x1b641b683e08147)) (q (w 0xd3c22f8311021a 0x11940ff40eb87da 0x544075873108d2 0x7fe3cf879281d7) (w 0x1d145288abb0a91 0x28cc19e81ff0e7a 0xd3c23483fb173e 0x3ac39c831102a2))))) (q (q (q (q (w 0x104c39d80a30e6a 0x29440dd838e83ff 0x1cf41dcc7ab12ca 0xddc4cd838b0f26) (w 0xc441f6834f03fe 0x28c39a80eb0e72 0xbca0ffc4130e76 0x33412d80ed052a)) (q (w 0x23d450981090196 0x164c42f82890792 0xcfc1c583b90e7a 0xdf41bb899b067a) (w 0x3ac39c81ff08ca 0x5441f6834f0de6 0x1cd4209873b0622 0x1041a340a38146))) (q (q (w 0x1bcc08680cf0db2 0x27407080ed0e62 0xcfc144810b0212 0xffc3988b9f08be) (w 0x5441f6834f080e 0x1cc204ec0a30622 0x27439e8b43080e 0xfb41a780a30e5e)) (q (w 0x28e33189e2813b 0x3ae2208447173d 0x1782076c0cb0da1 0x2fda0a8c5930226) (w 0x5420ffc5ef0b26 0x8a413441518bde 0xbce210893e852b 0x176a04dc4c50135)))) (q (q (q (w 0xcbc16c4311900e 0xcfe21083510bae 0xd1e210835108b1 0x97c2de8bc70f75) (w 0xee62cc87890f56 0xf1e23a809d08e1 0x2561ec80951541 0x15942b585f30a6d)) (q (w 0xf862fc8c1887b3 0x143c1af82f50fa1 0xd7e285847b05c6 0x112406682891255) (w 0x28b21f1c10d0db2 0x252c4d043e585a2 0xdc5848af90362 0x267c1c583e50e6a))) (q (q (w 0x3341e08417061a 0x8641b9808a87f7 0x30dc0a984d50e72 0x267c36c806d00a6) (w 0xf9420b80eb0e6a 0x1c641c580cd0782 0x87c04543fb87f6 0xd3c1b187390db2)) (q (w 0x12415c82df1042 0x17d41e3440b808a 0x87c04643c7886a 0x10d605a8c3e8857) (w 0x2e7a21fc41101d5 0x33407644658806 0x11a60db849281db 0x1cea21fc43f0f85)))))))) (q (q (q (q (q (q (q (w 0x102c16a44778826 0x159407689370782 0x123e398821d0996 0x138c20d81cd1681) (w 0x1d1445f897514a2 0x136c0dd848f0e72 0x1b6423b87ab101a 0xc433283470e32)) (q (w 0xaa400682b50e6a 0x36398809d07da 0x1b64014802d0855 0x1ce41548665056e) (w 0x11dc39985991096 0x1cc41f6809d001a 0xe841c5839f087e 0x1cdc2ec400d8716))) (q (q (w 0x36203800c8053 0xe7a018ca2505b1 0xe2c51e838b001a 0x10d420583fa801b) (w 0x2b1216cc731001a 0xfee16c879b061e 0x1ed20c3c5fd030d 0x22fc42589fd07a2)) (q (w 0xbfc1d381870e72 0xf9439a847b089e 0xfec39d85990e66 0xe2c17582d907b6) (w 0xb66006843505de 0x3416c80cd0869 0xf6e1ff883085b3 0x293c16683fb973e)))) (q (q (q (w 0x10d407580cd0782 0x3616c800d0716 0x1b4216cc3ff17bd 0x1ebc4ad8061185e) (w 0x1c4082810b01be 0x8642bd83db173e 0x2ec15c86d90792 0x36406a82df021a)) (q (w 0xf2c398838b0de6 0x1be4326440b801a 0x79c08588f704f2 0x2c2403880230362) (w 0x1cd45cf815b006e 0xf242bd859507b6 0x35415c86d90176 0x102c38c82df17f6))) (q (q (w 0xf2c398838b05c2 0x1844c7440b801a 0x42c070899d0f5e 0x10fe03883bd020a) (w 0x243c23bc9cd10f5 0x38416686d100be 0x306c08283c901be 0xe2c3798071087e)) (q (w 0x306c082448f801a 0x6b403082d88923 0x1244036806f086a 0x2e7c07183db0b62) (w 0xd3c1c586f3091e 0xd8c36c83610e72 0x341e587310816 0xb6439f8b9e8817))))) (q (q (q (q (w 0x154052821900be 0x3152247c40b01da 0x284a248c2571246 0x124413c810901c2) (w 0x17c16c8b9f00e2 0x1b64247871904b6 0x2ec076801d11e6 0x1cc420580a50de6)) (q (w 0xe52247c00d0796 0xe56085810700e2 0x3e407e809d0111 0x1ebc47a806101de) (w 0x124637983950502 0x29424788f30db2 0x102c00683cb0e62 0xb7c01d808e892f))) (q (q (w 0x1a2225ac3630cca 0xe541a882790fca 0xec05582df0c46 0xfea000c0910002) (w 0x1ce41e4857b087e 0x23c16e88ed0572 0x2d2c25a86d90002 0x102c247849701a2)) (q (w 0xf2c398838b0de6 0x104407c4001801a 0xfee21a808f80c6 0x23d2205c00105a2) (w 0x114042810501c2 0xeec20582d50092 0x18c175800d0de6 0xd7c568440b8002)))) (q (q (q (w 0x1d141b08a51146a 0xd7e3f287350e72 0xd7c1b984770111 0x41408580e104f2) (w 0xbfc37980cd00da 0x10d44e5410580c6 0xf2c398810506bf 0x4160008411001a)) (q (w 0x16541e480cd07f5 0x41c5840b020a 0xfb430c86648003 0xd8c06c80a508be) (w 0x1cc400086d9021a 0x257a000c00d0796 0x222082c2a91312 0x87c031835f00da))) (q (q (w 0x105c4cf86d907da 0x1ce41a7800101d6 0x341e5873106c2 0xee408b873a86bf) (w 0x1cc41b0873906be 0x3ac20b800d0796 0x10d4079435f8002 0x23d21fdc06d01fe)) (q (w 0x14c12d440b9046 0x3e40808435052e 0x102c1fd808501ea 0x11641f680630de6) (w 0x267c36c80eb06be 0xf2c3988001082e 0x10d407c4001801a 0x3ae1e583c6801b)))))) (q (q (q (q (q (w 0x321afc0010e7a 0x1cc4000873d07c6 0x3b4248400d86be 0x1124006806300be) (w 0xd7c39883e3086a 0x43436c80010e7a 0x2a22006c35f0e62 0xad44af43e38512)) (q (w 0x3408282dc87f7 0x10d62f9893a820b 0xf22082c2b90209 0x164c1c581051032) (w 0x1124000873d001a 0x4161f680010e7a 0x119221fc0cd1495 0x2a42e9446587ee))) (q (q (w 0x23d41408b2888ef 0x20341768af6891f 0x1df422980d68923 0x2b412340bf817e) (w 0x12d60a28246892f 0x1c3a26ac0930d89 0x2cc26a44e1818e 0x100c5d240ad815a)) (q (w 0x97c5e244ef87ee 0x15bc2de85198b82 0x2a0455883b103a2 0x15dc5c74535818a) (w 0x235453387b08a6f 0x15062c9878c8a7f 0x15361298bb304a9 0x2a7a2a8c32b05bd)))) (q (q (q (w 0x157e181880d060a 0x1e242b2c1d90f75 0x16de07081088b4b 0x1382063c0c716f5) (w 0x30e427045c7918a 0x149e2f985268ba7 0x3a22edc43d1759 0xe341ed40e98502)) (q (w 0x17862fc84fa87b7 0x22ea1a5c44b0695 0x16540c545e78596 0x185e15d87488317) (w 0x2bc2113c0a7044d 0x16b4631461982de 0x4426a461d8be2 0x38e07180df0c47))) (q (q (w 0x200a31fcb710af1 0x19661398b150372 0x1a6459283f31019 0x2bdc40646638c96) (w 0x166c1e885c08d07 0x2b441a82468d33 0x98412f8252815b 0x1a8603080f484c3)) (q (w 0x203c44d46c58f5e 0x10cc23746d1886e 0x1c3a9446f86d6 0x17ec5e984370df3) (w 0x215a380c6f90796 0xc1c3df4703865a 0xcac19487ba8e13 0x6ec27189728653))))) (q (q (q (q (w 0x1c3e2e085bd04c2 0x12da396c0070e51 0xb723a4c1d103b2 0x2afa01fc2df007e) (w 0x10c444544438886 0x1e3629688148863 0x1f023c9c10d0dd1 0x90c20f8799895e)) (q (w 0x1342264243818a 0xd0c03b81eb05a6 0x17cc4d9407784d6 0x1e7e0a287ae84d7) (w 0x2c523d6c4131009 0xee2275c4eb12d6 0x16923dfc41f07de 0x224401447c3883e))) (q (q (w 0x23d4487402988f6 0xe5403880ed0b6e 0x1b642248289173e 0x43404e841107fe) (w 0x439e86f3001a 0x164c37986aa801b 0x204c39c80010e7a 0x34000873d0892)) (q (w 0x314416f400d820a 0x3b628e86c10c9e 0x1cf400680990f65 0x26639d8b7f0002) (w 0xe5615c868106fd 0xd7e006835f0e61 0xaec4b680bf1671 0x208451c83b30a8e)))) (q (q (q (w 0x26426e820506c2 0x212a05fc35f0e5e 0xf4c5054205868a 0x12f4195820515ee) (w 0x137431389f10a96 0xd7c3978099017e 0x17d412d8878840b 0x25a21a2c6f30657)) (q (w 0xd1439e896716de 0x7e40f981f70db2 0x1cc404c816f040a 0x1c241704205817e) (w 0x20342128af7097a 0x26426e8b1f0b32 0xd14195873c868b 0x5bc37981f90db2))) (q (q (w 0x2fc398835f0e5e 0xe54248432b840a 0x120c0bb84d1155a 0x27c4284853902de) (w 0x1b2426e854b097a 0x152c3b084bd0d0e 0x2fc1028b1f0656 0x1cd426e835f0e5e)) (q (w 0x2d4c4f840bf8132 0xbb4575420589ba 0xbb659f82bf112a 0x1cc42cb85f514d5) (w 0x164c082800d1096 0x26d415582ed0e5e 0x25c4096826f0e7a 0x814286850909ba))))))) (w 0x5fc0bf0132 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,118209580621876),(3,2072663),(4,220453289377796),(6,118209580376116),(8,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(18,1026920227353051177),(19,17047003262),(20,2576168108166914279373718675644460),(21,567487091509133334),(24,8302034753247349620804),(25,12818227222),(27,6912548900),(31,178127595159556),(35,16980476129),(37,1031446924644434117),(39,9408924972111030304974),(40,7305658333200229924999),(45,901258132033129809413424119852),(46,309503447895647244559117860868),(52,562979093231206422),(53,68725651152941),(59,5152341178371220455778609614471367),(60,5192893613644031880426393366282390),(63,8892375578158698905764),(64,22542538678277),(67,8412652158497456267406),(71,13758529681),(73,80273342496881),(74,3505268729207736336405),(75,572024229395554336),(76,12080611380),(77,1085494519158989007),(78,121510062096436),(80,12081062043),(81,56631425908743),(86,8855252404780949119110),(88,120411020476564),(92,2089179),(95,810710062112079913),(97,1002769818758124531896023425045),(99,89618654216292),(113,1080977173958058118),(115,9224371956933029675195),(116,139100771729555),(117,1148541614467481652),(118,38085295888482371839246382),(136,138554573168781),(137,1148557008569884834),(138,139103724535895),(139,16980517069),(140,17114734737),(144,1135039063399301268),(148,238718270792957957),(153,10773132750418941878293),(154,10773348923201055662084),(155,10773348927599169290244),(158,29140346839060),(161,9408947493957323702462),(164,810742502202318980),(165,9999654948),(166,1026915284316102788),(167,1026919682362613892),(168,9408979014206107541666),(174,1062975421308903557),(178,10847144907794660253702),(182,95668787273862),(185,62128917282833),(189,47833453740054),(190,8302016732799110881332),(191,77380587593332631518183569),(192,572025879736918108),(194,120960708116501),(195,132506252411085),(197,8523395679932774629508),(198,95118091780241),(203,4685981960860659458085),(205,220455974060076),(207,118760409899029),(208,125908847100037),(211,123709555245204),(212,17114833059),(213,1787976885586771972),(214,102266259734690),(218,563012082606710829),(222,8892344073304956895284),(223,9445881515601571905740),(226,130303738986644),(233,3355828239),(235,132506252148905),(238,17181302951),(239,1153060607593218210),(242,9076816018191838306482),(243,6912614447),(246,139103322169477),(250,14832746629),(255,77078356178959722744570018),(259,8855247895677857333265),(261,8892168410377017901201),(275,3557064723),(281,102266662445202),(289,572013784035156007),(304,4094124054),(305,53881573187643),(306,120959500714117),(307,115461875736669),(309,9408924972660920287408),(310,76776087812551869449257115),(323,140200551743650),(325,1148517422460141730),(327,1153052908058566781),(329,8523669591),(330,549473243426676762),(336,887298196832829572),(337,896305396087570564),(338,950348591616016516),(339,124804368744580),(342,15436669071),(347,125358017388676),(355,60480052453383),(361,117661570228358),(362,126457663250566),(364,14698053772),(369,572019281996062765),(370,2555863417153749640113457493278761),(372,224306412503116),(376,995365344221339735),(377,38387970002196153164841036),(378,8523726907),(379,828759096983265374),(380,508960090381574231),(381,27203708975707365268570116),(382,119860593524899),(385,6241755206),(390,8523595835),(392,110621398517234025747955790),(394,4169419075903608242180),(396,140754468577477),(399,8523409190731657134287),(400,633902378470248625024578281678),(401,1881766076444584329220),(404,69827377635407),(408,38387453479846891496267846),(410,74357830281905344559308966),(411,69826572378191),(413,1148553161084690594),(415,572024229395554372),(419,69825498677327),(421,1148536116372553878),(426,4612194984565083340852),(427,68726255132717),(431,14429880372),(435,4697792517),(446,131956429430928),(447,1071984270166769830),(452,1751949738842415122),(455,571991791386394668),(457,62129789829217),(461,71335072983983904251068580),(469,37783470270956635056218164),(473,508966136889843753),(475,14462706748440755486726),(476,572025878461775924),(480,999917878962077846),(482,9408924944069992808489),(483,9408852906269715365940),(490,441403896880578610),(491,432396696753373211),(492,596758434119235748101247860910),(493,16779034843),(494,38387527064138660698177552),(495,8892371100950639263949),(496,139104395624500),(497,77078245480477026371338320),(498,8523368657784918950023),(499,120409275154574),(500,999912929481638023),(501,16980476123),(508,9445872500154771898583),(509,1031445275376517253),(512,1044962114592628775),(516,1153060607929024717),(517,990889235673391244),(519,1153060609002799291),(522,77380587539285588571783374),(532,4649011904371877331020),(533,1085481869137510536),(536,140752589643992),(538,1148550411634589886),(543,9076798001593970188423),(545,140202430939286),(550,76775054650753708889129102),(562,1013431426019131444),(564,486444289657118765),(567,8302025743849005637777),(571,216057591799814),(574,213861857525859),(576,15436906723),(579,37782953708079925550268453),(583,797226204553945230),(586,9076766473640080965664),(587,99517749035155),(602,1031423832416952468),(606,68726255394893),(608,55528894308372),(617,67627347927078),(618,131951194325124),(619,558479892791279660),(620,68725986926624),(623,671095724884533289),(624,1966243),(627,119688342123799251673104425),(629,572025878931587117),(631,1013431426019033128),(632,37480722248671019093557292),(637,9445872508950931685538),(641,1153060607593390253),(642,1108009218291196102),(643,1135039063399170220),(647,62129319985199),(652,37783433359454087986708526),(659,17114734799),(660,77380661402831873436385442),(664,1148555360443424943),(665,1080995317645164718),(666,563001636642545716),(667,5838888967),(670,508950742586228783),(671,110621361578704934185582662),(672,140202833797270),(675,508966136889860137),(678,10847144909993683369990),(680,7449731142),(684,2617507847),(685,123709823836368),(686,140752589668560),(687,69827377602630),(688,139105000005805),(690,572025878461538351),(708,124809335308436),(721,1108007568553853078),(722,69827377741871),(729,68726255165481),(731,122058542899342),(732,67625804152854),(739,127558852305022),(740,47833453936662),(745,139103590449315),(749,140202699489376),(750,4612140932571314167849),(751,62129789599789),(752,1139543211641258146),(754,1153061708313116862),(755,70126220951342823417462991),(757,51683154124822),(758,572019281995571222),(768,213856219611140),(769,122058542596243),(770,216055242866692),(771,218254266122244),(772,38387527302855832113430532),(773,213858904293420),(774,222652312633348),(775,224851335888900),(776,5839044670),(777,141295700902000),(778,34637837885481),(779,53332153065494),(780,1080989812233936913),(781,6510207046),(782,1148550411634614491),(783,234199826416320516),(784,3219733),(785,8855419053362740609158),(793,3318049),(794,3542180229004751282192),(796,3219749),(797,3252517),(798,2662693),(799,302088200883787143912926838834),(801,3252519),(803,3350823),(804,216057927548972),(805,213861052039244),(806,217707194990636),(808,222105241501740),(809,224854020571180),(812,69827377405997),(813,108312969494662),(815,9335115471767049961634),(817,2576175538829280073252304631316526),(818,6510116881),(820,3350845),(821,9261373541367915528358),(824,5838733319),(826,3252549),(827,3318085),(829,3187015),(831,3252551),(833,38388006945224446039408716),(834,220458121805900),(835,222657145061452),(836,217709342736460),(837,1787978535861379090),(838,1801489334743490578),(839,3320801288466613714948),(840,218259904036963),(841,224307217989731),(842,216060880781411),(843,222108194734179),(844,68725852823612),(845,3318109),(847,6241755204),(848,120957890150545),(849,1049457474527338644),(850,3318111),(851,139103322169492),(852,218256615055366),(853,1148553161084747938),(854,454917444944371744),(855,3285359),(856,756685010740740136),(857,1026900988382969956),(859,1134987379439861884),(863,1143994578694602878),(866,990896932254859409),(867,963850593599782998),(870,1035908187637710950),(871,1008886589873487968),(872,1153045214162247885),(873,486444288650321940),(874,123709890871459),(877,69218973049173059629457468),(880,981902380337037398),(882,68723436593188),(886,123709555359892),(888,463926291520200745),(890,887268506998317097),(891,454900949786730537),(892,139103657705574),(894,17181941941),(896,139103657795686),(897,69827377619015),(898,74357719601440902302277839),(901,5839126535),(902,1139548160786202772),(903,309521886228221856221944512534),(904,1153060608935755924),(906,56631627259945),(909,4026966036),(912,1085491220154384592),(914,139103321964720),(918,92367298945064),(923,56631426015279),(927,932341889620869256),(928,1035926876180766772),(929,140202832879703),(930,8855473082259450224692),(931,77380144799411771899838671),(932,56629546967087),(933,62125158727697),(934,454896551270432809),(938,508950742452011053),(949,69825095983126),(953,38085775490320789081276492),(957,309515537338333352333466976260),(958,6308945939),(959,15089900570890291265540),(963,56631157776466),(964,69827377741886),(965,95118830026900),(966,9408970012505484394658),(967,1148541614803321040),(968,108313439240333),(969,1134986279256858657),(970,56629546762262),(971,56631157776406),(972,38387195225429858958237718),(973,139103322169540),(974,5838733332),(975,1031429330176352418),(976,8254898198),(977,1013432525396541492),(978,51682885394454),(979,4161183766),(980,2069021205924609869976410664353796),(981,69827377725500),(982,139102650925237),(983,12819202210),(984,60480052568134),(985,17114833116),(986,3542202753600629358668),(987,17114833121),(988,140202833838296),(989,69827377872990),(990,3557064724),(991,4686035998008068988980),(992,572017632124526614),(993,572025878663061551),(994,69827377872958),(995,572018181410177046),(996,140204511772897),(997,102266461036706),(998,1153060609002873052),(999,140754468831411),(1000,3320765255823988736044),(1001,140202833264782),(1002,55528894136325),(1003,9445872497404046229649),(1004,139102718148756),(1006,454892702778163205),(1007,977389431907557510),(1008,56631627382820),(1010,69825498669118),(1011,77380587521269540660576461),(1012,572019281996005438),(1013,1144032512986611838),(1014,572019281996062790),(1015,563017029805252677),(1017,33854018585810625662386222),(1019,9445881522749001547998),(1020,1148550411634221218),(1022,76171182117838041390874820),(1023,115461875015701),(1024,9408947493956987895987),(1025,4026966052),(1026,120960709066933),(1028,16980336855),(1029,4161183782),(1030,69827377856604),(1033,62128917282848),(1034,1148555905367113890),(1035,6308945990),(1036,1237024),(1037,62128917299217),(1038,77380587593332631719485585),(1040,7584096326),(1041,14765482124),(1045,27203708975711765798461486),(1046,56628405936150),(1047,110621398472192531379150926),(1049,123709756735696),(1052,72543998542330374631268369),(1053,12752191537),(1054,9408965512754617868478),(1055,262151),(1056,1013422079700615318),(1057,1712198),(1058,3557081110),(1059,118761349423125),(1060,1044961022799282309),(1061,563017031214735452),(1062,3557031941),(1063,55528894308390),(1064,1802387),(1065,936845491127328910),(1068,122058542530583),(1069,8117513256110117003314),(1070,6308978775),(1072,72543814246061062355009672),(1073,14765744276),(1074,1108009218291196054),(1075,563017031214342189),(1076,4649007398023202455628),(1077,572024230469419055),(1079,8117540225481078906921),(1080,1044961022799282285),(1081,118761685811348),(1082,77380661330740736307159092),(1083,495452589698629654),(1086,7583875089),(1087,572024230469492830),(1088,120957890101393),(1089,631419243840446821342454792354),(1091,9076811514592278274246),(1092,6912925764),(1094,60480052568102),(1095,4612194980714644938793),(1096,38387490413869084560539692),(1097,56631157776422),(1098,6912925715),(1099,572024780225306694),(1100,140753663099042),(1101,1153045214162247888),(1102,9445818456959042117839),(1104,9076870067985173766183),(1105,118760410349661),(1106,7583858705),(1107,140749837713553),(1108,311994743623349231121865490508),(1109,572025877991931983),(1110,121504558719036),(1111,137451705688242),(1112,14765482132),(1113,1153060609606951141),(1114,9076838540037728886919),(1115,56630687973398),(1116,1630288),(1118,56631426146372),(1119,572025879736934494),(1120,1613904),(1123,8892371100950437871782),(1124,17181376575),(1125,62129655119889),(1126,1157564203730337832),(1128,572019282331623472),(1129,120957353230469),(1131,15101255861),(1132,8781650092566125265041),(1133,140753663148177),(1134,125359090999464),(1136,125357547167876),(1137,14646976032443782733845),(1138,9445881518899099295766),(1140,12819259414),(1141,563009333827960868),(1142,7584096324),(1143,563000534983155732),(1144,31131979875570177766735876),(1145,6509740049),(1146,102266460979345),(1147,26642407428),(1148,69822545518633),(1149,9408843900169905340502),(1150,572019281996062761),(1151,123314603001751481291939888),(1152,140749300228149),(1153,16577446075),(1154,4612240023311276949550),(1155,125359091237045),(1156,60480052568105),(1158,1153061699789250623),(1159,936845489248256133),(1160,30829748429675369062522886),(1161,69827176046639),(1162,14429888659),(1163,567488191758975020),(1165,815241696668557333),(1166,9335115471763895337054),(1168,47832111587335),(1169,507923),(1170,4094124070),(1171,51683154124870),(1172,68726724984891),(1174,33853944789827131569438764),(1175,120960776290485),(1176,6375989316),(1177,76171440408285519812329668),(1178,17114833111),(1180,139102718148789),(1182,33854018585804027250196524),(1183,558497487125069900),(1186,16980590828),(1187,56631426072617),(1188,69826370846779),(1190,60480052248614),(1191,9076798001593969147936),(1193,1148557009710989502),(1194,2140061028622279188501),(1196,999917327528108167),(1198,16980050101),(1199,120960709066900),(1200,1243022085933121540),(1201,1613894),(1202,572019282331623504),(1203,572025879736918076),(1204,274751466596843564),(1205,55531914371117),(1206,4612172457768168833068),(1208,59380540940324),(1210,62129789739056),(1211,13355589729),(1212,8412706209390170570900),(1213,68726054076475),(1214,1824027674583752780),(1215,139103321890985),(1216,68725651243067),(1217,9408965508355497582782),(1218,17114833132),(1219,1783495277937418316),(1221,596753900130835802982527934599),(1222,17114734768),(1224,8781695141206177497110),(1226,1085494518219399313),(1227,563012082606932016),(1228,234198726703366148),(1230,132503634845858),(1231,6510329873),(1232,4132331908230449299472),(1233,486444287844851717),(1234,6778568709),(1235,56631426277455),(1236,56629546958889),(1238,3288719382),(1239,12027736550504988786694),(1240,12818202662),(1242,59380540940356),(1243,224853684822022),(1244,14462706768234515324934),(1245,9076798001593969721415),(1246,9076798001593969074199),(1247,15053106167432971141196),(1248,140753663099025),(1249,16980295843),(1250,68726725247067),(1253,120960037585041),(1255,12349513906),(1256,792713258406576263),(1257,110621361574187586971574311),(1258,1144046262788169902),(1259,436893149622231072),(1262,68726255534157),(1263,130307430326404),(1264,463924644199129120),(1266,31131979902594524645572612),(1267,56631426162767),(1268,1148550411634647206),(1269,16980517100),(1270,5172623582532897679568312717508646),(1271,131407076188294),(1273,16980386011),(1274,62128917299232),(1275,12148088994),(1276,74357424381469331744276614),(1277,14647174208971610841094),(1278,62129319985231),(1279,9076838537839242788999),(1281,8892375604550803300525),(1282,62128917299292),(1283,1085497268072390820),(1284,2089213),(1286,572019281391935567),(1287,3468393257657849970692),(1289,855786196131135633),(1291,140754468831457),(1293,5839142982),(1295,508967235126427693),(1296,990907379091939462),(1297,9445881521099398504670),(1299,9076870068535266394247),(1300,9445881514501254799550),(1301,9445881516150522241214),(1303,55528894357545),(1304,8855401004872927723568),(1305,1035947775090065607),(1307,1153061708313141438),(1308,62129185759237),(1313,38085258954455229361668140),(1315,1139543212782297220),(1316,1044962115666501694),(1318,101166882324642),(1319,1130525566757953671),(1320,572025879736934462),(1321,140202833838288),(1322,139104396083425),(1323,8117233976859939176518),(1324,139104999973084),(1325,1153061706366836926),(1326,9445881521099398504638),(1327,1085480221950484616),(1328,2535581007850779731441294495596550),(1329,224855966539780),(1332,1153054010859258063),(1334,51682885287958),(1335,9298172442926566744188),(1336,1148550411634647238),(1339,9408924972108949561510),(1340,4685878361574743728172),(1341,30225285519868054475153412),(1342,17114603704),(1343,51682885484566),(1344,6308945982),(1345,2535603286540910613948541442342918),(1346,563017029805056045),(1347,712724),(1350,563000534513369133),(1351,131957436235919),(1352,47834259169287),(1354,1153060609002799277),(1355,508966136889974829),(1356,18112131077400955559801738128393388038),(1357,17181425713),(1358,7382818823),(1360,3320801288470640820242),(1361,9335079445721628950732),(1362,572025879535558743),(1363,562979093835259945),(1365,9076798001593970114583),(1366,13503584176538181550119),(1367,71939646596776409890603142),(1368,6308945958),(1369,17181942010),(1370,138003474841748),(1371,1153045214430691535),(1372,38386936975519726462230604),(1374,74357498236005668643004591),(1376,56629010014249),(1377,1135039063399309484),(1378,15101255888),(1380,1153054010859307213),(1381,53332421533776),(1382,62127776063527),(1383,201764276387884),(1385,1801492083522560018),(1386,34156250045217882449068076),(1387,563017031214809165),(1388,69826371084375),(1389,69826370846742),(1390,38386900045993434027507756),(1391,53332622811168),(1392,30829305680793252013326340),(1394,1134986279256858705),(1395,247606143699950350403966746630),(1396,1008926177124515936),(1398,118210654806109),(1399,60480052051990),(1401,69825901010991),(1402,454892702778335252),(1403,432396697558696012),(1404,572019281996005417),(1405,572024230469533775),(1406,2535578532576713813189424635822126),(1408,279807093676060184251115978796),(1409,5838979122),(1410,5838979125),(1411,9076870067985174806567),(1412,6912606249),(1413,572025878663061566),(1414,1220630),(1415,4612194981816908029993),(1416,69825498636358),(1417,12818505781),(1418,69827377856572),(1419,55528894365737),(1421,11879112745),(1422,6912925776),(1423,68726725271643),(1424,4685932413567103205380),(1425,432396697558720590),(1426,37783101318059662709833774),(1427,56631157776425),(1429,11878604836),(1431,120960776290325),(1432,20771459338868439557629750568408170518),(1433,69825901322327),(1434,33853944789819433645621292),(1435,68723436593172),(1437,712736),(1438,62129319977047),(1442,572019281593335895),(1443,34156176249234388490338350),(1445,6510190624),(1446,31131979916107522685370389),(1448,12416516149),(1450,222657547345936),(1452,1148555359906676951),(1453,4685981960860659916841),(1454,558479892791304238),(1455,68726724976693),(1456,222104771739692),(1458,563000534983155748),(1459,26391030702085),(1460,62129655373895),(1461,59926403948580),(1462,38385534833790349327089670),(1463,69825297096763),(1465,3689794720588882346055),(1466,55529364168745),(1467,1139536064882180192),(1471,139102583685172),(1472,60480052314153),(1473,633901772974231032501610389545),(1474,5192928277476289010463490554888233),(1475,1085497268072390852),(1477,1139543212379906212),(1479,5839142919),(1481,29017724957491957525372972),(1482,68726724984883),(1483,1819524072674279468),(1484,141304357847136),(1485,9445818460806795624559),(1486,17114734761),(1487,981897982156111924),(1489,9445746397716005118097),(1490,981897982156013608),(1491,9445881484811152228514),(1492,9076870067984973611171),(1493,990887586405974161),(1495,508963388110798895),(1496,990887587077177492),(1497,10847144917140509089798),(1498,123709958062288),(1499,572024230469156911),(1501,490925348289396781),(1502,9335137992517187502287),(1503,162184005533772),(1504,1153054008510202018),(1505,65894058146399393546289284),(1508,9445872502353861918882),(1509,29319956398883712532529156),(1510,139104396026081),(1511,279805279438555332391464910852),(1512,8597119588787312271502),(1514,572019281996062807),(1516,567488191758958631),(1517,4648863266889791799318),(1518,38084373326078362148765718),(1522,31133160660864922755940356),(1523,31131979884579026288918532),(1524,51133398310982),(1525,558479892791279653),(1526,558480992504234021),(1527,6510133265),(1533,6509723665),(1534,140749300924578),(1535,129757943210147),(1538,8892407130847169839230),(1539,463922444504653863),(1540,56630218186820),(1542,140754468757724),(1543,1139532215585407016),(1544,16980312211),(1545,17181941996),(1547,140753663148207),(1549,1237012),(1550,14765138053),(1551,999912929481638033),(1552,1013423728363749521),(1553,7637807827212045525128),(1555,62127776047141),(1556,6510272529),(1557,139103321915554),(1558,5152341178370925285346085134778534),(1561,125358352932996),(1562,16980517026),(1565,574473998380395573308752715798),(1566,1044962115666583639),(1568,28715308972093318854197292),(1569,51682885386247),(1570,1630276),(1571,981897982156251268),(1572,125908712800453),(1574,126457864577158),(1575,1747451636101980164),(1583,4132331908230315040784),(1584,138003475005636),(1587,55531914207237),(1589,6912925737),(1590,17181941979),(1592,120960373522519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2741805 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2582082c57318cd 0x12f4170412d94c6 0xaec30d42058556 0xaae15983a484df) (w 0x183a105c2170415 0x146440642178ce2 0xca416f42ed8b32 0x24f21a2c7030657)) (q (w 0xe561a387ab16de 0x16f20d3c0a5034d 0x12461f88459060a 0x1cba25ec5f91781) (w 0x20ec2a4450d801a 0x14760ad89248a33 0x18ec3038159026d 0x168413d82948c37))) (q (q (w 0xeae1d585c2852b 0x147a1d9c4e50765 0x1a1c36482df057e 0x249228fc41d0832) (w 0x1a1c49486c913a6 0xaec41046278fa2 0x147c22c83ef0c4e 0xecc2a58543039e)) (q (w 0x84543451f86c2 0xfbc344861b11da 0xd84137877d08b2 0x76412b461b8e32) (w 0x2c940f9815512ea 0xea45b983ad12f6 0x9bc30d841905be 0xea61b087190a3e)))) (q (q (q (w 0xea41f884e306a9 0x13c5c2435586c2 0x1cbc20b85270512 0x29c43a043a98be6) (w 0x149c02743ad8572 0x15cc4a387350a3f 0x1ce41d483ad075e 0x1cbc39e871906aa)) (q (w 0x26321aac733001a 0x2fc39c8719078a 0x1cf438c873106aa 0xd5638187f2817f) (w 0x14441d4c3b314f1 0x9bc3f943ad86c2 0x1e2424883ad164e 0x107c3e18aa50f7e))) (q (q (w 0x2fc00085990e5e 0x2dfa05fc7190e62 0x2fc39d400d801a 0x29b2006c731001a) (w 0x106c59240bf8486 0x29e454b8b148487 0x9f419b8491164a 0xd843c487bf04f6)) (q (w 0xeb62cc841f0e72 0x30f21d7cc071125 0xebc00687350992 0x2dfc39d8789075a) (w 0x1cc4000872f083e 0xebe1378730875b 0x65422b81fb0a91 0x12bc086827f0a6a))))) (q (q (q (q (w 0x19143378bb301ae 0x124432586870caa 0x74401e856f0706 0x29b454083b50762) (w 0xebc1d6800d02de 0x2dfc39d8731018a 0x114c59d43c5874e 0x186e39883c50a6b)) (q (w 0x9540e889050755 0xebc38785710f42 0xe9c5bf873b018a 0x186c39883c50832) (w 0x321d5c73106c2 0x1ce41d6873d173a 0x36398850d0756 0x9ae10d84c904d5))) (q (q (w 0x321d5c8750e69 0x1192075c73d01d6 0x11ca1d6c00d0a4e 0x342fe83690872) (w 0x13f412d8ba6875f 0x6f45cf856704d6 0xeac3fc861d0a42 0xebc00685fd0de6)) (q (w 0x1cf4075872f075a 0x10dc390800c81d7 0xe0c1aa426b801a 0x1eec3cb85a505fe) (w 0x105c3d183b1076a 0x2dfc062873b08e6 0x17f429c826b0e5e 0x1cba135c0eb001a)))) (q (q (q (w 0xaa4000838d18e2 0x9ac1a781bd05c2 0x3520dec0eb001a 0xa3c2b3426b8182) (w 0x203412d84db0436 0x1bcc1f0873b1132 0xfb4075800d0bfa 0x32075c1bd013a)) (q (w 0x1e3a04ec09d0f72 0x27604e800d080e 0x3423384610ab9 0x1cf40068a53013a) (w 0x7e4323854c837b 0x2b5c2a486d905d2 0x17942d6850902fa 0xb0415d83830bc6))) (q (q (w 0xed43d283b104f2 0x23941a7800d1502 0xa3e06280eb0e72 0x6b456b81af1725) (w 0x17942d785090a5a 0x113c37982790bc6 0x16440758739001a 0x2ab40d98ace86ab)) (q (w 0x2c942df85430a96 0x95c1298acd0452 0x314472834f06aa 0xeac2538591051e) (w 0x6f423584630e72 0x1cec04e800d01d6 0xd5639e872f16fe 0x1c621d6c2bb05bd)))))) (q (q (q (q (q (w 0xaa424e8619098e 0x1b6439988a508fe 0x2c7c0be884b09b6 0xeb41aa83cf07a2) (w 0x129c2c888e5051e 0xd3c23584630756 0x1cec04e80c5037a 0x1ce4006872f16fe)) (q (w 0xf2c04ec73d01d6 0x3404e83c7001a 0x60c14f409d8e7a 0x81c2ca84b90986) (w 0x1b64284874503e2 0xd3c0be85430a96 0x136c21b880908e6 0x10342fd8047181a))) (q (q (w 0x274006873b16fe 0x198a023c0eb0e72 0xc3417f818390ba 0x144c22784170f46) (w 0xd7c397800d0a22 0x27402380eb0e72 0x81e06287c6837b 0xe8c0be88d91891)) (q (w 0x29436c840707b6 0x131c38c8a870c32 0x130c1bf857b0afe 0x142423f820702a6) (w 0x6f41af872f001a 0x5f60758739013a 0x152c24982d71435 0x13ac1ab81b70ae6)))) (q (q (q (w 0x259c062826112d2 0x3ac39c809d09ba 0x144c023817d0e66 0x1cbc0758739013a) (w 0x1394341417d86be 0x1cbc56e8ad9084a 0x9f43dd81bd8002 0x5f43e28ad704f6)) (q (w 0x3ac39c800d089e 0x5f604e80470b32 0x6f6006844f0379 0x9f413d859915ae) (w 0x1d1439c87bb0f8a 0x11c0be809d01d6 0xae4308872e808f 0x1cba0bec35f008e))) (q (q (w 0x157c3318001124e 0x11c15c800d089e 0x1ce404e85110a26 0x5f42ea827b01d6) (w 0x6f43dd4001813a 0x9f404e80eb0e72 0x43e28ad704f6 0x3ac39c809d0b32)) (q (w 0x2ad455940018132 0x2942068b82801b 0x1c745e6875115ea 0xa142f040478446) (w 0x11c10d829b080a 0x130c26640478df6 0xda45de85690682 0x77425e86e103d6))))) (q (q (q (q (w 0x13e42bd85a90412 0x1f3460684fb081e 0x1bec2028a1714b2 0xc1c3f7409992fe) (w 0x1c38989f6813b 0x9243cf802481d7 0xe9c46b80b70eca 0x2c0c3ac417d8e26)) (q (w 0x273c110827902fa 0x181c273417d8e52 0x1e043a586e8837b 0x1c4c14b899d11ea) (w 0x914124822d0246 0x5f6394817d016e 0xc420eec33d1001 0x131450141eb8b3e))) (q (q (w 0x84c14d420988fe 0x16442d685e2851f 0xd0629b892085ff 0x218a1aac5f70fcd) (w 0x1ebc2db435f87fe 0x21fa1d5c8f50426 0x100c15543ad912e 0xc8e11583228557)) (q (w 0xebe05a80af09a9 0x5d21e2c8f7130d 0x9ec05e80c116da 0xf1e0ad880b105a) (w 0x145c0b081e703b5 0x23da0e9c27d03a6 0x2cdc13f41db909a 0x1a1c5f2866f0152)))) (q (q (q (w 0x15bc1c182c50922 0x2c141d8877d076a 0x88c062825502c2 0xf86138898087b7) (w 0x11c2034c12b00d1 0x7445f5440d880e 0x103e12a825304c2 0xe92230c3ed0bb9)) (q (w 0x118e1f685bb0dea 0x2f9a232c66b0bd1 0x88c3d3825503a2 0x11ae003878088cf) (w 0x40e08383490205 0x1f421a4c5fd1135 0x6e4120447196be 0x2672266c273162a))) (q (q (w 0x3ac0be44e79162 0x1c3a740eb8eb2 0x13e6003875082fb 0x127a27dc2b10a0d) (w 0x42a0e2c78b038a 0x2a417d44fd809a 0x8f40538ae685f7 0xbfe21782fe8a0f)) (q (w 0x10be60e88510125 0x85e05480a7042d 0x23ac36980a508c5 0x21ac3e844638256) (w 0xf9606683e48a1b 0x362230c46110dd 0xfbc1a882e9042e 0x85e22d845d15be))))))) (q (q (q (q (q (q (w 0x145e16584470791 0xdfa012c0250001 0x125a29bc5230596 0x5c412a422f845e) (w 0x159e20c85ea892f 0x32606482c10769 0x26e2238c86708e1 0xc8c12b45ad8c0a)) (q (w 0x14ac51445eb84a6 0x8ec139805c8c37 0x2c61c680b080bb 0x426037828d0211) (w 0x426084818d0515 0x63600c80150c45 0x38c078805f06f5 0x2e3c4cc400b8016))) (q (q (w 0x12ea071c5770456 0x2c9203bc4bf00ee 0x261c186422b8a22 0x88c02e825486f7) (w 0xe3647b87a680bb 0x238c543451194f2 0x31412a81550c9a 0x192c627461d8446)) (q (w 0x9cc5dd85be8c47 0x88c553861c8c4f 0x2a9c4aa871a8c3b 0x2fbc36b46478446) (w 0xe4422080e68c9f 0x61c5348ba481cf 0x31241ce41878862 0x8b414088ae8723)))) (q (q (q (w 0x164c37786aa8503 0x180a335c4490e4e 0x180e14484490196 0xfb405a82b312bd) (w 0x1ac42088c1c8cdf 0x1b5a340c72b0c06 0x1ac4337868102e6 0x19be395866b0c06)) (q (w 0x168a133c2670001 0x1124066810b0092 0x1cac2c9866f0512 0x284c056825a8093) (w 0x22419e85e90b0e 0x17c2db83ab0e7e 0x1bbc47986d700e2 0x1ac405d84450b26))) (q (q (w 0xa241a580cd0c06 0x2e43358ba50a72 0x40a024c72b0092 0x46439340ad81be) (w 0x43422986d70e1e 0x1e8420c841d1676 0x40e50487290f4e 0x1c8c38784350e4d)) (q (w 0x76412a8aef0446 0x16f40dd891703a2 0x96e39582890b82 0x245a222c9ad0a79) (w 0x24142e1854b00d6 0x314081844504b6 0x2824394872706c2 0x106420e84170e56))))) (q (q (q (q (w 0x2632035c0490e3a 0x15ec2c088af133a 0x1bbc20b806b0d56 0x1b5a035c72b0512) (w 0xd841b187270232 0x1ae395806b08b2 0x40e08c899f0dad 0x1e942a682bb177d)) (q (w 0x1c9c0628b3d076a 0x12438e80c90206 0x1ca403583f107de 0x1ac29a872b1412) (w 0x1ca2024c0490e3a 0x112c60f406b9412 0x96e2c283a08207 0x35220cca9b0a91))) (q (q (w 0x142420c45358152 0x10f42fa82890bca 0x106639580490e3e 0x10f420c834f0ab9) (w 0x1cac024871f0bea 0x11cc15f88428833 0x149c21a84ef0e46 0x1cac2fa843d0512)) (q (w 0xf2c38e84190e4e 0x17d40c380490e3e 0x1c9c39580490e3e 0x24944b440498832) (w 0x1e244be8666830f 0x1e2220cc38f04ea 0x2944391443594f2 0x198a29ec7270092)))) (q (q (q (w 0xbd456b842504fa 0x166456c87bb0f8a 0x142c51387228a9b 0x24742bd85830a12) (w 0x206c36b842f128a 0xd8422c83ed0092 0x22c48780588b6f 0x2140228c4c8cc7)) (q (w 0x216156806110a6 0x199e1568c4d0cc5 0xdcc51987af07cd 0x199c022804d0116) (w 0xab4327821f010a 0x199a042c2b90dde 0xab40f8810b009a 0xeb420b864f12ea))) (q (q (w 0x12c42b685d904f2 0x214393850b0572 0xe52042c0490e46 0x106c3f287bb03b2) (w 0xeb653c8048872b 0x6640ea880b04e9 0x19a41d687c50fe6 0x6ec253839505d2)) (q (w 0xd1c2af880d0f56 0x208404282b90092 0xa1425e43958572 0x69639385e1034a) (w 0xb2c1688c0f085e 0xe54394872d0e3a 0xae4042864f0dde 0xfb437781a4872b)))))) (q (q (q (q (q (w 0x1c74168842f0e52 0xae4042864f0e5a 0x1fca0d2c39507da 0x1c7455287c30656) (w 0x307442886b08657 0x25dc19582d1075b 0xfb418181a507de 0x214253864f072a)) (q (w 0x25e2042c2b90092 0x257c1fd82b305b2 0x20d2c1f500be 0x2dc00041f591ae) (w 0xace1b78354816f 0x2e9216cc4490a51 0xfbc22d432b888e 0x224411820a86ab))) (q (q (w 0x2d405786b100da 0x2be03186ef1396 0x82e28989130a91 0x9c411289670a0d) (w 0x2a521cac59910ce 0x6e446843e78bf2 0x214c07e86c4897b 0xb8207ec7af0426)) (q (w 0x2109c09d06b6 0x8d411941398272 0x91612280008467 0x2123c2470001) (w 0x2cc00042498492 0x96612c80008167 0x2116c22d0001 0x514000413f827e)))) (q (q (q (w 0x51e0a38000828b 0x53a0a4c2350291 0x8d4050414f846a 0x14a649c80008143) (w 0x2327c9150001 0x201400046679236 0x19ae48380008cd3 0x2337ca210001)) (q (w 0xa2c00046818dfa 0x1aae4bf80008517 0x2369c95d0001 0x2374000439b8736) (w 0x5760ae80008db3 0x452379caed0001 0x1fc0004115846a 0x8d625a800080ff))) (q (q (w 0x225ac7ad0001 0x8bc00040eb81d6 0x26604c8000845f 0x2104c2090001) (w 0x24bc00041098212 0x614080008deb 0x17643c483330f69 0x23dc06a42818b32)) (q (w 0x1fe458d87528dfb 0x1c6629c86188e13 0x1d5a390c1250481 0x1a9421341d783ae) (w 0x9c43708651079e 0x2b242ae8a8306d2 0x1e240ea84170666 0x1d640d785990f8a))))) (q (q (q (q (w 0x1d6c06080470f5e 0xa2449187a704a2 0x17f437d844f04f2 0x75c12c82230eae) (w 0x1d5c10d85fd0536 0x2d4444c40478e3a 0x5bc3ab85fd0df6 0x10440c641d7808e)) (q (w 0x9ec5b6433387fe 0x8fc05489e48abb 0x202c47c855d04f6 0x30405e815b0446) (w 0x4a605481288e5f 0x2c7c12f89131055 0x1f1458a8afb0a8a 0x1cc62cc8ad70f76))) (q (q (w 0x17ec2048ab70319 0x1cce11682468813 0xe461e5838b0721 0xed22d1c5930b45) (w 0x2bba39aca6d1876 0x1cd239cc15b040e 0x1cee0628a490baa 0x1f1239ecaa50a99)) (q (w 0x291c3cd474194f2 0x311a3a2ca5503da 0x17ec1fc8ab70632 0x7b63cd840503da) (w 0x18be303862f021d 0x1d5a3a5c12516d5 0xc2c27646198c32 0x116410582428ec3)))) (q (q (q (w 0x1eac138880d068e 0x202a121c59906c2 0x29ea22cc1d503b2 0x2a342e1859d09ba) (w 0x19b413f477d8b82 0x11642a4427f8336 0x8b4441466d83e6 0x2d7c09587608f17)) (q (w 0x1d5a3b0c1950dca 0x1bec384478f973a 0x1d5c3c7898d0e3a 0x1e3e0f98bae8e13) (w 0x1fca0b5c16b0669 0x2c443e08703095e 0x9f41f883ef1562 0x31420f8b0b101a))) (q (q (w 0x114c42685108f3f 0x2c82288c421130e 0x3145588b110f32 0x1e860548799883e) (w 0x50a39cc0c50e71 0x2fec00d41438afa 0xf2c2fe846c8afb 0xda4562436f86de)) (q (w 0x13bc1b78ba486d3 0x3521b4c43706d2 0x2ec1b483f7165e 0xc21b4c3cb0716) (w 0x101c018c39d0552 0xf2c1c583c10572 0xda621b836906df 0x2ec1e082b90061)))))))) (q (q (q (q (q (q (q (w 0xf2c1c58437161a 0xe2c277839f09de 0xf2c37640318796 0x21041e043f78716) (w 0x14f413c80d50176 0xda4052843305d6 0xc41c583cb063e 0x11bc36b446d87ee)) (q (w 0x1e6c20282a9114a 0x1c9c018846d0e52 0x28aa018c3cb06d2 0x43c06b43698be2) (w 0x6cc27286331196 0x81c0b289110c8a 0x984149854d0a26 0x8245fe4207818a))) (q (q (w 0x101c05b86d909ce 0x17f444c8b510bfa 0x113c37782070e4e 0x1c7414987230e5a) (w 0x1a0a103c0490062 0x108c2128a790376 0xb04064855f0c22 0x1c74396844f040e)) (q (w 0x1fca103c0490062 0x1eec0c1846d90ba 0xafc15d872d0092 0x11be34c8af68307) (w 0x16642e0830b0306 0x1cb40248207162a 0xc438e82bb089e 0x13be13d80488307)))) (q (q (q (w 0x13bc0c1846f0b49 0x16642e0830b0576 0x1cb40248207162a 0x60e22780310e3a) (w 0x11be024844f1571 0x2fa458a830b102e 0x166410385c10306 0xc438e872d0092)) (q (w 0x1e2434c846e8307 0x2c542e0830b0306 0x1cb40248599040e 0x2ac2018c0310e3a) (w 0xfbc34486431766 0x16642488789168a 0x1cb4018871f083e 0x2a9415f82c108da))) (q (q (w 0x107c2cc84910f86 0xc438f872d0e06 0x124018871f1622 0x10441b980ae8307) (w 0xfbc1f88a78815f 0x81c2888788840f 0x166404b83f1040f 0x16642e0865907de)) (q (w 0xdce02480310e3e 0x9cc2cc8097040d 0x2bc4ca8ba4840f 0x1b5c052835f0e46) (w 0x13b41b180d90052 0x204c406845f0e4e 0x192c3e886b5040e 0x166404b81830e3a))))) (q (q (q (q (w 0xa613980310e3e 0xa2103c41b06a9 0x1241b9820709b2 0xb82014c0310e3e) (w 0x16641ac8373813a 0x11be018871f0092 0x182c4be85650fc9 0xd1c35a86bb125a)) (q (w 0x2e92277c5bb09da 0x9e4192810b0882 0x1e2421a80cd00da 0xfb41f78453075a) (w 0x60c38e80310e3e 0x87c5a882f6875b 0xc438f810d0dae 0x144622c85d8886b))) (q (q (w 0x10d420d87d114f2 0x166405783ad068e 0x1c7c139810d0dae 0x2bec3e840af8062) (w 0xd8410583ef0b76 0x1c7c05787270486 0x11bc13985990062 0xcaa057c0290092)) (q (w 0x2141a642438882 0x1c7c5d2807106da 0x60c38e82430062 0xeb65a882968657) (w 0x7641158727043e 0x114c3dd878904f2 0x2bc58a85c107de 0x1664014810d0dae)))) (q (q (q (w 0xa6018871f0092 0xa52057c6c50759 0x9744ce80af01b6 0xd840c240af8dde) (w 0x1b5c057872701b7 0x8f40c1871d133e 0x1c7c0248271044a 0x121c09a40af8062)) (q (w 0x10844c380950c76 0xfb41f880a9015e 0x89437285c1047a 0xa40ca82711252) (w 0x16640c180310e3e 0x12ac28d40298092 0x1b240cc892512f6 0x261c4be84190d16))) (q (q (w 0xd1c409845f060a 0x1e243f287c51246 0x16642e081bb071e 0x2142ca8aaa812b) (w 0xcac393853d0e1e 0x25408686d7011e 0x1f943c48509082e 0xd1c0dd838f0f8a)) (q (w 0x1c741c5880d0b82 0x1241af85990306 0xa4018871f016e 0x160411a87ae8093) (w 0xb3403a83c90216 0x31243588243019a 0x19a436c802d0636 0xd7c02483ed01f2)))))) (q (q (q (q (q (w 0xe2c37780b70c9e 0xa601481830e3a 0x104c60e404980d6 0xaa433286d700d7) (w 0x1c7c1c580b50746 0xa439484130062 0x267a03ac1830e3a 0x90c4ac4095892a)) (q (w 0x1b6436b82b10fbe 0x23341548291114a 0x14a434084b50da6 0x1c74209838b0dde) (w 0x2be01487290306 0xf243d7857b0ac1 0x284a0ecc38b0216 0x3d4070810116a2))) (q (q (w 0x1b40ec824300c6 0x1c7c04284130dde 0x33401487290062 0xbca0ecc1830e3a) (w 0x267c0b98b4b0836 0x2592166c6d7021a 0x1840e3872309b6 0x42c1e487af0b2a)) (q (w 0x222179c6ef091e 0x90c03185b70626 0x53c26882f3082e 0xb3403681d9091e) (w 0x21442886b1019a 0xe2c377853906c2 0x1c7420980310e3e 0xa439480750306)))) (q (q (q (w 0xc605780490e56 0x1bbc0188c350e4d 0x152a014c0290e52 0x72c26940319536) (w 0x57c4b440499226 0x1d6060826104ae 0x21640580390f4d 0x11a2057c33f0d11)) (q (w 0x101455b414f8376 0x10ec5d1415f8bf6 0x142c26187008307 0x17644ea833902a6) (w 0x9e414284731016 0x2d443e587250876 0x75c3ad8c2b0a72 0xf2c20280070df6))) (q (q (w 0x160c2bd8a0902be 0x17ec55985ab0b2e 0x72e01e887c82bf 0x105455185fb0da1) (w 0x75c1c583cb07f2 0x57c2fd8539000e 0xfe418c818c83b3 0x57c2fd879b0796)) (q (w 0x140c5fe424383b2 0x16ac5a886e10f96 0x90c2e581df13e6 0x13840af85fb000e) (w 0x1c120afc40503b2 0x2d6c23986f9067a 0x1b843ab875b0876 0x140c003875109a2))))) (q (q (q (q (w 0x136c60687b70a02 0x1aac014857b142e 0x172c2d484090796 0x7662fd815f080a) (w 0x1f5c0f880071461 0xf2c0ec87af0536 0x285c26d84e10812 0x17ec20285cb0b52)) (q (w 0x1d14003809883b3 0x2660af85fb03b2 0x14420afc5850fb1 0x2d40d241d984fa) (w 0x77e0b78838834b 0xca428a84250661 0xb362af897c8487 0x198a179c8470b81))) (q (q (w 0x1c44c5856b17a2 0x304300432b86da 0x19645cb4331817a 0xd84018433984fa) (w 0x1c242f786fb0226 0x261426d80990e9e 0x261418e85ef037e 0xc638485390f66)) (q (w 0x44e41e88fb0bd1 0xa20dfc58b0489 0x161c122413f827e 0x10941948a56863b) (w 0x232c26e875c868f 0x1c6a1d6c1f90e32 0x54c0bd42f385e6 0x31425c84bb0572)))) (q (q (q (w 0x97e12f894882f7 0x1026223844115d1 0xa1e2f982870535 0xd1a20ac4e312c9) (w 0xae44d443478576 0xd3c1e583488833 0xd2615484d505c2 0x1cec4068ad91645)) (q (w 0x281c26280c709b6 0x91a063c7070906 0xc9c06386b30b66 0x2a1c17082dd014a) (w 0xaa401484d518d6 0x113c150811f0cb6 0x17f403c40c78d8e 0x292439a8279082e))) (q (q (w 0xa4c06787070992 0x1b1c0d184d5018a 0x1adc18b82ef018e 0xa841a486c7000e) (w 0x1e4529871680f3 0x1e61508317061e 0xe5c36a843908e9 0x13542fe82a114a6)) (q (w 0x86c2658192819f 0xdd415b80c700ae 0xa8408e865b019e 0x1adc26a80790692) (w 0xafc16d40cf8132 0x2ffc2a78aaf0d9a 0xa8408e82a9054e 0xadc1a783490d8e))))))) (q (q (q (q (q (q (w 0x1b32177c4d500f2 0xbbc187c4c51112 0x1b1c15484d5056e 0x1352177c0790692) (w 0x1ada187c2a9061e 0x31e1a48099018e 0x1f1419c8b5501ad 0x15c28480c500f6)) (q (w 0x86c03f81930ad2 0xa8408e865b018e 0xc3c26a85fd089e 0xd2436380990d6e) (w 0xadc17780cf0d7e 0x1bc4012407980f2 0xadc2fc831880ff 0x31e150871309aa))) (q (q (w 0xaa41538c45097d 0x2682067c2a1023a 0x124c3728a2f0376 0x199409586f702f2) (w 0x33c2648029004a 0xaa404984d50b2a 0x1b3c06386b30d8e 0x2ec4fc42ef80f2)) (q (w 0xe2c052839901aa 0x3fc07d83c8861f 0xe2c044830f01e2 0xbac16a831b062e) (w 0xd52044c4d5043a 0x7c30740ff8d32 0x35c06c82e9017a 0x115417b4207840e)))) (q (q (q (w 0xb7417082c3040e 0x164c35f808d031e 0x26d427487e10112 0xc6c23d88bd1866) (w 0x199400d821d056e 0x1b3c35986cd0552 0xf6426a802900f2 0x1994175801b043a)) (q (w 0x68c26a82b71866 0x26d426d80290542 0x1b3415480790d9e 0xbbc366807f0d66) (w 0x1e436782a9018e 0x6a03fc6c70d66 0x16418d86650856 0x13540b782b71866))) (q (q (w 0x22603c86cf0552 0x29dc2648c3d0d7d 0x47416e82bf0e0e 0x135404480290542) (w 0xb4c03c86cf0552 0x1fc1d382b705d6 0x16543cf86c680ff 0x281c2e380cf09b6)) (q (w 0x196c04984d5098a 0x1e4367807f0542 0x31e08c84d48113 0xa8408f865b048d) (w 0x166c542805a819f 0x183c35e82e907de 0xd6406780a70152 0xb7417082bd0586))))) (q (q (q (q (w 0x24c05280890d9a 0x120c03c86cf0552 0xc14170405b80fe 0x9c435f880d09de) (w 0x24c4778273018e 0x1fc332801b0906 0x22603c86cf0552 0x224170845701b1)) (q (w 0x1e603c86cf0552 0x33a044c2590051 0x16e02d8079016e 0x1c4c03cc4f313d5) (w 0x1fc15084d500b6 0x1fe20d893e80b7 0x9e42ec836d1735 0x202446d859705fa))) (q (q (w 0x17e402b817f1566 0x47410d81931386 0x117a02bc4d50236 0x267c35689e100fe) (w 0x1fe23d810d06c6 0x155417e807117a1 0x2acc609829f0b52 0x6c10d85f9022e)) (q (w 0x15c26486cd00fe 0x16c2e986b309aa 0x15e35b80990d9e 0x304c00684db09bd) (w 0x174c35984130d02 0xa426a85f900b6 0x36209800c80ff 0x15e35b805700fd)))) (q (q (q (w 0x1adc02b81a90e2d 0x1adc26a8c3500af 0x15e00b805680ff 0x39a063c23101d1) (w 0x10dc20440cf8b62 0x3a617583de81cf 0xb6208bc5a703fd 0x16c379411d8b26)) (q (w 0x1260e78048823f 0x90a0c7c5130455 0x16d409041a3858a 0x6a623184608243) (w 0xa20ffc20d0051 0x8440144207841e 0x4e609c8028841b 0xa2100c2010051))) (q (q (w 0x86c014420f8432 0x86626580288423 0xa210dc4c70051 0x874014422b8992) (w 0x80e1018028843b 0xa202ac0550051 0x59c014405380a6 0x5a60b4802882cf)) (q (w 0xa209dc13b0051 0x62401441418282 0x6460c880288313 0x5b2014c1930051) (w 0x5bc0a6416d82de 0x5260b78148829b 0x133a0c9c16f09a1 0x5bc02c423182de)))))) (q (q (q (q (q (w 0x5be0b78b5080b3 0x1afa0efc53903bd 0x2c52121c3ed101a 0x168a12cc2730e96) (w 0x1cbc35f42a18892 0x211455380bb0542 0x88c0ad807f0546 0x135410c84c50d9a)) (q (w 0x1afc08f880c8543 0x136c2a984f7023a 0xa8401b81230946 0xa9c10c84c50d9a) (w 0x47603f84d500b6 0xa9c01b81230941 0x5b2150c11d00b6 0x165425f84b903d2))) (q (q (w 0x7a608e82a3054e 0x7a60f482a10d99 0x1afa150c13f0941 0x4ec26d880d050e) (w 0x16c03f84a1093a 0xa1e26a8211054e 0xa1c1f6814b0745 0xa842508123054a)) (q (w 0x7a408e82a700b6 0x12740e18148823b 0x864250414b8942 0x1afc20f83b88387) (w 0x7a42f984d483d3 0x46c15286cf04ce 0x29320f4c05b00fe 0x4e426a80890422)))) (q (q (q (w 0x7a4363811d004a 0x9020f4c6cf0236 0x216a133cb650ffe 0x170c2df83ed0ae2) (w 0x99c09184a309b6 0xa1e10c82a084cf 0x14842e382a30971 0xa8635f82a709aa)) (q (w 0x2c5c37280390ef5 0xe6095884f145e 0x13140ba88f10d99 0x52c13982710472) (w 0x29c01c86b304ce 0x16c26a80d901ae 0x1fc426838b054e 0xade47b868884cf))) (q (q (w 0xadc1a889d705bd 0x35c5a5823901fe 0x3fe098807f01b2 0x1232162c98d0d7d) (w 0x8fc12085750b76 0xb4c052895e85a7 0x3fc02d845f07da 0xadc06b42d980fe)) (q (w 0xfbc16982b78152 0xd4403f84d901fe 0x106c16240ff85b2 0xadc06c42c589aa) (w 0xd4407f845b058a 0x84403f84d905b2 0x47207fc4d504ce 0x3fc35981c30236))))) (q (q (q (q (w 0xa9c02d84d504ce 0x154c0b789c081ff 0x46c0e184a10946 0x16c26a86b3023a) (w 0x3fc086801b054e 0x1304068806884cf 0x5d41ab8c5e80d3 0xade09586e502f2)) (q (w 0x3fc086807f0126 0xce43e242c584ce 0x19344c684590d7e 0x1c6c47b860d04e2) (w 0x6c10f80c1017a 0x4bc09884d5021a 0x99c06a80ff0f7a 0x114c3dd42d380fe))) (q (q (w 0xa8425d87ab0a12 0x135403f822b0b2a 0xf4c34642d9854e 0x16744bd80090b82) (w 0x1b3423d846702c6 0xe9c401812f05b2 0x21140a980a70152 0xb1407f82d301a2)) (q (w 0x12fa004c07f04ce 0x8ac2ca85371786 0xd7c04784670d9a 0x54c004827304e2) (w 0x2a405380d1108a 0x6c16282d3014a 0xa9c26a80ff021a 0x8ac150400980fe)))) (q (q (q (w 0x10dc20640ff89aa 0x1b3c133c3cb0bfa 0x1b1a004c4d50012 0x842150c0091626) (w 0x135414d81f1162e 0x155c25142c58542 0x84410a814b0292 0xb14359829b0293)) (q (w 0x17f4153805b0542 0x236c2be421589aa 0x842169c2a109aa 0x8e414d81f102f2) (w 0x1b3c16982a109aa 0x1ea442242a1842a 0x17740628b0508ce 0x136c0dc84a30d66))) (q (q (w 0x170c091856f0b3a 0x29c1508b650b82 0xa9c02d82d30152 0x1b3c00486c700fe) (w 0x31445b42a1842a 0xf341ce86cd0702 0x1b1c02d84d5009e 0x1aca169c2150012)) (q (w 0xfb429382d3058a 0xa8626a85f30542 0x196432688e30f79 0x1b9415086bf0f86) (w 0x1b3c00486c700fe 0x1e843de42c5842a 0x1b3c15086bf058a 0xb1600486c7042a))))))))) (q (q (q (q (q (q (q (q (w 0x70c35981310f31 0x1afc153805b09aa 0x1b3c00486c70542 0xa6a098c123042a) (w 0x52c25181490aa6 0x48c098812b0d66 0x107c3c48279058a 0x16c26a82a10d7e)) (q (w 0x854367807f054e 0x3fa004c0090d8e 0x240fa40ff8b22 0xbf408e80248263) (w 0xe9c4e0832b0112 0x1afc40684db043e 0x1b3c08f84d50232 0x476004807f0262))) (q (q (w 0x128c12480250111 0x203426d811d03d2 0x23c1ff81190d7e 0x43405b801b0cd2) (w 0xe9c153805b09aa 0x4c4367807f023e 0x2dc12441198012 0x9410ac0890293)) (q (w 0x1afc40684db0946 0x16c26a81e90be6 0x2408f83a7054e 0x7a603f81310d9e) (w 0x104408e83630035 0x7a405b866906be 0x47c02d811908be 0x6e00481310d9e)))) (q (q (q (w 0xa7207fc0ff0d7d 0x1b3c2fe82110112 0x3fc5248c3d04f2 0x1b1c00484d50456) (w 0x1dfc36540ff8036 0xafc454853f0706 0x18940964119912a 0x464599868505d2)) (q (w 0x27744d282df13ce 0x2404982bf112a 0x1fc07f86cd08f6 0x95a08cc01b0d8e) (w 0x56c4848b27121a 0x101c1e6411d818a 0x1354511825b156a 0x47e052801b00b6))) (q (q (w 0x2ea455882a3160d 0x1644543811f082e 0x135408e86cd0a42 0x6c3638119054e) (w 0x11b208ec4d50be6 0x2a945888491065e 0x47e2cc841f0f86 0x108c0ea857515f9)) (q (w 0x2b6c12b8253084a 0x31403f809314fe 0x1b1c08e86bf0e72 0xed2096c1190036) (w 0x1fc04985d51662 0x9f400d86c7018a 0x2c540a789688263 0x53e2cc84e9013a))))) (q (q (q (q (w 0x2b741ab812702f1 0x9ec09887bb029e 0x1afc39c812d04fa 0x1fc0048119023a) (w 0x466359801b0d8e 0xa8c1d18a710485 0x136c250811b054a 0x1b340528b87098a)) (q (w 0x4641438c6b150e 0xa9c004801b0d8e 0x6e03f84d500b6 0x16e0fa83610ec9) (w 0x8c44994119830a 0x111c01283c90b2a 0x7d419984110eca 0xaa415c838b0cd2))) (q (q (w 0x1d6405d82e105be 0x354543875900b6 0xc1c49f405b8f02 0x230455a411b91da) (w 0x224075411d814a 0xafc29a8ae081d7 0x82c3e84127807a 0x16641f8842108a2)) (q (w 0x13d415884a4825b 0x53e33c803e8263 0x7562f2878d0bc5 0x31450d84ad1089) (w 0x77c3b841e98ae6 0x90e020808a8417 0x4561d381150df1 0x1b9411e801f0269)))) (q (q (q (w 0x18e43248271044a 0x6a626e81a88493 0xa1e20882b10749 0x14242ba89b11305) (w 0xa760ad8b81128e 0x86c23f81411091 0xa8615a88728283 0x42a151c447183d)) (q (w 0xa9e1e082a5855a 0x1ef2162c0070ec9 0x9fa169c0230042 0xb6626e81b516be) (w 0xbae1d98a430a85 0x16f2177c675055d 0xbde5c984e30606 0x310217ec05313a1))) (q (q (w 0x17643d887bb0e6e 0xc0e2cc847b1122 0xcea187c93502f9 0xcea18bc5930dfe) (w 0x4c02b43198b26 0x277a02bc319001e 0x104c00684f304ca 0xcd2006c0a51826)) (q (w 0x253218dc22b02ce 0x10cc3a3432b82b6 0x13dc106856a865f 0x7fc0d6420d8432) (w 0x179414d85af0a5a 0x31ac3bb43358bc6 0x4761a7811c8677 0xbfe30d82ff0319)))))) (q (q (q (q (q (w 0x10f4239811d0bc5 0x4762c882ff0806 0x6a17fc5870f91 0x4600c80150022) (w 0xf2c3688431113a 0xe0c0948a0e802b 0x281a00cc7870aee 0xa6a1a4c13b09ee)) (q (w 0x9e433343558422 0x4ec24f43578536 0x6cc3aa43758a02 0x293c4f783be8733) (w 0x164c2f185e50b0a 0xd2c2218010873b 0xf4e1e983d4877f 0x421eac5871305))) (q (q (w 0x58c3ca43d980e2 0xa9614482a487bf 0xa5c0ff82010515 0x23b2204c0890512) (w 0x16ec580440d85a6 0x34a211c3ef07e2 0x40c00840d383b6 0x76e23c88708207)) (q (w 0x279456a81e70a89 0x8ec05482730b76 0x88c3de82270dca 0x2cdc1398a7a844f) (w 0x2792215c71b0f7a 0x137416c8b5f1246 0xc4c1bb44318446 0x184046873f038e)))) (q (q (q (w 0x10341b08bce811b 0xdde23f817a8627 0x5a402980cd00a1 0x73c0fd405185a2) (w 0x13744cb81b50a86 0x19d432e82e1055e 0x73e1b086890d0e 0x2f62160c2c110f9)) (q (w 0x15bc22985c1150a 0x2b845488c4301ae 0x2a4053884503a2 0x1bc10181ee886b) (w 0x59e2968167051a 0x245a0f7c16f14f9 0x7cc4ba42038732 0x2cc4698246851b))) (q (q (w 0x48c595829a8167 0x75221cc2470512 0x2c243bb41d58512 0x79611681e48883) (w 0xb7c2a481930801 0x7e41b2871902ee 0x79c0d8818683f3 0x56c584803713da)) (q (w 0xcc431b8136830f 0x151c17540818102 0x5c60b8880285d7 0xc2448283850c7d) (w 0x266413781550646 0xecc4cb854b16ce 0x2a1c1a0817705c2 0xc8e062856706c2))))) (q (q (q (q (w 0x95c12a822904fd 0xd961118aa68453 0xe162e081bb0b79 0x62200c6fd0c99) (w 0xa2451b401984de 0xf0c05d80328887 0xce1c58593073a 0xe7615c88190b45)) (q (w 0xf0e029805509a9 0x15407880df0011 0x297c208806300a6 0x18c17e4009843a) (w 0x18e0d280110036 0x36430f839d06cd 0x4c00d40f181ae 0xc82007c017001e))) (q (q (w 0x2cdc21140138bde 0x13f416a40178e36 0x17c39f41a5855a 0xb5402682a480bf) (w 0x2d403280f8809b 0x2e426a818d00cb 0xf2419980cb019a 0x1362c9838b009a)) (q (w 0x163c1e4809f0465 0x1fdc24082830686 0x169c0a885ef12a6 0x27e007838b0b26) (w 0x17e10783c300bd 0x1fc05d88f30dd2 0x10fc14486030696 0x27c1c585930eca)))) (q (q (q (w 0xfbc0e7407f809a 0x80c401877d07e2 0x174447987a7088a 0x54620683610446) (w 0xc940a880bb0695 0x2a3432641518512 0x29c1f6860707c2 0xb643ae842b07f6)) (q (w 0x1e9c42281d102c6 0x135405d801d016a 0x5443af86030696 0x1fc1118289087e) (w 0x1341c585930ba2 0x23cc02f86e680ff 0x10fc1a584d50176 0x1fc3b186030512))) (q (q (w 0x136026838b0b26 0x1341e585f50065 0xc4a019c00f0812 0x136491880b010a) (w 0x11645218b6905bd 0xd8426e8b5f0a86 0x9e40a9846480bf 0xf2405d87a7108a)) (q (w 0xe2c2c9852b0596 0x30447981fa80ff 0x80c12485070cae 0x13742848549039a) (w 0x17441f185e909ca 0x13413c83610446 0x63403280fe82a3 0x27fc19980b90c06))))))) (q (q (q (q (q (q (w 0xcc1c5859300fe 0x5a4168878a81ff 0x19bc09c8245037e 0xe2c0a480b70666) (w 0x2d620a4c00f0112 0x2dc0a4831d0a56 0xc6407f80890066 0x23dc4224033801e)) (q (w 0x52605a83fa81ff 0x58e0ca892d16bd 0x164c41689bd0539 0x6fe3b2875f0b4e) (w 0x2082009c09f0025 0x1ddc3c0882d137a 0xe2c2c981bf0026 0xfb41f040138066))) (q (q (w 0x1e9c06a827f030a 0xae433683c90176 0x164c2e8882106c2 0x27e01983650716) (w 0x279435c876107c1 0x5dc05e88f703ce 0x27c3ba815b105a 0xcc11183650252)) (q (w 0xf241a581a4813f 0x20b456080bb04f2 0x164c009809f0ebe 0x1352009c0330716) (w 0x27fc008860300ca 0x164c03f83330172 0xc62009c0130716 0x3c2009c013001e)))) (q (q (q (w 0x7744874065907e 0x3ec0a388f5048e 0x424049833301c2 0x2dc06680cb0232) (w 0xae437483c900b6 0x164c3c088210e32 0x9408b82890716 0x15c0078033074e)) (q (w 0x111413f40578026 0x245c4c0827e80b7 0x841f685eb088a 0x2ec05b80d512be) (w 0xecc15c82a90792 0x17441b0882111da 0x1fe019838b0b26 0x243c123833d07a9))) (q (q (w 0x33407d801b028e 0x3841df818d11ea 0xa2432780b9011e 0x43437380b70212) (w 0xe9c012807f00ca 0x3c009803300ae 0xc3c02bc00f0632 0x196009806480ff)) (q (w 0x2ac1a78005135d 0xfb400e890f030e 0x19ec06a842f0126 0x33419288f50c42) (w 0x3ec316862b0176 0x43c1df818d01c2 0xa2432780b90212 0xe9c05b8065011e))))) (q (q (q (q (w 0xc5c3b183ad0dbe 0x1fc2c987650066 0x1600780570026 0xb7415481a701a9) (w 0xae42a080bb0796 0x11242c980050a0a 0x4e624895e800b 0xce3de8beb0e35)) (q (w 0x15e52f83d90115 0x15c032c36d0021 0x146203fc21d14be 0x132045c2790baa) (w 0x24e17a827b0a16 0x8fa04fc5130519 0x19f2055c23d17da 0x12a078c2c908ee))) (q (q (w 0xbc046404b888e 0xbf406f83c30036 0x81c0ce8bab01ea 0x42017c00f00c2) (w 0x42046c36b06e2 0x17dc21b8ac9177a 0xfe4197801081eb 0xd3207dc5f70566)) (q (w 0xdf4223810b0776 0x1f5c00881e103c6 0x173c14284ff0536 0x4260078c6d1792) (w 0x1c6c59b82730fa1 0x4661398720822f 0x61e15e82c305f5 0x6a0c6c2850535)))) (q (q (q (w 0x18a0cec3af07f6 0xf0c01787af1846 0x3c4288809041e 0x6c132895e805f) (w 0x8c1574063875e 0x27fc0a0801a834b 0x27fa0d3c38b0b2a 0x2a411f41bf8b2a)) (q (w 0xde20d2c2af034a 0x71c098833d00c2 0x13dc09d820d0ac6 0xe42098c2190422) (w 0x420eec42d0866 0xfac32f8583157a 0x78600785950b9a 0x420f1c8510035))) (q (q (w 0x19320fdc41107fe 0x102a103c27104e6 0x123c04180710666 0xf416f4083801e) (w 0x71e09d81c6841b 0x1eba0d6c00f0359 0x3c40a421d801e 0x99600788988467)) (q (w 0x2672141c00f114d 0x3c5264285801e 0xa2e007828a851b 0x178214ec00f1761) (w 0x3c61a42a5801e 0x62e007818a855b 0xeaa159c00f09cd 0x3c07e42cb801e)))))) (q (q (q (q (q (w 0xb46007833481fb 0x3ea007c00f03a9 0x3ee1e5840503ba 0xa620eac3511811) (w 0x9c45924299843a 0xa7c0ff829885ab 0x55c024817683ff 0x2f45ed89228093)) (q (w 0x2d605a82a082af 0x9b20bbc4030021 0xfc4286426d8142 0xa662cc841f07de) (w 0x1e74174870b136d 0x3141b084530c2e 0x16442fa82d08543 0x26dc30b82e885a3))) (q (q (w 0x326062871b0192 0xb66062822317b9 0x220410e42fb84e6 0xc3e1cc84d685fb) (w 0xf9c152821d182d 0xb455a870c854b 0xaca016c0f90282 0xc4e4c6852703f6)) (q (w 0x108423882d50e35 0x2bcc1b084150836 0xb7a16ac8bf0b32 0xd8420a841b030e) (w 0x216216ac2d5117e 0x107c05f4317951e 0xc661448368817f 0x13ea084c4130211)))) (q (q (q (w 0x9b4250849f038a 0x1ddc2ca821b08fe 0x1dba084c38b0212 0xf3405281090e22) (w 0x200c0918223047a 0xc761c587d88213 0xaa418e88ed0f01 0x2aca18ec0a510e6)) (q (w 0x57e052875902be 0xc741cf84130ec9 0x4240af838b014a 0x1dd2084c223047a) (w 0x28407940db81b6 0x11fc24f85c50b1e 0x104c06d85950436 0x2861c585ff014a))) (q (q (w 0x57e0258851034d 0x86c23f84130942 0x2862ff80a10ebe 0xd8418ec4130309) (w 0x17fc050876d0eba 0x200c0918223047a 0x15fc0b480768143 0x11fc60887d90d8e)) (q (w 0x1d4c27c821b0282 0x2942ff80a1079a 0x36a03bc223047a 0x88c11e8779115a) (w 0xe5c08880f68143 0x11fc13684a1093e 0x36e1c585950436 0x48c06d80a10ebd))))) (q (q (q (q (w 0x88c11e80a51006 0x29ea06dc3cd0b6a 0x13432c80f784fa 0x1db43b8875d0126) (w 0x200c00f80db0223 0x179a06dc223047a 0x2840b4c21b08fe 0x23b43ab40a18716)) (q (w 0x48c36d82a90142 0x88c11e80a51006 0x1d7c1c581688143 0x2c462480a10e9e) (w 0x88c11e80a50db6 0x424401812301b6 0x1dc084811100ee 0x88c401823d003e))) (q (q (w 0x1e14178876480ef 0xe04179839f0f02 0x2b8401e8a910b72 0x2c141e6825503a2) (w 0x1dc1d38115018a 0x294401801f0906 0x286111823d014e 0x1dc3b887990eb9)) (q (w 0x88c11e8803003e 0x83412a40778142 0x9f432688f70c0e 0x88c0498361009a) (w 0x4263c0878501b7 0xe8c01688e101f1 0x1dd4088c413005b 0x4443bc4169814a)))) (q (q (q (w 0x200c00f816901b6 0x88c11e80a7014a 0x1d5c06d875a8223 0x122434580ae841b) (w 0x16641f883ef090e 0x200c11187ab162a 0xbc602f8782815f 0xbce401812f015e)) (q (w 0xe2c17981110211 0x8f4053801f041a 0x446401812f0446 0x4543cc82f10211) (w 0x8f4053801f0222 0x1dc09780a10446 0xe2c01641099006 0x1d94016c17d0826))) (q (q (w 0x1d8c3b3875f12ce 0x29405080770212 0x3da03bc223047a 0x286026840d0126) (w 0x1be085806f0359 0x69c37380cb018e 0xaa4025821d0cca 0x86c23f84a106ea)) (q (w 0x48c05087750eae 0x31e111823f036e 0x2a41b0839901b5 0x57c4af40db814e) (w 0x2943ba87570826 0x8fa063c0c701b6 0xd8406d83990142 0x88c063878101ef)))))))) (q (q (q (q (q (q (w 0x136c0e6854a818f 0x86c23f849f0406 0x1de40138361009a 0x1e8454341098f06) (w 0xcfc569882e8223 0x1b2c00182d30af2 0x194c21580a10d22 0x1964088864d0336)) (q (w 0x88c11f859903b2 0x57e01e803e8143 0x19d430388f704aa 0x2a4053820d8c9a) (w 0x166413881d90142 0x42408880c70cb2 0x3dc3b840a18446 0x28611180a10eda))) (q (q (w 0x69c0c5839710a1 0x1d3c09184a10096 0x86c1118a87047e 0x31e3af847f0282) (w 0x214400988b50339 0x86c1ba8413053a 0x3de2ca835f08fe 0x19c084c20f0535)) (q (w 0x3cc077821d0822 0x3dc2ff826d038a 0x50410d838b0b2a 0x175439e406788fe) (w 0x5f45828b210eca 0x29405480670e9e 0x1d9c3af875d018e 0x2492033c0a10ec6)))) (q (q (q (w 0x9dc320819902ca 0xcc405e86610c0a 0x3fa050c1b7081e 0x76410380c79222) (w 0x6dc050859904e2 0x88c135823f0fba 0x9e408486e68143 0x181c47b808511e6)) (q (w 0x1e042cc81d9040e 0x1d5c1c581690bfe 0x28405480a701b6 0x36e03384830222) (w 0x80c22c81cd12e9 0x36c3c18361009a 0x31e063864c81b7 0x20fc12a81cb021d))) (q (q (w 0x66c06388f70c62 0x166413881d9040e 0x2a401687650cb2 0x1d9c3af80a1014a) (w 0x19c24180db0ec6 0x31a016c0770446 0x177c4f24067907e 0x74c1b080930a16)) (q (w 0x8f40538803003e 0x23dc31440778446 0x9a420d87a701ba 0x7c2d0830d04f6) (w 0x88c11e80a71006 0x674066802e81b7 0x3e44af88510f22 0x1e043b6841301bb))))) (q (q (q (q (w 0x27940d78659025e 0x29c03b875701b6 0x200c11e801f014a 0x1de149822303a6) (w 0xb541b08093061d 0xb32049c22303a6 0x202c3c487c5095e 0x1b9c107829b04f2)) (q (w 0x34c2da810d0bfe 0x74c326865117d6 0x3be111823f00ee 0x104c0178bfb0dcd) (w 0x9c413087810176 0x24c149875701de 0x2d2c4c340ef80ee 0x2dbc06880f791ee))) (q (q (w 0x2a405389e504c2 0x1dc11181d301de 0x29406e876c81df 0x1e0401989710826) (w 0x65432c81b70376 0x24c3ab80ef035e 0x1dc149822303a6 0x104c0c2875a80ef)) (q (w 0x24e111823d000e 0xfbc0c380c107bd 0x2d7c1f084e314c2 0xd844f280930f0a) (w 0x88c11e80a7081a 0x11640f389748127 0x200c61380928183 0x362049c0c106c2)))) (q (q (q (w 0x2d2c16f83d1030e 0x1bac40d810d02e6 0x81c3c28413005e 0xb6405d88f70eb6) (w 0x30404983990056 0x1dc3c18361081a 0x6e40cb402f8446 0x8f400f80a713ca)) (q (w 0xca00fc2231006 0x142c17a822303a6 0x13740d288a480ef 0x1664398810f15ae) (w 0x193433a80d300ee 0x142c17a86510c66 0x1934354822303a6 0xbd454e822303a6))) (q (q (w 0x6cc50f40778a16 0xbd400f80770127 0x1d8c3b3850b03a6 0x7e0168223005e) (w 0x11f42bc8acb0711 0x23b2016c1350c6e 0xb0c16f402f8046 0x35c07b89f481bb)) (q (w 0xc3418e803281df 0x21449185ac81ef 0x3dc042c4210116 0x103404f83611042) (w 0x2941d2408b800e 0x281418683ed0066 0x1c04583cd010a 0xd8447682a91042)))))) (q (q (q (q (w 0x1e4a042c40d013e 0x3bc04285ff0506 0x191a042c01f081a 0xbbc103408b81b6) (w 0x166410980690116 0x23b420680ef010a 0x27d2042c01f013e 0x21204fc361092a)) (q (w 0xf22042c01f02de 0x105c035838b0fd6 0xabc198867280d7 0x3be18e84c101aa) (w 0x3bc183806b1409 0x1d6c2ca81f90dd6 0x23b41b08785000e 0x10343bc88210572))) (q (q (w 0x1bac58b820a80d7 0x17fc14f828303e2 0x7c0b7806b0b6a 0x7aa035c08506c2) (w 0x116c22e83f506a2 0x23dc34e86cb130e 0x35c41f8b4b136e 0x216111812901b2)) (q (w 0xa5c10e81010d41 0x18c06681bf0106 0x434373841310a2 0xe2c3ba816f010a) (w 0x18e3c080070eae 0x2fea01dc03b01e1 0x9c410386e711c6 0x23e432c808b0506)))) (q (q (q (w 0x18c2da85ff02de 0x18e00f806b0f06 0x21fc502859f127d 0xe4c1848821057a) (w 0x1d32035c8ed0a16 0x1f44278822504be 0x177c184806b0836 0x1e3c476850b0726)) (q (w 0x1ae41082bd06c2 0xc7411180ab1581 0x1e3c035875b0f0a 0x1ae41082bf06c2) (w 0x1bac041c16f0505 0x17fc1e3877103be 0xd8403585b5161e 0x1e0a035c01f00c6))) (q (q (w 0x7c031806b078e 0xb84193803a80c7 0x104c4af82a905ba 0x1c06c80d7014a) (w 0x11dc06a406b82fa 0x18b431580350662 0x88c094810f085e 0x1d7c0fc84130dbe)) (q (w 0x7c3b2806b0ec6 0x18c3b383c700c6 0x20c36f406b803e 0xe4041c75d0e32) (w 0x213406c80d7014e 0x117 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16778747956),(2,2089175),(3,2072663),(4,8892253962825206505512),(5,72543666685635768194596997),(6,140754468872213),(7,9445881518899704086700),(8,14631420108),(9,8449599697538193670292),(10,140753663434967),(11,2535581006038756241241283882221588),(12,31133418946813199731040297),(13,9798992004),(15,1144046261780258856),(18,1026874047126208553),(19,17047003262),(20,8560081975006121230376),(21,567487091509133334),(22,1360484308933389308519641613150380963592814596),(23,62128916832261),(24,140204712837206),(25,558478243188293652),(27,6912548900),(28,37782658343973372821651460),(29,30830781591473529152528405),(31,178127595159556),(35,1013427571419430952),(36,69825900961833),(37,125909048418501),(38,4169423581150825586728),(39,9408924972111030304974),(40,1040449721154461736),(41,79723788034088),(42,79723788017704),(43,8892312542607792283784),(44,75325540171817),(45,38085332642344086060498966),(46,37780887402496352330072068),(47,311998673001202369788486524972),(49,1144046261780619317),(50,1085487370991141009),(51,252557299394164049790466523140),(52,563005482315620385),(53,1144046261780840501),(55,8191210154922366648465),(58,279256715491639303),(59,4685981958111410692140),(60,16980517093),(63,1085487366695616552),(64,3689583024465072283669),(65,77379517105643028977459241),(66,314474250811424736331595849760),(67,8412652158497456267406),(68,12415565864),(69,633893004572208097947531157536),(70,123709689569425),(71,13758529681),(73,62129789444141),(74,74356870952060642782347281),(75,572024229395554336),(76,2072801),(77,1085494519158989007),(78,68727664648261),(79,9076766473641289064480),(80,38387158363452614071615508),(81,56631425908743),(85,4575076286196907098132),(86,113812205387923),(87,314474552637028746322298445842),(88,14698610836),(89,120958225522740),(90,125908578656389),(91,1220660),(92,2089179),(95,572013784035155990),(96,508963389251690543),(97,1002769818758124531896023425045),(99,252557299394164049790466310148),(100,29319919518912415202246709),(103,120960977658043),(105,218256615145492),(109,572010483017015349),(110,6912868359),(113,391841758306279428),(115,122609976574048),(116,1085494519159013581),(117,1135024762163462184),(118,38085295888482371839246382),(122,9335137992517053268183),(125,1139543212245655767),(126,120960239263889),(129,9408821374473576038545),(130,55530907574277),(136,572010484828905512),(137,631424986976139913159822000214),(138,139095066730549),(139,37782252628212985362759700),(140,562979093499682836),(141,4575301490370417475662),(142,77380661375804778315497493),(143,4686036006255144476759),(144,1080994217461973117),(147,215423027224516386889220145170),(148,29140413915141),(150,2576175538829316989266697464004652),(152,9445818459158601900072),(153,10773132750418941878293),(155,10773348927599169290244),(156,95118829191208),(157,125905692565544),(158,29140346839060),(159,125905154768936),(161,1148548762098712766),(162,125905692565556),(163,125905155432500),(164,125908847091845),(165,70126147164355527891656745),(166,1026915284114505769),(167,224307083526148),(168,42374213577178705690005525295706578984),(171,567487091509133331),(174,1062975421308510260),(175,1459221257466732548),(177,309518863434048459936100737077),(179,1148544910317723688),(181,74357830281905344559308935),(182,95668719894569),(183,12415574057),(184,270245117989036071),(187,123709890969806),(189,9076870068535266394199),(190,139103255052384),(191,77380587593332631518183569),(192,572025879736918108),(193,1153045214430617745),(195,3800434644936837996565),(196,101715899654184),(197,1040453574210543748),(198,17181311151),(199,38388006967750691788636218),(200,8560118009300832780328),(201,131957033566249),(205,220455974060076),(206,8855468600655961276550),(207,118760409899029),(208,125908847100037),(209,572025879065714767),(212,7969556451925133008937),(213,1787976885586771972),(214,12483674284),(218,563012082606710829),(222,2576145821316349534419402820206596),(223,1040453574143393927),(225,8892362092100640342056),(227,8707894623874210431016),(231,20771479586612094483219372053249523716),(233,69825900986415),(234,56631359037508),(235,1013427571419430965),(236,69827176079407),(237,1044961018638082147),(238,1031448024693047511),(240,626468995062089384896128188588),(241,14765047940),(242,9076816018191838306356),(243,6912614447),(244,56631493320757),(246,139103322177751),(247,140202832470057),(250,15101255732),(253,1810638),(255,17181376552),(256,11879702568),(257,4649088457317393342510),(258,8389435469),(259,1783494176009527342),(260,1085494519158644788),(262,30225285537883552764542980),(263,11879456808),(264,16174686248),(265,68727664943181),(266,11006279720),(267,4612122919274128252960),(268,132506789388328),(270,1564844),(275,309519165776197345431603552292),(276,567478844769222678),(277,132506789404712),(278,12550823988),(279,11007057972),(280,131957033582633),(281,140204578291884),(282,1031422182813761588),(289,7674638251220450525319),(290,101167016345652),(291,97867541938228),(292,118781573913544846685339688),(300,572025875709927465),(301,138003206406292),(304,4094124054),(305,53881573187643),(306,17181843640),(307,16175079639),(309,163847),(311,6510272591),(319,567488191557648428),(320,38388006891177951707627582),(322,16174760113),(323,125908578574484),(325,140199410892852),(326,12349472940),(327,140750240456849),(329,8523669591),(330,69823015378970),(332,2576175538829316980256198869073964),(336,279803768834921855138711306293),(337,968387732090044561),(338,140754468872412),(339,8486502191785355755670),(341,1013428677172691077),(342,2072817),(345,132505916547220),(347,4612190477114547707920),(352,62128245579783),(354,123153624596567),(355,60480052453383),(357,122057670140046),(360,9408879932815751757864),(361,4630945797),(369,572019281996062765),(370,2555863417153749640113457493278761),(372,224306412503116),(373,2555893129226071178730421583560745),(374,4686035995257410584622),(378,8523726907),(379,20771662167914422621367140965862072364),(380,508960090381574231),(381,567522278364389429),(382,120959098060945),(383,140204243165363),(385,314474552710833739215743172652),(390,8523595835),(392,110621398517234025747955790),(393,17114734740),(394,4169419075903608242180),(395,8855513642150263242775),(396,140203907621071),(397,9076883578784056729640),(399,8523409190731657134287),(401,309519165739321870031815835689),(404,69827377635407),(405,60480052248617),(408,26105536516),(411,69826572378191),(412,1819524076835168309),(413,1135033558256771113),(416,5838807047),(418,8523849807),(419,8117233995004431229007),(420,1085494519158644776),(426,140753663148072),(427,9445525689437151043605),(431,1794196),(439,123709958054038),(441,68727664672845),(443,9076870068535266418775),(445,1783495277937262651),(447,1071984270166769830),(450,68727664771117),(454,218257219297284),(455,571991791386394668),(458,38388006967722100727808006),(461,71335072983983904049627188),(468,2576175538829058667287423843033129),(470,8264704357104150192145),(471,16107348102),(473,563012081197359145),(475,14462706748440755486726),(476,572025878461775924),(480,999917878962077846),(481,1080944184649654312),(482,4685909896117983830020),(483,69825901010985),(489,53882311630898),(491,432396696753373211),(493,38085775467803340633202741),(494,38387527064138660698177552),(496,68725651234869),(498,1040450275608510599),(500,999912929481638023),(507,15101255828),(509,1031445275376517253),(512,261234070107881476),(518,62128916963333),(524,109408319684649),(532,4649011904371877331020),(533,37782621450487975322484740),(535,120956010938481),(536,2555893129225886706771239306100740),(538,171523084184633091132607776236620799459349),(540,9445881481510737313833),(543,9076798001593970188423),(544,1135033558256451625),(545,140754603065569),(546,508950742586220566),(550,76775054650753708889129102),(556,7449518127),(563,31131979916104222539661316),(565,131949717749847),(568,2535603291982183741980529763196974),(571,216057591799814),(579,37782953708079925550268453),(584,563017030140936269),(586,9076766473640080965664),(587,225206922155171862),(602,139102650925108),(606,4685981958108189401125),(608,55528894308372),(614,572025875709927444),(617,67627347927078),(620,68725986926624),(629,572025878931587117),(636,139103523487844),(642,1108009218291196102),(643,30225359338372845508296710),(647,62129319985199),(651,9076838533990616522902),(654,56628942954537),(655,1148550411634647254),(664,1148555360443424943),(665,1080995317645164718),(666,3556950021),(675,508966136889860137),(680,7449731142),(684,2617507847),(685,123709823836368),(686,38385719301231086422605830),(687,69827377602630),(691,53332421566486),(708,124809335308436),(732,67625804152854),(740,47833453936662),(749,140202699489376),(751,62129789599789),(757,279247368904425476),(758,572019281995571222),(768,213856219611140),(771,218254266122244),(772,38387527302855832113430532),(773,213858904293420),(774,222652312633348),(777,141295700902000),(778,34637837885481),(780,8855468597348768489489),(782,562997786069868585),(785,3689754181594427990020),(787,563017027187785773),(791,3541923490836615577604),(793,3318049),(794,3542180229004751282192),(798,2662693),(803,4611956266294424485929),(806,217707194990636),(807,14429610036),(808,222105241501740),(809,224854020571180),(812,69827377405997),(818,6510116881),(820,120960709066804),(821,125359091236916),(822,508950741915131945),(824,5838733319),(826,3252549),(827,3318085),(831,3252551),(832,17181941812),(835,222657145061452),(836,217709342736460),(837,1787978535861379090),(839,3320801288466613714948),(840,218259904036963),(841,224307217989731),(842,216060880781411),(843,222108194734179),(845,3318109),(847,6241755204),(849,1049457474527338644),(850,3318111),(851,139103322169492),(854,454917444944371744),(855,3285359),(873,16980049972),(880,981902380337037398),(882,68723436593188),(890,120960776290356),(892,139103657705574),(900,140202094755926),(906,56631627259945),(908,125901665017873),(909,4026966036),(920,572025879736991852),(921,102815344263220),(922,8560329651540451844118),(923,56631426015279),(924,69825901289513),(925,1044962115666698327),(926,572025879736991831),(928,38388006954228345953943596),(929,140202832879703),(932,56629546967087),(933,59926940852265),(944,110016861775403971802210345),(949,69825095983126),(953,38085775490320789081276492),(959,15089900570890291265540),(963,56631157776466),(964,69827377741886),(969,1134986279256858657),(971,56631157776406),(979,4161183766),(981,69827377725500),(986,3542202753600629358668),(987,17114833121),(989,69827377872990),(990,3557064724),(992,572017632124526614),(993,572025878663061551),(994,69827377872958),(999,140754468831411),(1000,3320765255823988736044),(1001,140202833264782),(1002,55528894136325),(1006,454892702778163205),(1008,56631627382820),(1010,69825498669118),(1012,572019281996005438),(1013,1144032512986611838),(1014,572019281996062790),(1017,33854018585810625662386222),(1022,76171182117838041390874820),(1025,4026966052),(1028,16980336855),(1029,4161183782),(1030,69827377856604),(1033,62128917282848),(1038,77380587593332631719485585),(1040,7584096326),(1046,56628405936150),(1047,110621398472192531379150926),(1049,123709756735696),(1053,12752191537),(1055,262151),(1058,3557081110),(1060,1044961022799282309),(1062,3557031941),(1064,1802387),(1072,72543814246061062355009672),(1074,1108009218291196054),(1075,563017031214342189),(1076,4649007398023202455628),(1083,495452589698629654),(1086,7583875089),(1091,9076811514592278274246),(1094,60480052568102),(1095,4612194980714644938793),(1096,38387490413869084560539692),(1098,6912925715),(1104,9076870067985173766183),(1105,118760410349661),(1106,7583858705),(1109,572025877991931983),(1113,1153060609606951141),(1116,1630288),(1123,8892371100950437871782),(1124,17181376575),(1133,140753663148177),(1140,12819259414),(1141,563009333827960868),(1142,7584096324),(1145,6509740049),(1147,26642407428),(1148,69822545518633),(1150,572019281996062761),(1151,123314603001751481291939888),(1152,140749300228149),(1153,16577446075),(1159,936845489248256133),(1160,30829748429675369062522886),(1169,507923),(1174,33853944789827131569438764),(1176,6375989316),(1191,9076798001593969147936),(1199,120960709066900),(1201,1613894),(1205,55531914371117),(1206,4612172457768168833068),(1214,1824027674583752780),(1219,1783495277937418316),(1222,17114734768),(1224,8781695141206177497110),(1226,1085494518219399313),(1231,6510329873),(1232,4132331908230449299472),(1233,486444287844851717),(1235,56631426277455),(1236,56629546958889),(1243,224853684822022),(1245,9076798001593969721415),(1247,15053106167432971141196),(1250,68726725247067),(1262,68726255534157),(1264,463924644199129120),(1266,31131979902594524645572612),(1268,1148550411634647206),(1274,62128917299232),(1277,14647174208971610841094),(1278,62129319985231),(1282,62128917299292),(1284,2089213),(1286,572019281391935567),(1293,5839142982),(1303,55528894357545),(1307,1153061708313141438),(1308,62129185759237),(1316,1044962115666501694),(1321,140202833838288),(1325,1153061706366836926),(1326,9445881521099398504638),(1328,2535581007850779731441294495596550),(1335,9298172442926566744188),(1340,4685878361574743728172),(1347,712724),(1350,563000534513369133),(1351,131957436235919),(1356,18112131077400955559801738128393388038),(1360,3320801288470640820242),(1362,572025879535558743),(1376,56629010014249),(1377,1135039063399309484),(1378,15101255888),(1385,1801492083522560018),(1390,38386900045993434027507756),(1392,30829305680793252013326340),(1394,1134986279256858705),(1403,432396697558696012),(1404,572019281996005417),(1405,572024230469533775),(1410,5838979125),(1412,6912606249),(1413,572025878663061566),(1415,4612194981816908029993),(1419,55528894365737),(1422,6912925776),(1423,68726725271643),(1433,69825901322327),(1434,33853944789819433645621292),(1435,68723436593172),(1437,712736),(1438,62129319977047),(1442,572019281593335895),(1443,34156176249234388490338350),(1445,6510190624),(1446,31131979916107522685370389),(1450,222657547345936),(1454,558479892791304238),(1455,68726724976693),(1456,222104771739692),(1466,55529364168745),(1467,1139536064882180192),(1472,60480052314153),(1475,1085497268072390852),(1477,1139543212379906212),(1481,29017724957491957525372972),(1482,68726724984883),(1484,141304357847136),(1498,123709958062288),(1499,572024230469156911),(1509,29319956398883712532529156),(1514,572019281996062807),(1533,6509723665),(1538,8892407130847169839230),(1549,1237012),(1550,14765138053),(1552,1013423728363749521),(1555,62127776047141),(1556,6510272529),(1558,5152341178370925285346085134778534),(1566,1044962115666583639),(1572,125908712800453),(1584,138003475005636),(1589,6912925737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2741805 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x20e04580690105 0x19dc306815f02e9 0xf842e086510472 0x7cc30a8bb68117) (w 0x17fc041876281df 0x7c031806b0b6a 0x111409382de803f 0x2a1c06280a704aa)) (q (w 0x28243ac8223009a 0x18e00f8361000a 0x24c40a882a918c1 0x17443a988690b22) (w 0x27d420b84d9000a 0x1ae40983ef07da 0xfbc4fa84d90541 0x18c1e6806b1026))) (q (q (w 0x71a035c01f000a 0x16f4030875109b6 0x2a342cb823300be 0x174420b845302a2) (w 0x83c11187530b22 0x17e002810d0dba 0xf0c036832510c1 0xfbc428842f039e)) (q (w 0x17c50283ed07e2 0x1b742068167041e 0x17e08680050ea6 0x1340628a8d00b5) (w 0x114c1f083610446 0x18c035805f0ba2 0xbec064404d803e 0x13450283ef07e2)))) (q (q (q (w 0x7c03185d100be 0x10d4582404d80d6 0x16e1118a87018a 0x1343ab81150f02) (w 0x13600f80050ba2 0x23fa02fc6f90eed 0x9542b3820302e2 0x3145828a87136e)) (q (w 0xd0413782230cda 0x282447683610eb2 0x13400f80050ba2 0x191c0ab820c80c7) (w 0x67c1f0406b8446 0x1034035406d966e 0x1b41b083b30cda 0xaa403181a900d7))) (q (q (w 0x141e685d111da 0x2f2a031c04d003e 0x13643388217014e 0x58a036c84d01b2) (w 0x159c5af83e10616 0x9bc03480c50c3a 0x1d5c08a878100da 0x7c002804d00c6)) (q (w 0x145048758809b 0x7c1b08b1d00c7 0x11ac3ab4069809a 0x1a600f800500d2) (w 0x2a34326827f0719 0x141a041c22307c2 0x309c00b84310472 0x20c1f883ef044e))))) (q (q (q (q (w 0x37411180c1081a 0x3b200bc75706c2 0x159c43b8737083a 0x31458283db03d2) (w 0x1a400b82bf167a 0x13400f80050ba2 0xafc4108780802f 0x1aa031c063000e)) (q (w 0x1d5c0d488ed0552 0xd6422a801880d3 0x1a415f806d05be 0x1744026801700c6) (w 0x5e00f8005079a 0x31441f8477076d 0x10a200cc223150e 0xed41a9835b0706))) (q (q (w 0x74409382df1436 0x31458280a7108a 0x1d8c2e8804d950e 0x5c00f80050e9e) (w 0xa1c144810280c7 0x35c05280bb0162 0x6a43ae86df01b2 0x1a6002817d0eca)) (q (w 0xd0409480a70c5d 0xb7a035c223150e 0x1a2036c2bb06a6 0x5f43b283ad00d6) (w 0x143a78063079a 0x5e00b8763003e 0x27f41c1886705ed 0x7a450d87970b72)))) (q (q (q (w 0x7e15f80c5160a 0x362031c3ef05f1 0xee1a980d70076 0x1a62ad883302ed) (w 0xf2c0f68777063e 0x22e4282406b8716 0x7b43bb8595086e 0xd3c03540838796)) (q (w 0x20e00b806b8106 0x20c060c0990eb1 0xae44434083802e 0x3261a78a6f05be) (w 0x21340ec8395018d 0x3c62cc8867107e 0xebc005c2ab0015 0x10dc1f28ac50316))) (q (q (w 0x3de3bc831f080e 0x3fe1c583cb01e2 0x18cc16988a5021d 0x2cdc1358651018e) (w 0x4062cc81d90cb2 0xce401e887d16a9 0x344422825315c2 0x76408080a9014e)) (q (w 0x3dc080c2230b32 0x3fc1c583cb089e 0x9ac13980c681ef 0x3c43ad40ff8e36) (w 0x4043ad40f181ee 0x5c22780f701e2 0x2941fb40f18106 0x1002081c0d901ef)))))) (q (q (q (q (q (w 0x5642ae4109966e 0x344422825300ba 0x88c0948109014e 0x1664077886700bb) (w 0x20c07880170206 0x6840ee818a8207 0x1dc4084c3cb080e 0xf2c0d481030ef2)) (q (w 0x40e00b808301e2 0xfcc0ba823707a5 0x181c34d803f007a 0x193432886750d22) (w 0x84c433808b014e 0xec1704135814e 0x136c25182a905ba 0x11fc3728b5f0246))) (q (q (w 0x29c01c8751026a 0x1d4c42680d901ae 0x166443380ef00ba 0x113c07881030eb6) (w 0x90201dc083002e 0x2ed2041c13d097a 0x1a9c3b7840703ba 0x24c1a78083014a)) (q (w 0xf2c28585df05c6 0x20c22780768107 0x20e01d80170182 0x5c04180990f09) (w 0x166443380768107 0x2ec21b836e80ef 0x1c6c139802b0127 0x1dc3ad80f70446)))) (q (q (q (w 0xec00b844f0106 0x219420381dc8077 0x10f414482d080ef 0x1d4c00b803b03de) (w 0x1d62041c03b000a 0x1f4a078c0050f6e 0xa2451b8a8f1836 0xec00b84a70bea)) (q (w 0x81c53041038106 0x88c2a186070392 0x296c28480dd0a66 0xa245298a37069e) (w 0x3c420384a70bea 0x294a0a0c0a9014e 0x1d4430c86dd011a 0x101c05c8141161e))) (q (q (w 0x20c081800501e2 0x2a1c01dc0170076 0x2e600387848107 0xb7c160835b0c69) (w 0x211413e8ae1024e 0x31458280190ed6 0x3c619b80a70152 0xd043b5827b0379)) (q (w 0x29c05480c5160a 0x20c22780f1066e 0x3c601d80170172 0x2f5416389b7029d) (w 0x2e407882bf0a16 0x2e604180a90076 0xb7200cc1010031 0x3c631186890356))))) (q (q (q (q (w 0x1a5c1e941018426 0x40409a80c3044a 0xcdc05380a90116 0x166410980ef10ce) (w 0xc5458f84708117 0x84c04584dd0072 0x29c054801901de 0x13400cc3370b32)) (q (w 0xd6c27182ea8117 0x1b408080f10b3a 0xb2c0b782968187 0x128c62480710876) (w 0xf3c046812101fa 0x11fc38c86eb0186 0x29c05480a50ee2 0x22c2038779004e))) (q (q (w 0xec04180b90032 0xc5200cc017089e 0x9c447587d107a2 0x28bc0da8039040a) (w 0x64447812b09ba 0x29c054808b00da 0x5c227803b0172 0x113c00f40198106)) (q (w 0xec00b80b90032 0x7e2fa84428033 0x1362e8844f0099 0x17d4582816f1191) (w 0xec00c8017009a 0x5c04c87808033 0x6fc00d403b8032 0x41c1c080df009b)))) (q (q (q (w 0x202c05d857904f2 0x7429a87dd0d26 0x31c3298911086e 0x1dd4111826b03b2) (w 0x166459b80050f06 0x20e00287830cb2 0x2b1418f800b0315 0x2941e5838b080e)) (q (w 0xec3ba84370106 0x172005c019002e 0x36408c803b91f2 0x2643c080050f06) (w 0x6400b800b01ee 0x43c1ae82da8017 0x2b7402ec633013a 0xb443c1833904f6))) (q (q (w 0x16e42ac84170c4e 0x7440938ae1076a 0x314582884504f2 0x1e043ba844f0446) (w 0x2a1c05380a9000e 0x640058757002e 0xf8435e87608107 0x2a1c1a0861d136e)) (q (w 0x20c00387810117 0x2e00c800b0eae 0x20e07b809301a9 0x23600c80170eae) (w 0x22443e887490f89 0x68c599855f099a 0xc0a049cb37057e 0x3c42bb83e1151a))))))) (q (q (q (q (q (q (w 0xba4054877f15ee 0x68c599855f0126 0x1e0a049c895057e 0x1c3c080930e86) (w 0x6400b844f011a 0xab43bb400b8016 0x6615686e8802f 0x8741fe80651039)) (q (w 0x5fc2fc88db054a 0x196108822b0bf2 0x23608683630129 0x267c1c585950929) (w 0x1d943ac8ae50f26 0x1ee00582ad00f6 0x1440fd8c1d03c5 0x1943ac8051932a))) (q (q (w 0x2c00b807b0032 0x17f400a8046802f 0x2c00b80158a72 0x6640480f4802f) (w 0x11e3bc80050ea5 0x42032c7090eb5 0x7ec0d680cf01d2 0x26c23f83490636)) (q (w 0x1e14002875880f7 0x17f413c83548127 0x4540888765160a 0x297204ac0170016) (w 0x5ec13c85830c26 0x16441158539160a 0x1e141d3805f0a42 0x2c00b8115012a)))) (q (q (q (w 0x256156800a802f 0xb740a982b9118d 0x2e1c09182a902ea 0x2d7205cc4f31716) (w 0x5b2061c0d104c2 0x19fc29282c9006a 0xd6434488c70972 0xb841e782b9064e)) (q (w 0x52c1548c4905ba 0x11fc26281fb0292 0x1ddc2ca800b0136 0x5c04a87590eca) (w 0x2140618b74806b 0x4ac00585390f7a 0x1dbc00b8b17145e 0xd604a8765006a))) (q (q (w 0x2c0b785fd04c9 0xd600b8035010b 0x1304006c6130019 0x1405c87710a72) (w 0xd404980470016 0xc43ad4095802e 0xc601a8093012a 0x88c06281290c11)) (q (w 0x25629a8608806b 0xd629c841f0069 0x2c01a80850ec9 0xc60188017022a) (w 0x14e40b7861304c9 0x5e01880170016 0xc4428d841b0e81 0xc62cc84d9012e))))) (q (q (q (q (w 0x2a405384570059 0x166438d88030f56 0x236a016c6590446 0x20ba01ac131043a) (w 0x2163458ad305ce 0x21400180a701fd 0x81c0cd86910af2 0x1b04018802d04e2)) (q (w 0x76432c82230492 0x11dc06940038b32 0xc441f86c10d86 0xb62cc81d90cb2) (w 0x2f406880a1015d 0x25f419483108063 0x1b2c01e855f05be 0x9ec19c8653018e))) (q (q (w 0xc429a87a7108a 0x19640ec8003005a 0xc62cc875f0007 0x1ea001c5990005) (w 0xf44140407b8b2a 0xf8413d830d09d2 0x2134033409796be 0x2863ea80fe80cf)) (q (w 0x203417483d10621 0xb7c16e84850652 0x211401e85790abe 0x29c06880c7010a) (w 0x1b2c03380a10152 0x25c329819b0c9a 0x88c018807b0eba 0x1d3c2cc81d90cb2)))) (q (q (q (w 0x2c00b85390006 0xc655084868007 0xb612c803b0059 0x52c02581bf03c5) (w 0x11fc26281fb0292 0xb201ec38b0136 0xc00b800b0a72 0xe401e875c805b)) (q (w 0x36442680d7014e 0xb43af874f0076 0xc00b82590016 0xb600582670007) (w 0xb4005853903ad 0x99c00540038006 0x13dc4b184a4805b 0x1745c940398276))) (q (q (w 0x18342ac8127084a 0x1dac42280950672 0x2c140ec80a9014e 0x4445438659018a) (w 0x5c00585390b32 0x14e4045403b8006 0xc00b803b00bb 0x14437540038016)) (q (w 0x234108898d0eb6 0x14e403285950716 0x14613387668077 0x14e403280050076) (w 0x23415b87708077 0x142ca838b007a 0xee01d853900ca 0x1401d802d0ecd)))))) (q (q (q (q (q (w 0x5c005853900ca 0x1d9a016c003008e 0x240201dc74f000a 0x84402d87670bfa) (w 0x2c108898c807b 0xc00b800b007a 0x1740054003805a 0xe0168003002e)) (q (w 0x5e01980d306f5 0xba44c383d308b5 0x5c05389b70c0e 0x74c42689e10d5a) (w 0x5e111847b0146 0x248c3f2868f04c5 0xcc055823d0faa 0xa44037402d8446))) (q (q (w 0x54c01a80390322 0x1ba425784170176 0xbd4186825304a2 0x2ac5fd812304ba) (w 0x88c0e987bd0066 0x86415682110006 0x12a42eb40338016 0x61c22d859f07a6)) (q (w 0x19e45a5803f130e 0x88c41f89b70c0e 0xd605380a90906 0x6c00880cb0159) (w 0xa4029805506be 0xa5c0c4807e8053 0x9e40a9802906be 0x34400487a7108a)))) (q (q (q (w 0xcc05280350f26 0xab410880030432 0x25ac40140098016 0x1e9c13d89e5025e) (w 0xb405480a701a2 0x74c23d80170146 0x243b740178446 0xc00b800b055a)) (q (w 0x2415687588013 0xab43b240098016 0x2a004c00b0012 0x24a004c009002a) (w 0x260058009055a 0x2d3200ac27101b5 0xe1c18140178446 0x10ac23d89dd0af2))) (q (q (w 0x166400b853508ce 0xa611181d30cb2 0xd6422b8b351019 0x23dc16987dd05c2) (w 0x193400b80d30052 0x5432c822303a6 0x1eec25483d2802b 0x1a1c59a8b1f101a)) (q (w 0xb7417082bd06ba 0x23dc08782d30fba 0x1934014863301a6 0x88c0e98b370ca2) (w 0x14541eb40298cb2 0xf8417a82950616 0xa400b827116be 0x88c0e98659002a))))) (q (q (q (q (w 0xfbc0188162802b 0x8943728b5f07c2 0xc29c8014802f 0x271200ac00b0012) (w 0xd6422b811709da 0x1f7435e81d505c2 0x2794329884d05a6 0x1ef40db8223166e)) (q (w 0x240c1e440298e36 0x70c27b804b035a 0x1dc423c8219093e 0x223425982790572) (w 0x58422c880b096e 0x2ec05e80290392 0x14111838b0056 0x6dc091853900ca))) (q (q (w 0x14028871b0f7a 0x16f2014c53900ca 0x1ae40c384ed07de 0x134c25b888d09b2) (w 0x58422c80d111ee 0x29c05489e508ce 0x37454c402b8446 0xc2c00b835103aa)) (q (w 0x9c43728b5f07c2 0x5e11180a70056 0x26dc258855105d1 0x166c1f880a3030e) (w 0x5c3138a8d0ada 0xa413387670446 0x2400a8065000a 0x26001800b0a72)))) (q (q (q (w 0x1d241c189a701d9 0x7a450d879710ee 0xa4c15f80c5160a 0xc00580090a72) (w 0x49409e81788013 0x5e2cf8426802b 0x2b0458481e704fd 0xab40498b37002a)) (q (w 0x24001800b078e 0xa65698578802b 0x2d2c0fe82af0cc9 0x3440f386550ce6) (w 0x20b438a8b090662 0x34049402b8152 0xac3b3400d8a72 0x14e4032800504ce))) (q (q (w 0x2e5411d402b878e 0x1d2c0bc81b3001a 0x541e3802b024a 0x31ac00480030016) (w 0x13a001c0030012 0x3043a740098632 0x1d5c00287828017 0x12c21f801a801b)) (q (w 0x561c58c4907f6 0x2032015c0070015 0x1e243f2818f025a 0xfc44df402d8f8a) (w 0x109450688aa8063 0x15c1b686e08067 0x4201ac35f011e 0x79201cc35f011e)))))))) (q (q (q (q (q (q (q (w 0x4fc10a403d8006 0x9ec4d0403f8006 0x1604110808d04a2 0x56c1c580b7048e) (w 0xdc0d881230092 0x1d92027c0031612 0x14e4027805184ce 0x1ba405b8038809f)) (q (w 0x14e001838b011a 0x1ddc2ca809b00a2 0xfc0498759009e 0x7dc017820c809f) (w 0xf2c2208765006e 0x105c15c827d0782 0xcac05d80bd0496 0x17b457c82f51702))) (q (q (w 0x1463c084a70a16 0x634487816d1859 0x193c0df82cb0036 0x14c2ff844700e2) (w 0x1654002838b089e 0x32403440538006 0x14c3b283cb063e 0x165423f87190dd2)) (q (w 0x13c3c080510eee 0x1d641c580930906 0xacc14d404f807e 0x2942fe8051880e) (w 0x30f4543821d0eca 0x1314104851f0f0a 0x13c1d380eb0676 0x46c5a240538006)))) (q (q (q (w 0xb2c121405580da 0x29bc21d80711842 0xd7c01c842f05fa 0x1dac02a8765080e) (w 0x1560628a87014a 0x163429882350515 0xaa41d0825b0072 0x29422788ed079a)) (q (w 0x1543c28591150e 0x14c3c087190dd2 0x13c1d380eb0676 0xa3c007405b8006) (w 0x3e2fa843d0512 0x1e142c8805b0eca 0xcec38c86e900aa 0xe9c07580530f02))) (q (q (w 0x1b4a027c003009e 0x14e001804f0112 0x12d412385810029 0x8bc4048413016e) (w 0xf1457c405b8006 0x12c026405d8bda 0xa8a026c38b056a 0x193c0ce8039019a)) (q (w 0x19e0018413016e 0x16a034c079009d 0x12d2037c0370246 0xc3ba88ed0552) (w 0x70424d81e080f3 0x3e402d82b10932 0xc20980b7096a 0x13c034806f00f2))))) (q (q (q (q (w 0x160c1cd405b80a6 0x17e445987cf0b9e 0xc27980370246 0x16c07d80b90ebe) (w 0x1b7a037c04f00a6 0x1d8c148871900ce 0xc0fa86d30d02 0xb7406589ba80cf)) (q (w 0xe2c154804b009a 0x19c027404d8b2a 0x14e037805b00a6 0xaa420980b70749) (w 0x1d5c22783cd11da 0x13c003805300d2 0x1c029800b0006 0x165428b400b809e))) (q (q (w 0x14e13c8418809f 0x6b202dc1f50ebd 0x4085801b00e6 0x91c2bd821d028e) (w 0x2ec11083c9046a 0x95c12884170572 0x2c1c587891352 0xc0ad864f016e)) (q (w 0x6c1de83e88003 0x541cf80130096 0xbb41f686690292 0xe2c005827904fa) (w 0xc05b835f0c9e 0x17f405b8050802b 0x142c39e404b8006 0x1724450825680a3)))) (q (q (q (w 0xc0a3884880cf 0x94c0aa8b6080d3 0xc10a406f84ae 0x31405f811e80e7) (w 0x8d4561858880f3 0x162c00585b5016e 0x14841bb407b8006 0x1fe26287670b22)) (q (w 0xa2000c0150001 0x146c36086af0d2a 0x16641a287c50f12 0x56c0aa80470053) (w 0x244040824f049a 0x21600180d901ae 0x2c2402481b107b9 0xd32024c15b006e))) (q (q (w 0x1f14284801b008a 0x2c3278015088e 0x243c02b87530006 0xe41af807106da) (w 0x12437180b7043e 0x120c0058085021a 0x43af40458006 0x18f415740018e9e)) (q (w 0xb84011809d026e 0xdc584804900fa 0x8e001859902b6 0x401181f50ea5) (w 0x120c0058085008a 0x9e415140018006 0x1bac12880bb0072 0x79c08682210452)))))) (q (q (q (q (q (w 0x9c01d82470362 0x2dc0ad80371612 0x194023800504ce 0x120c00580850002) (w 0x13425040018006 0xa40328045804e 0x554127824d13d2 0x35c048808102a6)) (q (w 0x129c005848301b2 0xc00084c508fe 0x6b40b5801a8093 0x4c079803d01ca) (w 0x1a410480b703f6 0x165404d847f098a 0x11341bf40138006 0x1c402c80410086))) (q (q (w 0x87c01c80350a46 0x4c36e821d016e 0x1a4104844f021a 0xc2e8847f098a) (w 0x1d3c10e804a806b 0xc10480350026 0x19400280448027 0x11fc26280490026)) (q (w 0x8c04240018002 0xa2009c00d0eea 0x2040aa824f049a 0xc06c80d70122) (w 0x203426d815c8047 0x111c21f83ed0036 0x193c02680390cd2 0x2c08686e7016e)))) (q (q (q (w 0xc2ca847f0716 0xa408487628053 0x1d5c00984a70046 0x2c2418001001a) (w 0xdc017805c8003 0x11e43458262801b 0xb43fe87ab130e 0xfb449187890fca)) (q (w 0x2dc3348015011e 0xecc154800d0dc6 0x14e42da836111da 0x2c00085990426) (w 0x76c259400d8006 0xdc28581230e62 0x3402d401382b6 0xc00580010026))) (q (q (w 0x14e411880130ea6 0xfc000800b0e32 0x1d44fd8986801b 0xc3d583b905da) (w 0xc418686528027 0x20841d9801308a6 0x3bc1a2809f06c2 0x2c7a011c5990426)) (q (w 0x105c3da894f0a76 0x20412787c50f12 0x84c1a280d901ae 0x1ba014c0030b32) (w 0x13c1f680bb070a 0x13401c801512be 0x166405b81f50dbe 0x18cc001838b0016))))) (q (q (q (q (w 0x16540118029021e 0x2c00084830716 0x2dc4514015894e 0xf341d982a90026) (w 0x113c1b0882111da 0x166410980ef068a 0x14bc0d640138006 0x3841678061069a)) (q (w 0x3e421d836b00e2 0x101c01c80f3085e 0x1d3c011c003016e 0x129c00a86dd0026) (w 0x40058719001a 0x1ec252400d807e 0x14e447682a90942 0xf0200ac0270027))) (q (q (w 0x1fac21b82a700a6 0x5401d83cb016a 0x1429c8231008e 0x56006803f0002) (w 0xfb426d854712d9 0xecc15486690946 0x9c005836111da 0x2d43f540298006)) (q (w 0xa401d83cb00ee 0x1400a847f0b2a 0x16006803f0002 0xa2400f843d062d) (w 0x7cc009803b0452 0xdc58481230362 0x14e4118804702b6 0x4002800d0eb6)))) (q (q (q (w 0x14ac0894013807e 0x23c12d82890072 0x23b41e682a9016e 0xc3ad8591089e) (w 0x54007803a802b 0x1d6c36e80130b22 0x438c800d000a 0x51410e4001807e)) (q (w 0x101c15985fd06ae 0x2943ba875f0096 0x27434f40058006 0xc141b9400d95ee) (w 0x16644068385125a 0xd1403c800f801a 0x3143b585990906 0xd841d440138016))) (q (q (w 0x35c10986351616 0x1dac00980330e32 0x4062803f0b32 0xc4c3bc40138016) (w 0x9c12340158eea 0x30140bd85810b22 0x131423f82870162 0x1a8c123401f8006)) (q (w 0xa62f485850b0e 0xe4295844b02f6 0x1e0c37382890b22 0xf3400a847f003e) (w 0x31ac1d3844f1852 0xfc0098a87014a 0x35a00ac0030002 0xa141ab4005800a))))))) (q (q (q (q (q (q (w 0x2401387330bfa 0xc05283a700fe 0x10e4474811c8013 0x243c187631732) (w 0x2a1c00280d7014a 0x5400180c518d6 0x160098001007e 0x188c1f684e312d9)) (q (w 0xaa401083a503e6 0x23b41e683b30646 0xe9c227856706c2 0x2940368c6b018a) (w 0xa2004c003150e 0x19c1bb82790bb6 0xa1c05880110a56 0x1d7c1e6859108fe))) (q (q (w 0x31ac00983a70ece 0x2454380a5018a 0x2c01f8001000a 0xe2005c0030906) (w 0x1b8c20385f50306 0x8c37540118ef2 0x164417f8438802b 0x4400a80030bea)) (q (w 0x1c6463580130016 0x40028a87014a 0x2e4c0374001807e 0x166400740058d0e) (w 0x6b410082968017 0xc122400f843a 0x4e00182468023 0x9d200ac003016d)))) (q (q (q (w 0xc116401f8006 0x8e001864e8043 0x92014c0030cd5 0xc1c740258006) (w 0xbe00182ec805b 0x1b4a018c0030de9 0xc07140338006 0xf60018074806b)) (q (w 0x4e201fc0030111 0xc07540418006 0x11600181328087 0x4a001c0030165) (w 0x8400740478246 0x5403980410022 0x844146400f807e 0x1cc0ff80410bfe))) (q (q (w 0x174401f8033007e 0x4600a80108043 0x41c584130051 0x10601280208067) (w 0x11c01b40498002 0x6fc21f875f0b02 0x7c28e875e806f 0x180405d8661009e)) (q (w 0xdc00d801d0bd6 0x39c016803d1246 0x7ec2cc87ab070a 0xa43b283ed0822) (w 0xe2c00a80330046 0x6e01080490002 0x400d80410e9d 0x1c39c87768037))))) (q (q (q (q (w 0xe9c0038042803b 0xec40828608803f 0x4062841f0ede 0x7c00e84a7000e) (w 0x704009401d8036 0xd1c3c387f2803f 0xf3400a80310702 0x124401783ed07de)) (q (w 0xe9c55287c30f12 0x6c00e8599083e 0x427c876e803b 0x23cc02a86e88047) (w 0x6c00e8007018a 0x15cc2758298805b 0x107c1d8880d15f6 0x9ec00484dd0b32))) (q (q (w 0xb406280211616 0x6a00ec01b003a 0x1ba016c01d058a 0x34343838514f2) (w 0x1dac0108345040a 0xb42cc801b018a 0x36000801d0eba 0x42278b770031)) (q (w 0x43b68751001a 0x8a00cc0010ede 0x3200cc019074e 0x99c006401b8106) (w 0x7600087510eda 0x3143b583450015 0x3400c801d089e 0x8742c6801e8017)))) (q (q (q (w 0x5402580f90052 0x660068001080e 0x7600c801b0ead 0x53200fc58d0051) (w 0x3e400180130382 0xa42c68001002a 0x101c00f80108007 0x34008c03f0002)) (q (w 0x2bdc1c28a78803f 0x64c10283451492 0xa4c3b58775003e 0x1664006844f018a) (w 0x2c00c801d08d6 0x2643b7400b8002 0xcb400b40198002 0x3422787e90bb2))) (q (q (w 0x35200bc00b0a16 0x152416b87e1008a 0x7401f883a803b 0x18dc00b8279049e) (w 0xbd4328860b0d4a 0x1fb4171847b0a1e 0x142c0068019111a 0x1ac06040178016)) (q (w 0x23f40068017003b 0x5e00680190016 0x5e00b801d0019 0x20341f680030021) (w 0x6c3a884dd001a 0x4600080170016 0xac02180c50bd9 0xe9c005800d089e)))))) (q (q (q (q (w 0x64c52440178022 0x10c00b805f0a72 0x113c1d3802b0016 0x660008011001a) (w 0x122c2498575092d 0x7dc21280050602 0x113c2a287c10a86 0x443b5800b001a)) (q (w 0x17540c98734800b 0x10c00b805f0a72 0xe9c005802b018a 0x3422780190022) (w 0x10945a340178002 0x9ec00b87c1000a 0x3143b5801904fa 0x34227802b0086))) (q (q (w 0x2c00883a70046 0x1da40c9873a800b 0x7c29c80510e7a 0x400280110016) (w 0x6041f68002801b 0x14005801f001a 0x101c00140058002 0x5418940038002)) (q (w 0x163404383a08017 0x23c009836d00e2 0x43400a86eb0072 0xe9c06283cd01ae) (w 0x43b38027004a 0x2e005800f000a 0x40078c6b0049 0x462958038801b)))) (q (q (q (w 0x44225814302f5 0x2a1c37380a50072 0x64c06b810d0512 0x3406287750b22) (w 0x2c3b18783004a 0x2e0028001001e 0x2e0058003001d 0x3c00080250075)) (q (w 0x444c8400d800a 0x1e4c05280350572 0x31454388211472 0xb143c2833b1676) (w 0xe9c29c81930046 0x3c005800d000e 0x2a003c001000a 0xb92004c00f0012))) (q (q (w 0xafc00484dd040a 0x1b403183611042 0x26002800f0016 0x2a1c4d187730629) (w 0x1d7426e8205018a 0x2c03680070012 0x40078005001a 0xf0006)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  intro h4 h12 h14 h15 h27 h28 h33 h36 h44 h52 h53 h58 h59 h60 h64 h76 h78 h79 h94 h96 h100 h106 h122 h188
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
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
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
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
  have good : Claims4 f s2741805 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 Z1213 96),(R u78 Z2365 78),Z3317⟩,⟨(R (R Z375 u4 4) u136 136),(R u96 (R u79 Z1582 79) 96),Z2537,Z3649⟩,⟨(R u79 Z766 79),(R u37 Z1906 37),Z2797,Z4001⟩,⟨Z1022,Z2064,(R u121 Z2938 121),Z4163⟩⟩,⟨⟨(R u1 Z44 1),Z1235,Z2390,Z3413⟩,⟨(R u65 Z449 65),(R u101 (R u65 Z1692 65) 101),(R Z2591 u122 122),Z3753⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1941 101),Z2837,Z4026⟩,⟨(R u85 Z1064 85),(R (R u106 Z2167 106) u122 122),(R u57 Z3118 57),(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2421 79),Z3500⟩,⟨(R u27 (R u12 Z520 12) 27),(R u36 Z1774 36),Z2645,Z3820⟩,⟨Z925,(R u101 Z1995 101),Z2875,Z4086⟩,⟨(R u85 Z1108 85),Z2218,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1108 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u21 Z1452 21),Z2462,Z3598⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R (R u36 (R Z1844 u4 4) 36) u44 44) u52 52) u164 164),Z2766,Z3910⟩,⟨(R u27 Z954 27),(R u36 Z2028 36),Z2906,Z4136⟩,⟨(R u85 Z1158 85),(R u101 Z2310 101),Z3259,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u96 Z1217 96),Z2369,Z3322⟩,⟨(R Z403 u80 80),(R u96 (R u79 Z1589 79) 96),Z2560,Z3665⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 Z1911 37),Z2806,Z4006⟩,⟨Z1029,(R (R Z2086 u33 33) u42 42),(R u121 Z2942 121),Z1029⟩⟩,⟨⟨(R u65 Z65 65),(R u57 (R u27 Z1248 27) 57),(R Z2406 u15 15),Z3445⟩,⟨(R u12 Z473 12),Z1712,Z2606,Z3757⟩,⟨Z897,(R u37 Z1960 37),Z2841,Z4032⟩,⟨(R u85 Z1069 85),Z2181,(R u121 Z3137 121),(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1340 u94 94) u122 122),(R u79 Z2427 79),Z3517⟩,⟨(R u27 Z532 27),(R Z1791 u33 33),Z2680,Z3824⟩,⟨Z930,(R u101 Z1999 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4096⟩,⟨Z1129,Z2222,(R (R Z3206 u94 94) u122 122),Z1129⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R Z1470 u157 157),Z2475,Z3604⟩,⟨(R u79 Z656 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2770,Z3916⟩,⟨Z972,Z2045,Z2910,Z4141⟩,⟨(R u85 Z1168 85),(R u101 Z2320 101),Z3263,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1221,(R u106 (R u78 Z2373 78) 106),Z3328⟩,⟨(R u1 Z408 1),(R u96 Z1639 96),(R (R Z2566 u58 58) u178 178),Z3697⟩,⟨Z830,(R u101 Z1933 101),Z2814,Z4013⟩,⟨Z1037,(R u121 Z2102 121),(R u121 Z3036 121),Z1037⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1280 121),(R u79 Z2412 79),Z3472⟩,⟨(R u106 Z495 106),(R u106 Z1755 106),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3773⟩,⟨Z903,(R u37 Z1971 37),Z2852,Z4041⟩,⟨(R u21 Z1077 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3150 121),(R u21 Z1077 21)⟩⟩,⟨⟨Z139,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2437,Z3524⟩,⟨(R u12 Z566 12),Z1811,(R (R Z2699 u100 100) u124 124),Z3868⟩,⟨Z934,(R u36 Z2016 36),Z2893,Z4125⟩,⟨(R u21 Z1140 21),(R u37 Z2278 37),Z3211,(R u21 Z1140 21)⟩⟩,⟨⟨(R u79 Z335 79),Z1507,(R Z2484 u80 80),Z3613⟩,⟨(R (R u78 Z719 78) u80 80),(R u101 Z1892 101),(R Z2778 u53 53),Z3983⟩,⟨Z990,Z2052,(R u57 Z2925 57),Z4147⟩,⟨Z1182,Z2343,Z3298,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1225 96),Z2383,Z3376⟩,⟨(R u65 Z434 65),(R u96 (R (R Z1655 u80 80) u94 94) 96),Z2583,Z3742⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1937 101),(R Z2827 u53 53),Z4017⟩,⟨(R u21 Z1050 21),(R u106 Z2158 106),(R u57 Z3106 57),(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1305,Z2416,Z3489⟩,⟨(R u106 Z505 106),Z1765,Z2641,Z3813⟩,⟨Z920,(R u101 Z1985 101),Z2859,Z4046⟩,⟨(R u21 Z1083 21),Z2203,Z3167,(R u21 Z1083 21)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u96 Z1431 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3547⟩,⟨(R (R (R (R u12 (R Z591 u4 4) 12) u28 28) u44 44) u140 140),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u101 (R u85 Z2746 85) 101),Z3901⟩,⟨(R u27 Z944 27),(R u36 Z2022 36),Z2899,Z4131⟩,⟨(R u21 Z1144 21),(R u37 Z2287 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1144 21)⟩⟩,⟨⟨(R Z349 u69 69),Z1553,Z2488,Z3641⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R u101 Z1898 101),Z2793,Z3997⟩,⟨(R (R (R (R Z1015 u4 4) u28 28) u52 52) u148 148),(R Z2059 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4153⟩,⟨Z1201,Z2358,(R u96 Z3305 96),Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1214,(R u106 Z2366 106),Z3318⟩,⟨Z382,(R u96 Z1583 96),Z2541,Z3651⟩,⟨(R (R u79 Z771 79) u80 80),(R u37 Z1907 37),Z2799,Z4002⟩,⟨Z1024,(R u57 Z2076 57),(R u121 Z2939 121),Z4164⟩⟩,⟨⟨(R u1 Z45 1),(R u57 (R u27 Z1239 27) 57),Z2394,Z3415⟩,⟨Z455,(R u101 (R u65 Z1698 65) 101),(R Z2592 u122 122),Z3754⟩,⟨Z883,Z1957,Z2838,Z4027⟩,⟨(R u85 Z1065 85),(R (R u106 Z2168 106) u122 122),(R u57 Z3124 57),(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1336 u94 94) u122 122),(R u79 Z2424 79),Z3501⟩,⟨(R u12 Z521 12),(R u36 Z1775 36),Z2646,Z3821⟩,⟨Z926,(R u101 Z1996 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4088⟩,⟨(R u85 Z1109 85),Z2219,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1109 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u21 Z1456 21),Z2466,Z3601⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1873 37),Z2767,Z3911⟩,⟨(R u27 Z956 27),(R u36 Z2029 36),Z2907,Z4137⟩,⟨(R u85 Z1159 85),(R u101 Z2311 101),Z3260,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1218,(R u78 Z2370 78),Z3323⟩,⟨(R Z404 u80 80),(R u79 Z1595 79),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3666⟩,⟨(R (R u79 Z775 79) u80 80),(R u37 Z1913 37),Z2811,Z4008⟩,⟨Z1031,(R u121 (R u106 Z2093 106) 121),(R u121 Z2943 121),Z1031⟩⟩,⟨⟨(R u65 Z67 65),(R u57 (R u27 Z1251 27) 57),(R Z2408 u15 15),Z3469⟩,⟨(R (R Z484 u14 14) u42 42),(R u36 Z1724 36),Z2607,Z3765⟩,⟨Z898,(R u37 Z1961 37),Z2849,Z4033⟩,⟨(R u85 Z1073 85),Z2183,(R u121 Z3138 121),(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u27 Z1353 27),(R u79 Z2428 79),Z3519⟩,⟨(R u79 Z551 79),Z1808,Z2686,Z3825⟩,⟨Z931,(R u101 Z2000 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4100⟩,⟨(R u21 Z1130 21),(R u106 Z2250 106),(R (R Z3207 u94 94) u122 122),(R u21 Z1130 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u85 Z1490 85),Z2478,Z3608⟩,⟨(R u78 Z704 78),(R u101 Z1889 101),Z2771,Z3917⟩,⟨Z981,Z2046,Z2911,Z4143⟩,⟨(R u85 Z1170 85),Z2325,Z3292,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 Z1222 96),(R u106 (R u78 Z2374 78) 106),Z3372⟩,⟨(R u1 Z411 1),(R u96 Z1641 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3701⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1934 101),Z2815,Z4014⟩,⟨Z1038,(R u121 Z2106 121),(R u121 Z3037 121),Z1038⟩⟩,⟨⟨(R u65 Z71 65),(R Z1282 u91 91),Z2413,Z3473⟩,⟨(R u78 Z502 78),(R u106 Z1756 106),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3774⟩,⟨Z904,(R u37 Z1972 37),Z2855,Z4042⟩,⟨(R u21 Z1078 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3155,(R u21 Z1078 21)⟩⟩,⟨⟨Z173,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2439,Z3525⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R Z1813 u100 100),(R u101 (R u85 Z2736 85) 101),Z3872⟩,⟨Z936,(R u36 Z2017 36),Z2896,Z4126⟩,⟨(R u21 Z1141 21),(R u37 Z2281 37),Z3227,(R u21 Z1141 21)⟩⟩,⟨⟨(R u79 Z343 79),Z1518,(R Z2485 u80 80),Z3632⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R u101 Z1894 101),Z2790,Z3984⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2053,(R u57 Z2926 57),Z4149⟩,⟨Z1189,(R (R Z2351 u14 14) u42 42),(R u96 Z3299 96),Z1189⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 Z1226 96),Z2385,Z3384⟩,⟨(R u65 Z440 65),(R u96 (R (R Z1656 u80 80) u94 94) 96),Z2586,Z3747⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1938 101),(R Z2829 u53 53),Z4021⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u106 Z2161 106),(R u57 Z3111 57),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2417 79),Z3491⟩,⟨Z512,(R u36 Z1770 36),Z2642,Z3816⟩,⟨Z922,(R u101 Z1986 101),Z2862,Z4048⟩,⟨(R u21 Z1085 21),Z2205,Z3178,(R u21 Z1085 21)⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R (R (R Z1444 u76 76) u91 91) u124 124),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3548⟩,⟨Z618,(R (R (R u36 (R Z1840 u4 4) 36) u44 44) u164 164),Z2753,Z3905⟩,⟨(R u27 Z945 27),(R u36 Z2023 36),Z2902,Z4132⟩,⟨(R Z1154 u151 151),(R u37 Z2290 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z1154 u151 151)⟩⟩,⟨⟨Z353,(R u27 Z1566 27),(R u57 Z2490 57),Z3642⟩,⟨(R u79 Z761 79),(R u101 Z1901 101),Z2794,Z3998⟩,⟨Z1016,(R Z2060 u100 100),(R u121 Z2935 121),Z4155⟩,⟨(R Z1203 u32 32),(R u78 Z2359 78),(R u96 Z3306 96),(R Z1203 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1215,(R u106 Z2367 106),Z3319⟩,⟨(R Z400 u80 80),(R u96 (R u79 Z1587 79) 96),Z2547,Z3661⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z1908 37),Z2802,Z4003⟩,⟨Z1026,(R u57 Z2080 57),(R u121 Z2940 121),Z4167⟩⟩,⟨⟨(R (R Z61 u4 4) u130 130),(R u57 Z1242 57),Z2399,Z3417⟩,⟨Z459,(R u101 (R u65 Z1703 65) 101),(R Z2593 u122 122),Z3755⟩,⟨Z894,Z1958,Z2839,Z4029⟩,⟨(R u85 Z1066 85),(R (R u106 Z2169 106) u122 122),(R Z3129 u53 53),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1337 u94 94) u122 122),Z2425,Z3505⟩,⟨(R u27 (R u12 Z522 12) 27),Z1782,Z2674,Z3822⟩,⟨Z927,(R u101 Z1997 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4090⟩,⟨(R u85 Z1112 85),Z2220,Z3186,(R u85 Z1112 85)⟩⟩,⟨⟨(R u78 Z291 78),(R u21 Z1458 21),Z2472,Z3602⟩,⟨(R u78 Z651 78),(R u37 Z1875 37),Z2768,Z3913⟩,⟨Z959,(R u36 Z2030 36),Z2908,Z4139⟩,⟨(R u85 Z1166 85),(R u101 Z2316 101),Z3261,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u96 Z1219 96),(R u78 Z2371 78),Z3325⟩,⟨(R Z405 u80 80),(R u79 Z1599 79),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3668⟩,⟨(R u12 Z795 12),(R u37 Z1914 37),Z2812,Z4009⟩,⟨Z1033,(R u121 (R u106 Z2096 106) 121),(R u121 Z2944 121),Z1033⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1268 121),Z2409,Z3470⟩,⟨(R u78 Z491 78),(R u36 Z1728 36),Z2610,Z3767⟩,⟨Z899,(R u37 Z1969 37),Z2850,Z4037⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2188,(R u121 Z3143 121),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u27 Z1355 27),Z2429,Z3521⟩,⟨(R u79 Z556 79),Z1809,(R (R Z2697 u100 100) u124 124),Z3854⟩,⟨Z932,Z2009,Z2887,Z4102⟩,⟨(R u21 Z1131 21),(R (R (R Z2274 u76 76) u100 100) u124 124),(R (R Z3209 u94 94) u122 122),(R u21 Z1131 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u85 Z1493 85),Z2482,Z3610⟩,⟨(R u78 Z706 78),(R u101 Z1890 101),(R Z2776 u53 53),Z3981⟩,⟨(R Z983 u91 91),Z2047,(R u57 Z2923 57),Z4144⟩,⟨(R u85 Z1171 85),Z2329,Z3293,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1223 96),(R u78 Z2375 78),Z3373⟩,⟨(R u1 Z415 1),(R u96 Z1650 96),Z2571,Z3703⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1935 101),Z2823,Z4015⟩,⟨(R u21 Z1046 21),(R u121 Z2109 121),(R u121 Z3039 121),(R u21 Z1046 21)⟩⟩,⟨⟨Z88,Z1288,Z2414,Z3475⟩,⟨(R u106 (R u78 Z503 78) 106),(R u106 Z1758 106),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3810⟩,⟨Z906,(R u37 Z1974 37),Z2856,Z4043⟩,⟨(R u21 Z1080 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3158,(R u21 Z1080 21)⟩⟩,⟨⟨Z179,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2444,Z3545⟩,⟨(R (R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44) u140 140),(R Z1814 u100 100),(R u101 (R u85 Z2742 85) 101),Z3899⟩,⟨(R u27 Z941 27),Z2019,Z2897,Z4128⟩,⟨(R u21 Z1142 21),(R u37 Z2284 37),Z3231,(R u21 Z1142 21)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z1521 u14 14) u32 32),(R Z2486 u80 80),Z3635⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R u101 Z1895 101),Z2791,Z3990⟩,⟨(R (R (R (R Z1013 u4 4) u28 28) u52 52) u148 148),Z2057,(R u57 Z2927 57),Z4150⟩,⟨Z1194,(R (R Z2354 u14 14) u42 42),(R u96 Z3300 96),Z1194⟩⟩⟩,⟨⟨⟨Z35,Z1227,Z2387,Z3385⟩,⟨(R u65 Z443 65),(R u96 (R Z1657 u80 80) 96),(R Z2588 u122 122),Z3749⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1939 101),(R Z2830 u53 53),Z4024⟩,⟨(R u85 Z1060 85),(R (R u106 Z2164 106) u122 122),(R u57 Z3112 57),(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2418 79),Z3495⟩,⟨(R u27 (R u12 Z515 12) 27),(R u36 Z1771 36),Z2643,Z3817⟩,⟨Z923,(R u101 Z1987 101),Z2863,Z4049⟩,⟨(R u85 Z1103 85),Z2206,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1103 85)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1447,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3550⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R (R u36 (R Z1842 u4 4) 36) u44 44) u52 52) u164 164),Z2764,Z3908⟩,⟨Z946,(R u36 Z2024 36),Z2903,Z4133⟩,⟨(R u85 Z1156 85),(R Z2299 u173 173),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1156 85)⟩⟩,⟨⟨Z373,(R u27 Z1571 27),(R (R Z2511 u33 33) u53 53),Z3644⟩,⟨(R u79 Z764 79),(R u101 (R Z1904 u69 69) 101),Z2795,Z3999⟩,⟨Z1017,(R Z2062 u100 100),(R u121 Z2936 121),Z4159⟩,⟨(R Z1206 u32 32),(R u106 Z2361 106),(R u96 Z3310 96),(R Z1206 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u96 Z1216 96),(R u106 (R u78 Z2368 78) 106),Z3321⟩,⟨(R Z401 u80 80),(R u96 Z1588 96),Z2548,Z3663⟩,⟨(R (R u79 Z773 79) u80 80),(R u37 Z1910 37),Z2803,Z4004⟩,⟨Z1028,(R u57 Z2083 57),(R u121 Z2941 121),Z1028⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1245 57),(R Z2404 u15 15),Z3443⟩,⟨(R u12 Z462 12),(R u101 (R u65 Z1704 65) 101),Z2594,Z3756⟩,⟨Z896,(R u37 Z1959 37),Z2840,Z4030⟩,⟨(R u85 Z1068 85),Z2170,(R u121 Z3132 121),(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1339 u94 94) u122 122),(R u79 Z2426 79),Z3506⟩,⟨(R u27 Z528 27),Z1785,Z2677,Z3823⟩,⟨Z929,(R u101 Z1998 101),(R (R Z2882 u52 52) u184 184),Z4094⟩,⟨(R Z1128 u94 94),Z2221,(R Z3205 u122 122),(R Z1128 u94 94)⟩⟩,⟨⟨(R Z296 u69 69),(R u21 Z1462 21),Z2473,Z3603⟩,⟨(R u78 Z654 78),(R u37 Z1879 37),Z2769,Z3914⟩,⟨Z969,Z2031,Z2909,Z4140⟩,⟨(R u85 Z1167 85),(R u101 Z2317 101),Z3262,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1220,(R u106 Z2372 106),Z3327⟩,⟨Z406,(R u96 Z1637 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3670⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 Z1932 101),Z2813,Z4010⟩,⟨Z1035,(R u121 (R u106 Z2100 106) 121),(R (R u121 Z2945 121) u122 122),Z1035⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1271 121),Z2411,Z3471⟩,⟨(R u106 (R u78 Z492 78) 106),(R (R Z1737 u33 33) u42 42),Z2613,Z3769⟩,⟨Z901,(R u37 Z1970 37),Z2851,Z4040⟩,⟨Z1076,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3144 121),Z1076⟩⟩,⟨⟨(R u65 Z130 65),(R u27 Z1358 27),Z2435,Z3522⟩,⟨(R (R Z562 u76 76) u91 91),Z1810,(R (R Z2698 u100 100) u124 124),Z3866⟩,⟨Z933,Z2011,Z2888,Z4124⟩,⟨(R u21 Z1133 21),Z2276,(R (R Z3210 u94 94) u122 122),(R u21 Z1133 21)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1496 u94 94),(R Z2483 u80 80),Z3611⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R u101 Z1891 101),(R Z2777 u53 53),Z3982⟩,⟨Z989,Z2051,(R u57 Z2924 57),Z4146⟩,⟨Z1180,Z2332,(R u96 Z3294 96),Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1224,Z2382,Z3375⟩,⟨(R u1 Z421 1),(R u96 (R (R Z1653 u80 80) u94 94) 96),Z2580,Z3706⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1936 101),Z2824,Z4016⟩,⟨(R u21 Z1049 21),(R u106 Z2154 106),Z3105,(R u21 Z1049 21)⟩⟩,⟨⟨(R u1 Z99 1),Z1296,(R u79 Z2415 79),Z3488⟩,⟨(R u106 (R u78 Z504 78) 106),(R Z1761 u100 100),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3811⟩,⟨Z908,(R Z1983 u167 167),Z2858,Z4045⟩,⟨(R u21 Z1081 21),Z2201,Z3166,(R u21 Z1081 21)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2450,Z3546⟩,⟨(R (R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44) u140 140),(R u36 Z1819 36),(R u101 (R u85 Z2745 85) 101),Z3900⟩,⟨Z943,Z2020,Z2898,Z4129⟩,⟨(R u21 Z1143 21),(R u37 Z2285 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1143 21)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1524 u14 14) u32 32),(R Z2487 u80 80),Z3639⟩,⟨(R (R u78 Z722 78) u94 94),(R u101 Z1896 101),Z2792,Z3992⟩,⟨(R (R (R (R Z1014 u4 4) u28 28) u52 52) u148 148),(R Z2058 u100 100),(R u57 Z2928 57),Z4152⟩,⟨Z1195,(R u106 Z2356 106),Z3304,Z1195⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 Z1228 96),Z2388,Z3412⟩,⟨(R u65 Z446 65),(R u96 (R (R Z1658 u80 80) u94 94) 96),(R Z2589 u122 122),Z3752⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1940 101),(R Z2832 u53 53),Z4025⟩,⟨(R u85 Z1061 85),(R (R u106 Z2166 106) u122 122),(R u57 Z3117 57),(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2420,Z3496⟩,⟨(R u12 Z516 12),(R u36 Z1773 36),Z2644,Z3818⟩,⟨Z924,(R u101 Z1988 101),Z2869,Z4084⟩,⟨(R u85 Z1106 85),Z2217,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1106 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u21 Z1449 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3551⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R (R u36 (R Z1843 u4 4) 36) u44 44) u52 52) u164 164),Z2765,Z3909⟩,⟨(R u27 Z953 27),Z2025,Z2904,Z4134⟩,⟨(R u85 Z1157 85),(R u101 Z2304 101),Z3258,(R u85 Z1157 85)⟩⟩,⟨⟨(R (R Z374 u4 4) u136 136),(R (R Z1577 u15 15) u32 32),(R u121 Z2516 121),Z3645⟩,⟨(R u79 Z765 79),Z1905,Z2796,Z4000⟩,⟨Z1018,(R Z2063 u100 100),(R u121 Z2937 121),Z4161⟩,⟨(R Z1208 u32 32),(R u106 (R u78 Z2362 78) 106),(R Z3311 u124 124),(R Z1208 u32 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
