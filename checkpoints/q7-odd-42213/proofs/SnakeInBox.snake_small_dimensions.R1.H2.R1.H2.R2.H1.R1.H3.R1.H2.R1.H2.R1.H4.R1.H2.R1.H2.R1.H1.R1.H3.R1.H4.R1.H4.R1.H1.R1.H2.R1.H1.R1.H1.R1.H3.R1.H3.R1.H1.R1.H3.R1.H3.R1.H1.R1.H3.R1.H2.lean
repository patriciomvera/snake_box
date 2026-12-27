import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2506950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126458199326806) (lf 57349) (lf 57349)) (lf 3288703013) (lf 62128917192721) (lf 2023669)) (node (lf 9731940485) (lf 3959873587) (lf 14564384981) (lf 141304291786976)) (node (lf 1212552) (lf 17114325179) (lf 53332689952801) (lf 3277119)) (node (lf 8412526037914533249156) (lf 5369266184) (lf 1941739) (lf 1597603))) (node (node (node (lf 1409359877) (lf 16108052592) (lf 1409359877) (lf 1409359877)) (lf 7449485359) (lf 6107603027) (lf 16443547861)) (node (lf 26940249612297) (lf 270245118056103956) (lf 9224371956933029675162) (lf 3293461)) (node (lf 14832328853) (lf 2097342) (lf 6913040483) (lf 3293515)) (node (lf 100616656707719) (lf 6241787981) (lf 1080994218401956012) (lf 17046986878))) (node (node (lf 7231862348606289805445) (lf 16040452239) (lf 50583239802948) (lf 17114816731)) (node (lf 1812127763) (lf 34088551759894) (lf 14832804045) (lf 3293473)) (node (lf 303139) (lf 55531042021381) (lf 9003074085041039229092) (lf 3178861)) (node (lf 26391030824968) (lf 6376005711) (lf 140203773452495) (lf 123157382692916))) (node (node (lf 22541129293831) (lf 132503030849681) (lf 47834326425623) (lf 69826438225983)) (node (lf 14295408787) (lf 16845889723) (lf 123710025162959) (lf 3309867)) (node (lf 55528894275589) (lf 56630687948871) (lf 135805324288167) (lf 100065222246416)) (node (lf 483373) (lf 16040845519) (lf 132507192107185) (lf 14362894422)))) (node (node (node (node (lf 286727) (lf 125359358771296) (lf 286727) (lf 286727)) (lf 7315234853) (lf 132505178595473) (lf 2007219)) (node (lf 13758734477) (lf 12550840499) (lf 1794139) (lf 3227907)) (node (lf 14496727176) (lf 17114325167) (lf 53332622835744) (lf 3178821)) (node (lf 25841275035655) (lf 1695949) (lf 1941613) (lf 14362632278))) (node (node (lf 2483200005) (lf 4228243471) (lf 6107586579) (lf 17114783975)) (node (lf 114908697059465) (lf 134152566751380) (lf 6241869909) (lf 3277079)) (node (lf 14765211796) (lf 1614019) (lf 1876069) (lf 3227987)) (node (lf 127005875298439) (lf 7315628109) (lf 62129856897071) (lf 116559507521576))) (node (node (lf 4764803079) (lf 62125695688745) (lf 121510599237829) (lf 8255283293)) (node (lf 10403094675) (lf 135252212596902) (lf 69825498701915) (lf 3227941)) (node (lf 1351843) (lf 125907840311429) (lf 9003074085041038983332) (lf 3162479)) (node (lf 128104984289447) (lf 5302181903) (lf 9372026984762365821102) (lf 131953475846196))) (node (node (lf 1140924421) (lf 11879686289) (lf 47834259308566) (lf 69826371108926)) (node (lf 1745045) (lf 4094124085) (lf 17114603743) (lf 3260721)) (node (lf 99517413531813) (lf 118211393151111) (lf 9076870068535266394278) (lf 123154966773776)) (node (lf 1342104577880981538) (lf 1712209) (lf 132507191877809) (lf 1925315)))) (node (node (node (node (lf 1335429) (lf 139653010145376) (lf 1335429) (lf 1335429)) (lf 15906250925) (lf 132506252353681) (lf 2023603)) (node (lf 11745239183) (lf 12550824083) (lf 6376087635) (lf 3318163)) (node (lf 155037179789339) (lf 17114325179) (lf 141302345474265) (lf 3342661)) (node (lf 56627600613383) (lf 1695939) (lf 7584194605) (lf 15302156388))) (node (node (lf 10000343173) (lf 12819243183) (lf 14295916691) (lf 16577781943)) (node (lf 7674638247921714299016) (lf 1499191) (lf 6241820749) (lf 3195163)) (node (lf 12751945870) (lf 1613893) (lf 59930162274341) (lf 3211615)) (node (lf 26940786663461) (lf 14832738501) (lf 69826438291503) (lf 126455112319016))) (node (node (lf 9597689991) (lf 62125695672337) (lf 8117540287063797563540) (lf 8188166236)) (node (lf 46732801122323) (lf 4228358203) (lf 69825364451415) (lf 3211559)) (node (lf 1351717) (lf 1026937276495052932) (lf 56631493189671) (lf 3342703)) (node (lf 128104984289417) (lf 4058707078566841466894) (lf 62129856946225) (lf 117659958689846))) (node (node (lf 9731907719) (lf 16174686377) (lf 135804250415303) (lf 9445881521099734106302)) (node (lf 12147925125) (lf 69823216705591) (lf 140202699579599) (lf 3277107)) (node (lf 125906229469349) (lf 1035941177349128326) (lf 9076870067985174806694) (lf 139647641436176)) (node (lf 1925293) (lf 53331750412305) (lf 9445818464106941382832) (lf 123159530176596)))) (node (node (node (node (lf 1335443) (lf 139653278580836) (lf 1335443) (lf 1335443)) (lf 1062946280693858444) (lf 1080987069898670224) (lf 1859795)) (node (lf 13892706439) (lf 33538661720085) (lf 14832853203) (lf 3260685)) (node (lf 12550627475) (lf 17114325167) (lf 1153045214564942032) (lf 3162443)) (node (lf 88858040197222780681601030) (lf 1925339) (lf 13429734148748914294828) (lf 1925283))) (node (node (lf 13221601413) (lf 11745419407) (lf 1744981) (lf 1007707)) (node (lf 1204243) (lf 34638307581975) (lf 14832853205) (lf 3178785)) (node (lf 14899724430) (lf 6778691653) (lf 59380406452260) (lf 3195235)) (node (lf 216195324652584968) (lf 14832738445) (lf 140203907735783) (lf 100067638165556))) (node (node (lf 13355835527) (lf 11879702697) (lf 9003002018649834291348) (lf 2089087)) (node (lf 1220755) (lf 4228341811) (lf 12913288357382577635406) (lf 3162411)) (node (lf 55528894308389) (lf 5302181895) (lf 56631426072614) (lf 9663963152)) (node (lf 1044931881915957384) (lf 14027448463) (lf 62129789829168) (lf 15772074038))) (node (node (lf 11342520453) (lf 1466419) (lf 1108004270019068102) (lf 9408965512754617893054)) (node (lf 47832446984199) (lf 1432213954964701230) (lf 9371954918371161194702) (lf 3326269)) (node (lf 125905692565637) (lf 5436383241) (lf 132506789388457) (lf 12080930868)) (node (lf 1532067) (lf 62128917192781) (lf 811091) (lf 131955623329876))))) (node (node (node (node (node (lf 155653) (lf 15772336214) (lf 155653) (lf 155653)) (lf 4094042157) (lf 101553901350691461298487312) (lf 2056437)) (node (lf 11611021453) (lf 3691405331) (lf 15101272279) (lf 3162371)) (node (lf 14496727176) (lf 1564855) (lf 53332555735073) (lf 3309887)) (node (lf 8412526040113556504708) (lf 647245) (lf 1958123) (lf 14227767331))) (node (node (node (lf 2483101701) (lf 17047576702) (lf 2483101701) (lf 2483101701)) (lf 4228243495) (lf 5704933395) (lf 16443547829)) (node (lf 2951623176328392572936) (lf 32988905898004) (lf 1810525) (lf 3326229)) (node (lf 14832328845) (lf 17181425840) (lf 1594330349893869602) (lf 3342667)) (node (lf 127005875314855) (lf 7315529805) (lf 1957999) (lf 98967321215016))) (node (node (lf 1105927) (lf 8781505959783715618958) (lf 50583239802900) (lf 17114816699)) (node (lf 3422740499) (lf 104465887019174) (lf 1008927827197329612) (lf 3326241)) (node (lf 319523) (lf 11953940565911115702276) (lf 8707908163813707907236) (lf 3195245)) (node (lf 97318121824421) (lf 7449747535) (lf 140203773452463) (lf 125356405981236))) (node (node (lf 1140924423) (lf 11879686313) (lf 52232641372183) (lf 69827176546398)) (node (lf 117110136283283) (lf 12550824091) (lf 140202833862871) (lf 3326251)) (node (lf 88253503491431971867082756) (lf 56630687883271) (lf 128108608413863) (lf 13087408144)) (node (lf 385059) (lf 14966972559) (lf 141303419363561) (lf 15033983072)))) (node (node (node (node (lf 286739) (lf 126458870415456) (lf 286739) (lf 286739)) (lf 7315365933) (lf 132506252353741) (lf 2056439)) (node (lf 918828891648401540) (lf 12148170899) (lf 6376104027) (lf 3252619)) (node (lf 1269787) (lf 2089151) (lf 53332488618016) (lf 3195205)) (node (lf 56628003282983) (lf 1679555) (lf 7584194661) (lf 15033172003))) (node (node (lf 4630683653) (lf 7449600047) (lf 12470404365078758055954) (lf 17114783959)) (node (lf 114910844559497) (lf 1098977826827436180) (lf 53332555767885) (lf 3293463)) (node (lf 14765211788) (lf 1630403) (lf 59930162520133) (lf 3277139)) (node (lf 6715398561535624495238) (lf 14027432133) (lf 69826572574799) (lf 117659019165736))) (node (node (lf 2617434119) (lf 62125695688721) (lf 119311307415701) (lf 8255283261)) (node (lf 14161191059) (lf 135252682399910) (lf 53332690001999) (lf 3260709)) (node (lf 1368227) (lf 125908377182341) (lf 1892455) (lf 3211631)) (node (lf 128104447402121) (lf 7449862223) (lf 9372022478413690945710) (lf 139650057355316))) (node (node (lf 2751537157) (lf 16174686381) (lf 51682885550102) (lf 141304358985919)) (node (lf 12147925125) (lf 4094074925) (lf 140202699612375) (lf 3309873)) (node (lf 95119098552453) (lf 127007486173319) (lf 8781695141208057757862) (lf 125353990062096)) (node (lf 1433773) (lf 6510223439) (lf 9445818464107210014928) (lf 16107724912)))) (node (node (node (node (lf 1597573) (lf 126459138850916) (lf 1597573) (lf 1597573)) (lf 11611185293) (lf 1080987069898670284) (lf 2056419)) (node (lf 13892722831) (lf 1482805) (lf 8255168603) (lf 3326211)) (node (lf 1269907) (lf 12819292335) (lf 141302345474257) (lf 3227975)) (node (lf 56628540203047) (lf 1794255) (lf 62129722466349) (lf 15435874339))) (node (node (lf 11074084997) (lf 11879702671) (lf 14698602707) (lf 16577650871)) (node (lf 936845489248256140) (lf 34638307680295) (lf 12839366271999406669900) (lf 3277083)) (node (lf 14899429518) (lf 5704884293) (lf 59380406698052) (lf 3318163)) (node (lf 22542605918217) (lf 15906480325) (lf 13503521126143398363182) (lf 15771959336))) (node (node (lf 11208302727) (lf 62125695639569) (lf 9003002018649834406036) (lf 8188166204)) (node (lf 46732801122309) (lf 4094124083) (lf 69825364418639) (lf 3227943)) (node (lf 29140078370853) (lf 1630279) (lf 61029808136231) (lf 3252619)) (node (lf 792726454291169416) (lf 14027448519) (lf 62129856716849) (lf 123157516910646))) (node (node (lf 92918464454791) (lf 132503030800529) (lf 9076798002144061571270) (lf 9445881521099733975230)) (node (lf 14295408773) (lf 69823216672815) (lf 14967038159) (lf 3178813)) (node (lf 125905424130181) (lf 5436399685) (lf 132506789404901) (lf 11274616867)) (node (lf 1433763) (lf 6510223437) (lf 1007715) (lf 125358553464916)))) (node (node (node (node (lf 1597587) (lf 15772467302) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 1080987069898653840) (lf 1859763)) (node (lf 13892968591) (lf 32988906012708) (lf 16846135515) (lf 3178773)) (node (lf 14698111123) (lf 17248542897) (lf 1153045214564909264) (lf 3195211)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 132507057823949) (lf 16107044899))) (node (node (lf 11074183301) (lf 16040452263) (lf 51132995624981) (lf 1007675)) (node (lf 1543675923) (lf 34088551858214) (lf 123709890928845) (lf 3211553)) (node (lf 19327623184) (lf 5704818693) (lf 128108474179749) (lf 3228003)) (node (lf 26391030841380) (lf 15906480269) (lf 132507192058063) (lf 13087703092))) (node (node (lf 13356032135) (lf 132503030849705) (lf 1761367) (lf 69827243663455)) (node (lf 12147925139) (lf 8254906427) (lf 123710025195735) (lf 3195179)) (node (lf 55528088969221) (lf 6912925767) (lf 60480052314150) (lf 10939924496)) (node (lf 1044931881915941000) (lf 14966972615) (lf 62129789599792) (lf 131953610063926))) (node (node (lf 11342585993) (lf 3691421747) (lf 1108007568621101254) (lf 17249067249)) (node (lf 1252030384766599174) (lf 1432213954964668462) (lf 1843297) (lf 3162431)) (node (lf 125906229436549) (lf 5369282628) (lf 131957033582820) (lf 12214255651)) (node (lf 1925307) (lf 7584096337) (lf 811059) (lf 139652204838996))))) (node (node (node (node (node (lf 286725) (lf 131955757547606) (lf 286725) (lf 286725)) (lf 7315267629) (lf 132506252353743) (lf 2007267)) (node (lf 13758505101) (lf 92484965266054652776169490) (lf 15101272277) (lf 3187075)) (node (lf 1769620) (lf 17114325175) (lf 53332622934096) (lf 3326271)) (node (lf 1368103) (lf 745551) (lf 1925347) (lf 14228414548))) (node (node (node (lf 4630585349) (lf 139654083887216) (lf 4630585349) (lf 4630585349)) (lf 3154436111) (lf 6107619411) (lf 16443416757)) (node (lf 114908697059469) (lf 99517749035156) (lf 53332555817045) (lf 3211543)) (node (lf 10335977612) (lf 17181425840) (lf 15504023779) (lf 3178833)) (node (lf 127004935774343) (lf 6241755205) (lf 69826572574823) (lf 100066832859176))) (node (node (lf 1543577607) (lf 1450033) (lf 46734747664404) (lf 16846119099)) (node (lf 5570224147) (lf 1107989974220161190) (lf 1826911) (lf 3178789)) (node (lf 417827) (lf 125908377247941) (lf 9003056068993060733092) (lf 3309933)) (node (lf 92919941079177) (lf 6375989319) (lf 9372026984762366017710) (lf 126455917625396))) (node (node (lf 2751537159) (lf 97318390276241) (lf 51682885648454) (lf 69827176546366)) (node (lf 1220741) (lf 16845856923) (lf 15101321431) (lf 3178801)) (node (lf 88255274378863047984037892) (lf 12027736550504854511622) (lf 131407143297191) (lf 116557896908816)) (node (lf 483375) (lf 16040714383) (lf 132507192074417) (lf 15302418532)))) (node (node (node (node (lf 1161947396767268868) (lf 15772418144) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 11879686309) (lf 123709085556881) (lf 2023651)) (node (lf 9731956871) (lf 12550856883) (lf 6241869907) (lf 3260675)) (node (lf 155035032051730) (lf 12819325111) (lf 141302345490649) (lf 3227973)) (node (lf 30239321546759) (lf 1794253) (lf 62129722662989) (lf 15033720928))) (node (node (lf 4630814725) (lf 4058562945784431820814) (lf 14430150867) (lf 17114783927)) (node (lf 792713258540826760) (lf 1098977826827436180) (lf 6510321749) (lf 3326231)) (node (lf 14765162636) (lf 1728707) (lf 59930162520101) (lf 3178845)) (node (lf 8486285992611741450374) (lf 14832771277) (lf 69826572574767) (lf 123156577386536))) (node (node (lf 4764917767) (lf 26941055115281) (lf 134705007206597) (lf 8255152189)) (node (lf 945853788618653843) (lf 1107989974220161190) (lf 69825498701911) (lf 3309861)) (node (lf 1466531) (lf 954875284410613892) (lf 61029808365639) (lf 3285391)) (node (lf 97318121808009) (lf 6375989263) (lf 1974385) (lf 13087719478))) (node (node (lf 2751602697) (lf 132503030833297) (lf 119311441748167) (lf 141304358887647)) (node (lf 14295408773) (lf 1423171021246464044) (lf 14967070935) (lf 3326257)) (node (lf 125905692598437) (lf 127008023044231) (lf 9076843046387410583718) (lf 15771762704)) (node (lf 1417379) (lf 7583965263) (lf 9445818464107210014896) (lf 17047249022)))) (node (node (node (node (lf 1335431) (lf 15772450916) (lf 1335431) (lf 1335431)) (lf 15906218149) (lf 1008921229322190992) (lf 2056403)) (node (lf 113811198713999) (lf 33538661834773) (lf 4501428942933745877018) (lf 3350935)) (node (lf 1532059) (lf 140200551833775) (lf 1013431976714764496) (lf 3260743)) (node (lf 56628003266567) (lf 1925327) (lf 7315693645) (lf 15436374118))) (node (node (lf 13221568645) (lf 16040468655) (lf 14430134419) (lf 2056315)) (node (lf 936845489248256136) (lf 34638307680279) (lf 123709890978005) (lf 3293467)) (node (lf 14899724442) (lf 6778626117) (lf 59380406698020) (lf 3342687)) (node (lf 26940786663433) (lf 13758931085) (lf 13503584177088541343790) (lf 131952670539816))) (node (node (lf 13355786375) (lf 11215841098488869093392) (lf 9002984002601856041108) (lf 8188035132)) (node (lf 1243022085866012676) (lf 4094124059) (lf 12913153249393756520526) (lf 3309863)) (node (lf 55528357437477) (lf 5839118407) (lf 60480052543558) (lf 3187075)) (node (lf 1044931881915957412) (lf 14966989007) (lf 62129722499121) (lf 125356540198966))) (node (node (lf 11342520455) (lf 16174686353) (lf 999917878962176198) (lf 9445881521099197104318)) (node (lf 14295670933) (lf 1432179320012849198) (lf 17114587351) (lf 3244349)) (node (lf 99517413499013) (lf 4765294601) (lf 128108608659625) (lf 11275624488)) (node (lf 1532079) (lf 7583965261) (lf 1007699) (lf 126458065109076)))) (node (node (node (node (lf 873787397950718084) (lf 131956831289446) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 1728595) (lf 1728691)) (node (lf 927837190414786694) (lf 32988906012692) (lf 14832853147) (lf 3227925)) (node (lf 12550627475) (lf 1556656) (lf 1153045214430691536) (lf 3244363)) (node (lf 88859811120685952352403462) (lf 1679437) (lf 132507057823917) (lf 16107462768))) (node (node (lf 13221666949) (lf 12819226767) (lf 46734814781461) (lf 8523833435)) (node (lf 3422724115) (lf 34088551858198) (lf 15101305045) (lf 3244321)) (node (lf 19328139297) (lf 6778560517) (lf 130307497435301) (lf 3309923)) (node (lf 22542538801160) (lf 1695823) (lf 140203907735759) (lf 116560312827956))) (node (node (lf 891803995215036551) (lf 11879702673) (lf 52232641470535) (lf 69827243663423)) (node (lf 14295408787) (lf 4501284810151336230938) (lf 140202833862875) (lf 3244331)) (node (lf 29140078338053) (lf 5839052807) (lf 131407277777095) (lf 92368640737296)) (node (lf 385069) (lf 16040714439) (lf 62129655382064) (lf 139650191573046))) (node (node (lf 756683911430455428) (lf 3959857203) (lf 1108007568553951430) (lf 17249067233)) (node (lf 1252047976952643590) (lf 12819325111) (lf 53332690051153) (lf 3211583)) (node (lf 6641602578041397330052) (lf 4698177544) (lf 131957033582760) (lf 12215148598)) (node (lf 1053944579064430754) (lf 6510223377) (lf 679987) (lf 123159664394326))))) (node (node (node (node (node (lf 155655) (lf 139652339056726) (lf 155655) (lf 155655)) (lf 4094009381) (lf 123709085573265) (lf 2007251)) (node (lf 11610988677) (lf 12282405043) (lf 123159866687700) (lf 3195139)) (node (lf 1769608) (lf 1564847) (lf 53332622934048) (lf 3350935)) (node (lf 30239724216359) (lf 181425459019852) (lf 2056427) (lf 14362001443))) (node (node (lf 1409392645) (lf 7449468967) (lf 5839151123) (lf 134705476960436)) (node (lf 97316511015049) (lf 134152566751396) (lf 6510321755) (lf 3227927)) (node (lf 120956615032972) (lf 2097328) (lf 8634112179769926238370) (lf 3211601)) (node (lf 127005875364007) (lf 7315497029) (lf 62129856897103) (lf 13087604776))) (node (node (lf 2617319431) (lf 26941189333009) (lf 50583239688212) (lf 1144052309766652090)) (node (lf 3025491222364862709779) (lf 135252682399922) (lf 53332690034775) (lf 3195173)) (node (lf 811043) (lf 117111747289221) (lf 9003074083391570215076) (lf 3342701)) (node (lf 97318121824393) (lf 7449731143) (lf 8855513644349823500462) (lf 15772057652))) (node (node (lf 22541129293829) (lf 132503030833321) (lf 51682885648406) (lf 69827176415294)) (node (lf 1482901) (lf 1126004372998078618) (lf 15101321423) (lf 3211569)) (node (lf 88255274414894044026257412) (lf 127008023109831) (lf 9076870068535266394310) (lf 117657408552976)) (node (lf 483363) (lf 8781650092566125265038) (lf 141303419363537) (lf 15436636262)))) (node (node (node (node (lf 1106053) (lf 131956428636256) (lf 1106053) (lf 1106053)) (lf 11879686285) (lf 132505178579089) (lf 2023635)) (node (lf 113809185431687) (lf 12282388627) (lf 8255152219) (lf 3293443)) (node (lf 155037179535378) (lf 140200551866551) (lf 123709890961617) (lf 3293509)) (node (lf 56628540153895) (lf 1925325) (lf 7584194637) (lf 15301640227))) (node (node (lf 9463472261) (lf 11879702695) (lf 14698586323) (lf 16577781975)) (node (lf 936828446616682632) (lf 134152566636692) (lf 6510321741) (lf 3162395)) (node (lf 14966841499) (lf 1859779) (lf 55531981545509) (lf 3342685)) (node (lf 1384489) (lf 15906513101) (lf 69826438291535) (lf 125355600674856))) (node (node (lf 4765048839) (lf 62125695672361) (lf 9003002018649834406084) (lf 7315628093)) (node (lf 1220629) (lf 1531963) (lf 69825498701903) (lf 3326245)) (node (lf 1859747) (lf 1026932878448541828) (lf 61029808365607) (lf 3309935)) (node (lf 128104984289445) (lf 7449731087) (lf 62129856946257) (lf 116560447045686))) (node (node (lf 9740061023700435124228) (lf 11879653521) (lf 122610110881991) (lf 9445881521099734106334)) (node (lf 14295670933) (lf 1564735) (lf 17114587355) (lf 3162419)) (node (lf 99517145063557) (lf 963883583311200390) (lf 9076870068535266164902) (lf 131951059927056)) (node (lf 1532077) (lf 62128917192783) (lf 8892402629997261095088) (lf 117661971955796)))) (node (node (node (node (lf 1597575) (lf 131956697071716) (lf 1597575) (lf 1597575)) (lf 15906218125) (lf 1080978823360118928) (lf 2056371)) (node (lf 11745222791) (lf 29140480991253) (lf 14967087323) (lf 3211529)) (node (lf 1794203) (lf 17114325175) (lf 1153045214564942040) (lf 3342663)) (node (lf 56628540137479) (lf 1794243) (lf 7315693613) (lf 1925155))) (node (node (lf 11074117765) (lf 12819226791) (lf 14698569875) (lf 1040507)) (node (lf 936845489248239752) (lf 30239992635415) (lf 15101305051) (lf 3326235)) (node (lf 122058542629006) (lf 5167947781) (lf 55531914428452) (lf 3162467)) (node (lf 26940786647049) (lf 15906611405) (lf 13503584176538181550126) (lf 139649252048936))) (node (node (lf 11208351879) (lf 11216124826914795126800) (lf 9003002017000365523092) (lf 7248511036)) (node (lf 1243039678052057092) (lf 8254890043) (lf 12913288357932669026382) (lf 3326247)) (node (lf 29139809902597) (lf 6912860231) (lf 60480052543526) (lf 3219847)) (node (lf 1044928033423917192) (lf 16040730831) (lf 62129789829200) (lf 126456051843126))) (node (node (lf 9731907717) (lf 8855234388183685070992) (lf 1108007568621101266) (lf 9445881518900173848766)) (node (lf 47832446984211) (lf 1432213954964701238) (lf 17114587343) (lf 3309885)) (node (lf 125906229502117) (lf 5436399625) (lf 132506789404841) (lf 12080021539)) (node (lf 1925295) (lf 5436448785) (lf 1007667) (lf 15772319828)))) (node (node (node (node (lf 1089541) (lf 139653412798566) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 5839167571) (lf 9224480056518695862450)) (node (lf 1187857) (lf 29140413874196) (lf 16846119067) (lf 3277077)) (node (lf 10403094669) (lf 17181425840) (lf 1859683) (lf 3260747)) (node (lf 127005338443943) (lf 5436448837) (lf 130307497500845) (lf 17046683683))) (node (node (lf 13221798021) (lf 16040583343) (lf 51132995510293) (lf 8523833403)) (node (lf 5570207763) (lf 30239925518358) (lf 15101305037) (lf 3277089)) (node (lf 1335331) (lf 55531042086981) (lf 9003074085041039229124) (lf 3342691)) (node (lf 26391030841352) (lf 5436465223) (lf 140203907735727) (lf 117659824472116))) (node (node (lf 1122313) (lf 16174686383) (lf 52232641470487) (lf 69827243532351)) (node (lf 12147925139) (lf 12819325083) (lf 15101321435) (lf 3260715)) (node (lf 55528894341157) (lf 6912794631) (lf 131407277777063) (lf 98965710602256)) (node (lf 368675) (lf 13893165199) (lf 132507192107217) (lf 14228676692))) (node (node (lf 1207006484530044932) (lf 3557187603) (lf 123709622509781) (lf 17248952545)) (node (lf 14563844233) (lf 1564859) (lf 53332690051105) (lf 3244351)) (node (lf 8412490009117514285188) (lf 5369282568) (lf 131957033566376) (lf 1597475)) (node (lf 1417261) (lf 7583965201) (lf 67076786634802) (lf 125358687682646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1192413c35b08c9 0x184416548298996 0x182415742c38586 0xa1c16342a5854a) (w 0xb2e0b782a4855f 0x18dc333482b81e2 0x20be20f8466905b 0x1102418c2130249)) (q (w 0x7f2419c6510bea 0x199a180c3010612 0x19f428e43098bea 0x20de1da808a906b) (w 0x20e631584f108e5 0x152241dc35b08d5 0xaea2a1c5430c0a 0x5940f482f3030e))) (q (q (w 0x1a1434586c50dba 0x152600686830d12 0x15a241ec1c70639 0x199241fc6110c36) (w 0x185433748418b4a 0x137c1cd48438c1e 0x181c228484589ce 0x9ec15e445188b2)) (q (w 0x211e20f844288b3 0x1952424c62b08ed 0x183c23d484b8c6e 0x1804154447588ea) (w 0xbfc18381fc88f7 0x213e2908554909b 0x1eb2428c7570e35 0x145a429c7a9090a)))) (q (q (q (w 0x215e27488558cfa 0x14da42cc3170585 0xc5c163485b8bf2 0xb1a42fc62d10bb) (w 0x18dc33148618c66 0x219613d829e90c7 0x198a433c4e508ed 0x1992434c4650bea)) (q (w 0x1d5c358486b8c6e 0x21b635280fa8d63 0x402437c6a501f9 0x98c0fe487181ce) (w 0x8c010886490e7 0x8a411282ba90eb 0x8a61388326844b 0x1fea348c6910d55))) (q (q (w 0x176a355c7cb01de 0x1ccc39048778b4a 0x21e60f483870dc2 0xaa243dc1a10591) (w 0x38e071887d8516 0xf261e483cf10d1 0xc921e7c1690549 0x1a5437148698616)) (q (w 0x10b422946e383d2 0x220631682c690ff 0xc0c441c1a10585 0x221e06c8100910b) (w 0xb1a444c30b0271 0x17ec29b488b851e 0x212627a8848911b 0x1bfc353c7530d4d))))) (q (q (q (q (w 0x39c07487bc911f 0x1ab634a86ac9123 0x332449c20d03f9 0xa1c15448958226) (w 0xc3e18781fc912f 0x14da44cc303058d 0x139423a489b8a42 0x227e31e8666913b)) (q (w 0x2286307861d0591 0x7a2451c5fd0889 0x13a428d46e18dc2 0x19a62d28668914b) (w 0xf6c24b83b10735 0x2222453c51b0a3a 0x39c084488989d2 0x22ae31982c89153))) (q (q (w 0x22b60a5814d0efa 0x2b2457c0e50211 0x191430f411f823e 0xe1c428874a9163) (w 0xcc41bd48b38b66 0x22de3a98688916b 0x168245cc00d0dba 0x22ee29f8545042a)) (q (w 0x1684108821503b5 0x3445b871c917b 0xd2c45d48b7870e 0x230613d829a917f) (w 0x14d2461c7530e39 0x133423248c58be6 0x232613d82ba918f 0x14ca349c6950d25)))) (q (q (q (w 0x187a34ac4410bf2 0x10cc32288cb851a 0x21f606f887c8c8b 0x7f2466c1590375) (w 0x107c23248cf851a 0x234e31b865091a3 0xc8246ac1590a6d 0x162c3ed48d785fa)) (q (w 0xfec28548d98faa 0x237632181fc91b7 0x3246fc3390881 0x110a344c68b0d12) (w 0x4d2345c29f0bfa 0x10cc45848e1822a 0x238e19c87c29163 0x1942472c5890bdd))) (q (q (w 0x233c16348e7874e 0xa9a467c14b034e 0x162c3da48e9850e 0x23b61fd837e91d7) (w 0xc72095c1150255 0x22e40f448ef84de 0x23c619885449173 0x7a2479c3fb06f5)) (q (w 0x17ec15d46dd8dba 0x110c2fa865091eb 0x23e62f9853291ef 0x195238ec71d070d) (w 0x23f622088fb8bea 0x128247fc33906f5 0x240632084ef022e 0x1102481c0810259)))))) (q (q (q (q (q (w 0x1a0c00649058956 0x44c09a46838d0a 0x241e181831c8d0b 0x2372484c2450639) (w 0x13bc33c48dd8b0e 0x243613d82be9217 0x1512487c5fd057d 0x162c32849118696)) (q (w 0x24560ac81bc9227 0x195248bc1130251 0x1d5435749198bee 0x246e13680b28d5f) (w 0x24763d584cd0f6d 0x247e218828f0c3d 0x19e2490c0e11129 0x1dc05749238622))) (q (q (w 0x249608b8128815f 0x110a493c05f06fd 0x10b423b4929819e 0x24b625186509257) (w 0xb8e17282e30c3d 0xb962c882eb0ca5 0x1cc2497c05f0201 0x1364428c38710a2)) (q (w 0x2be04080ae89b3 0x272491c6431245 0x139428a49318472 0x15141d985409267) (w 0x24de1988450926b 0x150249cc3d30a29 0x10b422a493b8b12 0xa7c2fd8534927b)))) (q (q (q (w 0x25062fc8554927f 0x24405a494388d2 0x251e2d28662928b 0x11124a4c5c303f9) (w 0xa924a5c33910b6 0x19ca4a6c327041a 0xcc42a3494f89d2 0x254e290855692a3)) (q (w 0xa9a385c7570e15 0x7be0f7828902fe 0xa924aac05b0591 0xf742e4495782a2) (w 0x256e109812c92b3 0x25762d785b110f1 0x15a24afc5f90ab1 0x14c08349618a4a))) (q (q (w 0x97c46b81fc92c7 0x21124b2c32704d6 0x2132422c7bb0f8e 0x259e190832704d6) (w 0x25a620284e10a35 0x25ae20584bf0a39 0x25b626d84b70a2d 0x15c24b7c58b0ca5)) (q (w 0xfa428e497186a6 0x25d6177882c92e7 0x4124bbc58b0a71 0x11424bcc1070062) (w 0x39c152497b8946 0x25fe1ff838092fb 0xc8419382691099 0x90e04882429303))))) (q (q (q (q (w 0x14844c1c35b0ab1 0x261e2d18554930b 0xd6c4c4c95f08d1 0x263617e81fc9317) (w 0xb124c7c11505cd 0xa924c8c62d060a 0x255a4c9c0310066 0x4540944957819e)) (q (w 0x265e4af8464932b 0x16943fa499986b6 0xd6c402499b8ff2 0x267e1ad8468933b) (w 0x15b2118c2311125 0x3bc22a489380aa 0x268e2d288629343 0xa9a4d2c5710af9))) (q (q (w 0xe024d3c6050c36 0x10b44d049a98662 0x1a4c00649ab8c4a 0x15cc317856c8d27) (w 0x8442a349ad8a4a 0x26be03683808423 0x17724d8c2ef0641 0x6a416449b387fe)) (q (w 0x20941298770936b 0x26e61ad855a936f 0xc3a4ddc0910271 0x18c4157430f862a) (w 0x26fe17782c2937b 0x16942ec49c1830a 0x27162d186789387 0xb0c4e3c2390271)))) (q (q (q (w 0x14842ac49c98626 0xc1431682ae9397 0x273e1ad837c939b 0x1fe24e8c8dd0ce1) (w 0x1daa4e9c76504a6 0xc924eac81704a6 0xac445649d7909a 0x27662928566915b)) (q (w 0xb0a4edc03508a9 0x16fc46e49dd8606 0x1c324efc6770ce6 0xc9a461c3871186) (w 0xc4433949e184d6 0x19da4f1c8dd03fa 0x5fa33ac6750c16 0x20da33bc0370426))) (q (q (w 0x15c49848378072 0x19de0a486769263 0x172a323c5870c8d 0x160c2e345cb8b06) (w 0x17162c185c48b8f 0x149a1b8c32b06e1 0xcac1b74527865e 0xd36194834c86df)) (q (w 0xd421a7c329069d 0x52c0d543518652 0x6b60a581ac8357 0x16822e4c5830b91) (w 0x5240bf45a18b02 0x5f60a4817c82ff 0x60a0c0c1490301 0x12044d541838292))))))) (q (q (q (q (q (q (w 0x8c60a482309357 0xaa24acc58312b1 0x184423d49e581ce 0x6660a1819888f7) (w 0x66a0cec1430339 0x514142419b8286 0x58e0a08162850b 0x59a0b2c14102c9)) (q (w 0x188448841678282 0x268631289a09223 0x233a453c329114d 0x160445e48cf8c62) (w 0x7be0fc81ee917b 0x22fa1e4c4d30791 0x5042a448bf8c42 0x1a3e347800c8a93))) (q (q (w 0x32343c6870019 0x1b640f4400d8d1a 0x1b6636d81e88d1b 0xa120f4c6df03d1) (w 0x1bbc14246db8de2 0x1b7e38c8386850b 0xe1a377c71b070d 0x1c841c346f18e3e)) (q (w 0xe1e39183868e33 0x10aa38dc7290855 0x1cec291442b8e56 0x1c8639f85228e3f) (w 0x148a391c7390a45 0x1cdc29147298e7a 0x1bee3aa86fa8a47 0x1a32395c7550e91)))) (q (q (q (w 0x1d54142468d8eaa 0x1b7e3aa86de850b 0x1b1a291c7550a45 0x1d5c3a146c78eae) (w 0x1a1e3ab86868e6f 0x1bba36cc7570db1 0x1d5c39146ef8eae 0x1a763a9869c8e47)) (q (w 0x1b4a364c7530d91 0x1d4c38646d38ea6 0x1c4e3a987128e1b 0x1c7a38dc7530e35) (w 0x1d34365471f8ea6 0x1a663a686988d97 0x1c52374c74d0dd1 0x1d3400647158e9a))) (q (q (w 0x7a63a681e8801b 0x1a82378c74d0de1 0x1ccc35a46a18e66 0x1b0639986c08d6b) (w 0x1a3a387c7330e1d 0x1ccc38c468f8e66 0x1c1638387048e33 0x1ada367c7070d9d)) (q (w 0x1c1c36b46b78e0e 0x1a8e38386a28daf 0x1b0a37cc7070df1 0x1c1c37646c38e0e) (w 0x1c1e3f4801c8ddb 0x721c8c3910039 0xca400e432d865a 0x1cce3bf801c8653))))) (q (q (q (q (w 0x72195c32b0039 0xe2c00e432f865e 0xe5e1cb801c8717 0x7239cc7a70039) (w 0x1f7c00e473b8fca 0x1cfe3f6801c8e7b 0x723a1c7eb0039 0x1f3400e47498fc2)) (q (w 0x1d4e3f3801c8e9b 0x723aac7e30039 0x1d8c00e47578f76 0x6e00d839a803b) (w 0xe6a3b1c7810735 0x5c1cd40138026 0xe6e3cc8762802f 0x149a383c7990e0d))) (q (q (w 0x4fc3994527829e 0xcbe0a7832e8e67 0x1ca2390c1470e41 0x51c2914729828e) (w 0x1c8e0a387228a47 0x1ce238fc1470e3d 0x1e4439d47398eea 0x1cf63c2873c8e77)) (q (w 0x1d0a39fc7a10e7d 0x1e243a447438f3a 0x1d363be874c8e93 0x1d523a9c7950ea5) (w 0x1de43ab47558f1a 0x763ad801c8eaf 0x24fa3adc8cf0585 0x16242a3476382b2)))) (q (q (q (w 0x1e060ac85388eff 0x1e9e0ac888d0535 0x1eee13f827d1171 0x68c3e6c6310ad9) (w 0x1f8613d829c8fbf 0x1f8e0b8828b0555 0x1f9606e80ed0e71 0x1f123f3c58b1365)) (q (w 0xd7434447e986b6 0x1fae233846b084e 0x1fb63e485a50f89 0x15a2467c3391031) (w 0xc2c19049e78346 0x27ae0ac829a93d3 0xc8412e82691319 0xcc422b498d864e))) (q (q (w 0x25bc2fb89ea93db 0x27c601d82a693df 0x4b20f7c1ef0512 0x19424f9c2a50cee) (w 0x22da4fac5350be6 0xe0245bc4230842 0x54429b49f787f6 0x110406785f9054a)) (q (w 0x131423e49f9888e 0x228e451829c93f7 0x27f60c581911171 0x7be14481ef0551) (w 0x27fe134825d03f9 0x155a500c2ef0639 0x280e29085a5031e 0xe1a44fc4c9113d)))))) (q (q (q (q (q (w 0x12521fcc3ef07f2 0x3040874a058c7a 0x281e144898e8183 0x6ea504c7290bfd) (w 0x332505c1430282 0x37c089828b086a 0x283e2528386941b 0x2262508c2830579)) (q (w 0x28563198a13850e 0xb7250bc52b0bfd 0x12942204a19821e 0x129426485069437) (w 0x287e0ce81ba943b 0xbde17b81e505f5 0xbee181830b0fb9 0x19e2510c5fd0579))) (q (q (w 0x8340bf4a2389ea 0x289e0c78558944b 0xaea514c30b0ce9 0xce41c04a2b8bee) (w 0x28be2d585d6945b 0x1cfa518c18d057d 0x28ce4118013002e 0x5040a385350f1d)) (q (w 0x28de2d285d6946b 0xc9251cc58b0a65 0x18dc4b74a3b8606 0xbb251fc7f3147b) (w 0xb5c34686f38de6 0x1a02520c6570ca2 0x290e193831d060a 0x1c02522c6df0de5)))) (q (q (q (w 0x291e16882f903d2 0x236a524c3fb0bb5 0x6dc1c04a4b895a 0xed401c834e949b) (w 0x3d40968457149f 0xa042ff4a518c4a 0x2956279847494a7 0x19e252bc63b0ca9)) (q (w 0x8843324a598c56 0x19ec4344a5b843e 0x297e19c869494bb 0x296a530c63308f1) (w 0x28ae10f821d1456 0x298e12b868d0dc9 0x1c92532c02b0a71 0x8741604a678dbe))) (q (q (w 0x87c15d4a69843e 0x29b629085fe94d7 0x29be0a181410379 0x1a52538c2030cad) (w 0x1942539c595067e 0x29d62ca839f11f2 0x254a53bc04d0ab1 0x14d253cc221043a)) (q (w 0xf2c2aa4a7b8a42 0x12c53b4a7d878a 0x29fe015853694ef 0xbe2540c2ef0575) (w 0x16e42f84a8385b6 0x2a1e2908532950b 0x14e2532c15b14c9 0xb32544c3a50752))))) (q (q (q (q (w 0x18fc3334a8b8c66 0x2a3e1d48532951b 0x14e2548c5b90ce9 0xf0c3314a938b2e) (w 0x194a54ac4cf0a12 0x17fa54bc5970406 0x194a54cc6490a5a 0xfac1bf48f991f2)) (q (w 0x2a7601f83289537 0xe0254fc64f0a71 0x231454b4aa187fa 0xa40de48c58b2e) (w 0x6c00b873a952f 0x8145384aa38026 0xabe31982ae94e3 0x1422552c185037d))) (q (q (w 0x3d422b4aa787d6 0x2aae17786669553 0x11d254ec1491539 0x199a556c353098a) (w 0x9d44124aaf899e 0x18fc3324ab18ee2 0xe7c1d188329567 0x2ade1358322956b)) (q (w 0x277e33d830b13be 0x2ae638c87450b31 0x1d442d94abb8416 0x2afe31c8654957b) (w 0x6c00980170e91 0x3d444b4ac19006 0x6140de4ac38c4a 0x2b1e2108440958b)))) (q (q (q (w 0x9ac12f830113a1 0x9d419149d18cf6 0x2b2e20e84409593 0x114c22a83b1069d) (w 0x2b3e21a847c959b 0x1c62568c0171539 0x1c72569c4cf0992 0x286a56ac4cf0992)) (q (w 0x6c5194a1b8842 0x13d43fd4a339046 0x2b662db85d895af 0x19e256dc58b0bb9) (w 0xf4c2094add87ba 0x9ac12f81fc95bf 0x161c337882295c3 0x5340a482a695c7))) (q (q (w 0x2b8e2c18ae295cb 0x17fa573c35308f9 0x162c34a4ae9856a 0x9d43b64695895a) (w 0x2bb631c865095d7 0x6aa577c1170249 0x2bc62b685670476 0xaa2293c5850a4d)) (q (w 0x63c0dd49f193e2 0x2bd611f85c695e7 0xcb224dc49b0c8d 0x2140964af7886a) (w 0x2bee07a82a895f3 0x58a57ec18f0b6d 0x51415f41638d9e 0x16542994aff8286)))))))) (q (q (q (q (q (q (q (w 0x64c15d4b01866a 0x2c160cb82be9607 0x2c1e1e183bf0aa9 0x17fa584c35306f5) (w 0x13ac2394b0b84f2 0x15741ee8370961b 0x19ac17086468abb 0x3435480fa8cd7)) (q (w 0x4cc11e809c961f 0x162c2ec423d826a 0x19f44a683009623 0x2c4e1818320929b) (w 0x27e258ac3050641 0x14c0d649f98672 0x26d631889b4962f 0x2c6619c858b11f1))) (q (q (w 0x2c6e31485b913a1 0xdc258ec33906f9 0x120c4334b1f80aa 0x2c862c4854290cf) (w 0x15c2449c0531125 0x15940d64b2380a6 0x1422592c05b0476 0x3940964b2787f6)) (q (w 0x11e2595c0871653 0x10042ee4b2d9142 0x2cc62628504965f 0x2cce2d383570aa9) (w 0xc8259ac23504ed 0xdea59bc9e10602 0x33c4234b3986b6 0x8e431881ac9677)))) (q (q (q (w 0x2cfe134831c967b 0x265a493c9270201 0x20b417782c3030a 0xfec282499786b6) (w 0x36407287389683 0x2d1629285409687 0x3945a3c0770201 0x2d2e1fd85dc9693)) (q (w 0xf425a6c5ab0cc5 0x16ac1aa83c98792 0x2d3e19c853687a3 0x27d25a8c9ff0639) (w 0xce42234b5382a2 0x122c248844296ab 0x50c0a282ba96af 0xc8416f823096b3))) (q (q (w 0x18dc2ff42df864e 0x22be03c88ae96b7 0x4e25aec27b0bfd 0x2d8633a8b5f8482) (w 0x19ba5b1c1710549 0x294a5b2c6290b72 0x12044244b6785ae 0x18044334849885a)) (q (w 0x138449c4b6988a6 0x2dae0e185689273 0x21a25b6c62f08f1 0xb7c1524b6f84e2) (w 0x2dc6274867485bf 0x16f62de84f70ce9 0x394096802f0205 0x11dc1ed8478805f))))) (q (q (q (q (w 0x2dd603d810096e7 0x2dde22983b108a9 0x14ca5bcc36908e9 0xd342a24b7b8c96) (w 0x19bc57a867296fb 0x2bd6067829c8cdf 0x21aa5bfc84d0639 0x17a41914b818b4a)) (q (w 0x2e0e21884528bd3 0x114a5c2c2170b41 0xf5c33a4b87897a 0x12fc28a4b8987aa) (w 0x2e361ff85da9717 0x2da5c7c0e70209 0x2e4e2078b91810a 0x4a25cac69d0de9))) (q (q (w 0x12b42204b9781ce 0x3bc240887e9733 0x2e6e219847690ff 0x2e7621984ed08ed) (w 0xb225cfc0e908a9 0xfa428c4ba1851e 0x2e9606781009747 0xaaa5d3c1a30591)) (q (w 0x2cb25d4c0ef0c4a 0x2cb6319805300aa 0xaaa495c6331255 0x188c0b88bab81b6) (w 0x2ebe369819c975b 0x332109c21302f9 0xb9a08dc4370236 0x6c39e411d823a)))) (q (q (q (w 0xb9e3fb80170026 0x2bda21bc311140d 0x18bc23a847706da 0x364072873c940f) (w 0x8d611a85c895ef 0x2ec60b88289054d 0xb12439c25910e5 0x107c2344bb38c62)) (q (w 0x2ede3148566976b 0x15a42b5862f06dd 0xea424583869773 0x232e31888ca9777) (w 0x2ef617882f310f1 0x6625dfc03f02f9 0x2f062aa8559044e 0x27a25e1c5250fbd))) (q (q (w 0x34c34949e98cfa 0x12b447e4bc581a2 0xa43498bba91fb 0xa6c32a829d0ca6) (w 0x2f2649882c2978f 0xc601d803103a5 0x2c323ddc7bb0539 0x1152586c62b0866)) (q (w 0xbac32a4bcb81ba 0xd9c1f1847c979b 0x121c0824bcf813a 0x2f4e1b9850497a3) (w 0x9ec13f802d161d 0x2c3e21f829d0546 0xd245eac59f0a8d 0x2f0e2ba8bc297af)))))) (q (q (q (q (q (w 0x1b2407c8a3102c9 0x2f6637086dd0d1e 0x171a5edc2090cad 0xa6a5eec24107ca) (w 0xc825edc2eb17b6 0x2f861828bdf8cfa 0x3e415f804f08d1 0x25e406c873297c7)) (q (w 0x6e43b94be5820a 0x1e43f187328373 0x50c4c147e380ea 0x18e42ff4983828e) (w 0x1e3c2c58a3497cf 0x2fa60738896946b 0x189457d4beb8c46 0x2fb619c878295f7))) (q (q (w 0x2fac3c7853715f6 0x2fae14381470282 0x2fbe0a38141169d 0x181c0664bf18f1e) (w 0x2fd62c589f497e7 0x25825fbc67d0f15 0x2cb40834961834e 0x2fee122832297f3)) (q (w 0xdea5fec2ef16b1 0x24245054bff874e 0xecc1a64c018ee6 0x301630a847c9807) (w 0x107c2ff4c078cf2 0x198a604c147028a 0x6f2605c637099a 0x29ba606c77300be)))) (q (q (q (w 0x2d62537c0e7125e 0x1dec1388c0f9402 0x29bc3b94c1197d6 0xecc45e4c119822) (w 0x39c2a085450fc6 0x29bc3b9857502e2 0x1e6c51a86230a4a 0xf4c5dc47e39822)) (q (w 0x188c5d848bd8ad6 0x2fac607877a946b 0x1e5c09f8a3510e6 0x2fac3bd8bfd1802) (w 0x2ec621085fe94df 0x14dc19889ab17d9 0x29bc3c781470282 0x1e3c1ad87868f1f))) (q (q (w 0x50c3f187930ab2 0x1d4080478f828e 0x1e414787328fc7 0x68c3f181010592) (w 0x15dc0ec47338c62 0x9c40dc4a6f84e2 0xc7432c8681048a 0x2d6417782f90642)) (q (w 0x414080848500be 0x79c0f181410286 0x4043998c0c8373 0x1e4c399c1410286) (w 0x1bec0dc877b1306 0x3a414f80d70d36 0x1e0c0a0800b000a 0x160a2878f0eee))))) (q (q (q (q (w 0x13142658bf70ce5 0xccc378835508ca 0x1e4c22086290e02 0x260c326879f05f2) (w 0xa6c31a86370c72 0x5145ac82ef1812 0x1ddc0f381e30282 0x6e6002841f0f1e)) (q (w 0x1d624c1c28d0589 0x17743b9840104de 0x9143c5879b1416 0xc8418e8be10cf6) (w 0x18dc32583030f3e 0x5040a2829b1812 0x6e43bd878f0eee 0x235c4394005800a))) (q (q (w 0x1d6622d8bd08373 0x1ddc0a08145053d 0x33c49b479b8f1e 0x24de1ea851c91af) (w 0x2582505c63d0bfd 0xfc1a649618c62 0x2fb61778bfa97d7 0x6ec5fbc245064d)) (q (w 0x2fc25fec1410286 0x104428d4bf18af2 0x11443108a4e8823 0xc9a527c453025a) (w 0x4fe3cb813f0372 0x4fc3bd89b116b1 0x168209fcbfd0ee6 0x191c30f41b9876e)))) (q (q (q (w 0x3f457f4797822e 0x26c6002800b0012 0xdec330855706c9 0x16641c18ab50a0a) (w 0x1a9435487370e2a 0x240a18b591362 0x19445f7800503be 0x51c2ff843d095a)) (q (w 0x77e3cd81450c6e 0xfa45f882710bdd 0x6f41c085a30ee6 0x4043c9805f0aae) (w 0x16240ef877b0e66 0x33c2ff8651087a 0x18dc340879b0b9a 0x5040a281430cb2))) (q (q (w 0x1e2c256813f028e 0x8bc41e8b168287 0x1ccc08081478586 0xa7c06783051486) (w 0x5043c78777028a 0xbe209fc13f0cf6 0x2bfc5ac80fd111e 0x2c004813f0ef6)) (q (w 0x1e7c00281e703c6 0x120424187830286 0x2f92004c0050f0e 0x1e1c0048107165a) (w 0x18842294005800a 0x24082400b897a 0x4fe06788648013 0x143bd81410012))))))) (q (q (q (q (q (q (w 0x2e12002c78f0eee 0x189443f40098776 0x50e13a8a5c8283 0x29ca0a2c63310f5) (w 0x19ec59b41df8962 0x79e3178bce83c7 0xf421ddc2011189 0xe2420c43d189a6)) (q (w 0x18342b744198836 0xa2c5d6441b8ad6 0x15ae1d08a74887b 0x21921e8c3ed07a1) (w 0x283c220456f82b2 0xfac03288b7178a 0x34c1bd837d07e6 0x12ac1c34715800a))) (q (q (w 0x148446a4733894a 0x1dce00d8ad08e6f 0xb4405d8a771171 0x6ec14f829b043e) (w 0x63c13d88c9057e 0x80c14d4777800a 0x63c13d87770376 0x1ddc010829e8eef)) (q (w 0x14840c781bd04f6 0x1c842ff477782b2 0x3dc15a86930ef7 0x119c416835d06b6) (w 0xce419d800508ca 0x1e0e20f8441083e 0xafa3c3c161053d 0xb4c15d478b831e)))) (q (q (q (w 0x23d42ab478f85a2 0xd3a3c9c221043e 0x14ee5bb803f0a76 0x14843cdc35b0aa9) (w 0xdec20e89ec8f3f 0x2054551487b88ca 0x223e2fc844290ff 0x135a45cc0470331)) (q (w 0x14ca462c6ef0e62 0x16362fc83350b1a 0x23d6315843308f9 0x26c607b8283057d) (w 0x27b625888e70881 0x14341869b01a9 0x23441e0837e941f 0x8040b34a7386aa))) (q (q (w 0x93c126840294eb 0x2ad606d81049547 0x422165c0ef0595 0x3bc0804ad1890a) (w 0xfec1fe876e95ff 0x7dc12c8b7e962f 0xa940b4862515ca 0x1f8c3834b3781de)) (q (w 0x2b941658b3703fa 0x5a415482890516 0xb2e31280ef054a 0x252259bc7e71041) (w 0x252631485710b06 0x6e622481b90a7d 0x5c009801b0039 0x24dc28b44498eda))))) (q (q (q (q (w 0x2d662568504926f 0x2e1607b80f9141d 0x110c223833b116d 0x2eb6002864f0b1e) (w 0x2f3e20584bf0a31 0x2f9624684910a09 0x2fbe10e82270bb5 0x253a5a6c5f51699)) (q (w 0x10fc3c0494f8616 0x5642c589f50ec6 0x10ae248842a97e3 0xaf415d804b01f9) (w 0x300602a847497fb 0x302631e84d10cc5 0x1426884d310f1 0x181430c8456981b))) (q (q (w 0x14241d085068c33 0x2576002895c981f 0x1a0a4fec00513f9 0x140064683800a) (w 0x1a1e0028686801b 0x1a4a45bc005116d 0x143444693800a 0x1a3e002868e8d13)) (q (w 0x1b8a370c0050dc1 0x1436e46e3800a 0x1a36002868c8dbb 0x7a236cc0050db1) (w 0x143f541e9800a 0x29060028a408fd7 0x298a43cc00510f1 0x145234a63800a)))) (q (q (q (w 0x2ef60028bbc948f 0x1eea587c005161d 0x145e347bb800a 0x2f160028bc4978f) (w 0x21e2002c00517b1 0x1b540cd4bd987d6 0x1a3c3704c118d1e 0x20fe41f82c89827)) (q (w 0x14940d185750ad1 0x305e03d81d2982b 0x17ba2e5c5cb0bdd 0x1b3260cc215041a) (w 0x66260dc1650d1e 0x41a0ccc6dd0da6 0x5c3aa4c1d80ea 0x307e406801b0026))) (q (q (w 0xdea610c693070d 0x23ea611c3eb06aa 0x309625684470532 0x155a613c18f1309) (w 0x2322614c2bf0bf6 0x11da615c19305e6 0x30be21a8c2d8c66 0x1472618c159053d)) (q (w 0x85c0964c338906 0x30de6008102986b 0x30e630e860f058d 0x30ee36f872d0965) (w 0xa6c14e80291835 0x30f60bc85429837 0x21e443582271191 0xba425884a9177a)))))) (q (q (q (q (q (w 0xf042eb4c3f85d6 0x14e2620c5ab0cc6 0x310e19c84450532 0xd740ca85b10ab5) (w 0xe1c38e8bc50e3e 0xd54232419590f2 0x1c82623c4d3188b 0x31261ad835d178a)) (q (w 0xa6a436c68710d9 0xdb42b64c4b82be 0x283a626c62f034a 0xfac45b4c4f8176) (w 0x132c263871c98a3 0x315611085b298a7 0x145262bc30f0cf1 0x308262cc3b7075e))) (q (q (w 0x18c45d34c5b8666 0x25c60c28970974f 0x1db413a8bf11041 0x56412281c100da) (w 0x9c459b844897e3 0x2fc43d98b3784de 0xe641ca838f048a 0x317e185882298bb)) (q (w 0x211c630c0cf0209 0x318c2718ac098c7 0x128c262882d1046 0x105c631c51d0a36) (w 0x31961cc8395071e 0x16142c18aa50ad1 0x14fc5f58540954b 0x1b4552860117d7)))) (q (q (q (w 0x31942b982710f66 0xe541c782450892 0xbbc2c285810732 0xc6c62e88150872) (w 0x16041c78bea98bb 0x2ac0834beb8b0a 0xe541c78c5d18c6 0x2ae18d82ef0732)) (q (w 0x212c26482e910f1 0x2b8a62ec3cb0b5a 0x131462e88230c52 0x12b42c785910a0a) (w 0x318e0c2856898bb 0x31765248c5d0bb9 0xc6c122882107f6 0x15cc516887e98cb))) (q (q (w 0x10541fe806d0bd6 0x1ecc63282750892 0x307c18d85810b06 0x17ae1cc838f072a) (w 0x112441083fd18b9 0x9142f5826f04e2 0xe3c1ca8c1f0636 0x18c460a45eb8732)) (q (w 0x31762568442945b 0x20b2055c0ab0bd5 0xc2c4118c65899a 0x9d44104c6785de) (w 0x31a61fe83fb0eda 0x1fdc635c0e90209 0xc0c3ec40ab8156 0x61446487d898db))))) (q (q (q (q (w 0x2fac3008569182a 0x17742c588150aea 0xbbc2c285830872 0x106c1988b0898df) (w 0xaec31081850a7e 0x9ec4d9858b102a 0xffc2c285810b06 0x1f6431889e69613)) (q (w 0x279e2c285831612 0x279c2ba87e710fd 0xbbc1228c6f0fee 0xe54137844907fe) (w 0x9c4410838f0732 0x2c2603681c093cf 0x2a92637c2750892 0x11245f5806d0c02))) (q (q (w 0xe3c12282750ae6 0x200a552c399072a 0x2b8c262846f11a2 0x24b428c4ae386a6) (w 0x20b443584c50b9e 0xdfc1f48ae30c6e 0x16142c1857106a6 0xf40804ae385de)) (q (w 0x18042a3834d006a 0x6fc0a8818515c6 0x16142c0838f0382 0x4fc0804ae38872) (w 0x17c464813f8366 0x2a944108ae318da 0x10e42f58bf1102a 0xc6c05582ef048a)))) (q (q (q (w 0x307a2f5c9e70f66 0x1204242880318ce 0x279e1cc8395071e 0x702552c5730ad1) (w 0x279c3fb4ae382b2 0x702055c0ab0bd6 0x1ecc2f5c151125e 0x91407782cb054a)) (q (w 0x4124f3c0ab0f8e 0x73c5b54beb81de 0x159a0e7c5850b06 0x160c5b5c56900b6) (w 0x25542b84bf18b0a 0x319e2c285830352 0x55429882ed0ca5 0x33c37a887f088a))) (q (q (w 0xa9c15286890c46 0xa0414181510046 0x6ec0df85f70bfa 0x6140e487b30576) (w 0xe641ca838f048a 0x21c2153c7d90f8e 0x319c153857100aa 0x16142c1804317e2)) (q (w 0xa9e3fb87c705de 0x12b44068ba306f5 0x21fc19c89f90946 0x11bc236861f0c46) (w 0xe541c7858706de 0x11b61a985850732 0x12b4406897306f5 0x21fc19c89f90946))))))))) (q (q (q (q (q (q (q (q (w 0xe541c783990c46 0x32c383497386a6 0x161c4f882a90c3e 0x7240d549f18b0a) (w 0x7dc2c189730ae2 0x159a5d1c2b10b0a 0x16142c18ba312e6 0x1f1c4f387f70636)) (q (w 0x91459b49738156 0xe641ca838f166f 0x160c23685709747 0x2e8c0d5446d8b0a) (w 0x7dc158897308da 0x27c4311887f0fee 0x1f1c18d89e7054e 0xe541c783990156))) (q (q (w 0x18044f242a798da 0x2ac3e382a708db 0x7c40e7817e854f 0x1c7438f852912fa) (w 0x107c26885ff13da 0x19941e5800f0a96 0x11f24b9c82d0c6e 0x25cc56089f186da)) (q (w 0xe541c7882d098a 0x1fdc62f82ef0732 0x1f1c30e827913ce 0x25ce15386110156) (w 0x279e4c980eb0201 0xa9c14589730e0e 0x15c2055c0ab0f8e 0x31bc2be42a786de)))) (q (q (q (w 0x5c429f81510f66 0x27e440a86230a8e 0xe641ca838f048a 0x2ac25685850b02) (w 0x120c3fb8c1f069a 0xe641ca838f0902 0x153c15d497393ce 0x18dc2ff86651747)) (q (w 0x9e420f82ef18be 0x39c44b87d90552 0x25cc40180ab1036 0x317e0c782ba92e7) (w 0x25cc3fb82cb0f66 0xaa444b82790fb2 0x2ac40d82ef01ce 0x5fc0e6810092e7))) (q (q (w 0x25cc31180e7054a 0x7365c789e703e2 0x317a4b9c18f037d 0xbbc63689e784f6) (w 0x317e3e387b31036 0xffc18588771045 0x9bc13884491042 0xe541c7824518be)) (q (w 0x734055881b0732 0x73616187d88157 0x6fc0c28877831e 0x1ecc055824500da) (w 0xe641ca82750892 0x2bcc3ec4c5f871e 0x63c16287d895e7 0x30942204c67830a))))) (q (q (q (q (w 0x13145a04c25895a 0x307c34084ad0cf2 0x176c1bb855a98db 0x31b433e88230b4a) (w 0xe541c785830b0e 0x1fdc0df88210732 0x1804304862118ce 0x317c3d980ab048a)) (q (w 0x152c2be4c67902a 0x16040dd81510a82 0x1eca637c7b30b0a 0x319c637818510ee) (w 0x205462f80ab048a 0x319e2c18b7090ef 0x198c606818b1371 0x2b02637c5a50c6e))) (q (q (w 0x19541688c6f0906 0x131428d85190946 0x198c2c7859107d2 0x18dc5c089c30bb6) (w 0xe3c63388230b4a 0x1ecc4108399072a 0x31c62d28a4898df 0x1314401841f104d)) (q (w 0x208c33886750c56 0x1fdc6378c1f18e2 0xe3c2c18587048a 0x20840558399072a) (w 0x1502637c87718be 0x18842c285810afa 0x19c43168af298e7 0x6e263ac5830b0e)))) (q (q (q (w 0xfa428d85190afa 0x7c433185db098a 0x18dc41086210b0a 0x6e46388c1e8373) (w 0x54463a88230b4a 0xe3c1228c6f18e6 0x152c0558399072a 0x1ecc40a8c5f1042)) (q (w 0x164443c41b990ee 0x1f1c07382aa90ef 0x9140dd815102b2 0x184431687d9031e) (w 0x2ac3d986710c02 0xaae0dc85870b06 0x19ec410858b1695 0xe3c1ca867d183e))) (q (q (w 0x9140dc82ab0732 0xb0c59681ac8557 0x7dc02f89730fb2 0x91408387b30a96) (w 0x1b45754b2d8156 0x1f6450189731042 0xce446a87c7055e 0x91459684810fee)) (q (w 0x6e43d985210156 0xe6456082ab1046 0x1b82155c38f072a 0x11b416348d585d2) (w 0x2ac61387d9050e 0xaae15587b30372 0x6ec236c1850585 0x6e40ac80ab048a)))))) (q (q (q (q (q (w 0x280e15587c70f66 0x2bca575c0ed15a1 0xaac3e381591406 0x6e63d981b9048a) (w 0x1004406867d16e1 0x9142c1858b0bba 0xe641ca826f0892 0x6e41388821071e)) (q (w 0x18444f242ab8156 0x306c3e34a038c02 0x1fdc43c82cb0502 0x3e425684a70c9e) (w 0x6bc41d850501ee 0xe641c78395183e 0x1f1c17487e095e7 0x1d408089e5019e))) (q (q (w 0xe540fb8139013a 0x19e443c86010c22 0x169c57984c5098e 0x176c2c785910b52) (w 0x10042c385830bba 0x1124190867d183e 0x2bce1c78399072a 0x160c2c3862b1445)) (q (w 0x2cb607481009447 0x12b44ee87f7107a 0x18b433c84c50a0a 0x288c4018af30fb2) (w 0x307c20085870b06 0xe5422483210cfa 0x9bc122838f0732 0x2ac0dc82711042)))) (q (q (q (w 0x9145c642ab8556 0xe641ca826f0892 0x9c441085a5071e 0x6e615588230372) (w 0xaae371858f1579 0x150c29f8601039d 0x2b8a0e7c5850b02 0xe3c2b9887f00da)) (q (w 0x1502511c399072a 0x15a440a8ae38c02 0x7040c2815102b2 0x9140368af3837e) (w 0x1ecc13a84490b02 0x16140dc881b04e2 0x160c1c783950732 0x16042c18af296e3))) (q (q (w 0x2efc29f4af38b0a 0x16040f88b8d8a82 0x70c5714bbf8b0a 0xdec1a9841b0ace) (w 0x160c0e7833107fe 0x6e440d85850b02 0xe641ca826f0892 0x1f9c22441c3871e)) (q (w 0x70c43f824504de 0xe3c1cc8b711042 0xb1c0d541c3872a 0x1504300860917e2) (w 0x6ec4668151102a 0x1ecc2c081f7030a 0x33c49741cf8b0a 0x1f6443f856f0fcf))))) (q (q (q (q (w 0x15a43008631177e 0x70c3d98af3039e 0xe541c78583048a 0x206c05585850732) (w 0x17fa0e1c2930372 0x1c7c2ff41cf884e 0xbc42a486dd018a 0x54c0ab806505e6)) (q (w 0x6ec0df82bf0576 0x288c22440c584f6 0xe541c7824504ea 0x11260dc881b0732) (w 0x307a511c0ab0641 0x2b0432e84831492 0x41c2a489b1018a 0x55c02f804505e2))) (q (q (w 0x233415f82bb02a6 0xe541c781bb037e 0x1a02062c27b0732 0x4fc062465d8cb2) (w 0x17c12281b91042 0x4fe0e187b30892 0x3443fb8ad10cb9 0x197c2ff465d819e)) (q (w 0x1314085813495c7 0x3dc2138467018e 0x307c1a988ec95e7 0x2b0431784830ae2) (w 0xe3c2c1865d15e6 0x2ac2c28399072a 0x1124410881b1446 0x41c0dc827b0386)))) (q (q (q (w 0x1c74199837c8cbb 0x117c248842b06ca 0xaf433385ab0bfe 0x1c5c1788ab30c7e) (w 0x1a4c00685490e52 0x1c1a248c6890d1e 0x2e432e807100ee 0x5640a981570922)) (q (w 0x3140c6813f0382 0x208413d81b9048a 0x70c3d9844904ee 0x1f8209fc1f703e2) (w 0x17c3278101019e 0x31a447685dd0a0a 0x19f42628353183e 0x18a433886791292))) (q (q (w 0x1124410813f1046 0x160c2c381f1048a 0xe541c781fb0f32 0x206c05585850732) (w 0x7343d981c30372 0x394080413f8156 0x7ee4458706839b 0x1ecc0df805f0399)) (q (w 0x6a40fd8245030a 0x6e440d813f0ac2 0x1fda248c0ab0386 0x19c433e8c6d01d2) (w 0x161c06281011046 0xe641ca838f0b06 0x6ac22480531042 0x6142b084910fb2))))))) (q (q (q (q (q (q (w 0x7dc12287b3027e 0x70c0dc881b0156 0x4fe07b8466818b 0x3142ba8b3710fd) (w 0xe541c783990386 0x26f2062c1b91036 0x1f1c0dc881b0156 0x3ac38341c3818a)) (q (w 0x16409c444981b6 0x27405388708923 0x2ac1ca81f70272 0x25e455a832a814f) (w 0xdbc3cc80a708de 0x3143e340a7872a 0x131424840a7814e 0x200c1a980ab11a2))) (q (q (w 0x6e440d80a706da 0x31457f87c68157 0x2ac3fb80a700aa 0x2ae19c8814814f) (w 0x40406280e70f8d 0x159c0e481ab00a6 0x70c3e38a030ae2 0x16140fb8583018a)) (q (w 0x29e05381b91036 0x1462062c86d08d1 0x109423241b9897a 0x81c10585348387) (w 0x9f413f89fc8393 0x161e31085408ac3 0x1cda32ec1130265 0x1a1c43747378672)))) (q (q (q (w 0xd8c07c89888f33 0x222e0c7899890df 0x1b724c4c0d90e0d 0x12a43284a238d92) (w 0x2c7c0814af38c72 0x1b8c3a84aff88f2 0xa6a5b8c5b5166f 0x16a443c4bbf82a2)) (q (w 0x317e31b865297e3 0xfec634c4cd0a09 0x31be2a98a4898db 0xdc2638c979140d) (w 0x31ce09c805980b2 0x141263ac3390889 0x12b44fc4c77894e 0x265e266899698f3))) (q (q (w 0x110a63dc0a70639 0x31f6199833b116e 0x198a63fc27d0535 0xd0a640c4cf0b5e) (w 0x1452641c6930e22 0x2b1a642c4e508fe 0x322619c8c878952 0xd6c21284d108c9)) (q (w 0x323634687409917 0x2482533ca670805 0x14da490c431051e 0x142a647c15b0682) (w 0x32461f98381074a 0x254e4a981b114f5 0x17fa649c5a51386 0x122c61d4c958506))))) (q (q (q (q (w 0x326611181be992f 0x326e36e818d0d11 0x319a64ec63f10f1 0x1942633c67d0616) (w 0x194a64fc6390916 0x1b72650c63b05d2 0x80c43c4ca38b5a 0x176c10285d6994b)) (q (w 0x32a6255850a994f 0x1b42655c0a7120d 0x29c5004cad8db2 0x19441d085d6995f) (w 0xf141bd4cb18b1e 0x32b40cd4cb38782 0x32d620f89ec995b 0x6ac1b78a030ae1))) (q (q (w 0x16141ca81f70b06 0x40402a8b22996f 0x16142c180e71406 0x15c40e585669647) (w 0x2c8c5018cb706de 0x116c2c283950b06 0x1a4a501c0e70202 0x3e407b8b238676)) (q (w 0x206c1ad899f06fa 0x107c65a83871406 0x404242805f0fee 0x280e07387d9020a) (w 0x280a65bc67f064d 0x20b433283cb09a2 0x280e6558637195e 0x41c4bc8c010e0d)))) (q (q (q (w 0x120c55a84e51973 0x2fba501ca031006 0x18fc4204cbb87fe 0x262603a89889083) (w 0x3446238be31841 0x12143fb841f0952 0xea4014810504f6 0x1f84329829b019e)) (q (w 0x1f1c13d86370caa 0x32f665587d91406 0x237c3c184d10329 0x17fc6238c3f108e) (w 0x12143fb841f196a 0xba4175827b0c6e 0x40a65fca030f8e 0x20dc3838cc180e2))) (q (q (w 0x4a409681130072 0x7c425e80e908a2 0x19941138c0c9987 0xc74177882d1192) (w 0x32fc66187f7196a 0x29c65e82eb05d2 0x1f6450187c70c6e 0x36465c4a039956)) (q (w 0x200c24184e5020a 0x1142501c80d1406 0x319c4064cb9897a 0xc9a406ca031046) (w 0x28044164a038d02 0x208c26680a718cf 0xc244134cbd901a 0x330e0738bd0997f)))))) (q (q (q (q (q (w 0x251c662c5f30aad 0x2d240fd4cc78b4a 0x2f2402b81ad0c62 0x7dc18181390586) (w 0x63c4d841f7872a 0x332e30085709993 0xc72666c0790399 0x13144454ccf860a)) (q (w 0x2f662538bd899a3 0x142a669c4a30251 0x176a66ac4af07e6 0xc2c18e4cd78456) (w 0x32f665e80a719b3 0x1a2266dc4c7070d 0x291c5e34cdd81f2 0x33860cb886e99bf))) (q (q (w 0x155e111822b0aad 0x338e5fe800d0d51 0xa6c02580bb0052 0x9ec3f084591192) (w 0x339e01a834c99cb 0xe3c08281010902 0x56440a854719d3 0xa7414d80cf02a2)) (q (w 0x32f440185850b02 0xb1c3e382790c12 0x32f44018633055e 0xbcc36c42af8f66) (w 0x208a2c0c6bb05e2 0x32bc675c305105a 0x15cc40a4ced98f6 0xdf447683391042)))) (q (q (q (w 0x18bc2b8856906a6 0x160c0c2818f1036 0x32f4401880d0b0a 0x33c6256865499df) (w 0x33ce40682bb0bee 0x15c41b684490201 0x33bc40d805f0c5e 0x160c6798185031e)) (q (w 0x33b43ec8caf0b0a 0x33a2224ccbd1006 0x1fda077c9ab01de 0x32f440180ef0892) (w 0x2ac1c044498f66 0x1db438383fd087a 0x17c03c807b00ea 0xb2c3fb8871101a))) (q (q (w 0x2082224c4490157 0x20541a9857311da 0x6cc31785710ad2 0xa6c0c2881b02b2) (w 0x160c13d88c913ce 0x32f4401880d0b0a 0x1f6467582ae8edb 0x1f1c3d98caf0eda)) (q (w 0x3940fd42af8892 0xc0c31982c30342 0x7ec03c81008edb 0xc0c31982c30342) (w 0x33943ec41fb8eda 0x32bc65e880303f6 0x7ee15784490f8e 0x34c157c33b088d))))) (q (q (q (q (w 0x1a9409486870946 0x112605c80fd0226 0x33bc31188970fb1 0x17c01981bd02fe) (w 0x5443d981f10202 0x1fda0f8c0e7054a 0x32f440181f101de 0x3142055c0ab01df)) (q (w 0x309428284430666 0x1c1c0218157095a 0x33c14f80e501b2 0x2ac3e3880d04f6) (w 0x1db610585dc83e3 0x18dc5de84210929 0x42c410867b1046 0x4a41f983fb07d6))) (q (q (w 0x12b417584c30a0a 0xe641c782ef0646 0x10e40fd84fb014e 0x2ac3e3880d03e2) (w 0x10fc1bc850483e3 0x15c443283530e2a 0x33bc40d81b30c5e 0x7c446489e7030a)) (q (w 0x32f440185850b06 0x1f1c4068cab0fb2 0x120463541f18156 0x7c41c7c7f703f7) (w 0x7c665e88030f66 0x21940a8898903a5 0xc605380cf0062 0x1e403a84490e0d)))) (q (q (q (w 0x61402580310202 0xc7417788c9057a 0x32ac3ec827b014e 0xc605587c7197a) (w 0x32f4401838f03e2 0x2ae19c885a814f 0x7da0f8c61d08f9 0x34467141f7898a)) (q (w 0x33bc03581b3053e 0x32f417788c9031a 0x1f1c3d98c7b04f6 0x29c0fb87d901de) (w 0xe5461b837081df 0x120423a84770c5e 0x131407787f7085a 0x3a40538cbd1006))) (q (q (w 0x2322077c0ef0fee 0xc407741f7830a 0x30741ca83708063 0x120423a84770c5e) (w 0x3bc01887f7085a 0x29c2628cbd1006 0x29e06986888063 0x3be1e583c10bb5)) (q (w 0x20bc232804d189d 0x56c0e0438f883e 0xf1423443958042 0x6fc0228bb48733) (w 0x11021b1c19106c6 0x17fa19fc33f151e 0xf1c4314449891e 0x161620f8c748b07)))))))) (q (q (q (q (q (q (q (w 0x315419f85f30cc9 0x1bba383c751070e 0xb743a585fb067e 0x43c559863f0b66) (w 0x43e38386b70dc6 0x231219fc4a9157d 0x32241c3410f821e 0x1c563188a128e0f)) (q (w 0x6f40e0821d0339 0x1f1e23d82c48f67 0x6f23ecc3c50dbd 0x23ac4fa47f7809e) (w 0x49425182df0cfe 0xa9433b815113e6 0x194a33bc0310a52 0x7740ce48038c76))) (q (q (w 0x1ecc53a8167037e 0x205606082dc901b 0x1a3c36886cd1019 0xccc1c3481b8d0e) (w 0x208e10185dc9043 0x216e0de8a75037d 0x17741248a711481 0x2086410844091d7)) (q (w 0x1a4a4c4c1150261 0xe1a509c38706ba 0x13442698637196a 0x1b442aa87b2951f) (w 0x87443c86d90796 0xbd25dac1bd0382 0xf1c11583870e0a 0x30de07389f2984b)))) (q (q (q (w 0x2032628c54d0bfd 0x1b7c38e86c50da6 0x17fc15b885a98f7 0x1b1436b880c9957) (w 0x31ea657c5230e42 0x30c65785ff091e 0x123c6554c7b9036 0x1a3c1c387210d9a)) (q (w 0xd6c63d80f70d26 0xe9420f835506ea 0x1194417833b009a 0xd54610448f883e) (w 0x123c2224c7b8676 0x123e2c2841f0886 0x16161b0818b10f1 0x1f6a5d7cbaf0db9))) (q (q (w 0x27043344cab939a 0x6a42b64669998e 0x18d455582c69383 0x8454b4aab8c16) (w 0x8401481c0952f 0xefc1e385d6997b 0x33a612386dc99cb 0x70231ec63d070d)) (q (w 0x31245054ceb840a 0x107c19c833318f6 0xce440d4a0b81a2 0xd6c3d9481b8056) (w 0xbc45464ced86ea 0x9ec0a98548951b 0x23402e4cef82b2 0x161436987b299e7))))) (q (q (q (q (w 0x199a2c2c1bd0dba 0x317267ac63f05a2 0x14945db4cf7883e 0x31ea67cc5730b72) (w 0x110c22283a50952 0x20bc20f8465009a 0x33f638c872899f7 0x17fc67fc35506b6)) (q (w 0x340e1d2864d1a03 0xa740ac841f0952 0x111467d827f053e 0x123c20f84650886) (w 0x341631682cc99f7 0x341e12782490db9 0x342625884a90e39 0x2022126c24d19d1))) (q (q (w 0x31fa674c7d517c2 0x29b40ce4c7f85d2 0x206a16bc1e505ae 0x95a40dc35b06ea) (w 0x2ec4364a6d8146 0x107c232804d1a17 0x175c12b4d0d905e 0x14b60db852d0146)) (q (w 0xd6c1c386d70339 0x12c4254819d86aa 0x32f40de8441043a 0x3434010802b0052) (w 0x107c232804d19f6 0x1ca42244cfb905e 0x11140ac83a518f6 0x107c13d88650886)))) (q (q (q (w 0x341c0dd444986b6 0x61c0dd4d0d8f1e 0x34c0ab88649a1f 0x344434784489a23) (w 0x342431c88208893 0x107c13d8c490bfe 0x342446f482186aa 0x1a4c20f83551042)) (q (w 0x3e42248d110d12 0xe9c32b444981ee 0x19f4314894e9043 0x34562fb86509a27) (w 0x1194224838f091d 0xe3e67d882f083e 0x1c9c31d8aa30dc5 0x1c7c1c386ef0bfe))) (q (q (w 0xe041d08d090952 0xac2208cbd06aa 0x6f415b818f030e 0x123c1c780290042) (w 0x33ec41784650892 0x1adc40a4d17883e 0x3224383864f10f2 0x81420f844106aa)) (q (w 0x323c5328a890be6 0x61c15c82b71a2e 0xa465e81bd0882 0x123c1c780210056) (w 0x33ec41784650892 0x2f4c220438f883e 0xe3c20f8465095a 0x341402b81ac871f)))))) (q (q (q (q (q (w 0x19d430b85bf0b72 0xdfa224c62d0ce6 0xd7463d448f808a 0xf9433c45bf8666) (w 0x112409c47078272 0x1243fb4449862e 0x2056044812c8fef 0x11a402580450379)) (q (w 0xe9c2ee47f78fee 0xde01b821297a7 0x84e1fc8bd3070d 0xc8242ec61710b9) (w 0x33a440c4bd385f6 0x18b442e867899d3 0x9fc349485d860a 0x1d8c14f83411776))) (q (q (w 0x33ee0ac8443088a 0x9fc682c3c50189 0x111414f8cfb0682 0x11a21a0c159083e) (w 0x8ac2da4cfb81ee 0x1ca40c789e70ab6 0xe1424985ff1892 0x345e3a8841f04f6)) (q (w 0x63c4f386610ab5 0x63c32f877a9a33 0x16623bdc2bf057a 0x31ec0624d1b81de) (w 0x156a062c41f04fe 0x1cc40c584d712ba 0x1c7437788790e3e 0x156c0d9837e98f7)))) (q (q (q (w 0x6cc1164d1d8e42 0x1b8c17b837f036e 0xf2c2698d1d0e0a 0x17fc63d83c1079a) (w 0x54c174864d1a06 0x12b4062829f053a 0x11145ab84430962 0x91c20140c5883e)) (q (w 0x6241bf81bf0492 0x21e41ae80650e4e 0x123c23441898dde 0x1c9e1e284038782) (w 0x1fdc0a9827d0312 0x340c20181889a3f 0x54c68f829d05d2 0x12c425680c50fee))) (q (q (w 0x107c2228b570886 0x8742c28bb4818b 0x7042fd827d05d6 0x9414f82a3037a) (w 0x12c4062800102ae 0x107c221844516ae 0x21b46768468818b 0xa5c3fb86870da2)) (q (w 0x62606880d3083e 0x1fdc3448d051a11 0x100e06880d3083e 0x107c14b81890882) (w 0x124c2ff4189818a 0x21b423485bf1892 0x161620f80d101a6 0x18a429285b91549))))) (q (q (q (q (w 0x3140c48584954b 0x107c39388c48313 0xa64425833f1042 0x107c21f81890fee) (w 0x16622c2c38f018a 0xd74032874511da 0x131c32b83a70e32 0x54c14c85850996)) (q (w 0x31421f81890fee 0x11a20c4c41f071e 0x1aa42c2c3c501f6 0x107c5e2800d070e) (w 0xdf2006c0d101a6 0x2862410c35d00ca 0x208400642f785ee 0x624220848b0962))) (q (q (w 0x31620f838f018a 0x1fdc1a0840311bd 0xe3c20f80c502b2 0xf2c3498d1c818b) (w 0x11a463d80f70782 0xba43268d030bfe 0xa7425684b102a6 0x110c222886516ae)) (q (w 0x107c13d8be31a22 0xd060c7855a8313 0x1a2421f8cb31a11 0x9ec5f1818901a2) (w 0x3432201cd11083e 0x1c8419f818f0532 0x1a3c2498d170bfe 0x2a3c68880d10d12)))) (q (q (q (w 0x9ec5f18189178a 0x343c3704a19883e 0x4ec14c82e9049a 0xe9c2858bdb0cae) (w 0x9ec1c384d7073e 0x346c32b424d8e6a 0x9ec14d8153036e 0x87c0dd4bb58706)) (q (w 0xbac37081871192 0x17fc31d8bb50532 0xf2c1bf83410e42 0x286412683c50782) (w 0x2a3c35c84030882 0x1a0c34786890e8e 0xe3c0c480d1178a 0x107c13d8be31a22))) (q (q (w 0x87c4644189818a 0x1a3c3708187119a 0xa6c06882e905d6 0x2f8c0c4815910ca) (w 0x107c062827b1a22 0x267c1ba880c818b 0x1694504418988d2 0x12c234424d8cb6)) (q (w 0xd74201c06510b6 0x439387190d9a 0x203602b8b3c8cb7 0x2ec36686d50311) (w 0x21b440d84688313 0x62440dc02b083e 0xac199865b0e32 0x168c1a04189883e))))))) (q (q (q (q (q (q (w 0x282633a87c50fd2 0x284250cc5730a7d 0xa0c5718a1181ee 0x107c3948b2315c7) (w 0xb401281bc9647 0x2c8a59ec9b10d26 0xc82591cb3d031e 0x19d24a6c031129a)) (q (w 0x15642d185fb1502 0x28625dac18f0682 0xc41804a198a4a 0x7f601881fc8603) (w 0x2132453c031114d 0xc445f484d8062 0x1d6e018875a917f 0x259a45dc0311175))) (q (q (w 0xc411849678062 0xc3e018830e8463 0x275a4c0c0311301 0xc44f149d78062) (w 0x4e018801293c7 0x27fa4c6c0311319 0xc400b49ff8062 0x6e018801a802f)) (q (w 0x2b824e8c03113a1 0xc40f14ae18062 0x2c6e0188b1a83c7 0x2d424b2c03112c9) (w 0xc416f4b518062 0x21ce018887285bf 0x1dca5bfc03116fd 0xc462b47738062)))) (q (q (q (w 0x315e1d0837a8063 0x17fa63dca97141d 0x2a5c06a4a839506 0x2a0c5084ced9362) (w 0x2cf43498187017a 0x1c7c32d87050056 0x1334265838718a6 0xe3c20f8333098e)) (q (w 0x132c0628189018a 0x32aa541c38f098e 0x2cf6152814903c6 0x2e62655c20902cd) (w 0x1b6a541c41f1506 0x1b2c29185ff05a6 0x327c19f8cab0d8a 0x1c01581890926))) (q (q (w 0xe3c06287270fee 0xdd4657433f883e 0x2ec05e84690bfe 0xac062841f1036) (w 0x3141c781890926 0x342c1cc46db867e 0xac1c7833f0db6 0x2a943ca433f883e)) (q (w 0x52c3c887a10f3a 0x1b2c1e284028733 0x35434d869f0dbe 0x2312201c0070002) (w 0x2f41e28cff16b6 0x1b6e6858a0f08d2 0x1b5437786910b09 0x8401487b30da2))))) (q (q (q (q (w 0x100e20186db0006 0x175c2db82490bb9 0x122c25884028b0b 0x31420f833f0882) (w 0x11a219fca83071e 0x107c201c0f906ba 0xbe416886548db7 0x124c2ff87210e0a)) (q (w 0x82c5de4705918a 0x1c14268884b11a6 0x2f44d88a11030e 0x11a41e286db141e) (w 0x3141c7841f170a 0xac21f833f1506 0x19f44a646db8666 0x1c9e25888c48e0b))) (q (q (w 0x93c62a481b8916 0xacc65e8c0d0cca 0x2b8c2ff8a0f0502 0x1c7c0c681870e9e) (w 0x34243518ced0e32 0x107c54786370962 0x206c1c7848b018a 0x1b6c2208a83071e)) (q (w 0xdea159c41f067e 0xacc1e283c10db6 0x18ec52942b3871e 0x1b6e31189e4867f) (w 0x1a8c4cf80bb01a9 0x11224a6c02b070e 0x294e3e587c90cf6 0x1fdc1b186cb14e9)))) (q (q (q (w 0x107c06a8a0f0d3e 0x9140dd4363818a 0x1b2e152831d02a2 0x1f740c282870f8d) (w 0x1b2e17d8b3d0d96 0x6bc3658a530f71 0xe9c47583631992 0x2e64015894d073e)) (q (w 0x1314062841f095a 0x133426582b3019e 0x2f721b1c38f098e 0x19f433a81390892) (w 0x1f043dc87cb062e 0x1b2e44b87dc8893 0x1c143e3c8970fa5 0x33a43118ae50d96))) (q (q (w 0x19fc4b344498892 0x2b945f487db11d7 0x9dc1198138929b 0xc74144817713fe) (w 0x2e0417789e5054a 0x2b943e3894d0b9a 0xdf2119cc370c46 0x8cc080805f0fd2)) (q (w 0x134c0c484410946 0x31420f844909a2 0x33c0d7838f098a 0x6261b182b30a96) (w 0x26c443780c518f5 0x6260c482b3031e 0xf141e080e7124d 0xe3c5ab88c504ef)))))) (q (q (q (q (q (w 0x107c2218cf70962 0x4c3ab42b38312 0x23408b811306c7 0x1d7c4448135081a) (w 0xef4539830b00da 0x1f041c784c5118a 0x19f428c80c50f96 0x12c415987c10f96)) (q (w 0x33dc2218b570946 0xe3c26280c5083e 0x203409c42b38312 0xa1c18182c3058e) (w 0x17fc38f8d088893 0x39c4f2823304f2 0x128c31b8c370c46 0x83c5944233835e))) (q (q (w 0x15c0fe8757063a 0x52c11c81150226 0xc0c16181350272 0x83e25182330f72) (w 0x2a3c38c865b1645 0x134c26880c5083e 0x111410784b1071e 0x1314062841f108e)) (q (w 0xacc26984cd0312 0xf144624189871e 0x26443a6420f88d2 0xace20f88de8467) (w 0x30dc3e0465b8312 0x203612b8a1e8f8f 0x29b2437c48b1189 0xa1403f813d03ca)))) (q (q (q (w 0x2a6434c86e90d7a 0x6fc34d869f0d3a 0x12c02280d50fee 0xf3423480bb1a16) (w 0x165c43783c50782 0x1bfc17b42858b16 0x1b4436986b10db2 0x17ec290821d0f66)) (q (w 0xa41ca8c8f152e 0xa1400180010042 0x107c47c86490b2e 0x12b4258838f0916) (w 0x196c21f80c50312 0x107c05d820e850b 0x12b4258838f0916 0x1140df420f8cb6))) (q (q (w 0x794296804b05ef 0x1fc176813d08d2 0xf141e083cd0796 0x1a6437486f70d7a) (w 0x1a7c350869d0dbe 0x83c06a8a0f0d36 0x2994299853902aa 0x122c20f82850c9e)) (q (w 0x62425684b1071e 0x1fe32d843f018a 0x6ec113822310d5 0x1b4406863714b6) (w 0x25bc2cb8a990f66 0x1772107c63711f2 0xe02142c1bf06ee 0x16cc14281b70ba6))))) (q (q (q (q (w 0x79416882d70cca 0x193c29c815505da 0x11a42ff8521041e 0x18dc00380bb017a) (w 0x1eca05ec7190e9e 0x840148c8f0a42 0x1bb405e80d50002 0x2a3c36b86a30df2)) (q (w 0x122c20f807f09a6 0x3140c484b1071e 0x285a03fc65b087e 0x1a3437940bd8c92) (w 0x107c03f8c74841f 0xce40c4407f8312 0xb5e5de88c4850b 0xce416b81551525))) (q (q (w 0x3dc5088469078a 0x62403f81df083e 0x14b61c7848b095a 0xe3c20f82d7021d) (w 0x43e0c4807f03be 0x1b04051c13d0145 0x95a09ec6e114c6 0x1abc37486b90146)) (q (w 0x4f416e80c10d66 0xf041e684690572 0x2a5c0c3810f078a 0x283c0108027072a) (w 0x162c32785fb0a42 0x14dc3fb86490b2e 0x122c25680c50a72 0x111432d852d071e)))) (q (q (q (w 0x62403f841f050a 0x11a43ec869a804f 0x9c0148b8501aa 0x122c2968285088a) (w 0x3141c7841f0cb6 0x9e0c4807f03be 0x1fe33e867b101d 0x28e3ba87050f59)) (q (w 0x1f22062c27b17c5 0x27844eb410f96de 0x28a09ec67f04e2 0x28e013841f1252) (w 0xc9c13183010641 0xa1600b83628313 0x13ec5e843638036 0x116c21c80a3071f))) (q (q (w 0x28e20f8443019e 0x29742f085e50a7d 0x277c33a86010c1a 0x1dd4262867b0616) (w 0x18c1bf43958662 0x2f142df813b00c7 0x84e06882130d86 0x236c18585011212)) (q (w 0x110c22084cb098e 0x64c2ad43cd883e 0x192c1b985ff0e52 0x168c12285db0bb2) (w 0xc2c34786750646 0x1a3c60d82e90dc2 0x1e9413d80c517b6 0xf343d6867d17c2)))))))))) (q (w 0x1e8c06883950f6a 0x110c220802b0146 0x9c20f87b70f5e 0xe3a051c2b3098a) (w 0x33c1c7c45b0872 0x72b 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,16617114660564635238629881849370001412),(4,16108069005),(5,8449622214436684710036),(6,1927051767851252924138447939215366),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(19,5839167529),(23,14765719685),(24,631424986976139917556459077794),(27,98967322140813),(44,126457663250575),(49,43985162870791),(63,141304357847136),(81,6198673514552435073109),(83,14647097629632178044934),(85,55531042136100),(87,114358941237381),(94,4021845122763840856114),(96,155037179535383),(98,391858251249393671),(113,134154714259603),(119,62128782958640),(135,9445881482611658719284),(141,120408469831827),(142,1126004372998078611),(143,6493952053811352813704),(149,14765482124),(158,132506252026018),(159,423386199232012307),(160,120960709206197),(161,17114734737),(162,968374537145360519),(163,1035932380182225033),(177,15089670863666976956420),(178,10773348923201055662084),(179,10773348927599370608644),(190,810742502202318980),(191,1026915284316102788),(192,1026919682362613892),(193,1026919682631049348),(196,140754602500258),(202,1416233449504485025002825425036270948674011157),(204,17531416839961858464342022),(205,10847144907794660253702),(206,222855504012169952133688647686),(213,819750800968704134),(214,1035923583082487942),(220,1153045214564884688),(225,51683154124870),(228,55531914371117),(230,1114245),(231,549493036447842323),(239,6778691661),(241,17114734754),(243,69823399128548118870745222),(244,220455974060076),(247,1099003665954807976),(248,1108007568553853107),(251,91813382119477),(253,1761493),(254,102266259734690),(263,274751466596843564),(264,73752924623199418436657316),(265,1260124148230925264310401210156821119773188117),(274,30239925592079),(276,17181843625),(280,105015844151461),(281,77075588789000661973893174),(282,1144046262788145329),(286,999912377309855878),(289,8781505959783715618961),(294,1000293939306824141793743487026),(315,12147482703),(322,8043708269822869651508),(338,12148048020),(339,609138438938087858917432672390),(341,274855635713426033815390109740),(343,50583239294981),(345,55531511930965),(353,12752183462),(357,14295670953),(363,237713202851774116047855476780),(367,140749636329620),(369,9076897086833086128283),(370,67077793030189),(371,981901280825409620),(379,216195324652478471),(381,12818825270),(384,140200551743650),(388,69825297276990),(391,1148522920622260386),(404,887298196832829572),(405,896305396087570564),(406,950348591616016516),(407,124804368744580),(415,53881573171255),(416,495452588557656105),(422,116561924366468),(423,125358017388676),(424,125358554259588),(433,981897982156111924),(439,117661570228358),(440,126457663250566),(451,224306412503116),(453,923326993851793540),(455,81370370728021),(456,932334193106534532),(458,53332153114645),(459,986377388634980484),(460,734156016010969188),(461,119860593524899),(477,6778396717),(484,38387453479846891496267846),(487,99517413531796),(488,69826572378191),(508,1837530776884428881),(513,47834259185671),(520,9445818456959444779153),(524,131956429430928),(525,1071984270166769830),(533,14757823148216879308818),(539,140204511289525),(542,125906229469331),(548,122058073088168),(552,990910679573102740),(556,34088551882774),(566,12752183335),(570,122060287959238),(573,16577372308),(583,43985162919943),(584,122059146903687),(589,139654822863034),(620,4649007398023202455628),(657,213861857525859),(659,15436906723),(669,604185167070210948325298184340),(673,1062977070777794724),(676,21103522817663573781386730943262277636),(683,56631426015279),(686,131407277514886),(688,31131795439656287464644612),(693,6778658893),(695,454893802491289620),(704,1301610115526746156),(705,69825297244231),(706,906210194089666827543739220009),(707,8707908163813708046500),(710,62129185644621),(720,131957301805228),(734,1153061708514320574),(735,3320805793169309999122),(738,1144046262788341934),(739,1080995317645164718),(740,1144046262788145326),(741,5152328797761643523430703074508974),(756,1153054011798724798),(757,90719641796649),(780,1022438075987951764),(798,1837538475210555468),(802,74357940935341591244529847),(803,139654822838458),(814,14899372174),(820,824228558381310046),(821,141304090280127),(823,633902378359595187678180262094),(826,1153061708313116862),(827,8301850077070761959464),(833,213856219611140),(834,14899724435),(835,216055242866692),(836,218254266122244),(837,414377898519330836),(838,213858904293420),(839,222652312633348),(840,3318039),(841,224851335888900),(842,508962289740324932),(846,3252501),(851,3252503),(853,1143996227424780340),(854,3350807),(858,3318043),(859,3350811),(864,3318049),(865,3350817),(867,3219749),(868,3252517),(869,9372044967269266079798),(871,3350821),(873,3252519),(875,3350823),(876,216057927548972),(877,15369412786),(878,217707194990636),(879,213861052039244),(880,222105241501740),(881,224854020571180),(884,3285297),(887,216060075294796),(888,220458121805900),(893,3187007),(898,1148541612185632916),(899,9408965512753544028350),(901,3219781),(902,3252549),(903,3318085),(905,3252551),(906,15503646901),(908,222657145061452),(909,14647120165776485146642),(910,217709342736460),(911,218259904036963),(912,224307217989731),(913,216060880781411),(915,38084705520616069168537678),(916,222108194734179),(917,3187055),(921,1837521980522930254),(923,463926292661051433),(924,756685010740740136),(925,1026900988382969956),(926,954843394345042004),(927,1143994578694602878),(929,1080944183911415920),(932,963850593599782998),(934,819735405523927094),(937,1035908187637710950),(938,1008886589873487968),(939,810728206269186100),(940,123159530602583),(941,127006345191596),(945,486444288650321940),(950,508950742452011053),(953,981897982156251301),(955,463926290647785513),(957,8275537585286510760625446454632470),(959,9003042556542897651821),(960,486444289657053225),(961,38387896201707409774387255),(963,454892702778163205),(965,463901001544704022),(967,33539064520742),(969,463901001477644326),(971,628947897897908516290251079835),(972,387322213545590788),(973,60480052543575),(975,60480052568151),(979,454900949786730537),(985,88859811120683203371794438),(989,18135842856281024290144260),(995,8412724224885640658996),(998,8560329705973257527462),(1007,8560329705973257527465),(1008,32989040254996),(1009,11342610567),(1010,959359089606967336),(1011,172041),(1012,1035926876180766772),(1013,1787980734951243780),(1014,8855473082259450224692),(1019,391858250309730311),(1025,7248248891),(1034,120960037789844),(1037,4649011904372078714958),(1040,47833319546887),(1041,508966136889974829),(1043,56631157776466),(1044,436896998114320454),(1045,12148088965),(1046,8523595838),(1047,51682885672982),(1048,95118830026900),(1049,59379802611780),(1050,1148541614803321040),(1051,108313439240333),(1052,9408812373322977894598),(1053,56631157776406),(1054,104464947404937),(1055,9076870068535266042022),(1056,572019281995743291),(1057,1153061708313116883),(1058,1013432525396541492),(1059,50583374045204),(1060,17114521813),(1061,8523579452),(1062,12819202210),(1063,60480052568134),(1064,192970331111500),(1065,977373484559269928),(1066,1148541614937571544),(1067,140202833838296),(1068,17114259622),(1069,88255274414892394825711620),(1070,140203706269879),(1071,17114259634),(1072,118210252169394),(1073,8523726942),(1074,30240126828564),(1075,135255031472338),(1076,17181958320),(1077,8523726910),(1078,243207025469734916),(1080,1482888),(1081,102266461036706),(1082,30240126607365),(1083,34156176199688195385278510),(1084,3320765255823988736044),(1085,604181237950323938583386914886),(1086,16376045715),(1087,1026940575633997924),(1088,140200484724914),(1089,104465886945415),(1090,12282306695),(1091,1204360),(1093,463922444504588329),(1094,55529901023268),(1095,54432000286740),(1096,9999908916),(1097,9076843046387410083975),(1098,115460667506835),(1099,134152700993684),(1100,16510279858),(1101,56631627382820),(1102,123709555400902),(1103,69825498669118),(1104,14161469606),(1105,382843355748802580),(1106,1153061707440652496),(1107,9445746394416664862917),(1108,14496997512),(1109,118209782366374),(1110,14429905059),(1111,14496899205),(1112,74357940935341591244529842),(1113,33854018585810625662386222),(1114,13221101638),(1115,3136320334185749331972),(1116,10846928735012546469897),(1117,73753330478608783041462468),(1118,71939646596776409890603142),(1119,72544109497576525491961989),(1120,32989040255012),(1121,178676679950412),(1122,4649011904371877331020),(1123,572010484829143110),(1124,34088551882790),(1125,75566866777478066511241399),(1126,454892702644117542),(1127,1144039658134085701),(1128,51682885673030),(1129,8523710556),(1130,1819487788119474220),(1131,990910679572062229),(1132,1080989267109191734),(1133,62128917282848),(1134,1148555905367113890),(1135,55531511914578),(1136,14899724475),(1137,1026919676791791668),(1138,8892402627796626964589),(1139,67076383940677),(1140,134152700993700),(1141,16175079586),(1142,62128917102600),(1143,12752068753),(1144,9003056068993060470853),(1145,62128917102660),(1146,1148539965468762310),(1147,59379802611732),(1148,59380406452284),(1149,6174695484),(1150,53332018757692),(1151,55531042111558),(1152,140202498285778),(1153,120956212355205),(1154,436895898602676292),(1155,1499312),(1156,1556529),(1157,9408965512754617868478),(1158,30240126844950),(1159,45633423851542),(1160,8560320698775009263749),(1161,67077793423452),(1162,454892702174330888),(1163,14765162643),(1164,6174507059),(1165,8892267487367984693388),(1166,9371909852130196578344),(1167,75566940623001156706558099),(1168,14295687315),(1169,1148553160883421371),(1170,14765744276),(1173,999917878962200759),(1174,14832058476),(1175,1212425),(1176,113260906021007),(1177,1013430876934693072),(1178,9003056068993060806820),(1179,1153045214430691535),(1180,8302025743849005637831),(1181,9003056068993060470893),(1182,9002984003701568995476),(1183,486444288650280980),(1184,60480052420678),(1185,495452589698629654),(1186,936845491261546632),(1187,572024230469492830),(1188,631419243840446821342454792354),(1189,55531041751060),(1191,1153061709118619873),(1192,9003074083391569952837),(1193,4058770141607484596265),(1194,1107994922022486151),(1195,12147007509),(1196,1144046262788087982),(1197,120957890240660),(1198,38387490413869084560539692),(1199,56630419439654),(1200,8781695141208258961583),(1201,14496882823),(1202,140753663090850),(1203,17181843618),(1204,9445818456959042117839),(1205,1153054010859258061),(1206,1153045214363582679),(1207,67077793423420),(1208,9076870067985173766183),(1209,463901001410486280),(1210,12818833502),(1211,62129185521700),(1212,1769605),(1213,972894630654935133),(1214,1482916),(1215,62126970511368),(1216,17181196433),(1217,1107989974488637606),(1218,56631627538470),(1219,131398552535110),(1220,12752216206),(1221,56630687612950),(1222,140749770604689),(1223,137451705688242),(1224,140200014921894),(1225,12147826821),(1226,14765482132),(1227,824228557710172247),(1228,56631157776422),(1229,8855473099851636269140),(1230,1080981565830127687),(1231,56630687973398),(1232,972894631594852533),(1233,69826572509278),(1234,609139043659283615057878253734),(1235,15235195044),(1236,13221101576),(1237,118211795779765),(1238,8892371100950437871782),(1239,43985028849681),(1240,47832447107091),(1241,62129655119889),(1242,127005875388551),(1243,9372026932528314458153),(1244,60480052453414),(1245,122058542801041),(1246,127006345191605),(1247,12282282047),(1248,74357498236005667501957255),(1249,572019282331623472),(1250,9408965512753543889007),(1251,122058542801063),(1252,14899667119),(1253,56631627399206),(1254,17114259637),(1255,56630687858696),(1256,9408947495607328972962),(1257,8855391997672062066729),(1258,8855464055267173736489),(1260,9076870068535266418886),(1261,73752444949314401467441285),(1262,1499302),(1263,1148553161084747938),(1265,77380661402821424854696098),(1266,16376045746),(1267,463904850171043881),(1268,2089185),(1269,454896551270432809),(1270,67075914219597),(1271,508962287257034793),(1272,9076838537839242788999),(1273,1026941673467609236),(1274,59380406648868),(1275,62128917086216),(1276,99512581062741),(1277,1108003719927611487),(1278,31131979875570177766735876),(1279,102266460979345),(1280,1441855),(1281,139654084690096),(1282,4685896383670841393178),(1283,8523395679932774629508),(1284,42540468449085759573716914625845821481),(1285,2576081446922891215255984782090246),(1286,14429888659),(1287,234198726703366148),(1288,47832917008403),(1289,27204041026120539034501124),(1290,14429905077),(1292,9003096605238333579460),(1293,53332421550148),(1294,572010485097603104),(1296,45633893752854),(1297,161082346160172),(1298,1026918033095172228),(1299,463924642386993193),(1300,140754603065566),(1301,69822679752751),(1302,1071983720276615337),(1303,572019282331435087),(1304,247725470047715335),(1305,1144034165945630846),(1306,125906632220841),(1307,572019282331623504),(1308,62129185767492),(1309,17181368496),(1310,69826572492860),(1311,8412670130559130435644),(1312,486439340780929068),(1313,131956429217968),(1314,27203708975711765798486060),(1315,567488191758975020),(1316,62129789739056),(1317,62128917225504),(1318,360325356873654309),(1319,990910679573217428),(1320,1026941675615436981),(1322,118761685901510),(1323,6174507067),(1324,9408965508355497582782),(1325,69827176046639),(1326,17114734768),(1327,59380406648917),(1328,972895731106496695),(1329,4132331908230449299472),(1330,486444287844851717),(1331,33853465129440271045066768),(1332,30239858483222),(1333,247725470584791078),(1335,1085494515132055688),(1336,6174416941),(1339,56631425687559),(1340,56631627227183),(1341,59380540940324),(1342,56631426277455),(1343,454917440850272261),(1344,105007051849766),(1346,77380661380308928101482672),(1347,59380540940356),(1348,55531578957860),(1349,968378385771675814),(1350,69825297080375),(1351,1837538473331581013),(1352,9445881516150925017278),(1354,572024229395554336),(1355,22542538678277),(1357,53331616120840),(1358,108312969494662),(1359,454914694219014180),(1360,53330877489160),(1361,831924723608170158329017245737),(1362,1148550411634647206),(1363,53332622827552),(1364,9003002017000365523125),(1365,1130504123730354270),(1366,118761684983879),(1367,572024229395554366),(1368,1144011620587798544),(1369,69826370846779),(1370,14496997523),(1371,140753663148205),(1372,33853944789827131569438764),(1373,33853944789827131569438781),(1374,15053047628335000698926),(1375,6174761020),(1376,981902380337037398),(1377,14295687349),(1378,91811972677640),(1379,50583642480708),(1380,140753663148177),(1381,116004651442244),(1382,73752887684684622807072900),(1383,1108007568553853075),(1384,123709353525384),(1385,1824027674583752780),(1386,1783495277937418316),(1387,1004420928631717972),(1388,906210194089666827543604756526),(1389,62129185620016),(1390,77078245480477032680317118),(1391,1080987069898653895),(1392,132503634845858),(1394,16376045731),(1395,1108007568553951303),(1396,4501446951832817950743),(1397,123709353427077),(1398,7248511067),(1399,14698053772),(1400,609136625549358428175966994566),(1401,7248502869),(1402,81917643235378),(1403,116558232862804),(1404,120960037585041),(1405,14295670962),(1406,906210194015744717419274641447),(1407,74357424381469331744735380),(1408,6778798157),(1409,463904850171019311),(1410,463901001544548359),(1411,56631426162767),(1412,26391030824977),(1413,98414478770258),(1414,1148538315999994054),(1415,28110661563314022130049030),(1416,62129789771824),(1417,2097335),(1418,17181958327),(1419,131951059804241),(1420,62129185660988),(1421,1148550411634221218),(1422,55531042029576),(1423,126457663250569),(1424,1044961020786016365),(1426,131404995559591),(1427,62128917299232),(1429,14765367429),(1430,1745032),(1431,508966138030718993),(1432,122602056810576),(1433,62129319985231),(1434,8855513613009849483408),(1435,201764276387884),(1436,56630687957060),(1437,81919790997589),(1439,12752101521),(1440,62128917299292),(1441,92368977051688),(1442,9003074085041173471396),(1443,9933299845),(1444,1187973),(1445,62129655521328),(1446,572019281391935567),(1447,55531914567716),(1448,104466088214673),(1449,90716957876316),(1450,55531511914516),(1451,52232909922324),(1452,53332622876752),(1454,549493036112338997),(1455,131406539243695),(1456,1153061707239112879),(1457,125906229469332),(1458,9445881521099398504670),(1459,441397847553171511),(1460,68010194893611054587854996),(1461,9076870068535266394247),(1462,1040450275608510662),(1464,38085295888475773427105836),(1465,1108004270019068111),(1466,11342610577),(1467,9002984002601856114836),(1468,999917878962151559),(1469,553998286080999485),(1470,604184865318429938479590047876),(1471,11812569250),(1472,69826572509246),(1473,9003002018649833898131),(1475,9003024536647971258516),(1476,1153061706366836926),(1477,1013431976446263501),(1478,604186074354943536044875022504),(1479,1769653),(1480,936861434247258248),(1481,1085480221950484616),(1482,2597141),(1483,14765432986),(1484,53332018872388),(1485,1108007568822436055),(1486,135254628827351),(1487,1098997070630109380),(1488,135252212498579),(1489,4095641109555126394930),(1490,1114133),(1491,127005875388585),(1492,117110136520868),(1493,1098977826827436179),(1494,34156176177170196241481734),(1495,30829748465705265861550086),(1496,549493036716564530),(1497,1040435979809603750),(1498,77380661294669605875671081),(1499,9408911461862038323398),(1500,71939646596776409689276550),(1501,1837528577726980174),(1502,38386715538020300621275180),(1503,90713736257586),(1504,88859848212345678522023942),(1505,1040457421293019305),(1506,1842018980395655174),(1507,302086084451810955135031590918),(1508,927845989125062799),(1509,9002984002601856041107),(1510,67076383744045),(1511,1153054010859307213),(1512,123159665344660),(1513,17180901430),(1514,73752924623204367514050724),(1515,73752924623204365970473093),(1516,29319882584885822614781996),(1517,50581092057133),(1518,131957436235919),(1519,17114603710),(1520,17114603703),(1522,53332421533776),(1523,53882177339442),(1525,14497259701),(1526,17180385329),(1527,62127776063527),(1528,279808000370424894123485380652),(1529,1103479775576621203),(1530,62129185718308),(1531,2097201),(1532,118761685704839),(1533,17181425713),(1534,10256777048639016419346),(1535,59928753053766),(1536,999917878961578119),(1537,130306356584580),(1538,1130538761300140230),(1539,77078097870495646521802942),(1540,69826371084375),(1541,69826371133527),(1542,38386900045993434027507756),(1543,53332622811168),(1544,30829305680793252013326340),(1545,2140029502323630850052),(1546,9076870067985376010409),(1547,792726454291169425),(1548,8892402627796626940069),(1549,247606143699950350403966746630),(1550,14496899207),(1551,1008926177124515936),(1552,3320765255821304053764),(1553,53332153065540),(1554,33551012250551835888664630),(1555,463926292795285545),(1556,495452587550883862),(1557,572013781216305199),(1558,999917878962176183),(1559,999917878961954963),(1560,454892702778335252),(1561,1153045214430683344),(1562,130306893258900),(1563,125359090999464),(1564,14161526967),(1565,3542193746401240399948),(1566,8707908163811694452869),(1567,38386826250011039647588405),(1568,572024230469533775),(1569,3984951630218375176245),(1570,51682885648463),(1571,69824827506767),(1572,30226798337552225449451541),(1573,454896551270432813),(1574,8560329705974398263431),(1575,234199826416320516),(1576,4501505510174121058354),(1577,1783478785128718412),(1579,51132458647620),(1580,1067476821644869837),(1581,27203967239140392348729348),(1582,53332018872340),(1583,8523710524),(1584,1769493),(1585,9076870068535266394151),(1586,69825498636350),(1587,11812200542),(1588,572010485164728400),(1589,1769685),(1590,572019281593335895),(1591,4169428084751056896039),(1592,1040453574210543778),(1593,1035949973911953598),(1594,55531042127892),(1595,53332622925904),(1596,99512581103701),(1598,3394583758416468148230),(1599,3959857188),(1600,572024229798355023),(1601,30226244885681618611650564),(1602,1013430876867567824),(1603,6107603012),(1604,6778740821),(1605,69825901322327),(1606,200664764760108),(1607,454917444138770437),(1608,53331481591816),(1609,4685981960860659916841),(1610,549493036112338963),(1611,3542202755249762582604),(1612,283753167957860360),(1613,143617668984422448746939432964),(1614,38387933077173461364097068),(1615,7248535643),(1616,7248240693),(1617,14610393325660497461292),(1618,27203708975711765798461486),(1619,62129789599789),(1620,436895898468458528),(1621,10773389486384832880644),(1622,30829748429675369062522886),(1624,67077793497165),(1625,6375989316),(1626,67076048461901),(1627,16175079600),(1628,1013428677709955220),(1629,62125561405457),(1630,26391030702085),(1631,572013783833829438),(1632,118757189099655),(1633,123159665344693),(1634,67627347927078),(1635,572019281996005414),(1637,9039976579837755703462),(1638,1384581),(1639,17114259632),(1640,1004359347591372841),(1641,10335977565),(1642,6510190624),(1643,508950742586228783),(1644,2089136),(1645,15052980065543490486348),(1646,14647106637931078631428),(1647,171522585582110755588177033808649392373766),(1648,56630687752199),(1649,25994192765705135744663556),(1650,62129655373895),(1651,116561924366473),(1653,490917101146767368),(1655,2576009637333004807194080471728132),(1656,67076719550524),(1657,891803995416363143),(1658,69825297096763),(1660,1148550411634647238),(1661,391858252256043027),(1662,3763586205431351590988),(1663,3689794720588882346055),(1664,302087596051928944325132083250),(1665,2028471244416515167258044996755506),(1667,1783487578738401321),(1668,217709544120398),(1669,243207025671061508),(1672,382836208453361669),(1673,140204511650017),(1674,7248511027),(1676,38387195229924111663145001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506950,get4 s2506950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2c18e88e110e5 0x14b6125813a879b 0x622299c30b1211 0x1de43e085d38cfa) (w 0xf3626283cc8bc3 0x27a43c645e58146 0x150a1cac3950bca 0x17962bc816d0b3a)) (q (w 0x2dfa32dcbdb10f1 0x107c5cc83310bca 0x1a6640c82710f42 0x9c434c8cb71021) (w 0x2fdc1094699904a 0x236c2808b630f96 0x13ec26584c70d02 0x11042e68819019e))) (q (q (w 0xe5415980a30d32 0x64c40f4213883e 0xba40ea86dd0aea 0x23243448c1b030a) (w 0x7fc0b6827b018a 0xc745bf82ef05f6 0xc8234cc7a11032 0x22c457884d0a22)) (q (w 0x4540948125097e 0x1a64137826310e6 0x2d8c3e580d10f42 0x110401582131022) (w 0x107c06783951032 0x28e05182b3004e 0x4400a814b0465 0x211a109c019029a)))) (q (q (q (w 0x185c33940a38146 0x8ce316831710be 0xace35e852d0db9 0xe561a6807903b5) (w 0x2134296c8730639 0x4c00d87388d33 0x10e459d8bd08d43 0xb0a351c4fb08b6)) (q (w 0x21ca357c101107a 0xbf6193832105fa 0x102358ca771781 0x17dc14d40418102) (w 0x1bce2a8819a8ddb 0x4e237cc6ed0ca9 0x18a4188867517ba 0x2d823ecc9e303fa))) (q (q (w 0x330a18cc7d90632 0x13ec3ecc45b0872 0x203440d80a2901b 0x2e5c33e82de901b) (w 0x9dc406481b81ce 0x122c256872684ef 0x9c2e987a28e4f 0x28c25687c10ef2)) (q (w 0x3943aa427784ee 0xf343d6480d81b2 0x28c256878d004e 0x1cd45e28444879b) (w 0x122c46284d7074a 0x21be36281648e6b 0x2f843be85d30f49 0x22261e6877d804e))))) (q (q (q (q (w 0xe041bd80490e69 0xbac43747359966 0xcec58788650d06 0xf0439a843f0672) (w 0x3dc258848b118a 0x1cd646283c508d2 0x31427d848b004e 0x9dc44484b1083e)) (q (w 0x17fa13bc3cd0146 0x5c447443cd8de6 0xc340fe46f38c46 0x156c40f430d8626) (w 0xbec16181850346 0x28c39383c50796 0x9c13b87b70fba 0x5444bb88248627))) (q (q (w 0xa9433f8819119e 0x39c5cb82df16c6 0x1f2c062873485bf 0x122c251841f05be) (w 0x204425880270f6e 0x9dc18980a3095a 0x9de08a852c8147 0x232216fc4ad0d45)) (q (w 0x27a43d643138336 0x27a45e8452d804e 0x116c21c8847019e 0x330c251881a8d47) (w 0x1784351845b0872 0x1252296c2df0a5a 0x44c3ab44958c72 0x404094807900ea)))) (q (q (q (w 0x220c4068bd08bc3 0x1eb422d8439060a 0x14bc68146a3804e 0x119432684a90bfe) (w 0x219414e8443088a 0x9ec5e880cf0a5f 0x116c21c86a30fa6 0x14b416f80a3083e)) (q (w 0x31245f342df8efa 0x342422088df0b7e 0x1a2423283550d47 0x107c16f827b018a) (w 0x14b406980d10146 0xb7c13d852e8e4f 0x1c9c29680a3083e 0x14b600b86a085bf))) (q (q (w 0x1f2a297c35b103d 0x233a350c2df0fb2 0xffc1c0873f087a 0x1dc402f807900ea) (w 0x20940738b750202 0x1e843e586a1027a 0x4f616f80270f6e 0x20942c58c4311f1)) (q (w 0x233c30d87df0aee 0x207c5e18ba71032 0x1edc20f835306b6 0x107c3ee8465004e) (w 0x34c34486a28d43 0xd5407b80c504f6 0x20bc20f86a108ca 0x1a8e16f80a3027a)))))) (q (q (q (q (q (w 0x110c393c4a90b7d 0x3dc23286a3088a 0x4f4417841f0d42 0x66a051c2df0146) (w 0x26c4508813d8446 0x1b6c67f8b0a85bf 0x11042518c370cee 0x11a44cf82df0b7e)) (q (w 0x1e9420184d1019e 0x32d420f84c50892 0x28c54786d70c6e 0xcec1be46a1804e) (w 0x2ec080869300be 0x33c54786a108c6 0x28c22487a50806 0x1a8620f8027098a))) (q (q (w 0x12a42ff867719fd 0x26f43d28783056a 0x1194177835b0f62 0x1a8465a8667105e) (w 0x33c1c787ad0c6e 0xad60518027083e 0x1a4c07b899f05bd 0x112436a87a50806)) (q (w 0x13142688719070e 0xd6c38a87b0871f 0x1e9407b87268893 0xe3c41784650892) (w 0x111422183a50676 0x107c3d18c47056a 0x16fa15ac0a3004e 0x9dc094438f81ee)))) (q (q (q (w 0x19de08a86988893 0x1a6633b884d0269 0x22a350c6770251 0x49418e83b904de) (w 0xee633b884d0d42 0xa940a4816902de 0x32606481348cef 0xafc32f82f30799)) (q (w 0x153439443cd857a 0x200c16c80bd0bfe 0x2f631b866319ea 0x107c2328c250cc5) (w 0xf1c38c80bd071e 0x12a422284650cc6 0x20b4423882f0962 0xb66051841f0c6e))) (q (q (w 0x3dc1418d0108d1 0xe3e19d83390d26 0x153615a80e70ced 0x178233bc3030d5d) (w 0x1a2419d84410946 0x40403c87570172 0x107c33b87b90806 0x18dc65a871d0fc6)) (q (w 0x28c15a84d309a2 0x98c42645e18a9a 0x1ee233bc321064e 0x1d5c0218885071e) (w 0x32d422280e501b2 0x18dc2f080cf151e 0x28c20f84d10a9a 0x74420d438f856a))))) (q (q (q (q (w 0xbbc2d1831d107a 0xd4c3f4882d10c6 0xe3c20f810108ca 0x7462a680a3056a) (w 0xe3c0e880cf05b1 0x1114010837c83a3 0xcec62d42b58676 0xe3e2d6866485b3)) (q (w 0xd74234804506f9 0x18dc2548d008a9b 0x256460a45e1883e 0xe02351c6311786) (w 0x341d086af925e 0x107c2a68445019e 0x110405184d103a2 0x82414d400d883e))) (q (q (w 0x153633f89648743 0x1c5618688e103f9 0x277409a814b04ed 0x65213bc4c50606) (w 0x9fc2f041958a56 0x8a2295c3390b7e 0x1e43a645bf8cfe 0x17863f18101122e)) (q (w 0x17642ad821d1819 0x93439482e90c9e 0xb6413f85ff0542 0x39406c874d0086) (w 0x1f6c17281650bc2 0xcec19c852b0b7e 0x1c6426687d3004e 0x13442698637196a)))) (q (q (q (w 0x7440518a8f0d9e 0x10fc2518277083e 0x6542ff4277801a 0x234c5e6829505d2) (w 0x9dc0cac84b108e 0x74420f8637196a 0x28c00684d309a2 0xa862d685d884ef)) (q (w 0x44c39c8b2b03f9 0x4e409a8057022a 0x128c4e483030586 0x32d40ca87a50eea) (w 0x13140e8841f0c6e 0x28c00684d309a2 0x3422006c02704ee 0x110406880d30d12))) (q (q (w 0x2f417a4195888a 0x12a437787190dfa 0x6541158637196a 0x11940268863078e) (w 0x34c60940bd883e 0x110c5e68cf501a2 0x13411580bd1096 0x20b4417846510c6)) (q (w 0x744051841f0c6e 0x1bf417a400d801a 0x12a429540bd8db2 0x311c31b8cb5032a) (w 0x1340e880a3083e 0x9de417841f08ca 0x312a295c20702c9 0x2eec2ff87211886))))))) (q (q (q (q (q (q (w 0x88c32f82f10db2 0xafc15e86d10dae 0x107c231835b079a 0xe1a1e6c4d304f6) (w 0x3dc34982d918ae 0x9c1e68469056a 0x744006841f018a 0x9dc05184d309a2)) (q (w 0x134426982d8804f 0x34406284410146 0x3420f80270886 0x282c468427783a2) (w 0x9c220844304ee 0x28c20f80c504f6 0xdf2006c00d03a2 0x25642b4402791e2))) (q (q (w 0x8401589f68147 0x746105820e818b 0x13144e242778456 0x20ac1e783b8856b) (w 0x7f446e8436879b 0x44c5f982a8879f 0xdea06fc28b01be 0x296c150441f8746)) (q (w 0x150401e8c02886f 0x163c43b45bf8a8a 0x12dc25f801a8bc3 0x1c9e5f78c108dfb) (w 0x16fa394c34d1175 0xa1239acb63134e 0x2c82142c4b70dfa 0x17041b7477d8662)))) (q (q (q (w 0x4e45ee86788f07 0x1f7e01688a28fb3 0x206e25884a910f1 0xafc415c223148d) (w 0x20f66468598905f 0x211e439831b1305 0x1472188c31111c1 0x45c093486f8816)) (q (w 0x21de3698c52824f 0x220e0a4814b03a9 0x28b4351823f0585 0x288c0b246a38346) (w 0x228e1fe837e9113 0x33ba457c84d0641 0x346423248d182ae 0x238612281c091b7))) (q (q (w 0x23c61ed83d30a31 0x23b247cc3fd135d 0x8ec161492780da 0x4a408b852c9253) (w 0x28e051856c929b 0x28ca39ac1710e69 0x25124acc5b90b76 0x18c441f494584c2)) (q (w 0x24560c28914907f 0x4924e2c5731689 0xc343ad4217842e 0x278603288ec93af) (w 0x2fc24f1c31103f9 0x54c14d4a0b8b4e 0x240e0728902942f 0xa9a50fc065037d))))) (q (q (q (q (w 0x26e04d80970482 0x23d2120c0e915ed 0x120449542a789d6 0x24ae33e894e91eb) (w 0x31c2018c62d0061 0x188c39a494f89ca 0x26e11c809a8e6b 0x2aaa3c9c1930f25)) (q (w 0x1c16f4a238c2e 0x6761ae819c800f 0x253a16fc0150d31 0x36448b46998906) (w 0x28b61e98566929f 0x294e1fa806b1841 0x1c5618689bb0e29 0x26ee1bd8a5306f9))) (q (q (w 0x4d2529cb370b6d 0xeac1a64a6d822e 0x183430d82c694e7 0x2a0e203851494eb) (w 0xd2c488803b08a1 0x5340a582c8951f 0x2a660d381fc9527 0x2a4e3188a9313ad)) (q (w 0x2aae04080f30259 0x2442571c0930271 0x281257bc52502e6 0x2232502c4d1084a) (w 0x22360b08787067a 0x1fac212858d0e39 0xeac1a74b0b88ce 0xbf44238906961f)))) (q (q (q (w 0x211e13e829c85fb 0x11aa48bc0e1122d 0x2c8e07c82bf009e 0x15c2594c35306f9) (w 0x6c1944b2b87ae 0xd2c1a2839b002e 0xdfc19a8a129677 0x1c241a14a138702)) (q (w 0x5640a98004967b 0xffc031400584f6 0x2d6e212846680c7 0x1a6c06b4b6189a2) (w 0x164c6514b6f8d06 0x341c1fa85dd0bb6 0xa414d45938e3a 0x109c09f4b8596de))) (q (q (w 0x342c2138466827f 0x61c4644b9796de 0x1725d3c2f31733 0x1761b5857107ca) (w 0xdae06e80ed0ea9 0x1b8a5ddc00d1121 0x284409f877b0446 0x234421380f71362)) (q (w 0x1f84103827b0ade 0x3e4518477b90ca 0x1dee13d877b1463 0x9325e0c68f0499) (w 0x2acc15e866708be 0x234434782f10c7e 0xa8a126c27b1462 0x235e0ac87a711ae)))))) (q (q (q (q (q (w 0x1f8255ec6e31579 0x4e25c2c27b170a 0xd42a34bc38a1a 0x25462c48950978b) (w 0x1e2a5eec27b13d5 0xf6c1b74be384f6 0x540a5814f0ae2 0x2fa6138831e97cf)) (q (w 0x187a5f8c5f908c9 0x5340a7839b085e 0x300e10e8a6297e7 0x14da609c3310f01) (w 0x16f229bc15b067a 0x17e43cd45bd8616 0x2c43ae4c15904e 0x30961cd832c8163))) (q (q (w 0x310e20284e70a35 0x63c1ad895f11b5 0x257e17886e091b7 0x2dba130c26103f9) (w 0x9ec518818f1362 0x31260c787e1152e 0x26a2625c13f16dd 0x17d441349a987f6)) (q (w 0x63c6634c55928e 0x2b96572877898b7 0x26a2638c5c10f61 0xa345a849a980be) (w 0x31ee3188303058e 0x11a2646c0710201 0x8ac2d94ca3884e 0x17d41848caf8cc6)))) (q (q (q (w 0x330e0748450996b 0x7043d9824f1779 0x1a4c03589f7005a 0xe1c62a84270612) (w 0x15f236ac7190daa 0x5442a385430a4a 0x17740e083310b12 0x1ece129806d135e)) (q (w 0x26be36f86b90275 0x11aa664c6830e11 0x209c1ad85f90d62 0x33a607687568d63) (w 0x2dba585c3551615 0x305c00e40c5818a 0x4400a81490296 0x3dc66e4c178032))) (q (q (w 0xdec012834299bb 0x17c5964ced86fe 0x33b43868c52965b 0x1a2466e8ca299df) (w 0xdec19e833518a6 0x243a651c35b19c2 0x33ea487c403008e 0x1bc34b8687084e)) (q (w 0x33841bd837f004a 0xd4c2ad406f86b6 0x8c01285388d2f 0xebc1d5853e99ef) (w 0x2406217890099f7 0x156a510ca21133d 0xdba680c9430572 0x340e2b3856900b6))))) (q (q (q (q (w 0x2dba585cb0b08d5 0xf742e34d058176 0x1a5619c86948b8f 0x143c685c49d0985) (w 0x2dc0968125075a 0x343e304885e9a1b 0x276268bc3df0271 0x181c23949d98b76)) (q (w 0x326e0c38c9a9a33 0x34263448d0916dd 0x1662541c4e71505 0xf045f84d1b874e) (w 0x13cc1b84b07960e 0xcf44bb4bf188f2 0xf8c028809c9a3b 0x6aa028c1350262))) (q (q (w 0x347e2b4856700b6 0x34863058611131d 0x284e1bf83551425 0x348e0a6814f0c3d) (w 0x34963de800d0f7d 0x1e12693c00d0e79 0x168c4d24d29801a 0x52c54c49a586a6)) (q (w 0xb9a54cc5250ae2 0xdc2173cac1001a 0x3462695c3d3002e 0x12e44804d198c02) (w 0x16442c58c1a9203 0x2eee5dd87be9a5b 0x2a92697c30310c1 0x285a02dccf900b6)))) (q (q (q (w 0x312c5cb4a1785d6 0x1c7c5748466972f 0x8ac2f086dd091a 0x20b44a38a8d0b56) (w 0x12362c8863710c6 0xa0419f845f0579 0xe3c5c0871f0dc2 0x122c5de871d0e32)) (q (w 0xea431b848d09a6 0x129c1c3448d8b22 0x1f4400687ce95d3 0x34c61ff87b29897) (w 0x20fa62ac4cd18a9 0x7ac0d3875b047e 0x34ce1468ae0907f 0x34d631d86390bc1))) (q (q (w 0x1da269bcb0110f1 0x172a69cc5db07fe 0x15b22e5c3890756 0xd8a69dc14b029e) (w 0xe6a69ec4f109d6 0x9c44414d3f896e 0x3506241851a9107 0x1e4269fc4bf1a7d)) (q (w 0x1a542eb837b0efa 0x14523bec14907f6 0x12f42274d43897a 0x315e1d28c569a8b) (w 0x17562c585d519d9 0xe6a428c85109a9 0x351e28d8517075a 0xd145f9c64117e5)))))))) (q (q (q (q (q (q (q (w 0x35262c485471676 0x161a6a5c4bd0259 0x20ea2c3c14f0292 0x2fc447a4d4d8572) (w 0x23d6240842d0c66 0x9ec06880d319c5 0x338e1e2887897e3 0x18ac1ef83e5180d)) (q (w 0x108c5fe4c078272 0x29e06880a69a9f 0x344069835f0d11 0x2b4c199844706f6) (w 0x1b8437187330a0a 0xff43574d518dba 0x65c1af855a8d5f 0x111c06786ae9aa7))) (q (q (w 0x355e21184429aab 0x355416c8d5981a2 0x141433084c91aa6 0x81c14f4d5387fa) (w 0x128c09680cf0fc2 0x22c1fe8d511aa6 0x24c17882f3003a 0x13cc60381390f42)) (q (w 0x54008801903da 0x29b2045c2ef04f6 0xbbc045839b09da 0x10842ab88788117) (w 0xb441038c5d0bf2 0x317613d87e1053e 0x10fc3578af90039 0x5400880190946)))) (q (q (q (w 0x2cc409c4d53819e 0x6400e809d07fa 0x2cc60f980150022 0x141c3d085810275) (w 0x12522c0c4c509ea 0x4ec35d86ef0842 0x123c15f4d558a0e 0x1aec343819706be)) (q (w 0xc726adc13b0a02 0x142c1fd874304ea 0x4d40858d551ab6 0x2f6c598809f0b02) (w 0xe24177827b1aa6 0xe7462e80d301a2 0x6400887490116 0xf7c1b8408b802a))) (q (q (w 0x120c272813908ea 0x13cc04e410b802a 0x7cc00a8131026a 0x42c045878c8b03) (w 0x643a4854b05de 0xdfa045c011002a 0x9c41fe879d18de 0x42c18e878d048a)) (q (w 0x42e083805f0a96 0xdc449c88a30f19 0x42c097847506a6 0x17c00a854b0242) (w 0xf7c099410b820e 0x3542090c475047a 0x13943c683fd151a 0xa7c1038121098a))))) (q (q (q (q (w 0x160418587a10fc2 0x1d240c9827b0216 0x4400c8015003a 0x26cc5d687e08217) (w 0x74c12282710f3a 0x52c0a4810b01fe 0x4400c801d032e 0x2d9c346410b802a)) (q (w 0xce40b288b70d8a 0x1abc103833b0666 0xdfc2a887e1053e 0x120c02f878d07fa) (w 0x7408581050202 0x1dd40c9819704f6 0x6400a80110e92 0x27c1378c168217))) (q (q (w 0x1dd40cb8bf10216 0x22e04589e71192 0x1d2404581fb0e79 0x22e00a80110032) (w 0x40400e805f1145 0x54008801916ea 0x48600a82408217 0x114402f8331139d)) (q (w 0x4be24284bd0206 0x291a085c35b0215 0xd6c46d83410456 0x1ce44f38a171892) (w 0x484097878d0216 0x9ec00a80110032 0x34a4045810b8872 0xf4c1b8408b8116)))) (q (q (q (w 0x16064df8b80825f 0x6404589dd0e99 0x22e0a580150022 0x31e43c8862315c9) (w 0x2e3a49cc7790d5f 0x1d2449c878d0906 0x5245d48785001a 0x540088779029a)) (q (w 0x34644f249398032 0x19f4271851b025e 0x26fe0a680150906 0x1e144df86af0f19) (w 0x5340a487791752 0x22e04589388d5f 0x9c43ce85a70bb5 0x52c0a481d3048a))) (q (q (w 0x1d0c33d8ac8937f 0xd0400e82ef0b4e 0x26fc39c806d13ce 0x4400c837f00be) (w 0x22c1ab83eb002a 0x343c449bf8426 0x2ea43c2854b0d5e 0x5240a689bf0ef2)) (q (w 0x15542f98c808d5f 0x1e844dfc5af06ae 0x1d22357c08b0d5e 0x6426284d308ea) (w 0x351a4e7c0150022 0x2b9624184e3161a 0x1cf45d4810b0ead 0x19f45728789001a)))))) (q (q (q (q (q (w 0x1e340a4814d0426 0xdc400c80110d5e 0x152c00a808b077a 0x84e26988628217) (w 0x1d2424189cf10c5 0x42c3d085af0426 0x64357878d06e2 0xef42a580150022)) (q (w 0x138c6a0408b8116 0x52449a410b8cfa 0x15042d08213829e 0x52c0a68a8a8d5f) (w 0x1d4c62a87a0926b 0x53400c8bb31322 0x1e240a580150022 0x643a68303126a))) (q (q (w 0x28e249ac0150022 0x119c58585f9067a 0x5240f686ae939f 0x25442c246af829e) (w 0x1ce403586d50702 0x1fac3a786af0aea 0xd74257871d0e32 0x1094235850506aa)) (q (w 0x173441d84670f2a 0x18841fd814f0292 0x64008800d0e7a 0x1abe4e78791002a) (w 0x1ce461b856f0ead 0x5400880190e76 0x2844468a128dab 0x1b541658c170eae)))) (q (q (q (w 0x1cec2c585dd048a 0x64008800d0e7a 0x19342ff46d5802a 0x118467f87e104f6) (w 0x188436d887b0eae 0x31412086d50a52 0x141425184af094e 0x3dc006873d164e)) (q (w 0x53400c86af01f2 0x24d41fd80150022 0x128c1208452818b 0x10b41fd84810a0a) (w 0x4406287490e7a 0x1884062c0150032 0x5400c80110e7a 0xd4c45a85468d5f))) (q (q (w 0xfec5ac86ae8dab 0x1abc34a873a8d5f 0x1fae00a80110032 0x15fc05081af04a9) (w 0xf1c3738bb906fe 0x21e436c8795077a 0x8842d18ca11416 0x162c2ee85d70776)) (q (w 0x18943ab84af094e 0xfec0a7814b0b9a 0x5400880190e76 0x25465288778916b) (w 0x1fac39e88b50189 0xfec3578b270a0a 0x31600a80190022 0x1bbc31a84af1225))))) (q (q (q (q (w 0xc2c314874b0cf2 0x24d465187950b6e 0xf2c2d18c9f098a 0x17742eb8221018a) (w 0x1abe32c858b07f6 0x1abc3f5c4810e91 0x22d600a80110032 0x22d43d084cd0fd5)) (q (w 0x31400a80110032 0x21e465089508fd7 0x1d2425184af085a 0x162c64f84cd11a6) (w 0x5400880190e76 0xdec19a84d8916b 0x10b4315847306a6 0x22d43d086af0e92))) (q (q (w 0xeec1e582210fd6 0x162c64f85dd0bae 0x5400880190e76 0x1abe06284c507f6) (w 0x443f5c8490e91 0xdba45ac0150032 0x116c26280151a2e 0x162459d854692a3)) (q (w 0x175a4e7c5d70b82 0x15c41f285a31a92 0x52c0a489510272 0x188426283fb029e) (w 0xe4c1c68bf287cb 0x5242d189ce92a3 0x1e524e7c621029e 0xc2c357808b07ca)))) (q (q (q (w 0x1d4a1f2c8b5018a 0xf9431488b58116 0xf9600a80110032 0xbc417985e10bad) (w 0x643a985a510d6 0x284e3d080150022 0x17242d086d50ae1 0x348c3238393071a)) (q (w 0x1d242168a130c5e 0x1e8426484cd099e 0x1734357862107ca 0x54008801903da) (w 0x7cc0a7814b0292 0x31449a83fb03f2 0xe36240847283e7 0x30821f2c2f11565))) (q (q (w 0x2d54211858d0042 0x3146598a1b11be 0xce41c088ff0092 0x5400880190e76) (w 0x191e1fd81f30f0a 0x1c74389808b06c9 0xe0402486470956 0x3450d88ff1966)) (q (w 0x4400c873b0672 0x1e1406283fb002a 0x12b43c2464783e6 0xbcc2f046af83e6) (w 0x132426788d305e2 0x18ac3a987a11702 0x5400880190c5e 0x19416c837a8dab))))))) (q (q (q (q (q (q (w 0xcfc39c83530846 0x17842b485750ae2 0xe3c3ca871f0b46 0x1c745de8b810cca) (w 0x234c31b85910b1e 0x52c00a80110032 0x20ca47fc529029e 0x1362509c3330b1e)) (q (w 0x23fe509800d11fe 0x181c33c855d08f9 0xc2c2a3855d8c06 0x1df43d083310b12) (w 0xf142678cb30bae 0xfec0a781490796 0x1d2432380c5098a 0x440f98785001a))) (q (q (w 0x150a3bec0150032 0xcc418585470aba 0x327c50d87a10b12 0x1b543be88ff0992) (w 0x4400c800d0e92 0xfec0a78149002a 0x1e1406284c5126a 0x1576357864703e6)) (q (w 0x1362357c1f31a51 0x11f23bec8d3193e 0x1df42c485470c0e 0x53c0a484ad0daa) (w 0x1abc3a48647098a 0xd4c1c083330662 0x7cc3c2837f078a 0x64008855d126a)))) (q (q (q (w 0x31606283fb002a 0x19420f9c4a715d9 0x12b447b455d8efe 0x1abe25a85168c8f) (w 0x1b560a4814d1751 0xce463a85f91471 0x1dfe0a4897c8efb 0xc0c0a5814d1765)) (q (w 0x64008874d029b 0x16043a948ff802a 0x194c246874d11fe 0x18dc0a5896f0caa) (w 0x5400c80110f42 0x20dc541839a891b 0x45c2428451076a 0x1dec067812d0252))) (q (q (w 0x20da47fc4bd03da 0x2b44096845100f6 0x12f40f68121090a 0x5400c80110e7a) (w 0x5343a688ff0eea 0xba4006873d0f42 0x543bf8757091a 0x3143c680110032)) (q (w 0x88c4dc41218f2a 0x2e044d18cb1181a 0xbac17481210b4a 0x1d5c3d08637091a) (w 0x5400c80110efe 0x536478836e8243 0x1e443108951139d 0x15c42d185d70b16))))) (q (q (q (q (w 0x116c33e84bd029a 0x1e3404587950c52 0x53c0908015018a 0x13a40dc414d8296) (w 0x48433e814d07d2 0xe6a090c0c50f1a 0x2caa0a6c4bb096a 0x7b60a7814b07a6)) (q (w 0x25da090c1211a51 0x2c642fc8c750532 0x1e4619c848d9472 0x42c28b81ed1a7d) (w 0x19f4271862b0906 0x6400881210e92 0x22d4062878d002a 0x7b600c8011002a))) (q (q (w 0x151a478c42d10cd 0xe6c62c8b8b14e6 0x11d45cd860706ce 0x120c0a7814910ce) (w 0x6400887490c5e 0x139431788f1002a 0x6400880150e92 0x244c6208c3e829f)) (q (w 0x53c39d858b1632 0x22b43a688f10f0a 0x22c3ca862f0c6e 0x1dfc3ab80c50f1a) (w 0x7b43d081210e92 0x31600a80190022 0x11f2004c0090259 0x314090c32d0656)))) (q (q (q (w 0x7b6241889c829f 0x53c5c0862f0ea5 0x1dfe27a847c829f 0x284a3c2c58f0ca1) (w 0x2ccc43c489d8962 0x88c2f982db040a 0x331c2ed89470bae 0xfec5ac42db8b4a)) (q (w 0x120460f873d11e3 0xe2c1cb83910906 0xb6a47fc4c5018a 0x113c39e84ab094a) (w 0x31419683290946 0x307c1fd850507f6 0x1804317875303da 0xe44196832b08f2))) (q (q (w 0x23fc062838b072e 0x2ccc39942db898a 0xfec4a385050be6 0x111c3f3838091ff) (w 0x133c56987330666 0x81437086e311fe 0xbcc2d28a490bae 0x1d343a983fb05e2)) (q (w 0x18cc3178c1f0e7a 0x11d423e84830902 0xe44196832b05b6 0xb6e062838b072e) (w 0x15b42b3823b0b91 0x1f9e26288628e67 0xc9a47fc6371225 0x53a49ac3210462)))))) (q (q (q (q (q (w 0x53e16d882d098a 0x48216dc48108e9 0x13d439f4121898a 0xcb4195847d029e) (w 0x53c39f862b018a 0x2546067897a829f 0x12bc25384cb10f1 0x177428585090442)) (q (w 0x57c376497b8bae 0x23ba376c2e505d6 0x128c55449cf8616 0x256c2a34a138c4a) (w 0x834108495b986a 0x159c0d1857e8423 0x327c2324a518ae2 0x9042284a8b884a))) (q (q (w 0x128c2538c1f090a 0x2b962428d449567 0x2bb61fd84c70a09 0x21fc3108ae5183e) (w 0xca431c8ab31226 0x2b04006873d065a 0xe5c1c58391029e 0x2fbc0dd4ab3818a)) (q (w 0xb4c39c85e10492 0x33fc3a985ff0aea 0x544676835b08ba 0x188445d85470e1a) (w 0x16242c784cb18a6 0x1954328850510fe 0xca419785cd1226 0x53c560800d0e7a)))) (q (q (q (w 0x3141cb838b0722 0x1d32572c3fb1566 0x2944235833d19ba 0x1d4c27f83551846) (w 0x282c4bd86dd10f2 0x177465085a30442 0x188439d858b0bae 0xb9412084570c02)) (q (w 0x128c2578a130eae 0xcbc2e683fb15ca 0x1cf4196832b0652 0xe440a78ac1001a) (w 0x2acc06283970716 0x307c2428cc29427 0x2b04006873d1426 0xe5c1c58391029e))) (q (q (w 0x307c25e80c50652 0x2b04006873d1426 0xe5c1c58391029e 0x2efc2a34a13818a) (w 0x16242c5887f0c42 0x1cf4194832f0cae 0x2b0450985f7001a 0xe5c1c58391029e)) (q (w 0x14cc2ee4ae5818a 0x1cfc1fd8ae50c96 0x32e2299ca130c6e 0x14cc60f8ae5890a) (w 0x3439e83290482 0xe2c1c8814f1582 0x2902299c0c5072e 0x175c2ee8a710442))))) (q (q (q (q (w 0xf3a58cc64b161b 0x21fc10d854702ee 0x195c2c4858b1a6a 0xfec28284cb1632) (w 0x18944d08485183e 0xca419785330eae 0x1cfc006873d065a 0x53c5608a130c6e)) (q (w 0x3141cb838b0722 0x21fe3128aa88a67 0x25ec43c84ff1889 0x175c2ee815f0442) (w 0x1cec1fd84af0a6a 0x115c2428621183e 0x17d42f98ab308a2 0x1d5c50986490c76))) (q (q (w 0x1cf429984a310fe 0xe440a78ac1001a 0xca419683970716 0x21fc3ab8af5018a) (w 0x17dc29984a30c9a 0x2b04006873d1426 0xe441c5832d029e 0x14ce06283970652)) (q (w 0x218a324c5f508d1 0x1d2243fc0ef0b56 0x1d224bdc07700e2 0x27aa4d0c07500f2) (w 0x21dc09f49199232 0x2ac2204877800e 0x284e1aa87188157 0x11524ecc36713b1)))) (q (q (q (w 0xf64056453b8a76 0x38439f4aa9816e 0x2b0607a87ca9567 0x2e1a57ac0e90ff5) (w 0x10b43108af50902 0x12040814b198ff6 0x2cc63fd8af51657 0x11d41f084970ee5)) (q (w 0x20941f483530bde 0x27dc1c0837d048a 0x114c0a887b70382 0x14f4198853b16ee) (w 0x1884216848108aa 0x2c6440887fb15ea 0x1dc229dcb3100be 0xcc429d807b1542))) (q (q (w 0x1884216848108aa 0x2c6440887fb15ea 0x4a29dcb3100be 0x207a29ec4c10972) (w 0x120456647739136 0x60414986250d56 0x1aae3fd853b085a 0x1aac01d80331655)) (q (w 0xed409646ab8ff6 0x2b341a7844d1137 0x1136240803f085a 0x2aca3b9c7731031) (w 0x1dcc317847906da 0xfc198842d02a2 0x1fec29d844d0896 0x11442518bf48897))))))))) (q (q (q (q (q (q (q (q (w 0x2fd4412444d904a 0x10b40a8844f0946 0x1134067893e8ee7 0x1dcc31287cb0b16) (w 0x1cfa226c151104a 0x1f7413c80e1028a 0x2b040678865053e 0x1fec35581510076)) (q (w 0x213c1138b70828b 0xd9c40f85210ab2 0x3462355c3bd06a6 0x12e451986ab09e6) (w 0x165c37c82e90982 0x128c31289f50f96 0x5440a2845108aa 0x112c22685cd085a))) (q (q (w 0x5163fd853b1032 0x512225c4bb10dd 0x1f320a2c7fb0902 0x336c283444d8a4a) (w 0x1aae1748c9a8a77 0xee237cc82f0579 0x1cfc3d081131062 0x3a4666810100ea)) (q (w 0x286429743b98ff6 0x23e41fe833106fe 0x1cfc0388771136e 0x85441881130382) (w 0xa4c0c0817d0c42 0x60602f87b702a2 0x224c02a85e30ae1 0x186c340881f0e7e)))) (q (q (q (w 0xc9c0c7887d08f6 0x9140c286cb13ca 0x1f2c31281c1037a 0x17c3db81510302) (w 0x1fec1dc88110202 0x4020a2c145100e 0x1a02019c1450066 0x606190814595c2)) (q (w 0x1f2a019caf50065 0xcc3fd848517d6 0xa4c01b8d4a8d97 0xee401986cb01d2) (w 0xe7c1a140338ff6 0xee625c8452873f 0x2b92365c5f316f5 0xeb41b1477381d2))) (q (q (w 0xd8a1eac49707aa 0xd923d0c40d080e 0x1b2456a482f80ca 0x102c1b1486f90b6) (w 0xa1428b487d880a 0x324a142c969179e 0x168c431493f8b16 0x60e1318182936f)) (q (w 0x16062ad81850b01 0x25ca02cc3df00b1 0x13d44ef43df80da 0xc7e699831e92e7) (w 0x28ce17882f3041d 0x1772550c3fb0bad 0x244c3e14ab3849e 0xb8e17187969583))))) (q (q (q (q (w 0x9d43e283df0ebd 0x1e5e3bc82451636 0x1f2c315877912e5 0x402566c00d0f7e) (w 0xa440664ae59776 0x276631789d88523 0x11f257ac4b906c5 0x12146924b198c66)) (q (w 0x3740824b2b8906 0x2cce00687bd1663 0x1dc038865d0ead 0xe32054c3d50152) (w 0x16c1b7438d885a 0x12dc43e465d99f2 0x2d9e317886690fb 0x12643de800d0f7e))) (q (q (w 0x2dc61d68363096a 0x1f0c2928ccb1a61 0x25fc2ee81850a62 0x94c03681bf0382) (w 0x34da5bac7c90f46 0x18e431d824b04a2 0x162c48985dd0be6 0x2ccc57b83908497)) (q (w 0x18bc3df800d0f7a 0x15d420d8567034a 0x1de412587c30a4a 0xf4c1eb83bd07d2) (w 0x1d7c5ba84070ebe 0x2dc41eb83d3080e 0x1f2425183e90a1e 0x48e091813284a3)))) (q (q (q (w 0x248c09189ff0159 0x1de463687cb0c52 0xf641eb87c10946 0x94420984190152) (w 0x2b63e483d5075a 0x2b43df862f0719 0x104c56f83930986 0x2b61d683d504a2)) (q (w 0x19ec5b2412390fa 0x364072839684a3 0x4cc1b680a5024a 0x1274317877908fa) (w 0xe4c20a83d50932 0x126609183ad0986 0x18bc1ea83d30719 0xeb424c8af50932))) (q (q (w 0x1f2c31489de871b 0xe343df8505099a 0xf5425183e90ef2 0x2b609187c1015a) (w 0x48e097808d0265 0x1bbc0678333088d 0x1f2c05284cf1a1a 0x1aec153813308ea)) (q (w 0xf54251813b0246 0x1224054809f015a 0xd8c25c87bd093a 0x141413a83ad0812) (w 0x29625183e90a16 0xe4c1e982db0985 0xf5427d80a5082a 0xd5c16c40a5875a)))))) (q (q (q (q (q (w 0x144c28782848153 0x2961ea80a50f82 0x176a091c8431071 0x1f2c3f68b8117da) (w 0xd8c69583d70246 0xf541f48513096e 0x1f1405287c9075a 0x82c519412f815a)) (q (w 0x28dc5c087b9050b 0x11cc3e586331096 0xe4c261842d1072 0xfa4097841315be) (w 0x1f241d683d50946 0x2b605687c5014a 0x104c1c984810985 0xeb405280ad0a1e))) (q (q (w 0x1de45a88418814b 0xf641858137022a 0xf5425e84b906c6 0x1efc00687bd075a) (w 0x1f02056c5cd014a 0x17a433a412f897a 0x2b43e4830b0cf6 0x31a409740ad87aa)) (q (w 0x343de80ad0f96 0x128c1f480a50f7e 0xf5c1e98122814b 0x48e3868cec815b) (w 0x2c12097c5211471 0x13cc1b142a794ee 0xa0416e42db89da 0xd5e16d847485bb)))) (q (q (q (w 0x11121c6cb3f0eb5 0xf560b3833b0052 0x27621ecc3331209 0x32bc33344158ae6) (w 0x198c1e3837a888b 0xd92239c4cf07d6 0xd961bd83810092 0x126626783eb0a09)) (q (w 0xb44328827710c5 0x9de31b882d1096 0x12763e08b2b12c5 0x2a2287c7790ced) (w 0x111c2ac84230842 0x2244256888f0886 0x1d40218101019e 0x12740d287c5030a))) (q (q (w 0x2eec27a86808153 0x98c13887e305be 0xb7e28784fb063a 0xc6c0e9816d1099) (w 0x143c054807505be 0x60c0eb42df8ef2 0x22443f1418383b2 0x74c0a88b4f093b)) (q (w 0x14840c1857b04e2 0x1d400782df0f86 0x31320c1c7c50152 0x1f0a16fc5250aea) (w 0x343df82df0d2a 0x2a40c18a6f0f92 0x41a054c49d00ea 0x1d405487c11656))))) (q (q (q (q (w 0x146c05285168153 0xb7e1b68b6c8307 0x276a24ec6331741 0x2f2c3ab450f81da) (w 0x18041be850f0662 0xd5c600847706a6 0x17c240842d05b6 0x2ca423c42db8982)) (q (w 0x114c22886010662 0x10e416d8891085a 0x60a16dc05f0902 0x143e27183578cfa) (w 0xb6c21c88910205 0x155c33242db8902 0x15ee33f844a8a27 0xdc2093c4b9024d))) (q (q (w 0xc0c44281a31a2e 0x1304096466793ba 0x2340594695810a 0x19be320866e8eb7) (w 0x4ea41cc67b1521 0x21f60df884380da 0x221633b89cf0d01 0x11be23784710cf1)) (q (w 0xd32238c23f0b91 0xb1201cc039076a 0xb1631686790c2e 0x11e21a6c3bf160d) (w 0x26ea1dacb73163e 0x262223cc425084e 0x4c217fc9ff05fe 0x8ac59b49059262)))) (q (q (q (w 0x3024416844519ea 0x2b72491c63709a2 0x225a1edc36f07b6 0x26f2498c6230196) (w 0x18c4498861f05c2 0xb8631182870a4a 0x69c0fe81771755 0xb8400c8623050e)) (q (w 0xb8414382c885c3 0x5dc15642e18c62 0x16fc15649318c46 0x343a4496382f6) (w 0x1fea4e7c73d1313 0x276e40389d9801a 0x24c251cc9630655 0xa1c29281770b7e))) (q (q (w 0x25543e645bf8c46 0xa1c29286310352 0x14944b182e1139e 0xca23e6c623050e) (w 0x1f32498c5451222 0x14cc3a147cd9586 0x24c454e89aa92ab 0x188c29287cd05c2)) (q (w 0x2a9424d81409263 0x52c0fc80c50f3a 0x1f34216861f1262 0x188c3188525050e) (w 0x18c41b689c08283 0xf454e82ac83f3 0x198a01ec6230652 0x187c4ac86350242))))))) (q (q (q (q (q (q (w 0x53c1c5832d0e86 0x22c401e854502f6 0x69c2d185bf03fa 0x18c42b685671a76) (w 0x5041708623050e 0xf629287cd03f2 0xb8431182871471 0xf429281f90282)) (q (w 0x84c5be403d8f9a 0x50401e80110292 0x188c29287cd03f2 0x486062879c807b) (w 0x23a20a0c00d1009 0x26f4311830d02ee 0xf601e85730242 0x1eaa0a7c0390a8d))) (q (q (w 0xb863d48213801a 0x126e3108b3b0a7d 0x125621084a90929 0x16fe06e80ed0721) (w 0x1d0e25a84bb0a59 0x742118c28d0461 0xe023cec65505a2 0x100a3e6c33d19ee)) (q (w 0x2f6428448b18bfa 0xafa474cc0f0a0e 0x19e209ec2bd027a 0x24c631a85f3130e) (w 0x1a3c4698337083d 0x16c44ae86e118ae 0xa045d1833e866f 0x2884268833708be)))) (q (q (q (w 0x33841ad882d1422 0x209c2128336883f 0x107c1788661027e 0xdea20fc35b19c2) (w 0xf441e18599067a 0xe0c15549638e32 0x1b8c3a386e112c6 0xf0c3e68cec8557)) (q (w 0xaac4698c570e32 0xbcc370870f0d1e 0x3e422f8337105a 0x2ffa155c427001a) (w 0xcde62b88d30746 0x258c1e1848f0d11 0x1194212842710f2 0x30343a3886308d6))) (q (q (w 0x123e37086e30dba 0x20b43e6c22b10c5 0x316062839892c7 0x2bda1ccc67b0b79) (w 0x220c09045bd8aea 0x38e31280e29107 0x301a056c4f10159 0x18c454c44f189ee)) (q (w 0x4860908318930f 0x2aa18cc3b30b95 0x18c452840ab8672 0x172e5b98afe8767) (w 0x17924d5c1af1a61 0x347a1cac16d072a 0x17962f78569045e 0x260a08dc28f0235))))) (q (q (q (q (w 0x4c4aa430f861e 0x26f667e85fe9307 0x1d441c384d10889 0x824460463d8c7a) (w 0x234a4e0c2eb18be 0x1b7c39685e10966 0x273e61d88d28e5b 0xcac1968a610e99)) (q (w 0x18e424586549443 0x294600687f29473 0x6ea530c3f31951 0x13145034a6b94d6) (w 0xb4c16882bc9523 0x3ae07582a49533 0x214256ec0e11705 0x8fc2e24adf96ae))) (q (q (w 0x8fe1b4813907ce 0x1e121b4c3c50b05 0xf0443143e7874a 0x97418e43c18786) (w 0x115c18581fd106e 0x1874144812d02ee 0x27941658c37054a 0x291212ec62501ea)) (q (w 0x194454c820b0b1e 0x8ac2ad43c38caa 0xe7c1be45838446 0x13bc53645c586fe) (w 0x1abe26f86ae89df 0x128608b84b70941 0x185c30d83db1291 0xe2400787288f0b)))) (q (q (q (w 0x3e292873315e2 0x2a12394c045121d 0x31f422347338cf6 0xa940bb884c906f) (w 0x41c2728c00921f 0xa1c45549498906 0x2a1664788b6948b 0x2bc625484b114cd)) (q (w 0x2a162fc8b011509 0xe1c5de86ad17f9 0x2bd62fe84210846 0x211257bcb2508dd) (w 0x317a422c1830af6 0x9da0e4c5970392 0x258a57fc4cd094e 0xec2a34b05899a))) (q (q (w 0x141415a85da8077 0x17741fd87c8856b 0x224443d4b078f92 0x32fc15c80fa90f7) (w 0x1c64354874f0b6a 0xd341fd83f30de2 0x29dc3cd822710f6 0x26642fc8425084e)) (q (w 0xd6c3de882708d6 0xd5e1ab87c08b6b 0x1aa651e8cf5041d 0x2a242b583e71499) (w 0x18dc46984d31876 0x234a378c58b193e 0x14543e58a4d8946 0xfec3e0848506ae)))))) (q (q (q (q (q (w 0x2c7e1f4858b098a 0x17d4365837308c9 0xdce2c589130cae 0x1dcc0aa833112ed) (w 0x28f41508cf5041e 0xdcc25188350f96 0x2c7c58387c1090a 0x116c69285dd07d2)) (q (w 0x24ca1b9c58b0b9a 0x128c25687c11656 0xdcc3df82db0f7a 0xb6c3de858b14be) (w 0x17741f483730f7e 0x2a4467a43738b16 0x28f4251881b1206 0x1f2c31b8c411482))) (q (q (w 0x162c3bc8b2b0a1e 0x1d7c12782490f8a 0x10e4692837304a6 0x1f042568a408a1f) (w 0x93c124858b0a1e 0x337415f450f86e6 0x18ec6678d070f72 0x34540ad81b10f96)) (q (w 0x162c4fa88d31226 0xb6c3df8373048a 0x23b20adc50f0f7a 0x14d443c81b719ca) (w 0x93c12485f30c76 0x12bc2c581f306e6 0x61412141b782b6 0x1ee418082bb0b86)))) (q (q (q (w 0x33d2121c779199e 0x7f412187cb099a 0xb3c16882d30106 0x6dc4b7820f025a) (w 0x9143e287791122 0x94c3af824f0492 0x1ef416d87bf06e6 0x6de0ad84a30a1e)) (q (w 0x20d442a84dd0f41 0x1f2c37886a88487 0x6dc3e084850486 0xb6c3df815b0946) (w 0x93c3af850f0f7a 0x56e1b982530492 0x23b20dbcb2b0485 0x1efc1ad89850366))) (q (q (w 0x1f0425687bd05b6 0x24fc3e584a3036e 0x6de0ad858b14f6 0x90e2c589531621) (w 0x18e431d83351415 0x55454381b71226 0x56c121858b14f6 0x1d7c12989b282ab)) (q (w 0xe020aac58b02aa 0x2a6a0adc3350ad6 0xd1c22841b786aa 0x93e13682608487) (w 0x9861c483930985 0x1d1c1c3859915e5 0x18dc3ce88d2868f 0x143e31089c486e7))))) (q (q (q (q (w 0xbf22b5c0831235 0xbf60d186310ef2 0xa3c2628975058d 0x2fe44bc8757140e) (w 0x120c3e586310ef2 0x6a43ab46a98f82 0x25e416180dd0d97 0x1ef42428303020a)) (q (w 0x1f0435487bf001a 0x23e463d875e8d53 0x1aa43de877911c6 0x6a463d81e68de3) (w 0xc0c61c82c30272 0x1de44eb81eb098a 0x9ac4db85ee83cf 0xfec3e485730b3a))) (q (q (w 0x275c0f38b5907d2 0x1de43de86f11a4a 0x1f220f3c7cb0d52 0x151c251859d18da) (w 0x3b41a5817908ae 0xb0c30e81a90eae 0x288c177891f058e 0x1efc2668631105a)) (q (w 0x149416d87cb0d52 0x2af2378c1e70c42 0x1e7624c884b19ea 0x115c459833108e5) (w 0x3b43ce84a3095e 0x187414781a90eae 0xb0c6058b050c12 0x2bfc41682ef058e)))) (q (q (q (w 0x7fc37887c302aa 0x18c42a5877913ae 0x18dc35487bf099a 0x79e3e581e705b6) (w 0x1e8a0ffc5f90a69 0xc8a0f3c1e705fa 0x1f242dc867b13a2 0x79c318877902aa)) (q (w 0xd8a354c2fd0f46 0x1bc63108b3b17aa 0x1e760fe88dd1195 0x23742ce8c190a81) (w 0x19740d383db07a6 0x2a9402d857319f2 0x21b202dc5250c62 0x11e41be846900d6))) (q (q (w 0x1d5c19880b91042 0xe241de88bf1176 0x15a41a981a906de 0x1e8c0f38631176e) (w 0xac469286210a4a 0xdbe3df87c905fa 0x16c1b7856310b1 0x1de40f38d250c42)) (q (w 0x217a02dc6a90f86 0xe263ab836f851e 0x16c2b881a903ce 0x1aa43e185250c62) (w 0x1bc60bc86f087b7 0x1e863bc864111ba 0x1bc44c3828d10bd 0x1494692805b07b6)))))))) (q (q (q (q (q (q (w 0x1bc60f386a90f86 0x1bc4217849708ad 0x3b41a587a10cf2 0x349431081e707b6) (w 0x18c402d8571034e 0xf6e35487c30a4a 0x115c0bc84a30ab9 0x19e430a863511ba)) (q (w 0x18843bc834b09ee 0x6a41ed85bf0712 0x1de402d8571034e 0x349429281e70c62) (w 0x126a02dc6a90f86 0x247c32083630b3e 0x18c40d4855f0eae 0x79c2e086210a4a))) (q (q (w 0x14943bc879d10b2 0x1aa43e18d250c42 0x69e0f3805b0b86 0x187421886cb0599) (w 0x69e6928631034e 0x2a3c1fd8b2b0f81 0x14fc2c483b70bae 0x2642166c34b0c42)) (q (w 0x10bc1b182cd0abe 0x1f242d185250c3a 0x1aa43e18d250b72 0x79c02d85c1034e) (w 0x1f042c48aa0859b 0x11540bc8b2b0a8e 0x3b41a582cd0f3a 0x170c2dc87c9034e)))) (q (q (q (w 0x3494310805b0b46 0x1de435487c30a4a 0x159433c405b83ce 0x2f5c69e40ed88fa) (w 0x185c304817901da 0x217c61c885913ae 0x14940f386310ef2 0x1e8c3e481550f86)) (q (w 0x79c41c805b05fa 0xb3632c8acc834f 0x16c0f384f5034d 0x216414786ca80b7) (w 0x16e02d81e710be 0x16a0d3c8910259 0x3ea02dc1e7062e 0x209c356804b084e))) (q (q (w 0xfcc28083871332 0x79e1a6838681f7 0xbf610e82210ab5 0x2162097c331025d) (w 0xe8c3284363830a 0x1f2a1c4c4af0a0a 0x12b44cb85b51a1e 0xede02d87c50946)) (q (w 0x11f4616861715ed 0x18cc61c885f10b2 0x242452443db860a 0x157625687bc88ab) (w 0x89c45c455f85b6 0x1f240aa879f130a 0x1c3431689df19da 0x314c1bf87cb0da6))))) (q (q (q (q (w 0x1de426284fd099a 0x1fa462b800d0562 0x1efc1db805b0f8a 0x19ec11945658abe) (w 0x1f2426284cd0f96 0x167e61c8b188467 0x4e4049808d06e2 0xfec3af82330f7e)) (q (w 0x141c28584c507fa 0xdc6181805b0aca 0x11f402b86670359 0x18cc61c82c31392) (w 0x16c02bc3030272 0x13d413b87ca8acb 0x3ea2b2c565098a 0x209c41d834d084a))) (q (q (w 0x16c3e282b10a0a 0x3ee2b287bf06e2 0x24c448983e719dd 0x8cc1bd87cb0c5a) (w 0x3ec2628501099a 0x15943df800d0fd2 0xdc402d87c50606 0x157c1db87be81f7)) (q (w 0x3ee1b880fb09fe 0x121408381470649 0x349433f81478606 0x3ec3e0863300b6) (w 0x116c0a38d248467 0x16c07d87c10cfe 0x1d5c06583b4828f 0x2fe4082810712f2)))) (q (q (q (w 0x1f0402d80cb8906 0x3ec11981470f7e 0x3ec5f087c0828f 0x1f2c3f685808467) (w 0xb6c3df87e90466 0x16c0a387c90f8a 0x3ec06587c0828f 0x16c0a38d250c66)) (q (w 0x32e48485da80b7 0x3ee55c8af511bd 0x1240358a0f088d 0xccc19b84230702) (w 0x227c07d83d907e6 0x19441058a33155e 0x18dc3de84ad0caa 0x116c2e6805b0f72))) (q (q (w 0x1f043de82cd0f96 0x8ce5698862828f 0x51e69281470f45 0x21ba166c5fd1a9d) (w 0xccc19d818d00ca 0x16c3dc8447106e 0x634032885a864b 0x16c3dc86c90d12)) (q (w 0x18fc17882dc869b 0x4ec19988f885bb 0x3521b8c6bd0e3a 0xccc21189f700d6) (w 0x32ac0e043b587b2 0x1b41298b2f0676 0x1b7c35c813b11f2 0xdc434e86c9076a)))))) (q (q (q (q (q (w 0x2d640aa84c9099e 0x13fc192437187f6 0x1ef41b88b59099e 0x1f041fd87a302aa) (w 0x142a192c1470f92 0xfec1928371895a 0x1f040a387c90f7a 0x1bdc360887c864b)) (q (w 0x1e3c10782ed0492 0x2a621dac05b0f72 0x6340c3820f189e 0x28e45ab833b076a) (w 0x141428587b9158e 0xede02d83fb095a 0x1b622afc4d90a09 0x4ec67886bb0c76))) (q (q (w 0xfec256850b076a 0x94c124837f036a 0xedc2af80ef078a 0xfec2568505001a) (w 0xed62c88ab2836b 0xc9444e83fb036a 0x1f043de81470f92 0xd6c2db41478f46)) (q (w 0x1c64386874f19da 0x6d626584c718a6 0x200c3a78afd0f1d 0x21ea192c8790e32) (w 0x128c253832506aa 0x175c11081b50a0a 0x1f0c31084390bba 0x16c3dc83fb076a)))) (q (q (q (w 0x1ac09f8cc8864b 0x6dc2658ced0e52 0xdc0d343b786aa 0x27dc29283310a8e) (w 0xd34676806b0fd2 0x128c253871d0e1a 0xedc3e1813f0a0a 0x16c3dc87a307f6)) (q (w 0x292411582c0806f 0xcfc2f08249030e 0x33b422e8cff08c6 0xdc2638c530e1a) (w 0x10e41928589076e 0x188402d87a30f72 0x2c3201bc3fb0f86 0xfec01b84af0b1e))) (q (q (w 0xc2c32e8a08806f 0x16c3dc84c50732 0x1fa20d3c67b0f7e 0x1972160c35319f2) (w 0x17e451387c50732 0x1f240d382c108ca 0x16c3d187b9006e 0x1f0c16d87bf0f96)) (q (w 0x1ee43cb8a5c806f 0x5543e4805b0f46 0x1e8c3e08147006e 0xed45de40378f96) (w 0xeda0aac3fb0b56 0x17e423582ab0392 0x22cc623835507d6 0x2a341c481551116))))) (q (q (q (w 0x2c146058aff105a 0xb6c31b87bf099a 0x1e8c3e087b9006e 0xde0a3843900b6) (w 0x1ee425682f306e5 0x77c07d414780b6 0x116c01b85790f86 0x234c10584990f7a)) (q (w 0x1f0431b865505b6 0x5562e6805b0f72 0x12643de845b01f5 0x195416d88d30416) (w 0x3ee02d87b90c6e 0x33c1ce83950d41 0x77c19987c3088e 0x5542f780a501f6))) (q (q (w 0xdc3bc85cd04e2 0xb6c46985890f7a 0x1e3a07dc5a30f82 0x18bc292857518c6) (w 0x1fb456085ad0bc2 0x21ac2d180fb0f92 0xdc31b865511a6 0x1ee43e0889f0932)) (w 0x51c3e040fb80b6 0x3ee16d87bd01f6 0xa3c4c90bc1 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1764713253186938012756388855562244),(3,10847144930335655264275),(4,131957301936276),(5,8449622214436684710036),(6,712789),(7,345767763502046089677965924044283152089256),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(19,73753035317191151377235976),(23,14765719685),(24,77078245444448234050519202),(25,139649050722388),(27,123157383282740),(28,14228693133),(29,73753182891143743201779845),(30,127008962437301),(32,7231862348606625349765),(40,855779597047955593),(43,126458737123511),(44,15436669071),(45,12282396724),(46,74357461319989074437668999),(49,62127104729095),(55,3800421136335905292304),(63,141304357847136),(69,1335399),(77,9076838540038198648975),(81,628947897750361596845895303334),(82,121510062096436),(83,1787975784867209222),(84,98967389003828),(85,55531511914532),(86,9445881502405955821775),(87,114358941237381),(88,515036255277526834930159779856),(94,283758665985802284),(96,155037179535383),(98,89618654216292),(100,122058542588051),(101,104461188841552),(111,1482899),(113,14295670931),(117,12148048005),(118,5172633493308279950223075567976615),(119,62128782958640),(125,8265109717906333859892),(133,140202833797328),(135,9445881482611658719284),(141,120408805376147),(142,1126004372998078611),(143,6493952053811352813704),(144,1153061708447334572),(145,14647165200672978731078),(147,120410818642060),(149,14765482124),(151,108309479481445),(158,88859811125191751070040070),(159,51682885427219),(160,131955757547605),(161,17114734737),(162,9482770491349847646370),(163,314470926154717812563137478702),(166,1013431426489106595),(167,73753182891143744275644557),(173,6778626056),(177,15089670863666976956420),(178,10773348923201055662084),(179,10773348927599370608644),(190,810742502202318980),(191,1026915284316102788),(192,9371954900227071549602),(193,9445746397715736461364),(196,140754602500258),(202,3136315830585585475590),(204,17531416839961858464342022),(205,10847144907794660253702),(206,27204041017110589860069415),(213,819750800968704134),(214,1035923583082487942),(218,20937592528695758147126962438873382958),(219,53332153065480),(220,1153045214564884688),(225,51683154124870),(230,1114245),(231,549493036447842323),(232,490925898380771374),(239,6778691661),(241,17114734754),(243,15053007084392475664460),(244,220455974060076),(246,15101255878),(247,1099003665954807976),(248,1108007568553853107),(249,7248552027),(251,91813382119477),(252,8560329705974398378119),(253,1761493),(254,102266259734690),(255,59380406575140),(263,274751466596843564),(264,9003042556542897758381),(265,117659019157544),(267,130303738986644),(274,30239925592079),(276,17181843625),(280,860288146155643045),(281,1824027675456184396),(282,1144046262788145329),(286,999912377309855878),(287,5152326320067807220812740979441799),(288,10000318548),(289,8117540287063461625989),(293,4169419074803627311121),(294,21103786592985056144139077716493352964),(295,1085469776657268881),(296,1148555360108077278),(302,1148538865554202786),(304,123160135106767),(315,69825297350708),(322,4685963921720319860788),(328,945858736420978835),(336,572019282331172911),(338,12148048020),(339,463924641380319239),(343,50583239294981),(345,14610330245024983646241),(346,5172633493306766826251792895574064),(353,12752183462),(354,9408911456361728368806),(357,14295670953),(358,10256777061285279285303),(363,237713202851774116047855476780),(364,3320796782121629925382),(365,118211795648564),(366,571990141984759834),(367,1040450275608510599),(368,117661972627496),(369,76775866442615785679896731),(370,67077793030189),(371,981902380739707084),(379,216195324652478471),(381,12818825270),(382,56629546852399),(383,97317651882126),(384,140200551743650),(388,69825297276990),(390,105015642783906),(391,77078097640790622163222690),(392,17114579131),(393,727939572995847766944275300358),(396,628946386297930151885222052014),(399,9445818437715373744290),(404,887298196832829572),(405,896305396087570564),(406,950348591616016516),(407,124804368744580),(411,8523456582),(415,53881573171255),(416,495452588557656105),(419,123314566121771383975936044),(423,125358017388676),(424,125358554259588),(427,9408839395468483756084),(433,17114259495),(434,12027736550504988786756),(436,8523472967),(437,1008923424519667808),(439,17114259603),(440,53332018855968),(441,572007734439215150),(451,224306412503116),(452,67076719624269),(453,923326993851793540),(454,127006345191569),(455,572024230469156911),(456,932334193106534532),(459,986377388634980484),(460,17114734799),(461,119860593524899),(463,11953940565911451246596),(464,490925348289396781),(473,72544330867513709645316279),(474,62127776047145),(476,9002997515050207035540),(477,6778396717),(480,8523489359),(481,302091525134643176763237498902),(484,38387453479846891496267846),(486,99517145038996),(487,1148517422460141730),(488,69826572378191),(490,88255274563533723457126437),(492,53332018872397),(493,1148539965200064680),(495,463901001410486289),(498,69826370822199),(499,67077793226821),(508,1837530776884428881),(513,47834259185671),(520,9445818456959444779153),(522,1085494519158989007),(524,131956429430928),(525,1071984270166769830),(527,4685972950911551987756),(533,14757823148216879308818),(539,572024230469533743),(542,125906229469331),(546,110621398517234025747955790),(548,990896382968873108),(549,9445818456959042101453),(550,8560329707622524969126),(552,990910679573102740),(554,104461188841569),(556,34088551882774),(566,12752183335),(567,77078245444445487419154622),(568,1144046262788145343),(569,572024229395554372),(570,122060287959238),(572,279800746077583395805943111686),(573,16577372308),(582,508962288934879285),(583,314469716417146869353330098220),(584,122059146903687),(586,51683154108442),(588,69825498677327),(589,71335183677961896652873934),(590,118209782268051),(592,1126023616800710866),(620,4649007398023202455628),(631,17114554558),(632,140202162643134),(647,8892393620049025999012),(649,4686022494356817854511),(657,213861857525859),(659,15436906723),(661,10773348932546904498180),(662,981897982156013608),(663,1144040757645729863),(665,80273342496881),(667,55531914207237),(669,123314012683421475182051360),(670,121510330744965),(673,1062977070777794724),(676,21103522817663573781386730943262277636),(678,132506252140706),(683,56631426015279),(686,954862083559366708),(688,31131795439656287464644612),(693,1085481871016599694),(695,454893802491289620),(701,1085491219751674061),(704,6752080350260161732678),(705,56629546967087),(706,906210194089666827543739220009),(707,1062977070777933987),(710,62129185644621),(713,119688342123799251673104425),(719,999917328065347767),(720,131957301805228),(734,1040457422299537541),(738,11953940565910712549380),(739,1080995317645107374),(740,1144046262788145326),(741,9076834030941080535188),(745,140202833420450),(746,97927160843884165482463281),(752,4169455102501000265774),(754,40878649520431437027892218338399928488),(756,1153054011798724798),(757,90719641796649),(780,1022438075987951764),(798,123315119578146137243762764),(802,74357940935341591244529847),(803,59380138156052),(804,67625804152854),(813,227808170937485680697634340910),(814,9408924972111030304974),(820,824228558381310046),(821,141304090280127),(823,633902378211994207992644591822),(826,1153061708313116862),(827,17181253794),(833,213856219611140),(834,14899724435),(835,216055242866692),(836,218254266122244),(837,414377898519330836),(838,213858904293420),(839,222652312633348),(840,3318039),(841,224851335888900),(842,117111746887825),(843,109408789782566),(844,127008694263970),(846,3252501),(849,9372026980363983577257),(851,3252503),(853,151045309478389147428267900932),(855,1153045214363582677),(856,10847149437785720930344),(858,3318043),(859,3350811),(864,3318049),(865,3350817),(867,3219749),(868,3252517),(871,3350821),(873,3252519),(874,14295670947),(875,3350823),(876,216057927548972),(877,15369412786),(878,217707194990636),(879,213861052039244),(880,222105241501740),(881,224854020571180),(884,3285297),(886,62129185398829),(887,216060075294796),(889,125906363785385),(892,4648854256392002174998),(893,3187007),(894,123709890871443),(898,1148541612185632916),(899,9408965512753544028350),(901,3219781),(902,3252549),(903,3318085),(905,3252551),(906,999899734134243473),(908,222657145061452),(909,14647120165776485146642),(910,217709342736460),(911,218259904036963),(912,224307217989731),(913,216060880781411),(915,279805279438555332391464910852),(916,47832446869511),(917,3187055),(918,2576145823130181102813050780991534),(921,9408924972660920287408),(922,1044961021859897513),(923,463926292661051433),(924,756685010740740136),(925,1026900988382969956),(926,954843394345042004),(927,1143994578694602878),(929,8302030245798761267240),(932,963850593599782998),(934,819735405523927094),(937,1035908187637710950),(938,1008886589873487968),(939,810728206269186100),(940,123159530602583),(941,936845489248239751),(945,486444288650321940),(950,508950742452011053),(953,15101239492),(955,463926290647785513),(957,38386604767472320273260564),(958,62129185660948),(959,1148553159339819206),(960,486444289657053225),(961,9408915964910768808070),(962,347128892705994133106923329066187260969094),(963,454892702778163205),(965,463901001544704022),(967,33539064520742),(968,62129185660981),(969,56628540219439),(972,387322213545590788),(973,60480052543575),(974,5172618633494152180603390147264674),(979,454900949786730537),(985,604187283169807904525403889681),(989,18135842856281024290144260),(995,8412724224885640658996),(998,69825297113135),(1004,77078245480486929828659390),(1007,3136216737647807332357),(1008,32989040254996),(1009,11342610567),(1010,959359089606967336),(1011,14966317166),(1012,1035926876180766772),(1013,9408798824585843736662),(1014,8855473082259450224692),(1019,391858250309730311),(1030,123155302629472),(1034,120960037789844),(1037,3431477246563149266988),(1041,508966136889974829),(1043,56631157776466),(1044,436896998114320454),(1045,567488191758958631),(1046,8523595838),(1047,98531217821735768159494153),(1048,95118830026900),(1049,59379802611780),(1050,1148541614803321040),(1051,414377900196921350),(1052,1148550411634589886),(1053,56631157776406),(1054,33853944789819433645621292),(1055,127558852468911),(1056,572019281995743291),(1057,158332426133513),(1058,77380144799408472894898228),(1059,32989308690452),(1060,17114521813),(1061,8523579452),(1062,12819202210),(1063,60480052568134),(1064,3542202753600629358668),(1065,977373484559269928),(1066,1148541614937571544),(1067,140202833838296),(1068,17114259622),(1070,140203706269879),(1071,17114259634),(1072,118210252169394),(1073,8523726942),(1074,30240126828564),(1075,135255031472338),(1076,17181958320),(1077,8523726910),(1080,1482888),(1081,102266461036706),(1082,30240126607365),(1083,30831187460378296322424851),(1084,3320765255823988736044),(1087,69826572312624),(1088,140200484724914),(1089,15570641059),(1090,1080987067213955217),(1091,1204360),(1092,30225285519868054475153412),(1093,463922444504588329),(1094,55528894136325),(1095,54432000286740),(1096,9999908916),(1097,9076843046387410083975),(1098,115460667506835),(1099,134152700993684),(1100,16510279858),(1101,120960037986452),(1102,7583998029),(1103,69825498669118),(1104,14161469606),(1105,53331011706888),(1106,1153061707440652496),(1107,9445746394416664862917),(1108,14496997512),(1109,118209782366374),(1110,14429905059),(1111,17181278370),(1112,47832447213575),(1113,33854018585810625662386222),(1114,1035917534291869828),(1115,3136320334185749331972),(1118,71939646596776409890603142),(1120,32989040255012),(1121,178676679950412),(1122,4649011904371877331020),(1123,572010484829143110),(1124,34088551882790),(1126,454892702644117542),(1127,1144039658134085701),(1128,314454301432251563378183651334),(1129,8523710556),(1130,1819487788119474220),(1131,66498890031566697129222185),(1132,1080989267109191734),(1133,4685936913316292501545),(1134,1148555905367113890),(1136,97309530816520),(1137,1026919676791791668),(1138,8892402627796626964589),(1139,67076383940677),(1140,3579091720553550413856),(1141,16175079586),(1143,12752068753),(1144,62128917299285),(1145,62128917102660),(1146,1035946126090887302),(1147,59379802611732),(1148,53330877685777),(1149,6174695484),(1150,53332018757692),(1151,69826572492892),(1152,17114554581),(1153,14765138053),(1154,927845988051402896),(1155,1499312),(1157,9408965512754617868478),(1158,30240126844950),(1159,1031429330176327828),(1160,8560320698775009263749),(1161,67077793423452),(1162,752156666665181192),(1163,14765695123),(1164,454914143926263849),(1166,9371909852130196578344),(1168,14295687315),(1169,314470623664981465878099370028),(1170,14765744276),(1171,508960088904769553),(1172,131404391702703),(1173,140204511772897),(1174,14832058476),(1175,1212425),(1178,17181393061),(1179,1153045214430691535),(1180,1335348),(1181,9003056068993060470893),(1182,9002984003701568995476),(1184,60480052420678),(1185,495452589698629654),(1186,1085481871150817416),(1187,572024230469492830),(1188,15101255815),(1189,55531041751060),(1190,8117495246116902567976),(1191,1802387),(1192,972894630654484501),(1194,131951194325124),(1195,12147007509),(1196,8892407130847169839230),(1197,73752924623212613851259028),(1198,38387490413869084560539692),(1199,14905541203348301398060),(1200,8781695141208258961583),(1201,8523595823),(1202,140753663090850),(1203,17181843618),(1204,9445818456959042117839),(1205,1153054010859258061),(1206,1153045214363582679),(1208,9076870067985173766183),(1209,1148553161084690594),(1211,62129185521700),(1212,1769605),(1213,963850594338021462),(1214,1482916),(1215,62126970511368),(1216,17181196433),(1217,8855419053362740609158),(1218,56631627538470),(1220,963850593599782997),(1221,56630687612950),(1222,140749770604689),(1223,137451705688242),(1224,140200014921894),(1225,12147826821),(1226,14765482132),(1227,824228557710172247),(1228,56631157776422),(1229,8855473099851636269140),(1230,1080981565830127687),(1231,56630687973398),(1232,963863238788849750),(1233,69826572509278),(1234,609139043474784617235405987911),(1235,15235195044),(1236,108311090176097),(1237,9003092097782495125521),(1238,8892371100950437871782),(1239,405366852517371920),(1240,47832447107091),(1241,62129655119889),(1242,127005875388551),(1244,60480052453414),(1245,279801652587444636142385905670),(1246,302088200883787143912926838834),(1247,69825901371471),(1248,69822679785517),(1249,572019282331623472),(1250,9003096605238333579428),(1251,122058542801063),(1253,56631627399206),(1254,17114259637),(1255,38387379701879445448671308),(1257,8855391997672062066729),(1258,8855464055267173736489),(1259,127005875339426),(1260,139652204838999),(1261,139652339761278),(1262,1499302),(1263,1148553161084747938),(1264,508960088904769543),(1265,1148539962448511138),(1266,16376045746),(1267,463904850171043881),(1268,2089185),(1269,454896551270432809),(1270,67075914219597),(1271,508962287257034793),(1272,9076838537839242788999),(1273,1026941673467609236),(1274,59380406648868),(1275,62128917086216),(1276,99512581062741),(1277,1108003719927611487),(1278,31131979875570177766735876),(1279,102266460979345),(1280,1441855),(1281,139654084690096),(1282,572007736318550042),(1283,8523395679932774629508),(1285,34156250045217882449068076),(1286,14429888659),(1287,234198726703366148),(1288,47832917008403),(1289,1824007332947394631),(1290,14429905077),(1291,29140413947945),(1292,9003096605238333579460),(1293,53332421550148),(1294,572010485097603104),(1295,26391030841351),(1296,65289927088805083517845558),(1298,1026918033095172228),(1299,463924642386993193),(1300,140754603065566),(1301,69822679752751),(1302,74357719601440902302277839),(1303,572019282331435087),(1304,391843407506776071),(1306,125906632220841),(1307,572019282331623504),(1309,17181368496),(1311,8412670130559130435644),(1312,486439340780929068),(1313,131956429217968),(1314,118209782390950),(1315,567488191758975020),(1316,62129789739056),(1317,62128917225504),(1318,14832099436),(1319,990910679573217428),(1320,125358553464919),(1321,38085258954455229361668140),(1322,118761685901510),(1323,6174507067),(1324,9408965508355497582782),(1325,69827176046639),(1326,17114734768),(1327,59380406648917),(1328,53332018831392),(1329,4132331908230449299472),(1330,486444287844851717),(1331,33853465129440271045066768),(1332,30239858483222),(1333,2029367053930694230052),(1334,14899962046),(1335,1085494515132055688),(1336,6174416941),(1337,116562259910788),(1338,15235268791),(1339,56631425687559),(1340,56631627227183),(1341,59380540940324),(1342,56631426277455),(1343,454917440850272261),(1344,105007051849766),(1345,1013430876934627473),(1346,3726625154492623298566),(1347,59380540940356),(1348,55531578957860),(1349,59379735519302),(1350,69825297080375),(1353,15503646892),(1354,572024229395554336),(1355,22542538678277),(1356,33539064520726),(1358,108312969494662),(1359,454914694219014180),(1360,62129789829217),(1361,831924723608170158329017245737),(1362,1148550411634647206),(1363,53332622827552),(1364,932341889620869256),(1365,120960574431365),(1366,118761684983879),(1368,1144011620587798544),(1369,508966136889843753),(1370,14496997523),(1371,140753663148205),(1372,33853944789827131569438764),(1373,33853944789827131569438781),(1374,33854018585804027250196524),(1375,6174761020),(1377,14295687349),(1378,91811972677640),(1380,140753663148177),(1381,116004651442244),(1383,1108007568553853075),(1384,123709353525384),(1385,1824027674583752780),(1386,1783495277937418316),(1387,1004420928631717972),(1388,906210194089666827543604756526),(1389,62129185620016),(1390,1098999269854716051),(1391,29017724939481407440912404),(1392,132503634845858),(1393,122059683774609),(1394,117659824881716),(1395,1108007568553951303),(1396,1837521980522872908),(1397,123709353427077),(1398,508960090381574231),(1399,14698053772),(1400,33853465142953269151776784),(1401,7248502869),(1402,314462765019928638537383469100),(1404,120960037585041),(1405,14295670962),(1407,572010485097619508),(1408,6778798157),(1409,463904850171019311),(1410,69825498636335),(1412,26391030824977),(1413,4169419075903608242180),(1415,125358352932996),(1416,62129789771824),(1417,2097335),(1418,17181958327),(1419,131951059804241),(1420,999917328870719671),(1421,1148550411634221218),(1422,55531042029576),(1424,1044961020786016365),(1425,423386197420032007),(1427,62128917299232),(1428,13355221000),(1429,123709622222900),(1430,1744905),(1431,508966138030718993),(1432,14497259667),(1434,8855513613009849483408),(1436,56630687957060),(1437,1031444175731146949),(1438,14315123807345938309124),(1440,62128917299292),(1441,92368977051688),(1442,9003074085041173471396),(1443,9933299845),(1444,1187973),(1445,62129655521328),(1446,572019281391935567),(1447,55531914567716),(1448,104466088214673),(1449,90716957876316),(1450,55531511914516),(1451,52232909922324),(1453,51683154124822),(1454,549493036112338997),(1455,131406539243695),(1456,69825095983126),(1457,125906229469332),(1459,127008694264018),(1460,68010194893611054587854996),(1461,9076870068535266394247),(1463,378313914779222020),(1465,1108004270019068111),(1467,9002984002601856114836),(1468,999917878962151559),(1471,11812569250),(1472,69826572509246),(1474,3099323250600973582342),(1476,1153061706366836926),(1478,604186074354943536044875022504),(1479,1769653),(1480,936861434247258248),(1481,1085480221950484616),(1482,2597141),(1483,3468379745205874638852),(1484,279253417023889449),(1486,135254628827351),(1487,1098997070630109380),(1488,135252212498579),(1490,1114133),(1491,571987392802971689),(1494,34156176177170196241481734),(1495,30829748465705265861550086),(1496,549493036716564530),(1498,77380661294669605875671081),(1500,71939646596776409689276550),(1502,38386715538020300621275180),(1504,21103786620223667493201326541576912900),(1505,1157548813856522382),(1506,73753182891143741054197893),(1507,302086084451810955135031590918),(1508,927845989125062799),(1510,67076383744045),(1512,123159665344660),(1513,17180901430),(1517,50581092057133),(1518,454896551404675113),(1519,17114603710),(1520,17114603703),(1521,463901001746030614),(1522,53332421533776),(1523,9076870067984973611171),(1524,140753663148201),(1525,14497259701),(1527,62127776063527),(1528,25995041347460474903633926),(1530,62129185718308),(1531,2097201),(1533,17181425713),(1534,10256777048639016419346),(1536,999917878961578119),(1537,4132331908230315040784),(1538,1130538761300140230),(1540,69826371084375),(1541,69826371133527),(1542,38386900045993434027507756),(1544,30829305680793252013326340),(1545,887268506998317097),(1546,60480052510807),(1549,247606143699950350403966746630),(1550,14496899207),(1551,1008926177124515936),(1554,65894242622850078675615876),(1555,463926292795285545),(1556,495452587550883862),(1557,572013781216305199),(1558,999917878962176183),(1559,999917878961954963),(1560,454892702778335252),(1561,1153045214430683344),(1563,125359090999464),(1564,14161526967),(1565,3542193746401240399948),(1566,8707908163811694452869),(1567,38386826250011039647588405),(1568,572024230469533775),(1569,1153054010859258063),(1571,69824827506767),(1573,117661972742198),(1576,4501505510174121058354),(1577,1783478785128718412),(1578,572019281996030039),(1579,6241755206),(1581,4685981958111276490793),(1583,8523710524),(1584,1769493),(1586,69825498636350),(1587,11812200542),(1588,572010485164728400),(1589,1769685),(1592,9408915951713541472296),(1593,1035949973911953598),(1594,55531042127892),(1595,53332622925904),(1596,99512581103701),(1599,3959857188),(1600,572024229798355023),(1601,30226244885681618611650564),(1602,1013430876867567824),(1603,6107603012),(1604,6778740821),(1605,69825901322327),(1606,9933299847),(1608,53331481591816),(1610,549493036112338963),(1611,3542202755249762582604),(1612,283753167957860360),(1613,17531453724441157293981700),(1614,38387933077173461364097068),(1615,7248535643),(1616,7248240693),(1618,27203708975711765798461486),(1619,62129789599789),(1622,30829748429675369062522886),(1624,67077793497165),(1625,6375989316),(1626,110621398472192531379150926),(1627,16175079600),(1629,62125561405457),(1630,26391030702085),(1632,118757189099655),(1634,67627347927078),(1639,17114259632),(1640,1004359347591372841),(1641,10335977565),(1642,6510190624),(1643,508950742586228783),(1644,2089136),(1646,1787976884513071108),(1647,171522585582110755588177033808649392373766),(1648,56630687752199),(1649,28715308972093318854197292),(1650,62129655373895),(1651,116561924366473),(1652,7859123705256610938932),(1653,490917101146767368),(1654,11953940565911384195142),(1655,247617327813474943094565208134),(1656,67076719550524),(1657,891803995416363143),(1658,69825297096763),(1660,1148550411634647238),(1661,9003056068993060839629),(1663,3689794720588882346055),(1664,4058747614811174461495),(1665,74357719601440902302318798),(1666,378315014492176388),(1668,3431445690026991599620),(1669,1008927826794610843),(1672,382836208453361669),(1673,140204511650017),(1674,7248511027),(1677,13429734148748914237484),(1678,62129185259525),(1679,609138438975003871658447847592),(1680,16577446075),(1682,117661972725812),(1683,954843394345042007),(1686,279807394320928447888084844550),(1687,14429905074),(1690,554004883889045550),(1692,8264789925498010206256),(1697,1013431976446304464),(1702,3800452665382124576807),(1707,50583239294995),(1708,50583239565331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6c3e0855d01f5 0x2ef44118c5e81f7 0xbcc1e883890bc2 0xfec4168aff05e2) (w 0x1ee431b84cd0f92 0x35344cc415580b6 0x6dc02f8ae4834f 0x17340d388b30393)) (q (w 0x18dc1c48aff02aa 0x1ee441682f31816 0x3ec3df84cd00b6 0x19ec5f440fb8f82) (w 0x173433d810e82ab 0x43e01b80fb0f96 0xaae1f784cb0a09 0xb06080805f036d))) (q (q (w 0x7263e0845b0391 0x1a4c213899f10ed 0x1ca41bf432599ba 0x19ec0c4434d86ba) (w 0xede1a68324872b 0xdc3bc830b0891 0x224425180fb0f96 0x33a21f7c7c1095a)) (q (w 0xdfc02f810101ba 0xfec692850508c6 0xfbc3e087c908b6 0x112601b80a9021e) (w 0x6d22aec6850ead 0x2ce432485a907ce 0x16f43e287e91286 0x72412587c30aba)))) (q (q (q (w 0x349422480370152 0x141418584c5001a 0x1f241fd83ef08b6 0x3ec3e587c1021e) (w 0x6d4442875e836b 0x43e01b810f0ef2 0x3263ab80c90201 0x5542568b410f91)) (q (w 0x1f2c01b87c10616 0x1efc16d87bd01f6 0x292c3e441b5821e 0xdc3e08779072a) (w 0xb6c3de80fb0f96 0x13c20e4c10f0f7e 0x394064424b8616 0x6d4262830b0202))) (q (q (w 0xdc07d87cb0152 0x1d5c1a98ace8193 0x32402f807906fe 0x1f2c31580370152) (w 0x43c3df84c501f6 0x1f040da81c90a02 0x1efa054cb2b006f 0x2a442240c989ca)) (q (w 0x32207dc0370cfe 0x60c07d87bd001a 0x32601b867f0152 0x2960528857006d) (w 0x343de84bd1069 0x121405280370f7e 0xdc3df800d0f7a 0x2a41ab40a58f96))))) (q (q (q (q (w 0x29401b84e309f6 0xe4c33740a58f96 0x43e0f6803681f7 0x3405488910209) (w 0x43e08781838f7e 0x273a0dac4a906e5 0x303460484d30b22 0x13ec3de82db0f7e)) (q (w 0x2a408141c9806e 0x33c1bf805f06af 0x21445798b570b9e 0x1f242d5803709f6) (w 0xcdc22d882d0192 0xd4c05282db0f7a 0x293428a4393821e 0x60a1cac3e90b9e))) (q (q (w 0x206c13b41838726 0x2942d585ad0b22 0xe5213bc0c90f92 0x21e410185dd0906) (w 0x139413b8c5f15e6 0x16ac2d684391a4a 0xcdc01b80c90f92 0x9de0878353014a)) (q (w 0x1cb416d81c30f7d 0x13ec19b82770f7a 0x16b40878353006e 0x3243e480a50b56) (w 0x1ee40c1866105e2 0x218a0c1c0a500b6 0x29406487c90392 0xbc417981b50387)))) (q (q (q (w 0x1ee431b8cb110d6 0x3243e480a500b6 0x181c01d41b58306 0x2a44338357140e) (w 0x162431784c50ef2 0xdfc02f83311882 0x238c29283530782 0x340da88511966)) (q (w 0x3494431803709f6 0xbc417981c30872 0x1ee431b8cb110d6 0x3243e480a500b6) (w 0xdca01dc10f0306 0x17cc332855b0326 0x1fb408783530aaa 0x1ee4064803b0f8a))) (q (q (w 0x31ca054c0a500b6 0x2a42548851077a 0x131417784fb066e 0xb6c3de8037128e) (w 0x17cc3328d010f7e 0x1fb408783530aaa 0x3243e4803b0f8a 0xde052805b0f72)) (q (w 0x1fba01dc7890ced 0x19fc3fe82cb18f2 0x26840ed403b8076 0x1ffc21e81710af2) (w 0x29aa01dc2710076 0x344c400405b830e 0x2a651a8036814b 0x19ca064c3a511cd)))))) (q (q (q (q (q (w 0x28c2087c6290c82 0x2c8c5cb41839162 0x70e25c8924836b 0xf2c43c838f1571) (w 0x2ef20e4c82d0cca 0x23c213bc309169a 0x13ac07d42db898a 0xc264ae8abc81f7)) (q (w 0x2ef21abc4df0941 0x18dc4e0882d0712 0xe4e1748a5686e7 0x24621cac4bd0a2d) (w 0x304c22843e78946 0x4c21f7c4a30c9e 0x73a1f1c13507c6 0xc7c16341cf84fe))) (q (q (w 0x146c24b851c863f 0x343fa439b8736 0x2ae2224c801087b 0x110c22380c90842) (w 0x1954345820b02b2 0xda24bc63711ee 0x9ac18e44a1942a 0xda26fc3031526)) (q (w 0x328443c44eb9586 0x317c10482a28aab 0x2654570455d85d6 0x5d60ba80ea8abf) (w 0x150205ec0bd1059 0x2e3210bc831042e 0xd2400945658b42 0x43e26e810e8b43)))) (q (q (q (w 0x13764aa828f1101 0x14ca2dac00d0ff9 0xfba2decaab122e 0x5644fa8763019e) (w 0x16fe5448c3a87df 0x106a1f3c3e711ad 0xd54247441b87c2 0x49668581248b83)) (q (w 0x90a2f7c4c716b5 0x11aa121c0130a7a 0x35a31fc0f906ba 0xb942aa4641800e) (w 0xaec0258bf08aab 0x1aaa333c27b057a 0x374299466f85d6 0x10b416f8979020a))) (q (q (w 0x344069866e81bb 0xee621783b88d43 0x3092354c3390f51 0x5c4c146ab8026) (w 0x12fc37e84b70d5b 0x1ab600d86ac8d97 0xce43be895712ed 0xfde1fb83868de3)) (q (w 0x1aaa37bc4c718ed 0x1b7c59e46ab802e 0xbac1d086528dfb 0x1d3e25e8adc8743) (w 0x14b226dc4db0a59 0x15ee357857b1886 0x1d5e2c5858f19d9 0x277a097c12f0f5d))))) (q (q (q (q (w 0x1ed43afc62b0eea 0x1df613a8b908ef3 0x1a123bcc4f50ef1 0x1152342c30b09ea) (w 0x1de431586790b46 0x11563db84f50616 0x7f4333821b148d 0x151c0a8817910ca)) (q (w 0x1ebc2c487390b42 0x194401b84910416 0x279423e8cf11226 0x184c30a86170c6a) (w 0xc4425684550c06 0x92c34287a914da 0x1dd4185884909ea 0x1edc3bc862b08b6))) (q (q (w 0x9e457d87a88497 0x115622c8037057a 0x1ec41e188390f69 0x8ac15f8c2904f6) (w 0x19441058a470446 0xf0e3db830b0caa 0xdfa248ca6919ad 0x343d48463165a)) (q (w 0x17745388a4688c7 0x12441e18d350cae 0xfec006846308aa 0x131c26584c50f6a) (w 0x29721e1c24b0f56 0x18444c7845595c2 0x13141e189df0c16 0xf0e3db830b0eea)))) (q (q (q (w 0xff43da81430eb9 0x1edc1e1850507f6 0x2974074855e8787 0x2322231c7a90eea) (w 0x282c1108cad148e 0xba417585d70bba 0x97401b8b850c9e 0x118c3da83fb0946)) (q (w 0x1eac3ba813f0c7e 0x12bc25384a30496 0x1edc1e184ad0f52 0xede00083b684bb) (w 0x2640fe88150a59 0x1ce409c8311012e 0x253c1db8325003e 0x13f4629838701d2))) (q (q (w 0x240412e84c50996 0x129c25684af0f52 0x1eac18583c30946 0x7e3db87750496) (w 0x16f404682ff199d 0x128c0a187b50eea 0x92e3d284ad0f52 0x187403e803508ad)) (q (w 0x217c08080530c12 0x128c12580e910b2 0x92e25687a90f4a 0x9763d284f507b5) (w 0x31c433c43258426 0x14141bf84c506b6 0x1d7422b83fd0a7a 0x14c39c8b49006a))))))) (q (q (q (q (q (q (w 0x182430e828f00be 0x217c42c81010c2e 0x1e94182862d01d2 0x1ea412e87ab0496) (w 0x13dc3834035864a 0x97627b8ae28497 0x7e3db801f0069 0x19d42d18bfb0bb5)) (q (w 0x1eb4274867d0616 0x1eaa01ac7b7003e 0x1b2c00683dd03da 0xfa40dc85190f52) (w 0x13a41858675006a 0x1edc00f87ad0cfa 0x7c42940358b9a 0x1eb433e857b0872))) (q (q (w 0xd43da87b7003e 0x1eac271875e864b 0x1eb419287a9001a 0xd43da87b7003e) (w 0xd62988446803f 0x32c426982f30e59 0x3024431886b07ca 0x2aec46943258c6e)) (q (w 0x18dc256833719e2 0x11121dbc4cf0992 0xfac27e86ef0e96 0x22cc36886b08787) (w 0x10b45b443db8dde 0xf763f284bd0902 0x2a9a07ac0f5006d 0x39c01b44638996)))) (q (q (q (w 0xa2e145803681cf 0x93a29ec5fd0741 0x1ce404680b30256 0x1dd457c80f301c2) (w 0x296c2ed40b3810a 0x2a2464b40e18b5a 0x162c41688d31882 0x1fe40a881770fe6)) (q (w 0x15d439a412b8c6e 0x1cb41fd83b48b43 0xfd41c045bd90f2 0x30c234460b8192) (w 0x1a242c18479137a 0x32c4588837706f2 0x296c1c780e10b26 0x1941e886370b5a))) (q (q (w 0x1c840e740c380d6 0x2acc10786e30f02 0x32465883f50b4a 0x317c2c985bd0d12) (w 0xf4431b80c30bc2 0xbd2061c06b00ca 0x1b740f48cdd0e02 0x258c2338377076a)) (q (w 0x10942688465105a 0x31aa061c06b0186 0x2fac01b4479890a 0x42c33e80ac89a3) (w 0x5a60b48036815b 0xda2c9c9e5006d 0xab401b42a98552 0xa961528036855b))))) (q (q (q (q (w 0xda078c0f1006d 0xa4c31340db81b6 0x184e31280368b7b 0xda311c623006d) (w 0xa1c01b416f82de 0xa261448036850f 0xda0b8c171006d 0x5ec01b417782ee)) (q (w 0x5f6149817c82f7 0xda312c8a9006d 0x264c01b4627939a 0x1c1e4d380368d63) (w 0xda396ca0d006d 0x225c01b41ef83de 0x1ce64f980368e6b 0xda3afcb63006d))) (q (q (w 0x2ad401b42cb8596 0x1e5e4fc80368ef3 0xda3cfcc79006d 0x30dc01b47058e0a) (w 0x1b6e36d80368f43 0xda1e7c3cf006d 0x1bcc01b40df81be 0x11ee23d80368de7)) (q (w 0xda1e6c3cd006d 0x2bec01b47a392fa 0x1b5636a80368f73 0xda3dec871006d) (w 0xf401b40e381c6 0x1efe5228036807b 0xda075c0eb006d 0x243c01b403b8076)))) (q (q (q (w 0x5d60ba80368f83 0xda149c2930ac9 0x2e3c01b45658de2 0x4ae09580368de3) (w 0x70201bc5a1006d 0x10dc2aa45a184a6 0x18dc2c58c4115e6 0x15362a68804886f)) (q (w 0x1fbc3c481df086e 0x1d7c3ff47c393b6 0xec40280e70aca 0x32cc4d1403b8fde) (w 0x17fc36285230dbe 0x10fc0b284a90962 0x230432a80d30876 0x18dc13d81af0fc2))) (q (q (w 0x28ba291c7d11382 0x1b1661f864f0782 0x4d404e850d1839 0x96408a83e30262) (w 0x19dc18e88ef10e6 0x7265ab81c8813b 0x274177882d0cce 0x174c4ed89c10c6e)) (q (w 0x1f443f7803b0f12 0xba436288d30b1e 0xec2e989db0a46 0x2763c487ef0fa2) (w 0x274286c1df086d 0xec2e989db0fde 0x23ac402403b8f12 0x48201dc7890076)))))) (q (q (q (q (q (w 0xf2c428409d89d2 0x18dc332882d0a47 0x70402f87bc8ba7 0x2ef42f08653040e) (w 0xc74402824510fe 0xec3d5878911d6 0xbbc25884a90c6e 0x1fbc3e882f105e6)) (q (w 0x1b456487668cef 0xec3d5867f06fe 0x1f8421d8b5c8d8b 0x31041a0864f0e42) (w 0x1b1440284370b56 0x206c37183c106d2 0xbcc17886771382 0xec3d587d105de))) (q (q (w 0x174c3f784b10c6e 0x1fbc27d84a90962 0x19fc3c489668953 0xa144694677900a) (w 0x1f4431b84a90caa 0x29c02282be850b 0x2342362c27b0d42 0x110c432842300ca)) (q (w 0x1b1631b86550d8a 0x1d7e1e0836906fd 0x1f1614c844315ea 0x1f1443286a10379) (w 0xbc436e82850d8a 0x195410587d105e6 0x163c01d87ab0c6e 0x1fbc25488d30cee)))) (q (q (q (w 0xba435081c8850b 0x20b410586371192 0x2ec45b8bc08393 0x6345d685ab197a) (w 0x74454c82d30f1e 0xe3c2e885ab0392 0x163c1428665105a 0x1954469867711fe)) (q (w 0x1fbc3e886370952 0x2720e4c03b0f56 0x2a94292854702ee 0x1ffa04ec67d0c46) (w 0x1fbc198809d0672 0x2762c481c913b6 0x180c30b820d0559 0x24ac43484550242))) (q (q (w 0x27422380cf09d2 0x6140c788010c52 0x794174878f1482 0x1f443c482cf03c2) (w 0x19f401d87ab0fde 0x83c04ec1c913b6 0x1eac3e881870416 0xb3422141218076)) (q (w 0x1a443f781210d42 0xec3d581870dc2 0x27604e820b0fa2 0x17f422180cf0e09) (w 0x1e2404e88c90576 0x7244ed87ef0fa2 0xaec0c780a4813b 0x2743288d150c6a))))) (q (q (q (q (w 0x276c01d87ab0fa2 0x39c382409d8392 0x1a9416685fe814b 0x1d8c37186d90e42) (w 0x2941d082e90d42 0x7244ed8789056e 0x1fbc04e864f0c9a 0xec3d58187031e)) (q (w 0x1164052409d8fa2 0x276c3e88789013a 0x2324052409d8392 0x276c3e88789013a) (w 0x10ec32a409d8392 0x326c390863b067e 0x285c5ee818d0d26 0x279c3f080d301a2))) (q (q (w 0x274052827b1192 0x1eac3f787d10f12 0xee0e489db0076 0xbbc0e48bdf13b5) (w 0x1f7c151403b8076 0x1824108409d81a6 0x18c44eb831d058e 0x2f8401d40a58a4a)) (q (w 0x6144d2854281a7 0x16242ed837f0c0a 0x26ac0df833102a2 0x25fc2d089b307fe) (w 0x6bc2e6825300da 0x6fc4b8837e8243 0x7260728040831b 0x26d40e488870e91)))) (q (q (q (w 0x74629285470c12 0x22dc0e883310329 0x14940c6805f00ca 0x168c2d285cf1002) (w 0x7460ab81510b12 0x1941bc88b70329 0x65423681be832b 0x74443585db05de)) (q (w 0x74643f889d02ae 0x3842ed85a5175d 0x704023806b032a 0x65631b8c7f0376) (w 0x74457982a10aa9 0xb94158887f032a 0x1ffc09087670c6e 0x15520e8c89d086e))) (q (q (w 0x84631b8af31882 0x8442e88a0110d5 0x2274108c24514b6 0x24ec4e142858c6e) (w 0x18c40a888010afa 0x7440ca86010c1a 0xb943ff828510fe 0x173401d82b1086e)) (q (w 0x276c31b87ef113a 0x1b6a069c1af01a6 0x15943ff803b050e 0x1ffa069c7ef01a6) (w 0x1eac3f785650de6 0x8420cac03b01a6 0x23bc3b341d18c6e 0x2e042ed82ef07fe)))))))) (q (q (q (q (q (q (q (w 0x1a8c40081d10b4a 0x27a44ed87c30ffe 0x227406987ab032a 0x15342e6803b0fde) (w 0x1ab201dc7890076 0x2342069c4b90982 0x11e401d419585e2 0x3292108c7fd03a3)) (q (w 0x176464f82d114b6 0x218c4358c5f1882 0x2d4a142c6371962 0x162c39c82a50946) (w 0xa866058324850f 0x317a156cbbd10d5 0x54c17581bb040a 0xb360a98cea856f))) (q (q (w 0x138c08583ad10a9 0xce454f80aa8217 0xc964d5880485a7 0x23a21d6c3a90b31) (w 0xec3fe443795a6 0x2c2221dc439095a 0x97c5bf445584a6 0x5443c48455100a)) (q (w 0x1d9a12fc0f5054a 0x1d240fe825f191a 0x38c0bd81770512 0x18843c482a50552) (w 0x38e16587ab01ea 0x14140a3c0e1028d 0x212c17488d30932 0x2d3a12fc63707f6)))) (q (q (q (w 0x8ac464445582a2 0x2f94628446d844e 0xf1c38c8a531a6a 0xf1e2c886e10b1e) (w 0x1d5c21d8d210569 0x11b4370870f078e 0x1ffc2ed80a904f6 0x201c4d9858b0b22)) (q (w 0x1d9c46e8401059e 0x9bc13188730ffa 0xc8418e867d048a 0x1e241858155100a) (w 0x96418e40a9900e 0x2a6403830b0152 0xf1c36089270275 0x34d467882e90dc2))) (q (q (w 0x142c28285dd01de 0x91452483fb08da 0x1eac21d827b142e 0x10e401d87fd0152) (w 0x7a438082f88877 0xc2c21d831c8953 0x11b42ed443b900e 0x1c3c3ab454d8492)) (q (w 0x27fc16786e1078e 0x17343c483250ece 0x17742ed87ef0c42 0x9ec50b854d048a) (w 0x41424287fd07f6 0x10ec3f78cd901d2 0x2a43d588070ffe 0x9145a587fc859f))))) (q (q (q (q (w 0x162c190831d0cfa 0xb3e403830b059e 0xc96185867b0641 0x201c19282cf1009) (w 0xa9412285ea859f 0x39c3d5830b063a 0x2a60548807059e 0x38c01d80e717a1)) (q (w 0x32840ac83ac81c7 0x2972167c1e118fe 0xeb63c483259636 0x29743b3824507bd) (w 0x1eac1d688010286 0x1f420a1c30b02aa 0x201433d8143162a 0x10c421786aa8287))) (q (q (w 0xd844a0846482ab 0x15ea1d6c4cb0b4e 0x300408343c78cfe 0xf7623f84e507ba) (w 0x114c2288621025d 0x101c2738d42825f 0x25fc02f8ad087bf 0x1ed407487730662)) (q (w 0xf7c3ae89370cfe 0x168c14243df897a 0x1ebc2bf858b1a06 0x1ec430086050c42) (w 0x4be3da812f08a6 0x1144097889b02a9 0xf741e383df0e86 0x4be24280e9003e)))) (q (q (q (w 0xc721e3c0490d25 0x164c1448321028a 0x1964266882d05de 0x4bc3d68775003e) (w 0x103c05943dd8c26 0x196400f40b38982 0x1734340832087bf 0x116c48e882d05de)) (q (w 0xf6a217c7b70f5a 0xb040d3c8b3034e 0xff463484a7085e 0x20b45828c0b01d2) (w 0x24743db86370712 0xb0609787ad08b6 0x3a41de81c30a59 0x195416a8abc8387))) (q (q (w 0x129c5028827179a 0x2cc0e181a7084a 0x2c1460583dd0f6a 0x1eb441686370712) (w 0x24743db842f025e 0x1d7409787ad08b6 0x2d12059c3df0582 0x1f3444f412f8c42)) (q (w 0x1d1455c868d15a6 0x193c2cc84990e82 0x70e2368664834f 0x17c1be83311279) (w 0x2dcc08183530c02 0x130425c852d14aa 0x10b424080e9149e 0x1342059c0b30f56)))))) (q (q (q (q (q (w 0x102c26d42c18902 0x120c619851712d2 0x1ed416ac2e10cfe 0x69a1edc0b31346) (w 0x234c1c482d10416 0x18dc4168cf1095a 0xf6c217c7ad07bb 0x14a405987a91346)) (q (w 0x120c28b43db803e 0x21e440d8abe8877 0x12f662f859108a3 0x14a421780b305a9) (w 0x7c2e680b30f52 0x13940178a0685ab 0x23c43d6802f8906 0xb543da82e10eea))) (q (q (w 0xf6c3d880b30f52 0xc1e18389c685ab 0xf412f84df0f69 0x2cc3d4801f095a) (w 0x15a41838d1e87b7 0x2532217c3db0a4a 0x1ed42238415019e 0x2ef42f0839d0666)) (q (w 0x168c43583e505e6 0x82c1ed87a5085e 0x132426788d319e2 0x1314256801f0c6e) (w 0x2cc3d4862f05aa 0xf9605d80fc87b7 0xcdc1428af30a45 0x1ed42c4845b05aa)))) (q (q (q (w 0xf6c00f80b30f52 0x18bc292856706a6 0x258432281fc885f 0xd5a26dc62f0a4a) (w 0x127c09b43578c2e 0x8dc11c83570c3e 0x14b421984db0356 0x1dd4217859d0b36)) (q (w 0xf6c3d682d5098a 0x15a42b3836716d6 0x2c209bc62f0a4a 0xdec1be83ff00be) (w 0x179411782390f6a 0xd4c2b48b6b0356 0x120c61740b18ace 0xfc54e8a730162))) (q (q (w 0x14fc2a083310072 0x2cc16a84c5026e 0x14945b583db0f5a 0x120c616403f8c5e) (w 0xf6c3d682d5098a 0x6aa01fc03f0c0e 0x2dac2b4803f060e 0x18bc29282d5098a)) (q (w 0xf6c5b387ac807f 0x7ac14940b18c0e 0xf5c67d85e70b92 0x196424185150a2e) (w 0x149416a84c5003e 0x2c401f83db0f5a 0x10541b3800e826f 0x2d7c2e4400f8c5e))))) (q (q (q (q (w 0x3c2d1886b05de 0x1462007c0b30cb2 0xbbc007867f0bd2 0x1eb416a84c510d6) (w 0x2c401f85a307b6 0x3e00f8137007a 0x11f201ec2ef0ccd 0xc0c16185631872)) (q (w 0x3c16a862f098a 0x4b4004814e807f 0x2cc0bd862301e2 0x234c25685d28013) (w 0x116c107859115e6 0x1ea431b838f113a 0xa0425e82810166 0x21ac1e5803f0f4a))) (q (q (w 0x227431b838f05aa 0x3c2b987b5003e 0x1bba058c0b30f52 0x66c36887231762) (w 0x4de15d82bd0096 0xf2c09b827b0161 0x227431b886b071e 0x1ed42a582d50a52)) (q (w 0x2cc3d4800f0ae6 0x2c601f87a5003e 0x1c7c5ae841d10cd 0x4de3d289c10dba) (w 0xd4c43f806304a9 0x1074210847d0bc2 0x24196414f8b22 0x17fc13c82e3086a)))) (q (q (q (w 0x14943ba8043029e 0x4d432c80b30f52 0x197c09b8623098a 0x1b64373862f05de) (w 0xa142c886dd0e3e 0x15cc3da82d50cc2 0x2c417882f3001e 0x14a400f803f0f4a)) (q (w 0x321c5de40098a96 0x108c64a41379966 0x4dc19d8689029f 0x164436e871f0012) (w 0x152c294889d050a 0x1ea400785730f6a 0xb5432f86610166 0x1e9405882f105e6))) (q (q (w 0x2a82004c01f007e 0x4de26484cf0bc2 0xbcc17880090f5a 0xfc3d280b10cc2) (w 0x3c2b987b5003e 0x169409b400985aa 0x81436c400f8f62 0xfd439885db0bae)) (q (w 0x145201fc85109aa 0x116c01f40b18906 0xfa4058403f8b4a 0x32c058c2d5098a) (w 0xfc249866505de 0xb5400787ad0b4a 0x31a007c0090f62 0xae43118111014e))))))) (q (q (q (q (q (q (w 0x664344853f0d66 0x19942c481e90dba 0x147c2eb8205008e 0xcec2fd85f30bf2) (w 0x3bc2ad837f0662 0xf146598a7d07da 0x1ea42be800f070a 0x16942e682d50166)) (q (w 0x1ec2007c0090f62 0x15c3d2403f9082 0xfe262803f05e2 0x11e0708bef1989) (w 0x15e3d885a507f6 0x1ec405885a5008d 0xfc00780570f5a 0x167a007c2d50012))) (q (q (w 0xbcc2c187a506a6 0x16c4262886b05de 0xfe00487b105aa 0x11e19983f306f5) (w 0x10ea02bc6670f49 0x283a058c2d5098a 0x108c010868f11aa 0xccc1f989ed0702)) (q (w 0xd7c10588371572 0x12b467883b711a6 0x31e31b84c9099e 0x31c3d6867f0161) (w 0x1ea400787b5007e 0x1ec416a85290166 0x87466240098012 0x12ac26c400f94b6)))) (q (q (q (w 0x7a01fc50b094a 0x2cc3d482130012 0x2c602188368013 0x1162065c633159d) (w 0x412025c8c90096 0x13842418b791686 0x12dc296800d0f56 0x2405987a9097e)) (q (w 0xbbc18180568223 0xccc261844714da 0x69c26284cd073a 0x97c10582e907ba) (w 0x14a400f884b11a6 0x2cc00487a90946 0x492004c1110f5a 0x2dfa02bc0390762))) (q (q (w 0xa240bb884d0302 0x7c36d82a50cb2 0x4443ba800901ce 0x7e05388368013) (w 0x128c24680090f41 0x2cc3d486a914be 0x1e82088c0090f5e 0x5443d141258946)) (q (w 0x1ebc2c58110826f 0xa640b141118012 0x286c22383870052 0x12642ca85970156) (w 0x1aa425688d31096 0x2cc3d480090f5e 0x14b2004c3df0f6e 0x2c720b1c96912d6))))) (q (q (q (q (w 0x58a0c0c381077e 0x4443da867f12da 0x1eb424180090f5a 0x2605982e10012) (w 0x28b2059c00d0075 0x5bc152411187ae 0x5be213899e82c7 0x4820cdc2f30385)) (q (w 0x69e0d787b30c02 0x48e38e8a670245 0xf042d784d30791 0x8162c4892c8387) (w 0x2b4a107c2d30f4d 0x841e34213866e 0xad210ec38106f6 0x27044af422f91ba))) (q (q (w 0x12b43e7423985e6 0x97e65086e084ab 0xa062b487830ad9 0x241202bc0570259) (w 0x343b3429387c6 0x189c3e842d58eca 0x1ffa170c6590152 0x201a171c0e30f3e)) (q (w 0x63c45942e185c2 0xbbc264886b0576 0x16c18e8c670932 0x1f4413c8ae102a2) (w 0x1cd43dc81ef054a 0x23fc46988050b2a 0x184c07187ff0f12 0x1fbc165800901ea)))) (q (q (q (w 0x49207ac2e105c6 0xb8c3f782cb01c6 0x121426840e381ea 0x38e071821081eb) (w 0x76c00441258582 0x1e5c25187c683b7 0xa940b1817b1012 0xb8609287f101e2)) (q (w 0x206422081811509 0x120c0824181919e 0x3c607180f105c2 0x1314208822900f9) (w 0xbbc312867f105a 0x1de44aa867f0642 0x20e445a42298906 0x255427181e30616))) (q (q (w 0x1cfa170c4830ef2 0x120c3bc82e10452 0x8a439687548453 0xaa2078c0e301e2) (w 0x2382114c6050c36 0x24152831d02a2 0x39c080805f00ea 0xb8e03a87bc85c3)) (q (w 0x1b6c3d184551011 0x63c15d82790bf6 0xb8e17782e30012 0x94c19385e3101d) (w 0x224c0e08571048a 0x5443b4805f00a6 0x1e8c64681010452 0x202c1b6862f01ce)))))) (q (q (q (q (q (w 0xbce3f882e105c6 0x17418d81890469 0x5438381d30ae2 0x252a02ec1a514de) (w 0x2024067805d02a2 0x2403a80370202 0x202c317836d05e6 0xde3f882e105c6)) (q (w 0x1ef202ec1710011 0xdc3e987bf00a6 0x2524071812501e2 0x206201bc0e301e2) (w 0x1fec145879f0db6 0x1cac2d940f18e7e 0x6f412b818f0dca 0x1a040a886650b9a))) (q (q (w 0xc7419382a505de 0x91427d8a710932 0x1cf2092ca2b0c6e 0x3c409284ad01be) (w 0x3fc02f807d013e 0x2437884810d62 0x181c30e82a880fb 0x319c262847b08fa)) (q (w 0x3c630881f081bf 0x49628286db098a 0x1dc425683fd0302 0x1c402a80df0ff6) (w 0x120407f807d0086 0x914004805f0de2 0x1e5203ec24519b2 0x1f407140df8116)))) (q (q (q (w 0x4dc0e0407d806e 0x1f6004805f00fa 0x1e7c3ea86230551 0x1d343e780db0516) (w 0x36e25086b10582 0x49209bc7970fa9 0x1f3c3b0813707fa 0x14c02a87bf04aa)) (q (w 0x1f406d81fb00e2 0x2bd201bc03701c6 0xdc3de40538932 0x1f60bd80ea806f) (w 0xdc49c80e70799 0x1fe44cd8a48806f 0x136428340db8ff6 0x15c440540e394c2))) (q (q (w 0x309c2d1818500aa 0x1d5443582bb0202 0xcc63287d31012 0x9e414587590872) (w 0x241c01b822908f6 0xc74177817702ea 0x5245bf81690012 0x28943ac87b9054a)) (q (w 0x2f42075c2a5006e 0x49601b845b0596 0x2dfc19082890289 0x188c0bb87c10552) (w 0x494152814901d6 0x184c0f7814481d7 0x2dfc0848321090e 0x5d403e86b1109a))))) (q (q (q (q (w 0x49401b845b01d6 0xaa2075c2a50292 0xa1a09bc6030c2e 0x1fe20a2c149079a) (w 0x29440a2880f0f3e 0xa940a4870503c6 0xdc15486230f72 0xa940a481e2828b)) (q (w 0x5fc358810082e3 0x34c59d845682f7 0x8340bd8105090e 0x49418e890b09ee) (w 0xdc22d830b0cf2 0x524382813708f6 0x51430e8609054a 0x83459a40d382e2))) (q (q (w 0x494185831d16a2 0xa2415281490e0a 0x34e0698171028a 0x2554439828b0239) (w 0x58c3f1884d16fe 0xa940a4813702d2 0x3409589da823b 0x28940bf831d05de)) (q (w 0x13ec01b87b908b6 0xaa431180d301d6 0x1ce2092c11d054a 0x1ac445781090a22) (w 0x3ac311812502ea 0x34c15281490552 0xa1c3f94109823a 0x47401b800d0ff2)))) (q (q (q (w 0x25c5e18104823b 0x5dc3e0895503fa 0x24d4145814900fa 0x47415281090512) (w 0x1f606980eb01ea 0x1f447580d301d5 0x202203ec2a50292 0x94c09089b30b16)) (q (w 0x16941ad8580812f 0x1f6073807c81a7 0x30ca03ac0750011 0x2882073c4bf0816) (w 0x22075c74d115a 0x11844dd40f583ae 0x1c2448683ed073e 0x14341866f0a9a))) (q (q (w 0x9ec518815702b2 0x4261748425084e 0xac3058a1306f9 0x16c5b786e100d6) (w 0x2e14174810910ca 0x28c42fa8427084a 0x1c62084c27b142e 0xd541fa85ff0c72)) (q (w 0xdf41c089770e42 0x1ac54b802b031e 0x1c641fa8584823b 0x49631b86390c96) (w 0x162c4898c9f0b7d 0xf1409285ff0e42 0x337409f8469133e 0x1b8c3a8811d0d12))))))))) (q (q (q (q (q (q (q (q (w 0x230463f86dd0dc2 0x285c518886500b6 0x34d456c411d84f6 0x1d440d885ff0c6e) (w 0x1b7437189b10e3e 0x5640ab827b000a 0x163c2458cfe824b 0xcfc3f08655172e)) (q (w 0x28c4174863b1942 0xddc0df412b84f6 0x4942a681870492 0x9ec50b835b0256) (w 0x4ae0ac81570212 0x317c65082990ef5 0x33e44e288110b12 0x5441a9835b1016))) (q (q (w 0x202a09bc1591012 0x204441c867b176a 0x6cc46482ef032a 0x3dc34187090b8a) (w 0x4dc2328469098a 0x55c0ac88090c42 0x51613d8a310fe2 0x63c3c58a9719b9)) (q (w 0x2c6c1e985f082c7 0x19ec67c85b90cba 0x2a2c25941698ae6 0x204419b848f11a6) (w 0x5c6371872f001a 0x1e020bac78d0649 0x17fc39081778b2a 0x111431e845d0192)))) (q (q (q (w 0x20440b8863706aa 0x1d440b1880b02ea 0x16c63f86e30dba 0x9ec50b85cd10ca) (w 0x6540b4881082c7 0x171440581b31192 0x1a0c09b8709144e 0x20242fc84270c42)) (q (w 0x58c0ab8159028a 0x116c00687f11462 0x307a09bc27b0f1a 0x8620a2c4f309da) (w 0xc04191416384d6 0x120c05641698cf6 0x5c62c78a36815b 0x12c0bdc0291a09))) (q (q (w 0x16540648a8682ff 0x62604681308303 0x656333804b106d 0xd441a784bb1909) (w 0x29cc2ef850e83af 0x18bc4d68569114e 0x255406f84830cfe 0xca40a58a9d065e)) (q (w 0x7be2b980de83c7 0x78e194895503c6 0x75e0f18b0f03ad 0xec4242867f0a39) (w 0x37a0f1c9550756 0xcbc2c385df117a 0x78c1a783290296 0x25541a781ef12aa))))) (q (q (q (q (w 0x25520f8c1e30652 0x532106c32903de 0x147428d88a70836 0x52c10680df090a) (w 0x7c44aa867f0652 0x1d2469381e3069e 0x15dc441414d83ae 0x1a5400e41d781be)) (q (w 0x10e4120834f11f2 0x75c004814d0eaa 0xca41a8833112aa 0x33c01c805683c7) (w 0x1cf42568057888e 0x7c60a687550662 0xe1c4de80bf0439 0x12bc25383c3052a))) (q (q (w 0x11cc2c488d318be 0x1b54062850f0c6e 0x2554294808b01be 0x7c454e83310a66) (w 0xca40f1814d0eaa 0x2c14389882e841b 0x21e438e838106f6 0x328425784a70786)) (q (w 0x1574239858911a6 0x31428780090c6e 0x22c06f81d70daa 0xcc42998955041a) (w 0xca40f88529153a 0x5360a6875503c6 0x5120ebc62b0efd 0x18ac07d414589ca)))) (q (q (q (w 0x3ce079824281f7 0x7220f1c40f0ef9 0x120c08541c980ee 0x37624080dc8217) (w 0xa02007c221001d 0x18a407641f18c52 0x8362568af081db 0x120e1c3610385)) (q (w 0x163c2ea400582ae 0x8a604c823e8443 0xf9a11ac3851245 0x98c004423f87de) (w 0x95613280088487 0x22131c2670011 0x964004416b82d6 0x996137800884b3))) (q (q (w 0x22133c2710011 0x15d4004426b8af2 0x9c62bb800884df 0x22139c2730011) (w 0x71c004425b84b6 0x1ee03d8008838f 0x2203cc0790011 0x72c004407380e6)) (q (w 0x67e0cf80088397 0x220d2c1a50011 0x5b400441a38346 0x5ce0b9800882db) (w 0x220e2c1c50011 0x75400441a18342 0x74e0e9800883ab 0x6aa004c1d90011)))))) (q (q (q (q (q (w 0x6bc0d641ab835e 0x5f60d7817c835b 0x26aa0d7c00d0541 0x17340d341d98b9a) (w 0xa061338326834f 0xa1e26283dd0289 0x1cfc1ee8ba7018d 0x14cc0f681d7183e)) (q (w 0xe5c1c5832d0656 0x1d3439e82898722 0x1d4c294826b00fa 0x1cfa145c9550ae6) (w 0xa2c58c84f5050e 0xe2c196832b0a66 0x317a145c73d0a52 0x2e7a14ac2eb059a))) (q (q (w 0x1884196814d0902 0x1cf2145c28b0543 0x14cc47a8b19050e 0xcac0eb873f0716) (w 0xa2401b41d7865a 0x152c0eb874d08b6 0xdc150873c806f 0x1f9c58c40378a52)) (q (w 0x1cfc2d1823b0356 0x33e4317856d0ace 0xcb41958955065e 0xdc3a941d78516) (w 0x1742a2403783ae 0x5a439f405d8c46 0x5b42c4816991a6 0xcbc0a685450a7e)))) (q (q (q (w 0x2dfa0ebc95504ce 0x8ee4aa826702da 0x150c2c4859d02d1 0x255425682670476) (w 0x9e44304169829a 0x33c432829f0e9a 0x21340eb84a308ae 0x15140a88215065a)) (q (w 0x126c0a6805d0c42 0xe4419781690e7a 0x1d5202ec28b072e 0xcac01b805d03da) (w 0x14fc10a817c806f 0x99c004405d8a8a 0x5f62d8851282d3 0x52c06f827103a9))) (q (q (w 0x19ec18f41d78292 0x192c0e74215860a 0x26142b089fd0536 0x1d342cb88f50e92) (w 0x14dc3bb8a7b18fe 0x8ee290854b02b2 0x2552143c305063d 0x1f8210ac62d042a)) (q (w 0xa02144c8c102f6 0xa864aa828b8cf6 0x26c423684cb19bd 0x222c4f38a170be6) (w 0xd6c513818f0682 0x852152c27b19c2 0x8ec39d42158116 0xcb40a684570c42))))) (q (q (q (q (w 0x7211dc0e90116 0x91413a81c100da 0x21e444f82ef063a 0x14840c0815902fa) (w 0x7631b8c8112aa 0x1cec01b89970e91 0x19545e682e9003a 0x18dc045823b0946)) (q (w 0x1d2200ec2150e7e 0x99c63384cd03f6 0x6064aa82a10e7e 0x1d520ebc26703ad) (w 0x5340c082158ee6 0x8ee56984448303 0x1d443b987550932 0x193c2ca86e10dc6))) (q (q (w 0xf9c11f8c7f0eee 0x1cfc31b89c100b6 0x53429981590fd6 0x1204075827b0302) (w 0x7bc02e40eb8e92 0x3ac39d8621006e 0x604197814d12aa 0x1fdc5b740eb8e92)) (q (w 0xa8c2fe827f0056 0x10e40ac89eb0f4e 0xa94266888a83df 0x15cc3a9801d0e9a) (w 0xcbc0a6862100ba 0x854075818112aa 0x5343b9405d829a 0x1ddc00e874c842b)))) (q (q (q (w 0x8543aa805d0e76 0x8dc0d5401d8302 0x2c6c2b88323199e 0x1cfc4ac867b0c52) (w 0xe2c195832f12aa 0x126445941ab872e 0x311a13fc9f50b2a 0x9fc55e864f03fe)) (q (w 0x7fe5828c0b046a 0x18a42dc8be71451 0x7fc39f81ab0cf6 0x31fc175801d0ea6) (w 0x14cc10a875503de 0x564075845b12aa 0x1f40c0805d0e76 0x1d540f682e6803b))) (q (q (w 0x15cc59088d280bb 0x52404580df018a 0x12b40068749006e 0x7439e814d12aa) (w 0x177c1cd408b8e76 0x19fc2a18bb90b36 0x52c06f8573082a 0x1d2401b84830292)) (q (w 0x1cec0458755001a 0x1cf4197814d12aa 0xce4107408b803a 0x22c03e81590e7a) (w 0xa645aa408b803a 0xce425680ab11fa 0xde01b873b018b 0x1f400e873d1312))))))) (q (q (q (q (q (q (w 0x1744aa808b03ae 0xcac1c583970722 0x255400e808b03ae 0x6f41dd8c02803b) (w 0x13941ca405d8382 0x151a045c47f0cfe 0x185c07640df8c42 0x3ae61c885910be)) (q (w 0x133c27e80e110f1 0x7f2076c637095e 0x11f20a4c26304b6 0x4e430a814b80b2) (w 0x53631584f50fb2 0x1d40e58ba10039 0x68c4c8418180f2 0x75e03c8aea8357))) (q (q (w 0x720f6c61901bd 0x5920f7c10700ea 0x9f463f829d0052 0x7fe36386d905d2) (w 0x8fa107c16b03a5 0x68416142158b16 0x46608c829084b7 0x168c2fd8a8114b1)) (q (w 0x63e0c78341144e 0x244213fc1a110b1 0x5ce137852502e6 0x16623a80590271) (w 0x22ac004828d0291 0xb1c11b81ac8293 0x20320d6c28f093a 0x8de082810700ea)))) (q (q (q (w 0xb0c16482310011 0x107c680886a8463 0xa864e0829186b6 0x9a151c07d0fa6) (w 0x188402f81cb038a 0x272c1b588090202 0x29d416181850342 0x343f8835b0606)) (q (w 0x272c2e240278546 0x404161805f030a 0x1c74386800d0606 0x70c1ad83371916) (w 0x62c5518878838b 0x31fc0de837f0382 0x1b7c392815700d6 0x72c07481c48397))) (q (q (w 0x1fc41ad8c8b066e 0x1f401381c3001a 0x71446d87d2838b 0x2772013c07d004e) (w 0x9c40581c58346 0x3427587f08397 0x6f41b5892e8547 0x202c4ee81850352)) (q (w 0x1fc41518159004e 0x115a0e5c1cb001a 0xdac1a580df040a 0x1d540bc800d0fe2) (w 0x18dc304861d051e 0x2a4c0e588090a4a 0x9c40589dd0352 0x9c40586311132))))) (q (q (q (q (w 0xba45088bc681bf 0x9ec31b8a8d05e2 0x1c8408485fe8397 0x203c1e881cb0dc6) (w 0x270401381370306 0x37c3e9819b04f6 0x26c09841378c6e 0x85c308884d03fa)) (q (w 0x10c40898119019a 0x3a408080750eaa 0x1e3409b826f02e6 0x202c292852908b6) (w 0x1f43f88621004e 0xcf429c409b801a 0x2024003868f02c2 0x1b4c37080270136))) (q (q (w 0x270431b819b0dba 0x2e5a098c0df0fa6 0x5645328a89181a 0x66c32881310ade) (w 0x26c40489c10c6e 0x1112098c0df0fa6 0x18dc2ca858b181a 0x7f209bc6e30ea2)) (q (w 0x21c18e817384b2 0x4b43aa82ef022a 0x28c407489170252 0x1fc409880430096) (w 0x4dc32884a31036 0x270404d88090f1a 0x9c31b819b04f6 0x29fa013c0df0fa6)))) (q (q (q (w 0x11ac66e878702c2 0x311c26983690bf2 0x26c40486dd004e 0x18dc0cd827b1382) (w 0x2f1a013c0df0fa6 0xba42698a110096 0x9ec0138a8d05e2 0x1f406f87d30c6e)) (q (w 0xb0c0d484dc804f 0x9742448b3a810f 0x21c3e989b11376 0x1da40a885470696) (w 0xfb40dd837906ee 0x14940df8a1f00da 0x162c404862104de 0x203c2ec85db0b12))) (q (q (w 0xbbc013881102ea 0x1fc41158223043e 0x26e44054087801a 0x8ac11180870137) (w 0x8ac111809a810f 0x37e132831c8137 0x203c2ed83ff0ed2 0x1624097413182ea)) (q (w 0x6ec2ec880902a2 0x343f88131119a 0x21c04d8175101e 0xbbc10f82230456) (w 0x21e03e80271022 0x92458882271199 0x6a41b581008137 0xd8c0df805f10b2)))))) (q (q (q (q (q (w 0x4be0ba880f0492 0x1fc40978b990fa5 0x21c0138811001a 0x185c42f412f80fa) (w 0x168c2d4807f0ce2 0x1f4c31683051372 0x4bc405818b1192 0x21c03e80271022)) (q (w 0x203c03f8280825f 0x26e209bc5a90263 0x9c408813706c6 0x2c0a09bc80b025e) (w 0x60e405807d04f6 0x21c0c181370fa5 0x90c03c820e826f 0x1874147879d003a))) (q (q (w 0x9fc0d186090c36 0x3a424341838356 0x1da20e5c1070202 0x23240e5807b1976) (w 0x5d440781830fa6 0x1f4043812f026e 0x204422d878d0436 0xac4324087804e)) (q (w 0x291c696402b805a 0x23242db8ca70bae 0xac3438c110e96 0x2e41bf835506ba) (w 0x1d543b483ff12fe 0x17c03a807900f6 0x5d4407854b010e 0x1f4013881104f6)))) (q (q (q (w 0x2e422d81ca8173 0x1bb465084a88173 0x291c144412f8b16 0x72e084811c826f) (w 0x9ec518800d02f6 0x1f841748004840b 0x3dc102800590ca 0x203c05c807d010e)) (q (w 0x816013881102ea 0x2dba107c00d0395 0x9ec518820f02ae 0x34095420f801a) (w 0x109c23483c5023a 0x476006820f027e 0x4fc21380ef0249 0x1f8400281b105d2))) (q (q (w 0x814486811d10ca 0x21c13d80b9142e 0x5d4407854b00fa 0x211a05cc0271022) (w 0xf14233411d85d2 0x1dc00e420588d2 0x7ac0fa8784841f 0x60c0d5827f0346)) (q (w 0x2d1a0d5c3050c52 0xa3c0d4875506d6 0x25c42f88590ed2 0x1f4c0d5800d0fe2) (w 0x18a40ba880f0172 0x9c408845b0f1a 0x19e426289988173 0x185c0c289b90b46))))) (q (q (q (q (w 0x18b4182885f10b2 0x2e440580271022 0x28c450b81368357 0x6ac3e9827b13ce) (w 0x1f40068087004e 0x202a09bc0b91016 0x6ae09b80b91316 0x250c26285a30589)) (q (w 0x6ac0c2835b08d6 0x4dc5f187d3060a 0x202c03e80271022 0x216440841378172) (w 0x315c32841ab804e 0xe8416b81f58b1e 0x13141e5867500fe 0x11ac32484250b46))) (q (q (w 0xaf4177899f1a02 0x1f413d80271022 0x1fe05c880b06b6 0x2c043988bdb03fd) (w 0x18e446284d718ae 0x21c013845f0bfe 0x202c1ad813700fa 0xba469642178172)) (q (w 0xe840fa85551416 0x85c41385f5084a 0x4dc03e80870b4e 0x153c05c880b06b6) (w 0x1f4405819704f6 0x2e403f813101ee 0x4dc0c281ab0fa6 0x278a03fc0271022)))) (q (q (q (w 0x131418e824304b2 0x1e34185807f182a 0x2e440580271022 0x1734098407f826e) (w 0x4c609b80271022 0x26c42018a471835 0x4dc04380271192 0x17cc17285fb1396)) (q (w 0xd6c2ac85f900fa 0x21e05c880b00fe 0x1314043885d0fa5 0x15642d185f9104e) (w 0x1fc01388111372 0x9e05c880b06b6 0x9e0138131101d 0x3d203fc62d061d))) (q (q (w 0x155c67140878462 0x2574332884f10c6 0x14d205cc6370a42 0x25ca07ac59702be) (w 0x33445da41318c56 0x42c356413786b6 0x90c0fe40fb81f6 0x19d419186430b86)) (q (w 0xc2c087415f8ce6 0x42e056810b0d5a 0x4c00d80170039 0x150c01c81628027) (w 0x7200bc16d0b3a 0x4600c8011002a 0x145c20284b50025 0x5624281b90896)))))))) (q (q (q (q (q (q (w 0x121459881d703dd 0x1abc27380128033 0x25b407380128037 0x112c00d403992d2) (w 0x7200ac485002a 0x2b9a00dc07500f2 0xa3c00d40758c0e 0x39e01387fc80f3)) (q (w 0x43e068843f0439 0x4a0cbc2030ed9 0x15a0d5c4f109de 0x1ab202bc4ad0662) (w 0x1d6c05a8085011e 0x6e60498012811f 0x8ba0eac18503a9 0xc74122824304b2))) (q (q (w 0x7be185814c83af 0xc741218259079d 0x29f428242038616 0x7ba10bc88f07d6) (w 0x90c0b9421d8516 0xc2c33983230c86 0x23742d18a5882e7 0x91412182591492)) (q (w 0x21d44fb422b863a 0x6c083422f8056 0x2a4625423186de 0x121c32c800d0462) (w 0x17c0834231843a 0xd6c3f883fb06fe 0x9fc14587f884ff 0x121c11887f50fde)))) (q (q (q (w 0x4a10ec9e9043a 0x2222118c4ef04ba 0x1f84432811d05d6 0x8641d7841284bb) (w 0x86604180b71552 0x9fe18281a30585 0x12b446c8a5f0fa9 0x237423781068503)) (q (w 0x67c18e8243038e 0x67e31485690ace 0x1f6c1fd830b03ad 0x12b410e86290022) (w 0x1f4a0e3c21d04fe 0x71e10e81c704fe 0xa2611783fb0e4d 0x8aa151c30b0455))) (q (q (w 0xa22115c8f1098a 0x23240258bf11aae 0xa24177822a8513 0x116c10e854b0022) (w 0x19b44f1422b895a 0x170c18e83210486 0x9bc292830b033e 0x4411580c5102e)) (q (w 0x34e20e3c1c7043a 0x168c18e80df048a 0xc2c1378525033e 0x71c40787911012) (w 0x312a0cfc21d0022 0x71e0cf821d04fe 0x67c0e3800d0151 0x1314128419f8cb2))))) (q (q (q (q (w 0x12b432885050c6a 0x1ccc2f683e90b12 0x19ec2dc827102ea 0x5d610e819f04ce) (w 0x18a433e84e302e5 0x8740ba80b30022 0x20c12a80b682e7 0xbb436486f482eb)) (q (w 0x71e0088202833f 0x1cc679417382e6 0xa8a039c36d034a 0x1fc4008865915ae) (w 0x18a101c1730ff2 0x1c344406386ba 0x314c593422b8da6 0xacc56d425199aa))) (q (q (w 0x474366820702ca 0x2e5c34788650fc2 0x13fc0eb4165827e 0xfec115825102ca) (w 0xfec1a6830b045e 0x9fc3e786290a96 0x75e0b98011043a 0x35c248812f04b9)) (q (w 0x1b4c66e800708b2 0x90408042558d3a 0x75c3f741a5834a 0x5cc3fc87f10406) (w 0x15404341738516 0x1494137844d03e2 0x57a02ac1a30c52 0x19f431484e90616)))) (q (q (q (w 0x71c0b9821d0022 0xc54494803082bf 0x171c078403183d6 0x287a0b9c88114b2) (w 0xc40b941c78322 0xd4c60286728063 0x18ac4f38bb505de 0x75e1af89e082e7)) (q (w 0x53632c82fb0299 0x217c14689ff199d 0x100415a41f18022 0x7c430b876704a6) (w 0xc14316815f10be 0x5346258203895a 0xd4c0c7414d801a 0x18ac23b84750c2a))) (q (q (w 0x75c1178798831f 0x12b46ac800d17c6 0x340a681ef1002 0x7bc0a1414d82be) (w 0x16d20a6c14d001a 0x3ea0a6c14d03de 0x2cc0a680ad0cfa 0x5e40e440ad829a)) (q (w 0x24404681fd003a 0xbec34283110272 0xa0402b81210ec2 0x18a43e980110cb2) (w 0x1f4c16d815f015a 0x3ae18280ea81f7 0xdfa053c0a70f75 0x5361f6806506b2)))))) (q (q (q (q (w 0x3ec0e4c4f501d5 0x65c52340fb815a 0xba431d8cf0832f 0x1e6412482f683af) (w 0x326c464890d0952 0x12b46ac81d703df 0x9ec22d8659142e 0x3ee0af80fb1a22)) (q (w 0x356434483930db9 0x1dc0bc804084ff 0x7f4406801d0692 0x20243b48091011a) (w 0x1a140d58791012e 0x3ec18583110272 0x57c05686290022 0x87c50f404189ea))) (q (q (w 0x232448684a90f32 0x34440eb8bdb1936 0x35640e487db04f6 0x116c056815f0cb2) (w 0x106020880f095a 0x2b404bc67d0215 0x80c3fe40418082 0x285c0f740ad801a)) (q (w 0x1f440eb827b1a22 0x19642568d59015a 0x57c00680410ffa 0x1040a080410166) (w 0x914521404180fa 0x2ce65e82ae815b 0x185c18280eb0061 0x4432c8ad710be)))) (q (q (w 0xc602087cf0082 0x23040bd81b31219 0x168c327818d0fc2 0x3ae1fd8a490bba) (w 0x740bc80770431 0xc4434289ff03fa 0xc2c09c808d0122 0x18ac00881210eca)) (w 0x1043fc865915ae 0x7782be 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,26296165957182364370239506),(3,10847144930335655264275),(4,1044931881714384936),(5,8449622214436684710036),(6,712789),(7,69825900978223),(8,163),(9,14631420108),(10,140753663434965),(11,8892375604549863710760),(12,15101239336),(13,9799016488),(14,9798992004),(15,14647129172425581174790),(19,15033172055),(21,37936842579973),(23,1040455223746420898),(24,1148549860804952118),(25,139649050722388),(26,4021845122214286106644),(27,532363183775460735135733424181),(28,1153054010859258071),(29,123709421158486),(30,7047043592457938182165),(31,311990209856310214339448127520),(32,140203840405589),(35,53332018831430),(37,34088551882759),(40,855779597047955593),(41,2576106207839850581583383564312620),(42,9408879935014238085160),(43,1008922877984776277),(44,1035949974583173310),(45,247725470450524196),(46,33853649452743827013107720),(49,62128245579783),(55,3800421136335905292304),(57,1040449721154461736),(58,1108020213407473735),(59,9408920467411555770580),(60,100617327550504),(61,9731907624),(62,52),(63,9408681751339047633058),(67,9076843019995104477224),(69,132506252402901),(71,72543592894139377095082119),(75,1148549861878800599),(77,508962286787223593),(78,46733271146501),(81,628947897750361596845895303334),(82,8523427194133372395682),(83,982950083080106754056984248324),(84,117656200593463),(85,55531511914532),(86,131956429217841),(87,114358941237381),(88,608036532934787092),(89,414377898183827461),(92,38387195256956705952972844),(94,4685896364976660398124),(96,155037179535383),(97,38387564128784485617836041),(98,55531847458869),(99,314470623701915491920863993902),(100,8187912261),(101,999917328065290387),(105,824228558381310039),(109,76775645018628802216624176),(110,127008023158897),(111,12751872040),(112,572024230469304367),(113,311990209745647764845791658016),(115,15034138720),(117,2743306117879284626946697799934015873109794822),(118,314470925711986946496147177516),(119,62128782958640),(120,122060220711091),(121,981903480318443653),(122,55531914305581),(132,34155364515930101770526761),(135,15089855533794372001813),(136,9076843046387410673871),(140,115461271486611),(141,120408805376147),(142,3959857172),(143,6493952053811352813704),(145,2271877492634384626566694634569744),(146,1260130953379701755274498276332429228990865445),(147,120410818642060),(149,2292127712169794637842396871991333),(151,4649088468862265368622),(152,140203907539106),(155,9445881440274957656105),(158,88859811125191751070040070),(159,51682885427219),(161,140202094755926),(162,122609976574048),(163,2576168111189524007851115193942074),(164,596757224566015142690764685352),(165,9076834034239615418511),(166,62127708905479),(167,549493036313665555),(170,117112150016204),(173,6778626056),(175,17114497064),(177,1085497264179544204),(178,4415701372559105374315944010970290753867137028),(179,10773348927599370608644),(180,1085495064686297128),(181,95118829854760),(182,125905692565544),(183,56630687481875),(184,572019281995890765),(185,633902377326437832633704947753),(186,936843839980765224),(187,454905898125926441),(189,378322711207911430),(190,572024229798363183),(191,25389729855899471699959829),(192,1108013613719822376),(193,9408879909722786119720),(196,104463940591751),(199,77077212327697060853112873),(202,27808467073966002502295605),(203,4649088457317393342510),(204,17531416839961858464342022),(205,572024226576769071),(206,27204041017110589860069415),(207,1319588229816942636),(208,100616522227752),(209,127005875298344),(210,1040423332270997544),(211,1031386442443857937),(214,74357424376948135702872105),(215,572019282465710135),(218,28412966872745219692077060),(219,53332153065480),(220,119860458823823),(225,69825901289551),(226,15503646760),(227,56628070391815),(229,279803466308278494661682995236),(230,1114245),(231,549493036447866899),(232,15101247574),(233,792724804889280552),(234,1044931881579380775),(235,53332018683957),(236,1099004210743418897),(237,1044931881580167208),(239,6778691661),(241,132504909652104),(243,15053007084392475664460),(244,220455974060076),(246,71335072956957909446852756),(248,17114259601),(249,7248552027),(250,67077793226822),(251,91813382119477),(252,8560329705974398378119),(253,1761493),(254,102266259734690),(255,14499591231038590124072),(258,47834259382294),(262,4132489554010965655568),(263,80274080735366),(264,14362083414),(265,1824027674583752774),(266,7969952768692341612585),(267,3800466178931262349332),(270,140203169316904),(272,11953999126450703745073),(274,30239925592079),(276,628946083992652248634367795335),(277,119989651124386389173518340),(279,508960087898234885),(280,140201424306321),(281,1824027675456184396),(282,38387527302854182846308396),(283,123159798612008),(284,1819524072674353205),(285,8215282099975579702837564225994828),(286,999912377309855878),(287,7969952765943562543145),(288,10000318548),(289,11879686184),(293,1148555360443424958),(294,21103786592985056144139077716493352964),(295,1085469776657268881),(296,1783487581355958304),(298,540389336303548743682726076985744222912516),(300,11879702568),(301,104465886666792),(302,30225174870929909120925700),(303,1819513626642726956),(304,123160135106767),(305,132503030833192),(306,11879456808),(307,16174686248),(309,132506789388328),(311,128108608659496),(312,132506789404712),(313,132503030603816),(315,314470925601283958557255327788),(319,27808430036345073612931076),(322,69826572566636),(323,9445881518900374855842),(325,17114734632),(328,572013783363805228),(329,104464813080720),(330,571986292754423816),(336,572013783363805237),(338,38084963784036999473045545),(339,463924641380319239),(341,508960090381541455),(342,38387453461827544915828780),(345,14610330245024983646241),(346,5172633493306766826251792895574064),(347,571986292754423846),(353,12752183462),(359,13429734139950069620777),(361,55531041955876),(362,117661972430864),(363,237713202851774116047855476780),(364,3320796782121629925382),(366,571990141984759834),(367,1040450275608510599),(370,67077793030189),(381,12818825270),(382,56629546852399),(383,97317651882126),(388,2576143351783574328584661903982636),(390,105015642783906),(392,17114579131),(393,727939572995847766944275300358),(396,628946386297930151885222052014),(402,140203907670178),(406,950348591616016516),(411,8523456582),(416,495452588557656105),(419,123314566121771383975936044),(434,12027736550504988786756),(436,8523472967),(439,17114259603),(440,53332018855968),(441,38386973864502624180953141),(451,224306412503116),(452,67076719624269),(454,127006345191569),(455,572024230469156911),(457,6174498869),(460,17114734799),(464,67073766473773),(470,508963389251969103),(473,72544330867513709645316279),(474,62127776047145),(475,38387527293850282663518278),(476,1098998720098902164),(477,6778396717),(480,8523489359),(488,69826572378191),(490,88255274563533723457126437),(492,53332018872397),(494,4685977452862583324757),(497,13893091482),(498,1252047976952668166),(507,1837518131426869265),(508,1837530776884428881),(522,1085494519158989007),(524,131956429430928),(533,14757823148216879308818),(539,1002769818794941442904845287456),(542,126458065109079),(546,110621398517234025747955790),(548,126458200227942),(552,25692551701192929574240300),(556,34088551882774),(561,53332153065504),(566,61026586763311),(568,1144046262788145343),(569,572024229395554372),(572,1843413),(586,51683154108442),(587,314470623296019557856663904276),(588,69825498677327),(590,118209782268051),(596,567488191557648428),(623,16175128759),(646,572019281861713973),(659,15436906723),(661,10773348932546904498180),(663,1144040757645729863),(669,123314012683421475182051360),(670,67075779764269),(673,1062977070777794724),(676,21103522817663573781386730943262277636),(678,4169324478868675223593),(682,302091525724938987123352444974),(687,1085488468354941076),(693,1085481871016599694),(695,454893802491289620),(705,56629546967087),(706,906210194089666827543739220009),(710,62129185644621),(734,134705476960309),(736,314469716417160383450747093036),(741,9076834030941080535188),(752,4169455102501000265774),(759,53332421566486),(773,67077793226760),(780,1022438075987951764),(799,51682885427207),(800,5963711797206095146526713565061124),(803,59380138156052),(804,67625804152854),(813,227808170937485680697634340910),(819,3173222820734921252885),(820,824228558381310046),(821,141304090280127),(823,18438148129684525821345796),(827,123709420339286),(833,213856219611140),(836,218254266122244),(837,414377898519330836),(838,213858904293420),(839,222652312633348),(841,224851335888900),(842,117111746887825),(843,109408789782566),(844,127008694263970),(846,3252501),(851,3252503),(855,1153045214363582677),(858,3318043),(859,3350811),(864,3318049),(865,3350817),(869,131956496638158),(871,3350821),(873,3252519),(875,3350823),(876,216057927548972),(878,217707194990636),(879,213861052039244),(880,222105241501740),(881,224854020571180),(884,3285297),(887,216060075294796),(891,53332421566544),(892,4648854256392002174998),(893,3187007),(894,30226466282644251840389124),(901,3219781),(902,3252549),(903,3318085),(905,3252551),(906,999899734134243473),(908,222657145061452),(909,14647120165776485146642),(910,217709342736460),(911,218259904036963),(912,224307217989731),(916,47832446869511),(917,3187055),(923,463926292661051433),(927,1143994578694602878),(935,1099002018633785491),(939,11953999126450703827014),(943,8523472904),(953,15101239492),(955,463926290647785513),(968,62129185660981),(969,56628540219439),(972,387322213545590788),(973,60480052543575),(1008,32989040254996),(1030,123155302629472),(1037,3431477246563149266988),(1043,56631157776466),(1044,436896998114320454),(1045,567488191758958631),(1046,8523595838),(1049,59379802611780),(1051,414377900196921350),(1053,56631157776406),(1054,33853944789819433645621292),(1055,127558852468911),(1057,158332426133513),(1060,17114521813),(1061,8523579452),(1062,12819202210),(1067,140202833838296),(1068,17114259622),(1071,17114259634),(1073,8523726942),(1074,30240126828564),(1075,135255031472338),(1077,8523726910),(1084,3320765255823988736044),(1094,55528894136325),(1098,115460667506835),(1102,7583998029),(1103,69825498669118),(1104,14161469606),(1105,53331011706888),(1106,1153061707440652496),(1109,118209782366374),(1113,33854018585810625662386222),(1120,32989040255012),(1121,178676679950412),(1123,572010484829143110),(1124,34088551882790),(1129,8523710556),(1134,1148555905367113890),(1138,8892402627796626964589),(1140,3579091720553550413856),(1144,62128917299285),(1145,62128917102660),(1148,53330877685777),(1149,6174695484),(1150,53332018757692),(1151,69826572492892),(1152,17114554581),(1153,14765138053),(1155,1499312),(1158,30240126844950),(1162,752156666665181192),(1163,14765695123),(1168,14295687315),(1171,508960088904769553),(1182,9002984003701568995476),(1186,1085481871150817416),(1187,572024230469492830),(1189,55531041751060),(1191,1802387),(1192,972894630654484501),(1197,73752924623212613851259028),(1198,38387490413869084560539692),(1202,140753663090850),(1211,62129185521700),(1213,963850594338021462),(1215,62126970511368),(1216,17181196433),(1222,140749770604689),(1227,824228557710172247),(1228,56631157776422),(1230,1080981565830127687),(1233,69826572509278),(1236,108311090176097),(1239,405366852517371920),(1240,47832447107091),(1246,302088200883787143912926838834),(1247,69825901371471),(1248,69822679785517),(1257,8855391997672062066729),(1258,8855464055267173736489),(1259,127005875339426),(1260,139652204838999),(1261,139652339761278),(1262,1499302),(1267,463904850171043881),(1268,2089185),(1269,454896551270432809),(1271,508962287257034793),(1272,9076838537839242788999),(1277,1108003719927611487),(1279,102266460979345),(1281,139654084690096),(1288,47832917008403),(1291,29140413947945),(1292,9003096605238333579460),(1294,572010485097603104),(1304,391843407506776071),(1309,17181368496),(1311,8412670130559130435644),(1313,131956429217968),(1315,567488191758975020),(1316,62129789739056),(1317,62128917225504),(1318,14832099436),(1322,118761685901510),(1326,17114734768),(1328,53332018831392),(1329,4132331908230449299472),(1334,14899962046),(1336,6174416941),(1338,15235268791),(1339,56631425687559),(1340,56631627227183),(1345,1013430876934627473),(1349,59379735519302),(1350,69825297080375),(1353,15503646892),(1354,572024229395554336),(1355,22542538678277),(1360,62129789829217),(1364,932341889620869256),(1366,118761684983879),(1368,1144011620587798544),(1371,140753663148205),(1372,33853944789827131569438764),(1374,33854018585804027250196524),(1378,91811972677640),(1381,116004651442244),(1385,1824027674583752780),(1386,1783495277937418316),(1387,1004420928631717972),(1389,62129185620016),(1391,29017724939481407440912404),(1392,132503634845858),(1393,122059683774609),(1396,1837521980522872908),(1398,508960090381574231),(1399,14698053772),(1408,6778798157),(1410,69825498636335),(1413,4169419075903608242180),(1417,2097335),(1419,131951059804241),(1427,62128917299232),(1428,13355221000),(1431,508966138030718993),(1437,1031444175731146949),(1440,62128917299292),(1444,1187973),(1448,104466088214673),(1450,55531511914516),(1454,549493036112338997),(1456,69825095983126),(1463,378313914779222020),(1465,1108004270019068111),(1467,9002984002601856114836),(1471,11812569250),(1472,69826572509246),(1474,3099323250600973582342),(1476,1153061706366836926),(1481,1085480221950484616),(1482,2597141),(1483,3468379745205874638852),(1486,135254628827351),(1490,1114133),(1491,571987392802971689),(1495,30829748465705265861550086),(1502,38386715538020300621275180),(1506,73753182891143741054197893),(1508,927845989125062799),(1510,67076383744045),(1513,17180901430),(1517,50581092057133),(1518,454896551404675113),(1527,62127776063527),(1530,62129185718308),(1531,2097201),(1534,10256777048639016419346),(1541,69826371133527),(1542,38386900045993434027507756),(1546,60480052510807),(1557,572013781216305199),(1560,454892702778335252),(1564,14161526967),(1565,3542193746401240399948),(1566,8707908163811694452869),(1568,572024230469533775),(1573,117661972742198),(1577,1783478785128718412),(1578,572019281996030039),(1579,6241755206),(1581,4685981958111276490793),(1583,8523710524),(1584,1769493),(1586,69825498636350),(1587,11812200542),(1594,55531042127892),(1599,3959857188),(1600,572024229798355023),(1601,30226244885681618611650564),(1604,6778740821),(1605,69825901322327),(1606,9933299847),(1608,53331481591816),(1612,283753167957860360),(1613,17531453724441157293981700),(1614,38387933077173461364097068),(1616,7248240693),(1622,30829748429675369062522886),(1626,110621398472192531379150926),(1627,16175079600),(1630,26391030702085),(1632,118757189099655),(1641,10335977565),(1642,6510190624),(1646,1787976884513071108),(1648,56630687752199),(1650,62129655373895),(1651,116561924366473),(1654,11953940565911384195142),(1655,247617327813474943094565208134),(1658,69825297096763),(1668,3431445690026991599620),(1672,382836208453361669),(1677,13429734148748914237484),(1678,62129185259525),(1687,14429905074),(1690,554004883889045550),(1708,50583239565331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506950 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x232422c80bb0cdd 0x1fcc5ee812f1862 0xfec117854d00ee 0x1fc432c807d04f6) (w 0xc40af80410ff2 0x63c04b87f480ef 0x10403b84e30906 0x1552018c03102be)) (q (w 0x1de04d858b19ca 0x19c2628b970539 0x4e415a864f00c2 0x2f242008b2f037e) (w 0x1fc43fc876513a6 0x9e401887ef02be 0x185c1258859030a 0x10418b862d10be))) (q (q (w 0xc5c42f828d16a2 0x18602087cf0022 0xfec5f786f70339 0x34d426389bc80cf) (w 0x149407582ab0a0a 0x2b6c2ee87f30b1e 0x1534084827b1462 0x12048c7f507f6)) (q (w 0x25e13d8a3116de 0x26c40cb81b11181 0x18a404880971422 0x8bc152854d0fea) (w 0x1fc4030865907f6 0x1043fc80310fde 0xc64f4807d02be 0x195a020c67b12c9)))) (q (q (q (w 0x18625688fd1a36 0x340a180110261 0x1e62048c0310b9a 0x6fc6ac8d11008a) (w 0x356450b8c9b121a 0x12b4688827b03ae 0x1b3c1ea805a808b 0x18ec3a087470d1a)) (q (w 0x195403088fb0bee 0x67c0b34061895a 0x184168882b0376 0x14c402d84a880c3) (w 0x23f432b85f70c76 0x191a075c4ad0caa 0xafa01ac4ad006a 0x35205dc2830176))) (q (q (w 0xd405d82ed172a 0x3ac168882b0376 0x12b4059804500c2 0x1b409d850a806b) (w 0x1c0c360804586f2 0x8240e0806185f2 0x78425688fd0cae 0x18441940b383ba)) (q (w 0x2cc103820b0382 0xd40ee81e1095a 0x194c258883c806b 0x356464d40618caa) (w 0x2ce25688c903ae 0x285a06ac06505b1 0x87c25440eb84f6 0x29c468881d70166))))) (q (q (q (q (w 0x83c05b40fb895a 0x103c127808d0226 0x4e438a81350112 0xa1a044c2310622) (w 0x18b4018867b0022 0x1f456b8172811b 0x2440af86590cf6 0x4dc3f7410b8062)) (q (w 0x1fd404687cf0216 0x2440af80310cf6 0x2340088324811b 0x23642480318062) (w 0x3282048cc3b0cb5 0x36a085c1e11572 0xfec28584ad17ee 0x2ae206dc4fb0d02))) (q (q (w 0x1264090c8d3179a 0x209406284ad0c6e 0x23466a80db0ff2 0x90409441318912) (w 0x128c256811713e2 0xfec593850b098a 0x2c5a094c62f0866 0x1fe4256850b1302)) (q (w 0x23409886810252 0x1cfa094c01109f6 0x32a098c0d901ca 0x17c00d837f06a6) (w 0xbfc08f81328197 0xdc11480990832 0x253c00d810101ca 0x142c25184c509f6)))) (q (q (q (w 0x47e04680da8133 0xfec22d803f164d 0x11f41f08570807f 0x68c45588a10c36) (w 0x1fea09bc3670c5e 0xc4a01fc08d007e 0x1c5c2d686610dae 0xea41b280491542)) (q (w 0xfec1d28c571922 0x3842c585548093 0x10740248637137a 0x12b43e7827b08fa) (w 0x142c262848b007e 0x18bc1b38137164e 0xef422d811f0a96 0x23404c403f87f6))) (q (q (w 0x5d442640498022 0xfa458b807b15c6 0x12600884c50092 0x8a404980af006d) (w 0x4404684f3129e 0x10d406c81188133 0xfa404c8b1681c3 0x12428385090946)) (q (w 0x31d419d852a8093 0x43c1b288650fc2 0x2bc19640998a16 0xfa458b80730126) (w 0x11f420e84350132 0x1b341c3845b098a 0x298438e87130e32 0xef40468825143a)))))) (q (q (q (q (q (w 0x1f6c1b3862f0a96 0x7f2039c011026e 0x254041803701c2 0x23c05a80b71206) (w 0xfa458b807b04ca 0x1cc28385090946 0x4401f87f90092 0x1fea01fc1290026)) (q (w 0x96a024c08d1496 0x1f843e740738606 0x36c08081c5019e 0xb94076801b05d2) (w 0x128c525894f0c6e 0x124593850b0992 0x2da024c08d07f6 0x2c5c03d808504ca))) (q (q (w 0x1243fc837107d2 0x127400d403f807e 0x12613881a30292 0x38c04984890025) (w 0x1ec1398b93016a 0xff41f584fd0ee2 0x23422d837107d2 0xff41f5820c810b)) (q (w 0x214047c5090a0e 0xfc2e6808d0ff6 0x110c2fa8120810b 0x25626785cd16aa) (w 0x253c08982610479 0x33c080807b0036 0x2b5400f8043012a 0x13145308a1d09f6)))) (q (q (q (w 0xfc1b884fd099e 0xfc2e6808f010a 0x2560dc80b4811f 0x116406082e905b9) (w 0x66c5de86b710f2 0x335431b89c1070e 0x132413389070f9e 0xbbc06f4099899e)) (q (w 0x14241fe8765105a 0xfc042808f0132 0x2165c98094807f 0x133c31b80c50241) (w 0x1cc098408f8992 0x4c2039c0cb0202 0x40404ac0cf0162 0xbbc09a81130036))) (q (q (w 0x116c03987dd032a 0x280a039c08d098a 0x209403980ef048a 0x140427f808d09f6) (w 0x544067868a8133 0x9ac02f81db0202 0x3141e2881906fe 0x140404c826700e6)) (q (w 0x4a039c08d09fe 0x9cc5c980850812 0x26603d8100810b 0xff41f58771012a) (w 0x23403984ad0a0a 0x6c0e6801c80e7 0x18cc12d82c7051e 0x20dc02180368163))))) (q (q (q (q (w 0x4406780d901ca 0x10e18180b0806f 0xd4c066861108f9 0x6c1bf84350226) (w 0x1314280810100be 0x2de04c8b16816b 0x141405b826718cd 0x1cc24c8037016a)) (q (w 0x5a201bc03f095a 0x1fe402f8271034a 0x25742d5837f0fea 0xdcc1b489c110c6) (w 0x13fc54684af094e 0x1ce04687fb0a06 0x9ac5bf816d03b5 0xe043f9826700be))) (q (q (w 0x178406485950ff2 0xe4c4e0819b10f2 0x1404264863711a6 0x1bba05ac0110932) (w 0x1ec04286bb0912 0xfcc3b2813b0ff2 0x2d428283fd07f6 0x10c3e780730932)) (q (w 0x23401b87fb007e 0xfe08a8292806f 0x18dc1fd814711e1 0x10c58987da8087) (w 0x12b40eb88d30932 0x1a045e940738d02 0x1ca042c08d09f6 0x1ce04284fb011a)))) (q (q (q (w 0x131423e82fb1871 0xff4451850506a6 0x2343ee863300da 0x18cc0d6873e810b) (w 0x33c10b8094816b 0x1dc45a480b5191a 0x2343ee881f010a 0x17c5624085895a)) (q (w 0x4c439f8101093a 0x30f42a181f902a2 0x275c29285730b3a 0x31402b8819010a) (w 0xdc03987dd09f6 0x5f2042c011011a 0x23c06383d90bf2 0x1cdc31b84ad07ba))) (q (q (w 0x286204ac5cd0fae 0x162426283b700ea 0x234c1ee80570faa 0x25431784ad018a) (w 0x1cc2e6803709f6 0x3541bf4057810a 0xb64565407586f6 0x2ae0ac80aa812b)) (q (w 0x19603281910379 0x95c04e81c7014d 0x2760f081e519ea 0xd4c1af809508f9) (w 0x8040078256812b 0x1bac00f81c700ca 0x1d45698ad507fa 0x13142648095008e))))))) (q (q (q (q (q (q (w 0xbd204acd59137e 0x227c04e835f0b06 0x1bbc37d86e9003e 0x1aec35c86bf0d7a) (w 0x141c1fe83f30276 0x26fc25680950a0a 0x21403985cd006e 0x26f204ac0570c66)) (q (w 0x54c14b8247193a 0x13c09d81bd037e 0x1b7c16c83750d72 0x10741ec84410886) (w 0x142c03a835308fa 0x132426280ab0932 0x1d41f9808e80eb 0x18cc04280730b9a))) (q (q (w 0x12b46ac809500ae 0x12b405583dd006e 0x21403985cd006e 0x3ac25480b280af) (w 0x20941fd854d0726 0x2ca039c08d1a22 0x173407580fb006a 0xd6688845b00e6)) (q (w 0x126446983930085 0x19bc026890c8087 0x27041ee83b704fe 0x356468880431096) (w 0x12b401a8ba70156 0xf8a01ac057006e 0xd0c2394043822a 0x1d140ab8ab90e1e)))) (q (q (q (w 0xba41678c7f13d6 0x18dc0f0827d1942 0x12202bc4a7095e 0x103400940498022) (w 0xb41a14073880e 0x1d60a58132805b 0xe6241867f0071 0x72017c011005d)) (q (w 0x12e40094085922e 0xbac36e408f8982 0x440fe409585d2 0x29e008884c813b) (w 0x27fa055c01111b9 0x4457040b38022 0x2de0088b7e816b 0xc32060c0110d31))) (q (q (w 0x444c640c58022 0x32e0088714818f 0x29206ac0110abd 0x440c140a58022) (w 0x1fe008807e81b7 0x222020c0110081 0x16740b140118022 0x10d408980748113)) (q (w 0x40444a801a80eb 0xc82070c6110c1e 0x36400d40e3814e 0x4206cc107020a) (w 0x90c0714011862e 0x3c0df40e3864e 0xbbc02c400f8316 0x2b4c1fc817081cb))))) (q (q (q (q (w 0xc6467340ed8992 0x16740b681db0a86 0x230a077c1eb04c6 0x17742ed87570b4e) (w 0x4161258bc881f7 0xc72083c01b0201 0x43e13a8083018a 0xc7413a803f0169)) (q (w 0x35201fc3030586 0x2d652e8399011e 0x68c1648079010d 0x41a03cc63104e2) (w 0x114a06ac0e91242 0x1cc20b410782aa 0x47e27e8cee8233 0x12bc2538c410e31))) (q (q (w 0xba447f858b0dc2 0x3b44d141218c6e 0x16ac26786628253 0x38e34080e28263) (w 0x13140c2869701e1 0xc0c69786690586 0xd43fd40f18b4a 0x92464c838e8267)) (q (w 0x31fc2c5802c826b 0x1c4c370855506ca 0x132426684ad0e1a 0x2c9c2858ad515a6) (w 0xb631b83fb19aa 0x50608e89510725 0x2f6c2c782b30bb9 0x59427f8c530726)))) (q (q (q (w 0x95435e813b00c6 0x51e1fd827b045e 0x11a437c812b1181 0x25c08480f7040a) (w 0xed413d822f0a9a 0x129c576412b87f6 0x16142c786ee8293 0x52e35c872b0d76)) (q (w 0x52c1c1835519d9 0x97a0a5c6bb0e16 0x1c3453c82210776 0x1c7438c80fb0dfa) (w 0x662012c37f004a 0x6442ad406f80de 0x6a416140fb86be 0x4f4230837c82a7))) (q (q (w 0x401580230bfe 0x219413d825d0e3e 0x4f63f080950da6 0x337458586610579) (w 0x66c04a813d111a 0x18dc13d81af0fc2 0x10840a68bbc82ab 0x53c2ff854917fa)) (q (w 0x47404a86a70e3e 0x18dc17287e110ca 0x1e4444e8ba704f6 0x424092414f9a22) (w 0xf440758865023a 0x2d844de4109974e 0x55c126842701ee 0x9ec62f88c10b1e)))))) (q (q (q (q (q (w 0xa640e541258c6e 0x57c4f7812482bf 0x2f2084c3d10212 0x30c3058135181a) (w 0x200205ec63705ca 0x1fba061c80b006e 0x201a092c7f1006e 0xd440341358286)) (q (w 0x57e01887fb1022 0xab20b1c0350fe9 0x2a5422285b30992 0x32d20b2c63719aa) (w 0x59e38d842b070a 0xaea0b4c0350f9d 0x20420b6ca47195a 0x2e20b8c7fd011a))) (q (q (w 0xcd411d41738852 0x18dc451838106d2 0x81c432417587fa 0x133416b41798fc2) (w 0x18fc025815b09a6 0x1b7411a822b0e52 0x4743f0813d02c2 0x56e31b819b10ca)) (q (w 0x24342a983f30465 0x3f607e837d0702 0xc000802b0046 0x17fc0b9868e8047) (w 0x97429082a71602 0x1b6437086a50046 0x30ac13d8865023a 0x8407e40238c6e)))) (q (q (q (w 0x218a010c0030056 0x17fc2a785510426 0x9ec31b80bb017e 0x35c00080208177) (w 0x7a4370869f0176 0x5fc15e40019856 0x8613d82f118fe 0x8436c86a50001)) (q (w 0x16bc1a340018046 0x2ee29080f48047 0x34243cd83cb104d 0xe840ae85f30bea) (w 0x5e446080f717b6 0x2fe175827b19c2 0x3d631b853d118d 0x9ec05f86490741))) (q (q (w 0x1b40ba40bf86b6 0x1aec3a581650276 0x31fc5d386d90dc2 0x15c1c940fd82b2) (w 0x6dc35d884280af 0x15c4748abd0db2 0x3458284cd1816 0x2c1402b86e082bb)) (q (w 0x3c43c4161801a 0xcdc091810b00da 0x56463f80b8801f 0xcdc38c8161001e) (w 0xd6c0068c8b0386 0x33b454581e6801f 0x1c441ad800d107a 0x1141bf40b98dc6))))) (q (q (q (q (w 0x2e41f984af06f6 0x1161ad86e10d82 0x47c0bd81911331 0x4741c98c7f095e) (w 0x48a05cc35b001a 0x2ec14a80f500da 0x322c0e18337001e 0x1ffa007c35b001a)) (q (w 0x1fea05dc819011a 0x12bc574411f8062 0x4820b0c53b0247 0x18dc17289ef0136) (w 0x5442c481ec8243 0xe4c63f8ca10946 0x285c2fb82e482e7 0x4ec1f8830882eb))) (q (q (w 0x141c2828863092a 0x1a3435c86e115a6 0x316c556834082fb 0x5633f801482ff) (w 0x3040c1c67701cd 0x62c01c881c8317 0xf041bd418b8306 0x22cc435418d86d2)) (q (w 0x322419c818d177a 0x8dc240812503be 0x5c431b89c10336 0x203c40580490fa6) (w 0x1260c1818b1012 0x8440c1c48301b1 0xdb40b5801c8317 0x6c12183b303a6)))) (q (q (q (w 0x1274549861b08e2 0x68c09b88ab0586 0x27ec13b4137811a 0xdb420e858d0842) (w 0x33c406817918ea 0x25fc3b4416b8c5e 0x4020bcc05f00f6 0x1fc419c817902d6)) (q (w 0x202409b87d301ba 0x8440c581711016 0x28a024c0490b9a 0x28e31881a3107e) (w 0x2da06ec18303a1 0x203c13381fb002e 0x124073880b04de 0x234071401781ba))) (q (q (w 0x5c024c5cd01ce 0x64013401781ba 0x1fe403c8c4a816f 0x5c006845b016e) (w 0x2704630815a816f 0x2dc00b8027090a 0x3761338cb6816f 0x9c00680b70ff2)) (q (w 0x11e401340b7802e 0x347406b4137802e 0x1a6c00381550532 0x16b436c868d0da2) (w 0x270462f828505d2 0x1fcc2c581c51896 0x3422d80b7026e 0x11e408f40b7802e)))))))) (q (q (q (q (q (q (q (w 0x5c05b8027001a 0x149413780a2816f 0x156625807900aa 0x25fc031802b1905) (w 0x17c03d860b05aa 0xc43fd863708b6 0x4f40678101001a 0x1b4400380dd0ff2)) (q (w 0x18dc4e0819b03fe 0x4dc01887fb00aa 0x3422d80b70a52 0x1122003c017004e) (w 0x116c013800708f2 0x3543e84007802e 0xa6c0bd829c802f 0x15624080d8804f))) (q (q (w 0x95412840638152 0x1ee00383fb028e 0x28e34e86d30c81 0x2de13d80f9004d) (w 0xa7414d80290369 0x12bc1c940d784f6 0x88c06b8c5305f2 0x1bfc05b8459121a)) (q (w 0xa6c14e80290146 0x1ea014c00704f6 0xe0203dc007045e 0xaea034c3fd00d2) (w 0x19ec177803303aa 0x9c41338327063a 0x86c08980508147 0x4040b680df0036)))) (q (q (q (w 0x9ec37c80f90616 0x28c03d80e9104a 0xa417482eb04f6 0xa62a5843900c6) (w 0x14603c828b0fb9 0x1f6c08a8cd30569 0x36c04e80ab0c52 0x9641218681162e)) (q (w 0xc7419080df048a 0x152c00384fb05f6 0xa601480e900a2 0xc7419082670d01) (w 0x196427d882d05de 0x4444724051899a 0x128c04788d30b76 0x334308861b122e))) (q (q (w 0xa400d84310226 0x18e074826704e2 0x10e403181a50011 0x13ec071826704e2) (w 0xa432c854b000e 0xa624380d88013 0x242a5800709f6 0x242a58007006e)) (q (w 0x11b42c1822c8013 0x9ec0c982250f26 0x1ec145881c80c7 0xdea03cc009103e) (w 0x19ec132802b162e 0x1be4190831d19ba 0x2e1203dc27b012a 0x28e67080b702de))))) (q (q (q (q (w 0x1dc203dc30b00f5 0x3a4015809900d2 0x25437c807b19ba 0xd6c03180bf0146) (w 0x18e21c807904f6 0x18c03cc47901cd 0x7dc0e940638152 0x29dc037407b85de)) (q (w 0x192405082fd0ab2 0x32842ee8a710be6 0xe9c2578cd503ea 0xeb4479802506fe) (w 0xa2c3ed814907f6 0x9600487d706b6 0x1f7401289e901cd 0x9606a80630872))) (q (q (w 0x960128063002d 0x18e012805100f1 0x270461584390001 0x240318801004a) (w 0x400c87fc8003 0x6031801700c6 0x14400382a11895 0x24000821d13b2)) (q (w 0x410e89d8800f 0x265c21e40178012 0x5c00380010012 0x4004843c8033) (w 0x19fc1338a3a804b 0x5c00380d30ff2 0x64073800d004a 0xfc34040078002)))) (q (q (q (w 0xec01440179626 0x2a000c001000e 0xda003c42d01d2 0xc72005c00100aa) (w 0x2e9414f815100f6 0x1314633401984f6 0x6c07f80e100ea 0x12440782670032)) (q (w 0x400480d90906 0x640c181708033 0x66000845b0016 0x6400581830fa5) (w 0x252c404400b8002 0x21c0e9826b02a2 0x404067880d0342 0x187a00cc2670c66))) (q (q (w 0x3bc33585270b7a 0x60414784350236 0x64062801b01fe 0x18cc13380b11476) (w 0x120c09280370016 0x23406c845b0902 0x203a00cc0090002 0x30c0af801901e2)) (q (w 0xdc005800908b6 0x406c84830902 0x262d2817f0003 0x20f2005c1631015) (w 0x48c00988d3073a 0x16437184f309da 0x1ddc64082ef05e2 0x45d380eb13ce)))))) (q (q (q (q (q (w 0x23e409d40198c6e 0x24f40b283310037 0x1b6430086c10e96 0x3a402b85cb0dc2) (w 0x45d380eb0032 0x2932012c42d0872 0xe74310844f107a 0x13b40a288091676)) (q (w 0xbc402c84e509e6 0x3ac4f3877705de 0x942168001174e 0xa4045880a8053) (w 0x58a012c5cd004a 0xe7401140378032 0x13940a288630fe2 0xbc402c86e3098a))) (q (q (w 0x3ac4f3877705de 0x202a011c001174e 0x9401b80230072 0x6c66a40258b9a) (w 0x48c469883d1a36 0x1a3437186c10e82 0x26fc02b87770dc2 0x2e9c0758163006a)) (q (w 0x16bc1a0401b8002 0x19201bc00106d2 0x206c24b801f0532 0xbc436e8061006e) (w 0x1fc4405873713ce 0x9424184810036 0x3ac2e68ba70c6e 0x3a449e40258002)))) (q (q (q (w 0x13b40af8b3b0c42 0x116c02c84e509e6 0x120c240815e8093 0x1ddc17780bb0092) (w 0x94024c81f13ce 0x96000808d08b6 0x2400c80290045 0x24f44d4880a8013)) (q (w 0x188407480070206 0x1e00082151026 0x13940a7803d00b1 0x1c0b187f51016) (w 0x422d8009103a 0x120c0054007804a 0x3b44a340098902 0x1b8c31b82390036))) (q (q (w 0x2e9c4f382f101d6 0x3ec00f400b8002 0x1fc4407881b0b4a 0x3ac01b86dd0016) (w 0x120400489e705e2 0x945d380070906 0x23422d80490002 0xe43e940078002)) (q (w 0x2ca452a400982d2 0x2ddc49e80130662 0x172c02f86010772 0x2e21680e90206) (w 0x1f6c27280e51701 0x2c0b480090fa6 0x1c3eb808d0fba 0x12040b487d28017))))) (q (q (q (q (w 0x1e003800b0906 0x212005c36714a9 0x2dcc00cc0f3011e 0x10b416f862f173a) (w 0xd0a00dc481000e 0x4ec00188f90192 0x1d2c2ff816502ce 0x7a4386871f0d82)) (q (w 0x3f436e86e10db2 0x1c2a5845b00ae 0x3ac01a8ba704f6 0x23400d81330c6e) (w 0x48c1c940038002 0x4ec35d86c30db2 0x4c43f981a7005a 0x18dc001812107f6))) (q (q (w 0x4cc01a8ba701d6 0x1c2a58001011a 0x1b2c01740038036 0x10845de401f8016) (w 0x1a3c38f814d16ba 0x34417882390dba 0x1fc401c87f88047 0x199c1e58ade804b)) (q (w 0x1da2014c82d10d6 0xbe02f806d03c6 0xd1c228815905a5 0xbc4371802f0ebe) (w 0x3ac22d839d0052 0x2344088ba7101e 0x20c577402f8002 0x27c4053880d047a)))) (q (q (q (w 0x4c219811714da 0x2f7201ac1450c5e 0x1054404815905a6 0x94407802f006a) (w 0x4003801b0006 0x7a012c0070182 0x17343f8802f8906 0x53c0118028806b)) (q (w 0x18dc2868d11113a 0x152c22d8811174e 0xc0758025006a 0x23400080070036) (w 0x1c01285cd005e 0xc04580088007 0x2c16f80188013 0x5a4240842d173a))) (q (q (w 0x2e00180070c5e 0x1f4c2418009003d 0xe00380030016 0x30e4433808d002d) (w 0xe00186330606 0x1abc25d8b890231 0x215c00a830b114a 0xe8c1c040078cfa)) (q (w 0x48c46985991a36 0x335421b40098ebe 0x1d04004806d0276 0x1b8434686e30d82) (w 0xb2004c00100ae 0x1b8c36081290276 0x8408e400b8dc2 0x243bb80fc8033))))))) (q (q (q (q (q (q (w 0x260008ba701d6 0xfec3ff81a70015 0x6400481210262 0x3ac21c8ba70c6e) (w 0x8c2004c0030002 0x12c013400b8d2a 0x1d9a00dc27b08b2 0x3a431081d90016)) (q (w 0xc0008135100e 0x12c35383e48017 0x15bc09780950df2 0x153400587ff17ba) (w 0x201c09a830b07f6 0x3ac13d80030012 0xda41b940098002 0x2a5c15c85ef08d6))) (q (q (w 0x4fc36e80050d12 0x2e9c63284cd0032 0x413d8a3101d6 0x32f40348a628017) (w 0x3dc66e80050056 0x9ec17480950df2 0x42a00fc00101d6 0x12a42658393095e)) (q (w 0x2dc00d80d70bde 0x2c00080eb003e 0x335423181608037 0x1ae40df806d0276) (w 0x55c3498683043e 0x61c02d89b11192 0x413d8a310036 0x2f7402d801e8037)))) (q (q (q (w 0x6c13d800102b2 0x4ac21c80090016 0x10e4004800b0002 0x6e00182110013) (w 0x1d7c1c083f714c5 0x1094015806b197a 0x73c2ff8005012e 0x6436e86e30e3e)) (q (w 0xa4431b8ba704f6 0x242002c00101d6 0x31fc11a85950b82 0x140ac8bdd047e) (w 0x3ac13d84390522 0xc00480e7090a 0x6600d8001174e 0x3ac21c82910211))) (q (q (w 0x6c00480190002 0x5400388248033 0x6400480e7090a 0x330400e401b8006) (w 0x1dcc3a787710696 0x2064074862103b2 0x121400384850002 0x400d82150032)) (q (w 0xc00480e7090a 0x2f34253819c800f 0x3c0ae80f5056e 0xe2458286370002) (w 0x1f440738009899a 0x5431b8003000e 0x11200ac0070fb6 0x89c05c85fd142e))))) (q (q (q (q (w 0x3a405a40199332 0x1c00a87dd0fb6 0xe244d7802c802b 0x2c142668c550262) (w 0x40a481750c6e 0x52c1d686ee8037 0x2c9c257813b0d76 0x5241fd80011682)) (q (w 0x1a545718012803f 0x7c262890101d2 0x1d8400d87dd05f6 0x43ea862103b2) (w 0x39c00a87d10872 0x21e2009c0070006 0x193403b85f91052 0x31fc0f98535066a))) (q (q (w 0x162c04d897717ea 0x39c009815913de 0x540ba80070fa2 0x41a009c0010006) (w 0x33c25183451506 0x121408e83930282 0x1abc03940218c42 0x2f43ee867d114a)) (q (w 0x18840ec87610042 0x4c24282150faa 0x10e400387d1002a 0x5f2003c0010006) (w 0x2434026810d008e 0x1b8464d827f0d6a 0x75c6888ba71ab2 0xc43f78807095a)))) (q (q (q (w 0x1c62580e701d6 0x1fea009c0010006 0x4c005c00d0016 0x1c625803101ce) (w 0xc003803b0006 0x4c00680048027 0xc01889db1896 0x1ac3af4005800e)) (q (w 0x18dc0008b97088a 0xcd40bb4015801a 0x1b643a58015181a 0x5643bb856f18fe) (w 0x3ac0098a31000a 0xc400089db174e 0xc0038c4b04f6 0x163c0298b5c800b))) (q (q (w 0x1b8c46981290e42 0x12b40eb850d0dc2 0x201c5d380eb0c6e 0x312c01880010fde) (w 0xc00380e7000a 0x312c01880e70016 0xec005c003000e 0x422009c003000e)) (q (w 0x4c00681af0b4a 0x1400584fb13b6 0x400380311896 0x50c00b40058006) (w 0x402003c003000a 0x31c340836f12f6 0xc00280e90b9a 0x13c0b98bae8017)))))) (q (q (q (q (q (w 0xcc42a987ff044e 0x249c56d8a49037e 0x1d9c129806d11f2 0x3a41fd81750016) (w 0x39c00282b10002 0x2c4a005c0070006 0x2c01880138d02 0x74400280070b9a)) (q (w 0x10c04e40078006 0x24c204856b018a 0x3140c4801c8017 0x45c09380830102) (w 0x18644ad40159242 0x23c27c8b3b0196 0x7200ac0150c42 0x24c4a280af00e2))) (q (q (w 0x248400a84090016 0x22005c0e90006 0x1c00282b10c6e 0x137c297837e8013) (w 0x143b883fd00da 0x1402080070002 0x2674052881c802b 0x23e4036837f0662)) (q (w 0x543b78b1705f6 0x400282b10006 0x5600180e70012 0xc7408780890189) (w 0x3400280331562 0x5e004809f000e 0x20ec41380191829 0x5a00cc0070002)))) (q (q (q (w 0xe3200bc0050082 0x209440e8005060a 0x14a40048019002e 0x2e008800a802f) (w 0x133400581f11049 0x1400a8017098a 0x2e00180e7000e 0x18b430b81050271)) (q (w 0x7c3b8885f098a 0x140ec801b0606 0x1c3108529001a 0x7c400940118002) (w 0x2c2e680110027 0x2e00180e7000a 0x2772008c03f0009 0x205c3b7806d122a))) (q (q (w 0x4600080050022 0x9b40968aa9011d 0xc7402f80c50106 0x20640ac8c7f00ba) (w 0x407482750cf6 0x5600280c7013e 0x9a40dd818500fd 0x56452182450166)) (q (w 0x2400a8817104a 0xc07380050022 0x6fa008c0010016 0x249c036858f00ce) (w 0xac43b589d5165e 0x400385cd000a 0x540568ada802b 0x39c1fd85cd000a))))) (q (q (w 0x442e680130006 0x2e23c80050016 0xc0c33f8ab71525 0x3c00487f501ce) (w 0xc01887fb0002 0x3400587f9000a 0x2f1451f4003800e 0x162400e810114ea)) (q (w 0x18241478151019e 0x31fc08e8ca105d2 0x54c31880bd058e 0xc06987f50606) (w 0x3400580310ff6 0x400282b1000e 0xfa 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h14 h15 h28 h33 h36 h44 h52 h53 h58 h59 h60 h62 h64 h75 h76 h78 h79 h92 h94 h96 h100 h188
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
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4126,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1077 21),Z2031,(R u121 Z2930 121)⟩,⟨(R u78 Z284 78),(R u57 Z1248 57),(R u76 Z2253 76),(R (R Z3311 u124 124) u126 126)⟩,⟨(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92),(R u96 Z1583 96),Z2444,Z3610⟩,⟨Z933,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u101 (R u85 Z2736 85) 101),Z3992⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4155,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1133 21),(R u57 Z2070 57),(R u121 Z2980 121)⟩,⟨Z370,(R (R Z1313 u58 58) u154 154),Z2325,Z3418⟩,⟨(R u78 Z704 78),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u57 Z2490 57),Z3668⟩,⟨Z970,(R u37 Z1907 37),(R Z2803 u126 126),Z4016⟩⟩,⟨⟨Z87,(R u85 Z1171 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨(R u1 Z417 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u78 Z2373 78),Z3473⟩,⟨(R u21 (R u1 Z836 1) 21),Z1732,Z2589,Z3810⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1960 37),Z2849,Z4041⟩⟩,⟨⟨Z147,Z1218,Z2185,Z3231⟩,⟨(R u78 Z492 78),(R u85 Z1488 85),Z2413,Z3524⟩,⟨Z903,Z1782,Z2629,Z3902⟩,⟨(R u21 Z1046 21),(R u101 Z1998 101),Z2889,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4133,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1083 21),Z2047,(R u121 Z2934 121)⟩,⟨(R u78 Z293 78),(R u121 Z1268 121),Z2276,Z3321⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R u96 Z1588 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3632⟩,⟨Z942,(R u101 Z1889 101),Z2753,Z3998⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1143 21),(R u57 Z2083 57),(R u121 Z3036 121)⟩,⟨Z386,(R (R Z1337 u92 92) u94 94),(R u62 Z2335 62),Z3427⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R u101 (R u65 Z1692 65) 101),Z2541,Z3701⟩,⟨Z982,(R u37 Z1913 37),Z2813,Z4023⟩⟩,⟨⟨(R u1 Z92 1),Z1189,Z2154,(R u62 Z3166 62)⟩,⟨(R u65 Z437 65),(R (R Z1391 u75 75) u92 92),Z2385,Z3491⟩,⟨(R u85 (R u65 Z862 65) 85),Z1757,Z2593,Z3818⟩,⟨Z1022,(R u37 Z1971 37),Z2856,Z4046⟩⟩,⟨⟨(R u36 Z154 36),(R u96 Z1222 96),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 (R u76 Z498 76) 78),(R u62 Z1507 62),(R u79 Z2418 79),Z3548⟩,⟨Z920,Z1809,Z2642,Z3909⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2011,Z2895,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4140,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1106 85),Z2057,(R u121 Z2938 121)⟩,⟨(R u79 Z334 79),(R u121 Z1280 121),(R u37 Z2287 37),Z3326⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u79 Z1595 79),Z2473,Z3641⟩,⟨Z946,(R u101 Z1894 101),(R u62 Z2768 62),Z4002⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1157 85),(R u121 Z2100 121),(R u121 Z3040 121)⟩,⟨Z402,Z1341,(R u62 Z2346 62),Z3443⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),Z1712,Z2560,Z3752⟩,⟨Z990,(R u101 Z1936 101),Z2824,Z4027⟩⟩,⟨⟨(R u65 Z115 65),Z1198,Z2165,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z469,(R u21 Z1449 21),Z2394,Z3500⟩,⟨Z883,(R Z1762 u100 100),Z2610,Z3825⟩,⟨Z1034,(R Z1983 u167 167),Z2863,Z4055⟩⟩,⟨⟨(R u76 Z172 76),(R u96 Z1226 96),Z2204,Z3259⟩,⟨(R u78 Z502 78),Z1566,Z2425,Z3559⟩,⟨Z924,(R Z1814 u100 100),Z2646,Z3917⟩,⟨(R u85 Z1064 85),Z2020,Z2910,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4147,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1128 u94 94),(R Z2062 u100 100),(R u121 Z2942 121)⟩,⟨(R u79 Z344 79),Z1305,(R u101 Z2307 101),Z3376⟩,⟨(R u78 Z650 78),(R u79 Z1599 79),(R Z2485 u80 80),Z3661⟩,⟨Z957,(R u101 Z1901 101),(R Z2776 u53 53),Z4008⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1167 85),Z2117,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z406,Z1358,(R u78 Z2362 78),Z3469⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R u36 Z1726 36),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3767⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1940 101),Z2837,Z4034⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1213 96),Z2169,Z3211⟩,⟨(R u78 (R u76 Z486 76) 78),(R u21 Z1458 21),(R Z2408 u15 15),Z3517⟩,⟨Z898,(R u36 Z1772 36),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3898⟩,⟨(R Z1040 u92 92),(R u101 Z1988 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4060⟩⟩,⟨⟨(R u76 Z181 76),Z1235,(R Z2220 u75 75),Z3263⟩,⟨Z532,(R (R Z1577 u15 15) u32 32),Z2429,Z3604⟩,⟨Z928,(R u36 Z1831 36),Z2686,Z3984⟩,⟨(R u85 Z1069 85),Z2025,(R u57 Z2926 57),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4128,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1078 21),Z2035,(R u121 Z2931 121)⟩,⟨(R u78 Z287 78),(R u57 Z1251 57),(R u76 Z2256 76),Z3317⟩,⟨(R (R u76 (R Z613 u75 75) 76) u80 80),(R u96 (R u79 Z1585 79) 96),Z2450,Z3611⟩,⟨Z934,(R u37 Z1873 37),(R u101 (R u85 Z2742 85) 101),Z3995⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4161,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1140 21),(R u57 Z2074 57),(R u121 Z2981 121)⟩,⟨(R Z375 u136 136),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2329,Z3420⟩,⟨(R u78 Z706 78),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R (R Z2511 u33 33) u53 53),Z3670⟩,⟨Z971,(R u37 Z1908 37),Z2806,Z4017⟩⟩,⟨⟨Z88,Z1180,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨(R u1 Z420 1),(R (R Z1388 u75 75) u92 92),(R Z2376 u126 126),Z3475⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1737 u33 33),Z2590,Z3811⟩,⟨Z1016,(R u37 Z1961 37),Z2850,Z4042⟩⟩,⟨⟨(R u36 Z148 36),(R u96 Z1219 96),Z2188,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z495,(R u85 Z1490 85),Z2414,Z3525⟩,⟨Z904,Z1785,Z2630,Z3905⟩,⟨(R u21 Z1049 21),(R u101 Z1999 101),Z2890,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4134,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1085 21),Z2051,(R u121 Z2935 121)⟩,⟨(R Z296 u69 69),(R u121 Z1271 121),(R u37 Z2278 37),Z3322⟩,⟨Z618,(R u96 (R u79 Z1589 79) 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3633⟩,⟨Z943,(R u101 Z1890 101),(R u62 Z2764 62),Z3999⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1144 21),(R Z2086 u33 33),(R u121 Z3037 121)⟩,⟨Z398,(R Z1338 u92 92),Z2340,Z3428⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R u101 (R u65 Z1698 65) 101),Z2547,Z3703⟩,⟨Z983,(R u101 Z1932 101),Z2814,Z4024⟩⟩,⟨⟨(R u1 Z102 1),Z1192,Z2158,(R u62 Z3167 62)⟩,⟨(R u65 Z441 65),(R (R Z1392 u75 75) u92 92),Z2387,Z3493⟩,⟨(R u85 (R u65 Z868 65) 85),Z1758,Z2594,Z3820⟩,⟨Z1025,(R u37 Z1972 37),Z2858,Z4049⟩⟩,⟨⟨(R u36 Z157 36),(R u96 Z1223 96),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3241⟩,⟨(R u76 Z499 76),(R u62 Z1518 62),Z2420,Z3550⟩,⟨Z921,Z1810,Z2643,Z3910⟩,⟨(R u85 Z1060 85),(R u36 Z2016 36),Z2906,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4141,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1108 85),(R Z2058 u100 100),(R u121 Z2939 121)⟩,⟨(R u79 Z335 79),Z1288,(R u37 Z2290 37),Z3327⟩,⟨(R u79 (R u78 Z645 78) 79),(R u79 Z1596 79),Z2475,Z3645⟩,⟨Z954,(R u101 Z1895 101),Z2769,Z4003⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1158 85),(R u121 Z2102 121),(R u121 Z3041 121)⟩,⟨(R Z403 u80 80),Z1352,(R Z2351 u14 14),Z3446⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R u36 Z1723 36),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3756⟩,⟨Z992,(R u101 Z1937 101),(R Z2829 u53 53),Z4029⟩⟩,⟨⟨(R u65 Z117 65),Z1201,Z2166,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z479,(R u21 Z1452 21),Z2399,Z3501⟩,⟨Z894,Z1765,Z2613,Z3854⟩,⟨(R Z1036 u92 92),(R u101 Z1985 101),Z2869,Z4056⟩⟩,⟨⟨Z173,Z1227,Z2217,Z3260⟩,⟨(R u78 Z503 78),Z1571,(R u79 Z2426 79),Z3598⟩,⟨Z925,(R u36 Z1819 36),Z2674,Z3981⟩,⟨(R u85 Z1065 85),(R u36 Z2022 36),(R u57 Z2923 57),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4149,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,(R Z2063 u100 100),(R u121 Z2943 121)⟩,⟨(R u79 Z346 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3412⟩,⟨(R u78 Z651 78),(R u96 Z1641 96),(R Z2486 u80 80),Z3663⟩,⟨Z959,(R u101 (R Z1904 u69 69) 101),Z2791,Z4009⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1168 85),Z2124,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u1 Z408 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2366,Z3470⟩,⟨(R (R (R (R Z798 u12 12) u14 14) u15 15) u32 32),(R u36 Z1727 36),Z2583,Z3769⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1941 101),Z2838,Z4037⟩⟩,⟨⟨(R u65 Z130 65),Z1215,Z2170,Z3225⟩,⟨(R u76 Z488 76),(R u21 Z1462 21),Z2409,Z3519⟩,⟨Z899,(R u36 Z1773 36),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3899⟩,⟨(R Z1041 u92 92),(R u101 Z1995 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4061⟩⟩,⟨⟨(R u76 Z184 76),(R u57 Z1239 57),(R Z2221 u75 75),(R u96 Z3299 96)⟩,⟨(R (R Z533 u12 12) u15 15),(R (R Z1578 u15 15) u32 32),Z2435,Z3606⟩,⟨Z929,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R Z2694 u100 100) u124 124),Z3985⟩,⟨(R u85 Z1073 85),(R u36 Z2028 36),(R u57 Z2927 57),Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4129,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1080 21),Z2045,(R u121 Z2932 121)⟩,⟨(R u78 Z288 78),Z1256,(R u76 Z2262 76),Z3318⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92),(R u96 Z1586 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3612⟩,⟨Z936,(R u37 Z1879 37),(R u101 (R u85 Z2745 85) 101),Z3996⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4164,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1141 21),(R u57 Z2076 57),(R u121 Z2982 121)⟩,⟨Z383,(R (R Z1335 u92 92) u94 94),Z2330,Z3424⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u121 Z2516 121),Z3689⟩,⟨Z972,(R u37 Z1910 37),Z2811,Z4018⟩⟩,⟨⟨(R u1 Z90 1),Z1182,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨(R u1 Z421 1),(R Z1389 u92 92),Z2382,Z3488⟩,⟨(R u21 (R u1 Z847 1) 21),Z1755,Z2591,Z3816⟩,⟨Z1018,(R u37 Z1969 37),Z2854,Z4043⟩⟩,⟨⟨(R u36 Z151 36),Z1220,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 (R u76 Z496 76) 78),(R u85 Z1493 85),(R u79 Z2415 79),Z3545⟩,⟨Z906,(R Z1791 u33 33),Z2639,Z3907⟩,⟨(R u21 Z1050 21),(R u101 Z2000 101),Z2892,Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4136,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1103 85),Z2052,(R u121 Z2936 121)⟩,⟨(R u79 Z331 79),(R u121 Z1274 121),(R u37 Z2281 37),Z3323⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u79 Z1591 79),Z2467,Z3635⟩,⟨Z944,(R u101 Z1891 101),Z2765,Z4000⟩⟩,⟨⟨(R u1 Z45 1),(R Z1154 u151 151),(R u121 Z2093 121),(R u121 Z3038 121)⟩,⟨(R Z400 u80 80),(R Z1339 u94 94),(R u62 Z2341 62),Z3430⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R u101 (R u65 Z1703 65) 101),Z2548,Z3742⟩,⟨Z985,(R u101 Z1933 101),Z2815,Z4025⟩⟩,⟨⟨(R u1 Z103 1),Z1194,Z2160,(R u62 Z3168 62)⟩,⟨(R Z455 u75 75),(R Z1393 u75 75),Z2388,Z3495⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1760 u100 100),Z2606,Z3823⟩,⟨Z1027,(R u37 Z1973 37),Z2859,Z4052⟩⟩,⟨⟨(R u36 Z160 36),Z1224,Z2198,Z3245⟩,⟨(R u76 Z500 76),(R (R Z1521 u14 14) u32 32),(R u79 Z2421 79),Z3551⟩,⟨Z922,Z1811,Z2644,Z3913⟩,⟨(R u85 Z1061 85),(R u36 Z2017 36),Z2907,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4143,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1109 85),(R Z2059 u100 100),(R u121 Z2940 121)⟩,⟨Z336,Z1294,(R Z2299 u173 173),Z3328⟩,⟨(R u79 (R u78 Z647 78) 79),Z1597,(R Z2483 u80 80),Z3647⟩,⟨Z955,(R u101 Z1896 101),(R u62 Z2770 62),Z4004⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1159 85),(R u121 Z2106 121),Z3105⟩,⟨(R Z404 u80 80),Z1353,Z2356,Z3447⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R u36 Z1724 36),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3757⟩,⟨Z995,(R u101 Z1938 101),(R Z2830 u53 53),Z4030⟩⟩,⟨⟨(R u65 Z118 65),(R Z1203 u32 32),Z2167,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z480 u12 12) u14 14),(R u21 Z1455 21),(R Z2404 u15 15),Z3505⟩,⟨Z896,(R u36 Z1770 36),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3866⟩,⟨(R Z1037 u92 92),(R u101 Z1986 101),Z2875,Z4057⟩⟩,⟨⟨(R u76 Z175 76),(R u96 Z1228 96),(R Z2218 u75 75),Z3261⟩,⟨(R u78 Z504 78),(R (R Z1574 u15 15) u32 32),(R u79 Z2427 79),Z3601⟩,⟨Z926,(R u36 Z1822 36),Z2677,Z3982⟩,⟨(R u85 Z1066 85),(R u36 Z2023 36),(R u57 Z2924 57),Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4150,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1130 21),Z2064,(R u121 Z2944 121)⟩,⟨(R Z349 u69 69),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3415⟩,⟨(R u79 Z656 79),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R Z2487 u80 80),Z3665⟩,⟨Z962,Z1905,Z2792,Z4010⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1169 85),Z2126,(R u57 Z3117 57)⟩,⟨(R u1 Z414 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u78 Z2368 78),Z3471⟩,⟨(R (R (R (R Z800 u12 12) u14 14) u15 15) u32 32),(R u36 Z1728 36),Z2586,Z3773⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1958,Z2840,Z4039⟩⟩,⟨⟨(R Z139 u75 75),(R u96 Z1216 96),Z2181,Z3226⟩,⟨(R u76 Z489 76),(R Z1470 u157 157),Z2411,Z3521⟩,⟨Z900,(R u36 Z1774 36),Z2626,Z3900⟩,⟨(R u21 Z1044 21),(R u101 Z1996 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4064⟩⟩,⟨⟨(R Z190 u100 100),(R u57 Z1242 57),(R Z2222 u75 75),(R u96 Z3300 96)⟩,⟨(R (R Z534 u12 12) u15 15),(R u96 Z1580 96),Z2437,Z3608⟩,⟨Z930,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R Z2698 u100 100) u124 124),Z3986⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2029 36),(R u57 Z2928 57),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4132,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1081 21),Z2046,(R u121 Z2933 121)⟩,⟨(R u78 Z290 78),(R u121 Z1265 121),(R (R Z2270 u100 100) u124 124),Z3319⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92),(R u96 (R u79 Z1587 79) 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3613⟩,⟨Z941,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u101 (R u85 Z2746 85) 101),Z3997⟩⟩,⟨⟨(R u1 Z40 1),(R u21 Z1142 21),(R u57 Z2080 57),(R (R Z2998 u124 124) u126 126)⟩,⟨Z385,(R (R Z1336 u92 92) u94 94),(R u62 Z2332 62),Z3425⟩,⟨(R (R u78 Z719 78) u80 80),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z2537,Z3690⟩,⟨Z980,(R u37 Z1911 37),Z2812,Z4021⟩⟩,⟨⟨(R u1 Z91 1),Z1188,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3155 u126 126)⟩,⟨(R Z429 u137 137),(R (R Z1390 u75 75) u92 92),Z2383,Z3489⟩,⟨(R u21 (R u1 Z849 1) 21),Z1756,Z2592,Z3817⟩,⟨Z1021,(R u37 Z1970 37),Z2855,Z4045⟩⟩,⟨⟨Z153,Z1221,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 (R u76 Z497 76) 78),(R Z1496 u94 94),(R u79 Z2417 79),Z3546⟩,⟨Z908,Z1808,Z2641,Z3908⟩,⟨(R u21 Z1053 21),Z2009,Z2893,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4137,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1105 85),Z2053,(R u121 Z2937 121)⟩,⟨Z333,(R u121 Z1277 121),(R u37 Z2284 37),Z3325⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1592,Z2472,Z3639⟩,⟨Z945,(R u101 Z1892 101),(R u62 Z2767 62),Z4001⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1156 85),(R u121 Z2096 121),(R u121 Z3039 121)⟩,⟨(R Z401 u80 80),(R (R Z1340 u92 92) u94 94),(R u62 Z2343 62),Z3441⟩,⟨(R u79 Z766 79),(R u101 (R u65 Z1704 65) 101),Z2551,Z3749⟩,⟨Z989,(R u101 Z1934 101),Z2823,Z4026⟩⟩,⟨⟨(R u1 Z104 1),Z1195,Z2164,(R u62 Z3178 62)⟩,⟨Z459,Z1447,Z2390,Z3496⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1761 u100 100),Z2607,Z3824⟩,⟨Z1028,(R u37 Z1974 37),Z2862,Z4054⟩⟩,⟨⟨(R Z162 u12 12),(R u96 Z1225 96),Z2201,Z3258⟩,⟨(R u76 Z501 76),Z1553,(R u79 Z2424 79),Z3553⟩,⟨Z923,(R Z1813 u100 100),Z2645,Z3914⟩,⟨(R u85 Z1062 85),Z2019,Z2908,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4144,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1112 85),(R Z2060 u100 100),(R u121 Z2941 121)⟩,⟨(R u79 Z343 79),Z1296,(R u101 Z2304 101),Z3352⟩,⟨(R u79 (R u78 Z648 78) 79),(R u79 Z1598 79),(R Z2484 u80 80),Z3651⟩,⟨Z956,(R u101 Z1898 101),(R u62 Z2771 62),Z4006⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1166 85),(R u121 Z2109 121),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R Z405 u80 80),Z1355,(R u78 Z2359 78),Z3449⟩,⟨(R (R u79 Z774 79) u80 80),(R u36 Z1725 36),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3765⟩,⟨Z1001,(R u101 Z1939 101),(R Z2832 u53 53),Z4033⟩⟩,⟨⟨(R u65 Z126 65),(R Z1206 u32 32),Z2168,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z481 u12 12) u14 14),(R u21 Z1456 21),(R Z2406 u15 15),Z3506⟩,⟨Z897,(R u36 Z1771 36),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3868⟩,⟨(R Z1039 u92 92),(R u101 Z1987 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4058⟩⟩,⟨⟨(R u76 Z178 76),Z1231,(R Z2219 u75 75),Z3262⟩,⟨Z528,(R (R Z1576 u15 15) u32 32),(R u79 Z2428 79),Z3603⟩,⟨Z927,(R u36 Z1825 36),Z2680,Z3983⟩,⟨(R u85 Z1068 85),(R u36 Z2024 36),(R u57 Z2925 57),Z4119⟩⟩⟩,⟨⟨⟨⟨Z35,Z4153,Z35,Z35⟩,(R u21 Z1131 21),(R u57 Z2067 57),(R u121 Z2945 121)⟩,⟨Z353,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3417⟩,⟨(R u78 Z702 78),(R u96 (R (R Z1654 u92 92) u94 94) 96),Z2488,Z3666⟩,⟨Z969,(R u37 Z1906 37),Z2798,Z4015⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1170 85),Z2135,(R u57 Z3118 57)⟩,⟨(R u1 Z415 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u78 Z2370 78),Z3472⟩,⟨Z830,Z1729,Z2588,Z3774⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1959 37),Z2841,Z4040⟩⟩,⟨⟨Z141,(R u96 Z1217 96),Z2183,Z3227⟩,⟨(R u78 Z491 78),(R u85 Z1487 85),(R u79 Z2412 79),Z3522⟩,⟨Z901,(R u36 Z1775 36),Z2627,Z3901⟩,⟨(R u21 Z1045 21),(R u101 Z1997 101),Z2888,Z4082⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u57 Z1245 57),Z2250,(R u96 Z3310 96)⟩,⟨(R u76 Z606 76),(R u96 (R u79 Z1582 79) 96),Z2439,Z3609⟩,⟨Z932,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R Z2699 u100 100) u124 124),Z3990⟩,⟨Z1076,(R u36 Z2030 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4125⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
