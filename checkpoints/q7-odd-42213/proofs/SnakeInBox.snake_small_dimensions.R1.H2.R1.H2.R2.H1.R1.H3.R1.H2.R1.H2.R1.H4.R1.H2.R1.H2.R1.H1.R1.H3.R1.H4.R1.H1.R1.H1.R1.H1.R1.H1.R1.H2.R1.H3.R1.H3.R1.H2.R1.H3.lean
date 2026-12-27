import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2755209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506533) (lf 57349) (lf 57349)) (lf 35736342700049) (lf 1859779) (lf 1053968771944571074)) (node (node (lf 92919001325701) (lf 98966515908636) (lf 92919001325701) (lf 92919001325701)) (lf 11342766245) (lf 745551) (lf 16980484325)) (node (node (lf 46732801122323) (lf 123157382692916) (lf 46732801122323) (lf 46732801122323)) (lf 11879686313) (lf 14027399313) (lf 3195139)) (node (node (lf 14563942553) (lf 126458870415456) (lf 14563942553) (lf 14563942553)) (lf 68723839311917) (lf 53332555816989) (lf 3424565))) (node (node (node (lf 9463472261) (lf 3506553) (lf 9463472261) (lf 9463472261)) (lf 123708011454617) (lf 125908377247941) (lf 128108608643271)) (node (node (lf 112709673787525) (lf 98966650126366) (lf 112709673787525) (lf 112709673787525)) (lf 128655344124076) (lf 5436448781) (lf 16040911023)) (node (node (lf 117110136283283) (lf 15772155968) (lf 117110136283283) (lf 117110136283283)) (lf 169328817643540) (lf 1531274456545656852) (lf 3326223)) (node (node (lf 51131384569883) (lf 16912449643) (lf 51131384569883) (lf 51131384569883)) (lf 139101174472861) (lf 139103053766813) (lf 3506497))) (node (node (node (lf 4764917767) (lf 98965710602256) (lf 4764917767) (lf 4764917767)) (lf 88255274414894044026257412) (lf 113812943986823) (lf 66527500738601)) (node (node (lf 96217938911367) (lf 12885426211) (lf 96217938911367) (lf 96217938911367)) (lf 15906349229) (lf 1695823) (lf 137454121795762)) (node (node (lf 17044108140551) (lf 1925187) (lf 17044108140551) (lf 17044108140551)) (lf 1482905) (lf 136903762043093) (lf 3440925)) (node (lf 8117288054694580748428) (lf 12953575611) (lf 15101288607) (lf 3195211))) (node (node (node (lf 40133852209159) (lf 105563317338136) (lf 40133852209159) (lf 40133852209159)) (lf 15503532199) (lf 12101532530700077006856) (lf 128108474212521)) (node (node (lf 1543675923) (lf 109962437656616) (lf 1543675923) (lf 1543675923)) (lf 16040452239) (lf 53331750363153) (lf 208915598770268)) (node (node (lf 10671546503) (lf 117661971955796) (lf 10671546503) (lf 10671546503)) (lf 12819341499) (lf 136904298930329) (lf 3424553)) (node (lf 18144022470681) (lf 35738221944865) (lf 53332555735073) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1204357) (lf 1204357)) (lf 88521357631641) (lf 55531042054213) (lf 59930162274341)) (node (node (lf 110511187435657) (lf 109961632350236) (lf 110511187435657) (lf 110511187435657)) (lf 385069) (lf 1679555) (lf 16980484269)) (node (node (lf 29138736029701) (lf 15772057652) (lf 29138736029701) (lf 29138736029701)) (lf 12953460905) (lf 14698586323) (lf 3293443)) (node (node (lf 17044376608787) (lf 138553498501216) (lf 17044376608787) (lf 17044376608787)) (lf 68723570810909) (lf 53332555767837) (lf 3178813))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (lf 8265006124671624773784) (lf 7822338331541218279556) (lf 1071984270166999206)) (node (node (lf 112711552966797) (lf 109961766567966) (lf 112711552966797) (lf 112711552966797)) (lf 7315267629) (lf 7315628109) (lf 130857723298000)) (node (node (lf 117108257235077) (lf 13423370312) (lf 117108257235077) (lf 117108257235077)) (lf 12685058213) (lf 990910679573217428) (lf 3293461)) (node (lf 85837127537679366701088780) (lf 139100905906333) (lf 139103322218701) (lf 3195205))) (node (node (node (lf 11208302727) (lf 117657408552976) (lf 11208302727) (lf 11208302727)) (lf 99517413499013) (lf 127008023109831) (lf 136904835916005)) (node (node (lf 1187857) (lf 14227767331) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 1712335) (lf 205616728293462)) (node (node (lf 10256777027746147745798) (lf 16644595832) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 2040001) (lf 123709622509721) (lf 3408159)) (node (lf 8117414157133615890572) (lf 12953575599) (lf 1843407) (lf 3342667))) (node (node (node (lf 40134925950981) (lf 116558433779736) (lf 40134925950981) (lf 40134925950981)) (lf 15503515783) (lf 119311039013063) (lf 9150634525732254580904)) (node (node (lf 12013707411) (lf 125355600674856) (lf 12013707411) (lf 12013707411)) (lf 26941189333009) (lf 14027448521) (lf 139105067049149)) (node (node (lf 7895918115861830975622) (lf 14227955796) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16845889723) (lf 9150562459341049888920) (lf 3162411)) (node (lf 18144022437905) (lf 1441187619047604256) (lf 1585320401323032608) (lf 3277149)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (lf 88521357598865) (lf 97926090784102505085681668) (lf 13134568226422339960868)) (node (node (lf 7379454317793297612932) (lf 125354795368476) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 876591) (lf 1794255) (lf 9298226494919463764140)) (node (node (lf 46731190509573) (lf 13087801408) (lf 46731190509573) (lf 46731190509573)) (lf 1482931) (lf 14698569875) (lf 3449251)) (node (node (lf 10404369013426366930962) (lf 136354743648356) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139101174472891) (lf 68725718556749) (lf 3162431))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (lf 29140078370853) (lf 47834058006599) (lf 1908841)) (node (node (lf 25840603766799) (lf 125354929586206) (lf 25840603766799) (lf 25840603766799)) (lf 7315234829) (lf 14027432077) (lf 130857454665904)) (node (node (lf 117110136348821) (lf 14362894422) (lf 117110136348821) (lf 117110136348821)) (lf 1564851) (lf 1761367) (lf 3408153)) (node (lf 103914654638235) (lf 1564735) (lf 121510330736797) (lf 3227975))) (node (node (node (lf 11208417415) (lf 15771762704) (lf 11208417415) (lf 11208417415)) (lf 1026915284316102788) (lf 8486466157489704943750) (lf 15638257865)) (node (node (lf 82209907429036952849072136) (lf 15435874339) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879702695) (lf 13893165199) (lf 2072827)) (node (node (lf 10671562903) (lf 117661166649416) (lf 10671562903) (lf 10671562903)) (lf 16711688373) (lf 123709622493385) (lf 3309861)) (node (lf 10551816850933027127310) (lf 12819226783) (lf 14698602655) (lf 3293521))) (node (node (node (lf 40134926082057) (lf 126454038577176) (lf 40134926082057) (lf 40134926082057)) (lf 26940786647049) (lf 7969930299079227113608) (lf 1958123)) (node (node (lf 14161240211) (lf 136350717116456) (lf 14161240211) (lf 14161240211)) (lf 35737416605713) (lf 123709085556937) (lf 139104999932092)) (node (node (lf 10330320810210796666888) (lf 123159664394326) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1548349) (lf 16846135515) (lf 3309867)) (node (lf 53328528793617) (lf 106115557105825) (lf 15101304993) (lf 3408225)))) (node (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (lf 106113677893777) (lf 112713432342661) (lf 1044961022799544484)) (node (node (lf 24740957921293) (lf 136349911810076) (lf 24740957921293) (lf 24740957921293)) (lf 1532077) (lf 1679437) (lf 1958095)) (node (node (lf 86321931657363) (lf 123158187999296) (lf 86321931657363) (lf 86321931657363)) (lf 1466515) (lf 186923151433796) (lf 3178765)) (node (node (lf 120407060603027) (lf 136354877866086) (lf 120407060603027) (lf 120407060603027)) (lf 106115557138589) (lf 139103322218715) (lf 3350935))) (node (node (node (lf 4764803079) (lf 85771570872336) (lf 4764803079) (lf 4764803079)) (lf 55528088969221) (lf 56629748359175) (lf 66527500755017)) (node (node (lf 96216999387271) (lf 136350046027806) (lf 96216999387271) (lf 96216999387271)) (lf 12684992677) (lf 15906611405) (lf 2056371)) (node (node (lf 7822230220957683957892) (lf 15302418532) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1368215) (lf 14430036119) (lf 3522841)) (node (lf 103914654638229) (lf 1432179870104240158) (lf 9298167940976811278492) (lf 3457353))) (node (node (node (lf 1122313) (lf 86871619387416) (lf 1122313) (lf 1122313)) (lf 56627600613383) (lf 57729796874249) (lf 16712016101)) (node (node (lf 7674638256168252850316) (lf 98967321215016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226791) (lf 1712209) (lf 2056379)) (node (node (lf 14429659287) (lf 13422649416) (lf 14429659287) (lf 14429659287)) (lf 1531963) (lf 119311307448473) (lf 3260711)) (node (lf 10671546511) (lf 1581121) (lf 1761439) (lf 3473749))) (node (node (node (lf 110511187370119) (lf 138548666662936) (lf 110511187370119) (lf 110511187370119)) (lf 10920940892388331929636) (lf 8560262142083443753096) (lf 68726792429645)) (node (node (lf 29138736029715) (lf 13087703092) (lf 29138736029715) (lf 29138736029715)) (lf 11879702697) (lf 123709085556881) (lf 1958079)) (node (node (lf 1261025489527668744) (lf 15772336214) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 35738221977645) (lf 16846119067) (lf 3244337)) (node (lf 53328528777241) (lf 581699) (lf 123709890961617) (lf 3539297))))) (node (node (node (node (node (lf 155653) (lf 3539301) (lf 155653) (lf 155653)) (lf 53328528744465) (lf 1613893) (lf 1876069)) (node (node (lf 110511187370117) (lf 105563585773596) (lf 110511187370117) (lf 110511187370117)) (lf 11342766217) (lf 876623) (lf 15906676941)) (node (node (lf 15944596496389) (lf 125356405981236) (lf 15944596496389) (lf 15944596496389)) (lf 106114751766673) (lf 15101206673) (lf 3227907)) (node (node (lf 14563877001) (lf 15033262176) (lf 14563877001) (lf 14563877001)) (lf 68723839311901) (lf 68725718605909) (lf 3473717))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (lf 123708011454609) (lf 117111747289221) (lf 128108608413863)) (node (node (lf 95118293082253) (lf 105563719991326) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 6241755205) (lf 16040960233)) (node (node (lf 86321931657349) (lf 136352327729216) (lf 86321931657349) (lf 86321931657349)) (lf 169328347742228) (lf 119311307530389) (lf 3522833)) (node (node (lf 51131384569877) (lf 16913358972) (lf 51131384569877) (lf 51131384569877)) (lf 103915996946589) (lf 123709890928845) (lf 3522881))) (node (node (node (lf 4765048839) (lf 105562780467216) (lf 4765048839) (lf 4765048839)) (lf 125905692598437) (lf 127008023060679) (lf 57731139051561)) (node (node (lf 113811198828687) (lf 548899) (lf 113811198828687) (lf 113811198828687)) (lf 15906218125) (lf 5436465223) (lf 991335)) (node (node (lf 47830836387863) (lf 1597547) (lf 47830836387863) (lf 47830836387863)) (lf 2039989) (lf 119311441764505) (lf 3490077)) (node (lf 8117414157133615939732) (lf 12953575583) (lf 15101255887) (lf 3244363))) (node (node (node (lf 40134925950983) (lf 10201096216) (lf 40134925950983) (lf 40134925950983)) (lf 127004935774343) (lf 119310502125765) (lf 16712016073)) (node (node (lf 1812111379) (lf 116559507521576) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715618958) (lf 12396576851988690042896) (lf 208915598770236)) (node (node (lf 118208171532423) (lf 123159530176596) (lf 118208171532423) (lf 118208171532423)) (lf 12685107379) (lf 136903761928345) (lf 3457321)) (node (lf 18144022470673) (lf 11806208975238779502624) (lf 193520556802128) (lf 3539287)))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1597573) (lf 1597573)) (lf 88521357631633) (lf 46734143692805) (lf 1603340847951945796)) (node (node (lf 110512261177481) (lf 116558702215196) (lf 110512261177481) (lf 110512261177481)) (lf 483373) (lf 1794253) (lf 15906480301)) (node (node (lf 46730922074117) (lf 136351522422836) (lf 46730922074117) (lf 46730922074117)) (lf 11879653521) (lf 14295916691) (lf 3326211)) (node (node (lf 32437673631771) (lf 126459138850916) (lf 32437673631771) (lf 32437673631771)) (lf 95507501207548606221221916) (lf 68725987057741) (lf 3244349))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (lf 303139) (lf 8412634141899923931268) (lf 1044962122311188646)) (node (node (lf 774704907479523460) (lf 116558836432926) (lf 774704907479523460) (lf 774704907479523460)) (lf 4094009381) (lf 14027432133) (lf 130857723297968)) (node (node (lf 117110136316053) (lf 14227767363) (lf 117110136316053) (lf 117110136316053)) (lf 12685058197) (lf 972894631594852500) (lf 3227927)) (node (lf 85837127663781805736280084) (lf 7084401006900703232156) (lf 123709890863261) (lf 3227973))) (node (node (node (lf 13355786375) (lf 123154966773776) (lf 13355786375) (lf 13355786375)) (lf 125906229502117) (lf 127008023044231) (lf 128108608659657)) (node (node (lf 44532435656713) (lf 14362001443) (lf 44532435656713) (lf 44532435656713)) (lf 4228259887) (lf 16040730831) (lf 2039929)) (node (node (lf 10256777031044682629126) (lf 16912449603) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1384601) (lf 136903762043081) (lf 3522847)) (node (lf 1302559) (lf 12819325087) (lf 15101190303) (lf 3178833))) (node (node (node (lf 22541666230281) (lf 117657945423896) (lf 22541666230281) (lf 22541666230281)) (lf 1035923583082487942) (lf 128106595147913) (lf 1925227)) (node (node (lf 14161191059) (lf 126455112319016) (lf 14161191059) (lf 14161191059)) (lf 35737416622097) (lf 114912858284177) (lf 139104127525053)) (node (node (lf 1253401) (lf 15772319828) (lf 1253401) (lf 1253401)) (lf 12550824091) (lf 9150593986187843141784) (lf 3195179)) (node (lf 35736342749209) (lf 1441187618913386528) (lf 193520556703776) (lf 3293533)))) (node (node (node (node (lf 106662426886276) (lf 3252619) (lf 106662426886276) (lf 106662426886276)) (lf 123708011454623) (lf 97926681079912863791333380) (lf 130307766132933)) (node (node (lf 7379454317793767399558) (lf 126454307012636) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 876603) (lf 1925327) (lf 1958119)) (node (node (lf 46732801187861) (lf 109964048269376) (lf 46732801187861) (lf 46732801187861)) (lf 12550840499) (lf 8043744303020015894674) (lf 3514795)) (node (node (lf 87421711769747) (lf 138553766936676) (lf 87421711769747) (lf 87421711769747)) (lf 103916399665309) (lf 68725718556701) (lf 3211583))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (lf 55528357437477) (lf 56630151028807) (lf 66527500755045)) (node (node (lf 43432789794823) (lf 126454441230366) (lf 43432789794823) (lf 43432789794823)) (lf 11879686309) (lf 14832738501) (lf 129757943038128)) (node (node (lf 117110136283269) (lf 15033172035) (lf 117110136283269) (lf 117110136283269)) (lf 1466519) (lf 188022327394326) (lf 3424537)) (node (lf 86322065875085) (lf 35738356244511) (lf 139103053717661) (lf 3342663))) (node (node (node (lf 13355901063) (lf 136349106503696) (lf 13355901063) (lf 13355901063)) (lf 1026919682362613892) (lf 1646665) (lf 15638257833)) (node (node (lf 6493974569610265067656) (lf 1925155) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819243183) (lf 1958095) (lf 16980599003)) (node (node (lf 118208171548823) (lf 123158724870216) (lf 118208171548823) (lf 118208171548823)) (lf 16711688361) (lf 136904298930389) (lf 3162407)) (node (lf 10551816850933027094542) (lf 1564847) (lf 1794207) (lf 3342673))) (node (node (node (lf 84122371432583) (lf 10201423896) (lf 84122371432583) (lf 84122371432583)) (lf 57727649128485) (lf 8560226109437932765320) (lf 1925347)) (node (node (lf 7748434236364146507923) (lf 138549740404776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416572945) (lf 14027432137) (lf 1139548160517701820)) (node (node (lf 1261025489527685140) (lf 125358687682646) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 35738222026805) (lf 2056411) (lf 3326251)) (node (lf 53330676293663) (lf 869299194305052832) (lf 15101272273) (lf 3440993)))) (node (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (lf 123705863938193) (lf 125908377215173) (lf 1062975421309026468)) (node (node (lf 9887797121270329483268) (lf 138548935098396) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1925293) (lf 5436448837) (lf 1958063)) (node (node (lf 117108257235091) (lf 125357211287616) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 186923151433748) (lf 3260685)) (node (node (lf 120409073885339) (lf 138553901154406) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472885) (lf 123709890977949) (lf 3408193))) (node (node (node (lf 1543626759) (lf 86871082516496) (lf 1543626759) (lf 1543626759)) (lf 55528894341157) (lf 98531217821735768159698950) (lf 66527500754985)) (node (node (lf 96217938927759) (lf 138549069316126) (lf 96217938927759) (lf 96217938927759)) (lf 11611185293) (lf 14832738445) (lf 1859795)) (node (node (lf 1237015) (lf 15435874371) (lf 1237015) (lf 1237015)) (lf 104465551376534) (lf 972895731106496662) (lf 3244315)) (node (lf 121508719763613) (lf 1432179870104141854) (lf 9298154428528259072156) (lf 3490121))) (node (node (node (lf 13745036271623) (lf 10200834072) (lf 13745036271623) (lf 13745036271623)) (lf 10847144907794593103878) (lf 12101532530700077023300) (lf 15638241481)) (node (node (lf 7674638256168252850312) (lf 105564391079976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11745419407) (lf 53331750412361) (lf 16846119099)) (node (node (lf 10671546515) (lf 15772221512) (lf 10671546515) (lf 10671546515)) (lf 4228358203) (lf 136903762026649) (lf 3309863)) (node (lf 12819095695) (lf 35738356260913) (lf 1695903) (lf 3490133))) (node (node (node (lf 110512261111943) (lf 86871887822876) (lf 110512261111943) (lf 110512261111943)) (lf 10920940888539839889416) (lf 647245) (lf 68726792429613)) (node (node (lf 46730922074131) (lf 109963242962996) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783057) (lf 14027432081) (lf 16779165886)) (node (node (lf 84122774184073) (lf 136353804124246) (lf 84122774184073) (lf 84122774184073)) (lf 35738221977629) (lf 1810525) (lf 3260721)) (node (lf 35736342732817) (lf 1614019) (lf 123709890961569) (lf 3391845))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178861) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53330676293657) (lf 46734412161093) (lf 59930430971973)) (node (node (lf 110512261111941) (lf 10469531676) (lf 110512261111941) (lf 110512261111941)) (lf 15637749927) (lf 12175328519692063703106) (lf 15906676909)) (node (node (lf 29139004497941) (lf 126455917625396) (lf 29139004497941) (lf 29139004497941)) (lf 12953460909) (lf 8265082710607389065360) (lf 3252619)) (node (node (lf 7969714099905612644488) (lf 15772418144) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661785629) (lf 53332555767885) (lf 3506485))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (lf 7084274890716363292816) (lf 125907840311429) (lf 131407143297191)) (node (node (lf 112710479126669) (lf 10603749406) (lf 112710479126669) (lf 112710479126669)) (lf 3288703013) (lf 7315497029) (lf 16040927409)) (node (node (lf 99516339658901) (lf 138551351017536) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674136010772) (lf 121510599237829) (lf 3178773)) (node (node (lf 51131384569869) (lf 138555109113976) (lf 51131384569869) (lf 51131384569869)) (lf 139100905971885) (lf 139103322218709) (lf 3547567))) (node (node (node (lf 9597689991) (lf 9664225296) (lf 9597689991) (lf 9597689991)) (lf 125906229469349) (lf 118210990497927) (lf 66527500509225)) (node (node (lf 927837190414786694) (lf 1597475) (lf 927837190414786694) (lf 927837190414786694)) (lf 8707709976289488437388) (lf 5436465167) (lf 991319)) (node (node (lf 47830433718279) (lf 1925315) (lf 47830433718279) (lf 47830433718279)) (lf 1581225) (lf 123709622509769) (lf 3522845)) (node (lf 8117414157133615939724) (lf 1581247) (lf 1843415) (lf 3260747))) (node (node (node (lf 22541666164741) (lf 13087473688) (lf 22541666164741) (lf 22541666164741)) (lf 11745419399) (lf 128106595147973) (lf 16712016041)) (node (node (lf 1812127763) (lf 117659019165736) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 12396644407632502292496) (lf 208915598639164)) (node (node (lf 14429708439) (lf 125358553464916) (lf 14429708439) (lf 14429708439)) (lf 12685107355) (lf 9150593986187843240136) (lf 3506473)) (node (lf 35736342749213) (lf 1441187619047702576) (lf 1585320401323032608) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (lf 106113677910173) (lf 55530236715013) (lf 1603340847951945764)) (node (node (lf 110512261243017) (lf 117658213859356) (lf 110512261243017) (lf 110512261243017)) (lf 876589) (lf 1925325) (lf 139104127590605)) (node (node (lf 46732801155093) (lf 138550545711156) (lf 46732801155093) (lf 46732801155093)) (lf 12953460881) (lf 14698602707) (lf 3350935)) (node (node (lf 50029859676187) (lf 15301697636) (lf 50029859676187) (lf 50029859676187)) (lf 95509714816837451367415836) (lf 53332555702301) (lf 3277117))) (node (node (node (lf 11074183301) (lf 3441021) (lf 11074183301) (lf 11074183301)) (lf 319523) (lf 8412670172895966150788) (lf 1071984270166769830)) (node (node (lf 1171471) (lf 117658348077086) (lf 1171471) (lf 1171471)) (lf 7315234853) (lf 14832771277) (lf 1071986469257216176)) (node (node (lf 99516339626117) (lf 14228676692) (lf 99516339626117) (lf 99516339626117)) (lf 12148056213) (lf 990909030104334484) (lf 3277079)) (node (lf 85837127663781805736280076) (lf 9298023808194401697964) (lf 139103322218653) (lf 3293509))) (node (node (node (lf 11208351879) (lf 125353990062096) (lf 11208351879) (lf 11208351879)) (lf 125906229436549) (lf 7896134315035445444742) (lf 128108608659625)) (node (node (lf 44533509398537) (lf 15033172003) (lf 44533509398537) (lf 44533509398537)) (lf 3288719375) (lf 1695943) (lf 25233924200)) (node (node (lf 10268893331) (lf 16913031292) (lf 10268893331) (lf 10268893331)) (lf 2039977) (lf 119311441666201) (lf 3178789)) (node (lf 10551681742394114621454) (lf 1564859) (lf 1843359) (lf 3211601))) (node (node (node (lf 40133852274697) (lf 123155503644696) (lf 40133852274697) (lf 40133852274697)) (lf 1384489) (lf 119311039013061) (lf 893035)) (node (node (lf 10403111059) (lf 11275165736) (lf 10403111059) (lf 10403111059)) (lf 35737416605737) (lf 15101206735) (lf 139105000063196)) (node (node (lf 18143619768341) (lf 136353669906516) (lf 18143619768341) (lf 18143619768341)) (lf 16845856923) (lf 190221686366234) (lf 3244331)) (node (lf 53328528793625) (lf 12953559217) (lf 1585320401323032608) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3309943) (lf 1089541) (lf 1089541)) (lf 88521223381137) (lf 117111747322053) (lf 1062977070778040516)) (node (node (lf 7379454317793767399556) (lf 10469859356) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 10994736881380318609442) (lf 1794243) (lf 16040911055)) (node (node (lf 46732801122309) (lf 116561118134336) (lf 46732801122309) (lf 46732801122309)) (lf 12148170899) (lf 1744981) (lf 3547567)) (node (node (lf 102815008792731) (lf 15435915366) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021045) (lf 105181121517887267174711324) (lf 3244351))) (node (node (node (lf 1543577607) (lf 3383707) (lf 1543577607) (lf 1543577607)) (lf 29139809902597) (lf 56630687899719) (lf 57731273498697)) (node (node (lf 9961593105863934074886) (lf 10604077086) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12685025453) (lf 15906480325) (lf 2056419)) (node (node (lf 6641530511650192507012) (lf 15033983072) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1564839) (lf 14564384967) (lf 3473689)) (node (lf 103914386186381) (lf 35738356146207) (lf 139103053652125) (lf 3408201))) (node (node (node (lf 13356032135) (lf 138548129792016) (lf 13356032135) (lf 13356032135)) (lf 1368103) (lf 44535120453641) (lf 136904835915977)) (node (node (lf 7674566190327676371080) (lf 16643981347) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702671) (lf 1695887) (lf 16980598971)) (node (node (lf 10268893319) (lf 125357748158536) (lf 10268893319) (lf 10268893319)) (lf 16711491737) (lf 123709622493337) (lf 3211559)) (node (lf 10805829783) (lf 1564831) (lf 1761487) (lf 3391829))) (node (node (node (lf 92918464454791) (lf 15771828248) (lf 92918464454791) (lf 92918464454791)) (lf 57727649128457) (lf 8560262138234951729288) (lf 2056427)) (node (node (lf 1220629) (lf 105565196386356) (lf 1220629) (lf 1220629)) (lf 11215841098488869093392) (lf 114912724066449) (lf 139104060407996)) (node (node (lf 1261021641035644936) (lf 126458199326806) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723839311931) (lf 1794203) (lf 3178801)) (node (lf 18143888220177) (lf 1597507) (lf 15101272225) (lf 3490145)))) (node (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (lf 123708011454621) (lf 117111478853765) (lf 1062977070777794724)) (node (node (lf 9887797121271134789636) (lf 10603487262) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1532079) (lf 6241787981) (lf 16040714415)) (node (node (lf 99516339626131) (lf 126456722931776) (lf 99516339626131) (lf 99516339626131)) (lf 33538661720085) (lf 186922681532436) (lf 3293453)) (node (node (lf 981886983952621714) (lf 16643981419) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557073053) (lf 139103053766869) (lf 3440961))) (node (node (node (lf 2617368583) (lf 9663963152) (lf 2617368583) (lf 2617368583)) (lf 55528894275589) (lf 118211393167559) (lf 57731273269289)) (node (node (lf 113810124972175) (lf 11274616867) (lf 113810124972175) (lf 113810124972175)) (lf 15906218149) (lf 15906480269) (lf 1859763)) (node (node (lf 17044108140563) (lf 15436636262) (lf 17044108140563) (lf 17044108140563)) (lf 1581237) (lf 123709622509781) (lf 3293467)) (node (lf 103914386137229) (lf 1432179320012783646) (lf 15101288663) (lf 3539273))) (node (node (node (lf 22541129293831) (lf 92369177608216) (lf 22541129293831) (lf 22541129293831)) (lf 11745435815) (lf 12101532526851584983048) (lf 15638241449)) (node (node (lf 7674638256168252833928) (lf 11274838056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 53331750412305) (lf 2072701)) (node (node (lf 118208171532435) (lf 136352864600136) (lf 118208171532435) (lf 118208171532435)) (lf 4094124059) (lf 136904298930377) (lf 3326247)) (node (lf 7010483411371519295630) (lf 35738356260897) (lf 1008926177661403294) (lf 3539285))) (node (node (node (lf 84122371432581) (lf 10469269532) (lf 84122371432581) (lf 84122371432581)) (lf 10920940892388331929608) (lf 630851) (lf 13429720636300764741676)) (node (node (lf 29139004465171) (lf 116560312827956) (lf 29139004465171) (lf 29139004465171)) (lf 12953460911) (lf 15101206729) (lf 3162371)) (node (node (lf 10805780629) (lf 138552827412566) (lf 10805780629) (lf 10805780629)) (lf 68723839311925) (lf 53332555817045) (lf 3326257)) (node (lf 53328528777233) (lf 1630403) (lf 1013430876934635680) (lf 3424613))))) (node (node (node (node (node (lf 1106053) (lf 3195245) (lf 1106053) (lf 1106053)) (lf 53330676293649) (lf 55530505183301) (lf 59930430971941)) (node (node (lf 92919001391241) (lf 13087506460) (lf 92919001391241) (lf 92919001391241)) (lf 11342749833) (lf 1695949) (lf 16980484301)) (node (node (lf 46731190542357) (lf 12080472116) (lf 46731190542357) (lf 46731190542357)) (lf 11879686289) (lf 14430150867) (lf 3260675)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (lf 68723570810925) (lf 68725987057749) (lf 3522869))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (lf 8264866511433774596240) (lf 125908377182341) (lf 1071984270166999238)) (node (node (lf 112710479093893) (lf 13087522846) (lf 112710479093893) (lf 112710479093893)) (lf 4094042157) (lf 5167947789) (lf 15638077617)) (node (node (lf 117108525703317) (lf 13422362691) (lf 117108525703317) (lf 117108525703317)) (lf 1387141674136010772) (lf 990910679573217476) (lf 3277077)) (node (lf 85835946946058649289785356) (lf 139100905971869) (lf 123709890928797) (lf 3178821))) (node (node (node (lf 10134560903) (lf 116557896908816) (lf 10134560903) (lf 10134560903)) (lf 125905424130181) (lf 127007083520135) (lf 15638257893)) (node (node (lf 927837191354310790) (lf 13422362659) (lf 927837191354310790) (lf 927837191354310790)) (lf 1433647) (lf 14027448519) (lf 843863)) (node (node (lf 47830836371463) (lf 16643981379) (lf 47830836371463) (lf 47830836371463)) (lf 1581209) (lf 136904298930391) (lf 3359007)) (node (lf 8117414155484147122316) (lf 106115691307167) (lf 15101255839) (lf 3293515))) (node (node (node (lf 40133852209157) (lf 109961363914776) (lf 40133852209157) (lf 40133852209157)) (lf 15503581351) (lf 110514274869385) (lf 15638012073)) (node (node (lf 10134659219) (lf 123156577386536) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 123709085573321) (lf 1711436585126035516)) (node (node (lf 14429642887) (lf 126458065109076) (lf 14429642887) (lf 14429642887)) (lf 16845873339) (lf 8265118743802991411352) (lf 3522857)) (node (lf 53328528793629) (lf 1441187619047702560) (lf 193520556802080) (lf 3244381)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (lf 123705863954589) (lf 55531042021381) (lf 1603338648727093284)) (node (node (lf 6198790635083801870468) (lf 123155772080156) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 483375) (lf 1695939) (lf 139104127590573)) (node (node (lf 29139004465157) (lf 12885450816) (lf 29139004465157) (lf 29139004465157)) (lf 7084346957107568115856) (lf 14430134419) (lf 3416479)) (node (node (lf 10404224882845128286226) (lf 15772450916) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115557187741) (lf 68725987057693) (lf 3309885))) (node (node (node (lf 13221666949) (lf 3473789) (lf 13221666949) (lf 13221666949)) (lf 1351717) (lf 1630279) (lf 1071983720075411622)) (node (node (lf 17043571204103) (lf 123155906297886) (lf 17043571204103) (lf 17043571204103)) (lf 7315365933) (lf 15906513101) (lf 130857723101360)) (node (node (lf 117108525670533) (lf 14362001475) (lf 117108525670533) (lf 117108525670533)) (lf 846776247694688404) (lf 990910679573102740) (lf 3375385)) (node (lf 85837127663781805736230924) (lf 9298023808194401632412) (lf 139103053717709) (lf 3342661))) (node (node (node (lf 13355835527) (lf 126453501706256) (lf 13355835527) (lf 13355835527)) (lf 810742502202318980) (lf 8486430125394151096454) (lf 16712016103)) (node (node (lf 82209907356971112272592904) (lf 15301640227) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 4228243495) (lf 16040714439) (lf 16712007896)) (node (node (lf 118207768879251) (lf 116561655005256) (lf 118207768879251) (lf 118207768879251)) (lf 2039961) (lf 136903762043033) (lf 3227941)) (node (lf 10551816850933027127318) (lf 12819325087) (lf 1794263) (lf 3260753))) (node (node (node (lf 40134926016521) (lf 125354526933016) (lf 40134926016521) (lf 40134926016521)) (lf 26940786663433) (lf 8560262142083443769540) (lf 1941739)) (node (node (lf 12013723795) (lf 15771959336) (lf 12013723795) (lf 12013723795)) (lf 26941055115281) (lf 14027448465) (lf 139105000063164)) (node (node (lf 18143619751945) (lf 138552693194836) (lf 18143619751945) (lf 18143619751945)) (lf 9224227824150620029082) (lf 1810651) (lf 3260715)) (node (lf 35736342749201) (lf 12953559201) (lf 15101305049) (lf 3375457)))) (node (node (node (node (lf 1409359877) (lf 3375481) (lf 1409359877) (lf 1409359877)) (lf 123705863938201) (lf 125907840344261) (lf 1062977070778040484)) (node (node (lf 15944059559941) (lf 15771861020) (lf 15944059559941) (lf 15944059559941)) (lf 1433773) (lf 1053962173398220994) (lf 16040911023)) (node (node (lf 83418980840616371454885892) (lf 117660629778496) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1532083) (lf 51132995510293) (lf 3383707)) (node (node (lf 120407194837147) (lf 15772467302) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021021) (lf 123709890978005) (lf 3277119))) (node (node (node (lf 2617319431) (lf 83572547584016) (lf 2617319431) (lf 2617319431)) (lf 55528894308389) (lf 47833655336967) (lf 57731273498665)) (node (node (lf 87420906365063) (lf 15771877406) (lf 87420906365063) (lf 87420906365063)) (lf 15906250925) (lf 13758931085) (lf 2056403)) (node (node (lf 7822230218758660702340) (lf 15301640259) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1564823) (lf 14564384919) (lf 3490073)) (node (lf 88521223348365) (lf 1432179870104240174) (lf 8265136760400524181660) (lf 3424585))) (node (node (node (lf 7305658333200028598407) (lf 85772107743256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628003282983) (lf 44535120437257) (lf 128108608430249)) (node (node (lf 7674638247921714299016) (lf 16912449571) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040468655) (lf 16040714383) (lf 2056411)) (node (node (lf 118207768879239) (lf 126457259802696) (lf 118207768879239) (lf 118207768879239)) (lf 1116998272785121432) (lf 136903762026697) (lf 3227943)) (node (lf 10671579287) (lf 12819226783) (lf 14430101663) (lf 3424597))) (node (node (node (lf 110510650499207) (lf 136349643374616) (lf 110510650499207) (lf 110510650499207)) (lf 10920688686960707141640) (lf 8560262142083443769480) (lf 1941613)) (node (node (lf 15944596496403) (lf 12080144436) (lf 15944596496403) (lf 15944596496403)) (lf 11215908654132681342992) (lf 15101206733) (lf 2056431)) (node (node (lf 1261025489527685128) (lf 14362173526) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 68723570860085) (lf 14698569883) (lf 3211569)) (node (lf 35736342732825) (lf 565315) (lf 15101206689) (lf 3514795)))) (node (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (lf 123705863905425) (lf 125907571875973) (lf 1892455)) (node (node (lf 86321394720901) (lf 92369580261406) (lf 86321394720901) (lf 86321394720901)) (lf 1925295) (lf 7315529805) (lf 16040911055)) (node (node (lf 117108525670547) (lf 12885778496) (lf 117108525670547) (lf 117108525670547)) (lf 169328817643556) (lf 1531274456545656852) (lf 3326221)) (node (node (lf 1286173) (lf 16644923512) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 121510733455517) (lf 3473729))) (node (node (node (lf 2617434119) (lf 92368640737296) (lf 2617434119) (lf 2617434119)) (lf 88253503491431971867082756) (lf 127007486189767) (lf 66527500738633)) (node (node (lf 113811198713999) (lf 12080021539) (lf 113811198713999) (lf 113811198713999)) (lf 12684992653) (lf 8707854109071898083468) (lf 1728691)) (node (node (lf 47830433718291) (lf 876611) (lf 47830433718291) (lf 47830433718291)) (lf 1482921) (lf 119311441764553) (lf 3391773)) (node (lf 6936696433977169445004) (lf 106115691405471) (lf 1843419) (lf 3162443))) (node (node (node (lf 22541666164743) (lf 98966247473176) (lf 22541666164743) (lf 22541666164743)) (lf 11342766215) (lf 12101532530700077023240) (lf 136904835899593)) (node (node (lf 1204243) (lf 13087604776) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 53331750395977) (lf 68726792364093)) (node (node (lf 14429642899) (lf 138551887888456) (lf 14429642899) (lf 14429642899)) (lf 4228341787) (lf 123709622395033) (lf 3408169)) (node (lf 1318945) (lf 35738356162593) (lf 1843297) (lf 3359063))) (node (node (node (lf 110510650499205) (lf 92369446043676) (lf 110510650499205) (lf 110510650499205)) (lf 10920940892388331913224) (lf 745549) (lf 13429788191944845393964)) (node (node (lf 46731190509587) (lf 117659824472116) (lf 46731190509587) (lf 46731190509587)) (lf 11879702673) (lf 123709085524113) (lf 3187075)) (node (node (lf 14563877013) (lf 125359358771296) (lf 14563877013) (lf 14563877013)) (lf 35738221912093) (lf 68725987057755) (lf 3391797)) (node (lf 53330676293661) (lf 1728707) (lf 15504023779) (lf 3457381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x269e399881d0fe5 0xf2415049a98bce 0x20ac3fd43c18782 0x1c5c3ef85328ff7) (w 0x26ae0bb87178e5e 0x1f7a4d6c10d0641 0x20ac41449af906a 0x1b844d9c7f11363)) (q (w 0x19e42c589b58bce 0x26e635e8628936f 0x14a4340802f0855 0x142436986ed0a4e) (w 0x7241b2819c9377 0x1adc29449bd8382 0x1bb24e0c6ed137f 0x4740df49c38da2))) (q (q (w 0x107429541bf8326 0x41419049c58266 0x27260a18532938f 0x24323acc80f0eb1) (w 0x1a0448149cb9386 0xf1c15049cd921a 0x155c47e43bf877e 0x24521e3c90b11f6)) (q (w 0x273e49189130aae 0x27462ad8563129d 0x27444ae855912d9 0x219c2ab886893a3) (w 0x254a4e9c9d110ee 0x25722b0c5630ac2 0x15862b089870abe 0x21dc433855d10d9)))) (q (q (q (w 0x20ac39f45618ac2 0x275636886f08e7f 0x261c45c82131245 0x1e0440e87408427) (w 0x2766415879a93af 0x1fba4edc39b13a9 0x20743c047ef906a 0x27762ec88a08f03)) (q (w 0x111402b49df91fe 0x278e34986fa93c3 0x1f524f2c6d1078a 0x27a63f889e79056) (w 0x18524f5c6810c29 0xd2c46d49ed8cc2 0xd1443049ef868e 0x1f7a4f7c9ef10ba))) (q (q (w 0x1fdc3fa47df8fde 0x1dfa4f8c7a10fdf 0x1dfc19149f393b2 0x27de221853a93eb) (w 0x1d044fcc81d0fad 0x149a3a0c1af0a3e 0x1b4437749fb882a 0x27fe319897e93fb)) (q (w 0x28063ce8781064d 0x4ac4454a0387c6 0x10542974a059102 0x282627e85fc940f) (w 0x1bd2505c0a90389 0x1c4c3a14a0d8d02 0x1dc43f687c68e27 0x4a3a1c295090a))))) (q (q (q (q (w 0xdc43784a0f888a 0x69e0d481a70af6 0x6a614a870d0ee5 0x1bc23b9c5070a51) (w 0x1a241504a11874e 0xa82509c3cd07a6 0xec41f44a158daa 0x1cae409872a942f)) (q (w 0x2814092812711f9 0x28162d98528824b 0x28662f589f107d1 0x286e1a0834b11b1) (w 0x1dfa50ec2b30541 0x25240094a1f9056 0x28861a588ec9293 0x288e2da86870de9))) (q (q (w 0x1f6c512c7f70f09 0x28a628e8323144f 0x28ae3ff88110fb1 0x14ba516c9e90bd9) (w 0x28be20a85b1023e 0x18b2518c6d11421 0xf341504a3384c2 0x28de4f983ea946b)) (q (w 0x1f6a516ca2d0a41 0x161c43c47db8fee 0x283e1fe8a0e9473 0x1e7451dc81d1035) (w 0x1dc63b88294947b 0x1aa251fc5ad1421 0x12cc24b4a41896a 0x290e2fe84cd0ade)))) (q (q (q (w 0x20b2453c8a70025 0x1b9419087818f02 0x4142c78389148b 0x292640e882c948f) (w 0xc9c525c7810dc9 0x293e2c786e4949b 0x612528c5b1140d 0x77c1f54a538112)) (q (w 0x19dc3564a5585ca 0xd3c1a1885e94af 0x296e1a7886894b3 0xf9c4ecc9d91051) (w 0x297e3c0831e94bb 0x29863b0881d0f39 0x1b02531c41b0c31 0x13cc23c4a658db6))) (q (q (w 0xc7a534c41514cf 0xe242c78a6b9496 0x29be0f9885894db 0x1fcc3dbc81d0f6d) (w 0x17ac539c45f14e3 0x29de16886b094eb 0x1db453cc8130e05 0xe941504a7b800a)) (q (w 0x1d8640e876094fb 0x29f253fc57b0a59 0x29e43e14395872a 0x1b8a53cc485000a) (w 0x20a43724a7d8cee 0x26cc37248298e1e 0x2a0605280d49367 0xe5e1cb83a90541)))))) (q (q (q (q (q (w 0x1c2a541c2370c1d 0xc54079470b8e1a 0x1c6441287be8e1b 0x1f5428c4719890a) (w 0xc5c3604a858e1e 0x2a2611b8278950f 0x146a545c6d30d81 0xc8a546c5890226)) (q (w 0x1f5c28c4a8f845e 0x1b94388c82d0e22 0x8dc321860e8faf 0x1c4620487109523) (w 0xf9a549c4690d61 0x179a54ac5e713e2 0x1a0c30a4a9793d2 0x77c1b883f29533))) (q (q (w 0x297652e86e49537 0x2a7619089f307cd 0x1aac263868b092d 0x1aa254fc3fd0d62) (w 0x26cc2f34aa18d16 0x2a82551c37d1367 0xa8429a856708d2 0x1b5c36c84970d9e)) (q (w 0xcd437d84cd0cea 0x2a8628a85df07fa 0x2a9635882b70d51 0x2a82553c7df0bcd) (w 0x2a86312862304ce 0x1b3c2ab84cd0899 0x2aa602a83fd12c2 0x2aa4555c5350d9d)))) (q (q (q (w 0x2ab62a086ce9553 0x2abe3548aa50d21 0x1aa2549ca930d9d 0x1b3c54982b708d2) (w 0x19d436c844d0542 0xff4549c6fb099a 0x1542988267066a 0xa82558c6250c46)) (q (w 0x2ac45544ab38db2 0x1b8a550c6231542 0x131c3584aa993b2 0x2ad60a189aa9563) (w 0x1ce23ddc7f70f75 0x2ade0bc87398e2a 0x220255cc4090a31 0x1f6c28d4abb820e))) (q (q (w 0x1b9455fc831157b 0x2b06086858706fa 0x1c0e38287030009 0x1e12382c37d1489) (w 0x2b0e1918abd957a 0x1a42562c9a902f1 0x2b1e35586b1095e 0x1b82564c64308b9)) (q (w 0xdc43724acb8cee 0x2b3e0358176959b 0x2b22532c50d14c9 0x10244814ac980e2) (w 0x136452b4ad191f6 0x2b4e2c3851894af 0x1d9a56ac4a50dc1 0x6540e247678e2a))))) (q (q (q (q (w 0x2b5e0868322838b 0xa5238ac7150f0d 0x29c42f64a7b94f6 0x2b6e201861895b3) (w 0x1db414a4add845e 0x2afe55f86e08edb 0x121256fc07108b9 0xe4c15047c38f86)) (q (w 0x29c422d4ae18746 0x1b545434ae38bda 0x2b9e02c817895cb 0x1cc2574c6810c2d) (w 0x2bb63bf8aeb9056 0x1aa2577c7fb0f69 0x20443dc4af1895a 0x2aee0868aba8f73))) (q (q (w 0x2bce038806d107d 0x220a57ac68f0c2d 0x1cc257bc20503f2 0x1bf40024af993ce) (w 0x2bac4fa46fd8dfe 0x27d611b81790dff 0x1f5428d4aeb821a 0x162428d47d58e1e)) (q (w 0x1d8e408876295f7 0x16242f34afd8e6a 0x2c060fc85e695ff 0x14ca581c3c50df5) (w 0xf544504b058276 0x2ace33a8ab2960f 0x2c2628d8af902e5 0x2b5a585caf90a35)))) (q (q (q (w 0x20a43cd4b0d8456 0x8dc30c891a961f 0x7b455a4b11845e 0x1cce40e87329627) (w 0x2c5e0b98b158f3a 0x245a58cc6d10df5 0x109c30c4b1b8692 0x2c7e0388176963b)) (q (w 0x9ea590c10902f1 0x362591c2370c86 0x1dfc1904b258146 0x2894190470f8e1e) (w 0x1f7c2f5477f8e6e 0x3e40b94a258a66 0x2ca618380d8964f 0x14b2595c4270a5d))) (q (q (w 0x1c45914b2d81ea 0x142c18c86c0965f 0x47c0c980f29663 0x2cd613088da9667) (w 0x17b259bc7850641 0x1f406a4b3993e2 0xe240898a449677 0xdb41b586c0967b)) (q (w 0x13843fa85ec86d7 0x27c59d47f58fee 0xd961b283ac9677 0xfaa062c2db0189) (w 0x5ac52c4b3f85e6 0x2a861a78aa09683 0x99c19a8aab1525 0x1894311805507fa))))))) (q (q (q (q (q (q (w 0x2a4e58b83ea8c47 0x2cf2555c5070a55 0x1e1c1914b178b26 0x12bc35547878f4a) (w 0xb6c0634b3d8d62 0x2d162c9851a9687 0x11c25a3c0bb01b5 0x6343a14b4989fe)) (q (w 0x1c0b44b4b8316 0x1a841504b4d8012 0x57c287853a969f 0x282e2d58a0a96a3) (w 0x25225a9c4090a39 0xe741504b5582be 0x209c3d44b57871e 0x2d6627e84788f53))) (q (q (w 0xc925adc5ff0c51 0x2d7608983258712 0x16a45afc4f10bf9 0x1ff640e87fc96c3) (w 0x200240ec66312b5 0x6404d4b638fee 0x2d763c18b5c8033 0xb8a5b2c8110ffd)) (q (w 0x1ffc5484b678176 0x8dc2048b5d1022 0x2046524881a8fff 0x70a40dc19506dd) (w 0x18ec4ab4a49832a 0x1a043774b5d8c8a 0x2dae37789a296d3 0x14aa50ec2d31439)))) (q (q (q (w 0x1ad437d4b6d8256 0x125b8c62f16df 0x191c315470b8e16 0x2dc06d4b738bfe) (w 0x28d61e98a3496eb 0x1b025bbc29d075d 0x1e943d1436786ce 0x2de628180dc8f47)) (q (w 0x1cda5bdcab30df5 0x105c30a4b6396c6 0xe441504b7d8d06 0x44c5a24b7f873e) (w 0x2e062ff8626968b 0x1d2a5c1c0270a55 0x28f41f4474b8f4a 0x1bb435a861a970b))) (q (q (w 0xa415d8250970f 0x2d0e0268b429713 0x1142062c04d0189 0xff4227445187fa) (w 0x18062008600889f 0x144a226c3fd0899 0xfec216451387fe 0x10a61fd8428885b)) (q (w 0x1a42215c3fb0855 0x19b433f46918cde 0x19f6336867c8cff 0x104a12dc22d04b5) (w 0xfe421d441387ee 0x8fe115823e8877 0x902208c3f70821 0x85459d42418456))))) (q (q (q (q (w 0x290e1fd8a429677 0x26ea54fc29b153d 0x1c2400249bb892a 0x1c0638080048e13) (w 0xa52002c7070009 0x1dac14a47078ed2 0xa563b782948ed3 0x12123b5c7bf0909)) (q (w 0x1f14242476f8f82 0x1f063e384848f7f 0x15b2242c7c90909 0x2054364456d8fca) (w 0x1d1e41a87468d93 0x1cda2b6c82b0ad9 0x1e943a247378fee 0x1c8e3d287228e8b))) (q (q (w 0x1d4a3c8c8250f21 0x20943834753904a 0x1dae412876a8e0f 0x1c023d2c827100d) (w 0x209c3b44701904e 0x1dbe413876e8ed3 0x1d5a3a7c8130e9d 0x204c3d547579026)) (q (w 0x1ec640987b08f57 0x1dea38dc80f0e35 0x203c3e7477b901e 0x1640780048f8b) (w 0x1efa14ac80f0529 0x1fb438e47bf901e 0x1ca63f687288e3b 0x1eb239ec7ed0e79)))) (q (q (q (w 0x1fb43e847ad8fda 0x1f263f687ea8f8f 0x1f02384c7ed0e11 0x1e6439047c18fda) (w 0x1d763cc875c8e43 0x1df238fc7990e3d 0x2514009477d8f32 0x123e24780128f33)) (q (w 0x4a1ffc3ff0025 0x231400943fb87f6 0x1f464a180128f9f 0x4a1fac3f50025) (w 0x100400943fd87fa 0x122624480128803 0x4a24ac4950025 0x24e400947e591be))) (q (q (w 0x1fb649480128fd7 0x4a3fbc92d0025 0x253400948079222 0x204e4988012901f) (w 0x4a40ac93d0025 0x24d4009482590ca 0x20ae47c8012904f 0x125a009c8870025)) (q (w 0x2c24b40118022 0x3e00784968017 0xc8a24bc48b1375 0x8dc3084835846e) (w 0x221e11b831e90cb 0x23161bd837d1135 0x237e322864112a9 0x23e632d841b08f1)))))) (q (q (q (q (q (w 0x287c443491189fa 0x3c00889489253 0x1832496c99f0016 0x5341fd49318ff6) (w 0x5344a4493582aa 0x13dc354493982aa 0x1724007493d8d06 0x28f41f349438b7e)) (q (w 0x253634986aa928b 0x18fc45449bb8ca6 0x18fc4a74b8b9162 0xe0c4404b8d92ca) (w 0x18fc4814b8f86fa 0x18fc4af4b9191f6 0x25c3a04b939326 0x194c4dc4097881e))) (q (q (w 0x100c30547418d26 0x2e5e1308628972b 0x19742ff8b998d26 0x1e0c5b2860c9737) (w 0x2e7e2d986f4973b 0x14b251bca37063d 0x2e240e44ba18806 0x5e457c85209747)) (q (w 0x2e962c4810715f3 0x5e256ccad908c1 0xadc50a4ba79616 0x29ea15bc6f50de2) (w 0x9e212bc25704b2 0xa8250ac22f04aa 0x5e2181c30305f6 0xc4c40d4ba98206)))) (q (q (q (w 0xfcc18186d51757 0x8b41158278975b 0x143c0ae80f2975f 0x57608e8193062a) (w 0xc560a580050e59 0x9f408580fb007e 0x2ebc39c817902ee 0x1d8c40f472d8ece)) (q (w 0x14625d8c6cd103f 0xa3c1dd4bb38afa 0x15f42f3428f8772 0xeee09e81728773) (w 0x1f543f84bb581f6 0x173c4964bb78bce 0x2eee58c84d31773 0x2ef607a822f065d))) (q (q (w 0x14743078bbf8622 0x1e325e0c3f7126e 0x1c9a5e1c38d052a 0x4841fd4bc5800a) (w 0x8e42084bc7888a 0x10aa5e4c60b0c1a 0x14fc25a832f0062 0x1bd4294852d0d72)) (q (w 0x141c2d981310de2 0x2f3609988069797 0x1bc25e7c1310a51 0x1b444fe8bbb0972) (w 0x27ee2d789fa97a3 0x2f4e2eb85d11259 0x201a5eac0f70e11 0x2f5e005800f0022))))) (q (q (q (q (w 0x2f66038840908c1 0x2f6e04f807f01b9 0x3725bac07716e9 0x27c03f800b09d6) (w 0x2f7e19e891a97bb 0x2f8602f814102ed 0x2f8e115860d119d 0x29fa5f2c1651145)) (q (w 0x110c4494a7f81ea 0x1b8c4d04be79112 0x1b0c4cd4be98cda 0x10aa5f6c44317d7) (w 0x72429684b70056 0x14fc2944bef8262 0x244c5f9c13117e3 0x10425fac5071106))) (q (q (w 0x2fde13f861100ca 0x2fe65ed8b751291 0x17542cf85b11259 0x4c4283853f0a52) (w 0x2d560b38b5497f7 0x27f25fec3f70a31 0xa4417b4bff8d12 0x3d40bc4c01851a)) (q (w 0x3016188832e9807 0x17c0bb803f04f5 0x1dda603c7670e72 0x302617b867f0f4a) (w 0x302e3b588050cfd 0x302a606c06504f5 0x1c1c3ba4c0b8cda 0x1f2a608c2f7181f)))) (q (q (q (w 0x30562718c138ed6 0x1eba60bc2a90cfd 0xfdc00e84110e16 0x2d9e1e88b669833) (w 0x2b2260dc01d02f1 0xe5260ec3f907ee 0x203a60fc67105ba 0x1212610c16702be)) (q (w 0x19b4370477d8efa 0x309615386e69847 0x1b92613c4091509 0x19e43704c2986ea) (w 0x2f165e281169857 0xcf4616c5d91145 0x30c60f68205185f 0x1b3441087ef0bce))) (q (q (w 0x19408581789867 0x306e0328c1a986b 0x5e40bb80e10e15 0x208a61bc2710472) (w 0x176445d4c398e72 0x30f634986b09877 0x9ea61fc7031011 0x30dc6064c4180e2)) (q (w 0x3036402880d0dfa 0x24944908395065d 0x27f2621c311067a 0x2f8461b4c458736) (w 0x120423f84e2986f 0x1a6c1e98b1888ff 0x310e621833d124a 0x24944908a1313f9)))))))) (q (q (q (q (q (q (q (w 0xc4419d833d0652 0xa543cb83b69427 0xd7e0e981cd06be 0x311e25184a90c21) (w 0x312607d80f70b29 0x1f0c3df87030fd2 0x30261548c089897 0x182a626c50717e1)) (q (w 0xefa627cbc90a2e 0x1ae437843bf8d12 0x6a44064c51865e 0x15f42c0811698a7) (w 0x26844ed891e98ab 0x306628b8c1898af 0x1bc25facbf51229 0xcf449286d10656))) (q (q (w 0xb340e94c439886 0x30e436642cd8596 0x8bc2bd8c429873 0x316e19e8bf498b3) (w 0x31762bd857d0b02 0x317e2c2858d18b5 0x19402f8c5d1896 0x15ec0bb817300e2)) (q (w 0x2bc12d827a98c3 0xd7c604875300d6 0xaa460b82cd100a 0x311c361860d185e) (w 0x1cd43fd87470ec6 0x15ec62b87310e5e 0x1eac3f38594815f 0x145c60c841101ee)))) (q (q (q (w 0xedc0c881ce86bf 0x1cec3bc82f70516 0x162407d87030f2a 0x313448941cf859a) (w 0x1d2c0e7833d122a 0x30bc1af860f1006 0x1ac07a847b0902 0x3184038806500be)) (q (w 0x315c057817702e6 0x2ec413d40af8af6 0x317462f8484839f 0x73c03880650e16) (w 0x2f8409e857b18ae 0x30fc60b41cf985e 0x1fec307860d1836 0x140406b42f78ebe))) (q (q (w 0x1ac19e88431226 0xbdc13d805900e2 0x73c260847b1686 0x284c12a82e517c2) (w 0x4f40e5857b1886 0x305a0e7c13b185e 0x194381860d1012 0x1fec3b18c4704f6)) (q (w 0x73c0a087310e6a 0x284c12a8c2f027a 0x2bc09d8c431712 0x30c462c857b04da) (w 0x276c46040af9866 0x276c48741cf91ae 0x15ec0e780af1296 0x110c31340af9866))))) (q (q (q (q (w 0xbde3498651039f 0x313a208c3d51175 0x1f343d487a5182e 0x141c29644c189c6) (w 0xcec60f8b188e77 0x1d4e1b883e70762 0x30ec3bcc31118a2 0x1de44d047958276)) (q (w 0x143938c55090a 0xc6c3ca8be1186e 0x8e411787a30af6 0x5e407080f50276) (w 0x208c39c827102ee 0x742002c2050d9a 0x1db41d983e706ba 0x1e541aecbe10e06))) (q (q (w 0x17ac0028483098a 0xbb41738c330af6 0x20843f7874b0f46 0x38407a8239045e) (w 0x1ce4138817702f2 0x2bc10286cd1046 0x1de624e85ea800b 0x1fbc1028c33000a)) (q (w 0x1605786cd1042 0x20843f784c10bd5 0x5cc40c87fb188e 0x208c39c817700e2) (w 0x1f2462444c18d9a 0x184460b880b181a 0x9bc260848106be 0x5dc0b9807100ca)))) (q (q (q (w 0x208c60387670e72 0x1b3440c87fb188e 0x1e9460b860c84df 0xd7e62384e30f9a) (w 0x1d54240c6c304b5 0x9ec0bc80e10e02 0xd7e1af85ea8983 0x1bc2308c35d0629)) (q (w 0xc4461d86d10ea6 0x17ac2628611027a 0x1304038835f0906 0x1ce43d182ed0af6) (w 0x20843f7874b0ece 0x20643fd8823180e 0xb9c137813b0d9a 0x183a137c20505e6))) (q (q (w 0x14137835f9836 0x208c39c82051866 0x2bc36688190ff6 0x1b4433b86ec800b) (w 0x9be46b8be3015f 0xfdc4a580af0c15 0x20643fd826f000a 0x16619857b0d9a)) (q (w 0x1b8a057c66d0c19 0x2fca137c67b054e 0x221449382a78a0e 0x2e82241cc1d1256) (w 0x183c260c5070262 0x184611588c910fa 0x33e06784e118b5 0x117a3a9c57b18b5)))))) (q (q (q (q (q (w 0x30043b5875309b6 0x1c6c3bd809d019e 0x1c9439380410076 0x5e40708117178a) (w 0x162c18d8c3102ee 0x208c39187390afe 0x120c40c87fb0c22 0x163c36688210f76)) (q (w 0x9c4152857b0b0e 0x99c570403b8472 0x22a462688aa813b 0x33e2bd85870bb2) (w 0x100c3b5873b12d1 0x33c22f8ac909b6 0x2f1439281410082 0x5e407a80e1022e))) (q (q (w 0x8e401d820502ee 0x15fc2c5831b04e2 0x1fec30888230e72 0x20843dd84831032) (w 0x15ec2c3858f0d9a 0x33e0708bc48077 0xd7438dc4c50bd5 0x8143858315090a)) (q (w 0x22ac153887a8e4b 0x4f4393c5d91152 0x1e8c2bf858b0e4a 0x120c3f7874b0e72) (w 0x163c30888210f76 0x1fec057857b0b0e 0x208c1028c071032 0x1c40bc47538d9a)))) (q (q (q (w 0xd7c06787530ef7 0x1eec24187390636 0x20643fd86111042 0x301c2bd85870b1e) (w 0x1d4e3668823040a 0x15ec2c3858f0e4d 0xdd41d983e68f2b 0x131626281cc8f53)) (q (w 0x1e543d487430bd6 0x1c40328bc501c6 0xc6c3a9817702e6 0x1ce43d1857f0b16) (w 0x1eec24187ef0e96 0x161c2c786111042 0x20643fd80af0af6 0x1b344118205180e))) (q (q (w 0x1401d82e705da 0x1c462d47539866 0xc6c06781790f2b 0x5da308c35f0c22) (w 0x30c460386110f2a 0x138423046118e72 0xec3a986108fcf 0x20843fd87bb0906)) (q (w 0x163c36688231032 0x30cc2bd80050b0e 0x12d433486b2800b 0x5421d842b0c3e) (w 0x1f0c02080cf0f62 0x178426d817702f2 0x1c4230845d09b2 0x1cec29f840312aa))))) (q (q (q (q (w 0x4c429487390f76 0x224441188210a0e 0x15fc2c786cd12ca 0x9b418d85870b16) (w 0x24dc467898d05ca 0x2f2a01dc57b000a 0x99c19d4611874e 0x111409087ea8ea7)) (q (w 0x14fc29d89c50a52 0x40c3924a138a0e 0x2554038817901c2 0x233c4c6813b1426) (w 0x2fc44aa4ba1926e 0x5dc0b9807101ea 0x136c3b54bcb8a0e 0x2554120845f0e9a))) (q (q (w 0x402f8041180e 0x2f2c09d8ba11426 0x184444885810b1a 0x1ce43a587bb0fde) (w 0x1b3441188210f46 0x263418d82e705da 0x18465ef857b126e 0x2f6c06d80b70fd5)) (q (w 0x5e445880590416 0x1d3606f80fb027a 0x17c6038bbd02f1 0x14043a64ba18e72) (w 0x3ec0bc807112aa 0x24dc467898d0e4a 0xd744584725986a 0x37406b820b015a)))) (q (q (q (w 0x255419785011712 0x16403880f501f6 0x2e84392817702e6 0x1ce43a587ef186a) (w 0x213441188210f46 0xbcc17382ed0d9a 0x233c4c682e504da 0xe9c2be8585126e)) (q (w 0xc444c985891122 0x264c308896517be 0x1bd41df8bac86bb 0x246c458884d074e) (w 0x8140f682031122 0x264c1ae81df03f2 0x144c7857b0076 0xd7600d827a8077))) (q (q (w 0x179a1dfc0fb0a35 0x1b3441086118fde 0x1faa3a6c2050e4b 0x2eb60058011001e) (w 0x2f7a5dec2a91849 0x16002803b0e9a 0x1e9c2f584db1791 0x20643fd87430e0e)) (q (w 0x1d9c5d788210fde 0x1e8c1f583e906b6 0x1c9a01dc6cd1046 0xed4167827d00e2) (w 0x1e8c1f487670076 0xfac1c086cd1046 0xee36688230f46 0x25a444a84c10c15))))))) (q (q (q (q (q (q (w 0x15fc2c786df0076 0x20643fd857b0b16 0x1b3441187a307d6 0x9e460384808077) (w 0x1e5c3b487590466 0xef43b38baf0f26 0x1e8c1f483eb06b6 0x1eba240c6cd1046)) (q (w 0x1c9e5fb825b0eba 0x1d7611c806504fd 0x15ec2c784830075 0xee36688210f76) (w 0x1c241c680f70775 0x3de38387710f12 0x311c36180710e4d 0x8cc157827904fe))) (q (q (w 0x1ce42408be101ee 0xd6c5d788190ff6 0x1d743d183eb07d2 0x3de36688230ece) (w 0x14fc07a877b12b1 0x8bc2018527180a 0x25a4057860b0a0e 0x11fc2f543bb8cda)) (q (w 0x12043bc85948903 0x1e343c787c50f92 0x1b440d34481871a 0x141c29f89f6834f) (w 0x6840d38c3a8e4f 0x1ac24081a50346 0xed4167827d00e2 0x1d143b3831b0512)))) (q (q (q (w 0xfa41ad88210fde 0x1b3441187a307d6 0xdfc629867e8343 0xfdc23e84830c16) (w 0xec1dd81a101ee 0x1fec39c857b0636 0x2ebc41087bb1032 0xfa41ad83710ece)) (q (w 0x1b3441187a307d6 0x8cc157860c8077 0x2ebc40c87fb1786 0x1b34411876706b6) (w 0xef207bc5890b0e 0x1e4437e8173027a 0xc443c485171742 0x19b4146838d0c16))) (q (q (w 0x1fec39c831b01ee 0xd6c1b88baf1032 0x1b3441187670eba 0x11ca07bc5890b0e) (w 0x266c5f685010ca2 0x100c4ea895f10aa 0x1ac37e80fb0a3a 0x1e2402c807100be)) (q (w 0xed41c6872d0d86 0xc6c5e080f70512 0x20643fd89e70af6 0xfa41ad8371175e) (w 0x1d9c3ae87a307d6 0x16242c386cd1046 0x33a01dc0050076 0x9f40bb8179007e))))) (q (q (q (q (w 0x120c3ca80f7975e 0x1ce43b387bb0eba 0x163c36688231042 0x5ca0d0c57b0636) (w 0x2f1c29d41a38e6e 0x14fc4e285290a4e 0x69648a89130a0e 0x2454489841d0e75)) (q (w 0x59c0af833d100e 0xa265e68914834f 0x69a157cc3902e5 0x6940b3815f0512) (w 0x69e5d8827c834b 0xa26366881f04fd 0xe9c0988c05045e 0xd6e49289151106))) (q (q (w 0xeee0bc8afd04fd 0x316c038833d06b5 0x11f63dd882086b7 0x100c240c6cd08c2) (w 0x3d4625873b09b6 0x15ec0bb8179007e 0x243c3ae827d1872 0x2ec4038891f1182)) (q (w 0x6842bd8915034a 0xd6c2c0858d067a 0xec2bd80050342 0x696349862c8343) (w 0x9fa1adca311249 0x220a241c179177e 0x16242c3857b06b6 0x1d7c3fd860e86b7)))) (q (q (q (w 0xec19e835a8e5b 0x8340ce403b8342 0xd6e17e82a08343 0x245403884c108c1) (w 0x8140fc8af717ea 0x141c098852c8983 0x1eec19e84c08ef3 0x1b342bd85e11042)) (q (w 0x2e8c60244c18076 0x36c16882b68f1b 0x58c03b850113c2 0x1e340968807016e) (w 0x2494489815d074e 0x2bdc49088a31086 0x80c0f6820503be 0x13042c38bd9067a))) (q (q (w 0x178436688210f76 0x1c94136857b0076 0x58e51e86cc8077 0x1d7407b42b787d6) (w 0x17860b2833a8983 0x120e39c87670905 0x2a123c8c92117ad 0x2a1440c449b8936)) (q (w 0x1aba3cac4090d9a 0xed41f447c5860e 0x1db4395814a8f93 0x1e8c1f48c29059e) (w 0x9f401f8c23175e 0x5dc0bc80e10ece 0x1c7c3e9414b8e72 0x1286250809b09c6)))))) (q (q (q (q (q (w 0x16e2271c66d0c15 0x2ffa38fc52b0966 0x7b461643a5874a 0xee19e803b040a) (w 0x1f4e05e84ef01b1 0x207e5e5813b1425 0x1fbc4f0c5870bcd 0x8143668821147b)) (q (w 0x1ce440f89651747 0x27544c986cd1046 0x2ebe10282b706e2 0x2efe09d82550675) (w 0x179a5e0c01107f9 0x25545d78bc78af6 0xadc1b8848300e2 0x1b3441188210fde))) (q (q (w 0xec48d8005040a 0x2f845da8a78800b 0x19f201dcc350772 0xb12241c7c11016) (w 0x1faa53cc0a30d12 0x2dd62808bdb16ea 0x11da002c33d0009 0x1fcc02385eb09b2)) (q (w 0x271429480e707f6 0x14fc50985270e66 0x29ea40fc507103e 0x1ea461a8be1176a) (w 0xbb417387a30e72 0x284c3fc85e69427 0xb9461e4a138b0e 0x2ebe179884d0a02)))) (q (q (q (w 0x237c31d898b1236 0x29ea5e4c6410c62 0x2f845da83b50702 0xfa41f587a9186a) (w 0x179c3fc87a30e72 0xb641ca4a7b8b0e 0x29ec4c989d51632 0x69434985d91162)) (q (w 0x24dc467898d131e 0x18c440f89651792 0x237c31d898b0886 0x207e00286411236) (w 0x2eba5e4c9a702ed 0x190431d898b0c62 0xec437d4baf91be 0x1fe43d183e91797))) (q (q (w 0x1a4c31386b50bce 0x246c40f857b175e 0x18ec4c584430c62 0xcf400288df0c82) (w 0x5741868b74903f 0x224448d88b1109a 0x7e410281ed0406 0x237c320881f03be)) (q (w 0x16043724005800a 0x203424282b7182e 0x3014067870b06e2 0x182c307822f0472) (w 0x118402084c309be 0x1454297840308ba 0x25dc49788cb0636 0x1eec40c89b10ff6))))) (q (q (q (q (w 0x190448b86cd1042 0xc5240fc0e101ea 0x137c22e803b0082 0x30d45ec840909b6) (w 0x38441087ef0f76 0x1ce4038817702f2 0xee32086cd1046 0x5e401d881f12c1)) (q (w 0x25442b5807102ee 0x24bc46585df02d6 0x1b34411873912ee 0xee00289730c82) (w 0x207e35d8b950a59 0x30125bac2710c19 0x2dd413d822f013a 0x19dc40f862904aa))) (q (q (w 0x25e432886930d5a 0x1404172888d0262 0x27648b82f31092 0x2745bac6c312e9) (w 0x20643fd88230ece 0x18a204ec6410d9a 0x25d412a86510d26 0x207c11786c304f2)) (q (w 0xadc1b886df180a 0x163c4468131013a 0x20643fd88230ece 0x27632089170d9a) (w 0x1a6c1f383b11631 0x25f44ea839506e2 0x208c3d18979013a 0x27632089170d9a)))) (q (q (q (w 0x179a40fc69b0729 0x1b3441087ef013a 0xbb43b8409d8c82 0x99c3144b9585ce) (w 0x2744b94baf8d2e 0x223201dc03b000a 0x161c2c4897d1462 0x25844b986410e4a)) (q (w 0x1fbc5e380050076 0x25cc32086cd1042 0x3c409403b800a 0x2764bc80110016) (w 0x245a01dc33d0075 0xec1028a31867a 0x8bc1af4005800a 0xc6c5d08c05178a))) (q (q (w 0x5e407087b50ff6 0xee3de873902ee 0x3404880c701ad 0x122c429820b033a) (w 0xa5c14c82b3090e 0x94421584d909c2 0x2e240188461038e 0x5ac3c68c050076)) (q (w 0x26444a388d504da 0x1c43bc84030622 0x141c294853f12ba 0x15ec2c788990262) (w 0x142c3896d12f6 0x17ac53884608077 0x30dc5df827a8533 0x1e74399876102ee))))))))) (q (q (q (q (q (q (q (q (w 0x176445c478d8f52 0xbb43a1878d14e3 0x12141e982c711aa 0x13023c6c947133a) (w 0xfac3ce87330ec2 0x1e3426d82988983 0x15fc2c583111246 0x257403887790806)) (q (w 0x4c428385290a7e 0x25ec2bd858f1132 0x2b84260858712da 0x2574038803b06e2) (w 0x141c09885290a7e 0x161c2c7896d1132 0x251c4cf831b0af6 0x14491897b1322))) (q (q (w 0x13061058bf88077 0x25b450988b902ba 0x267446a850117f6 0xbcc42982e5128e) (w 0x306c07081168f1b 0x2f6456c817702f2 0x67c3c6895d00e2 0x1edc3fc87390636)) (q (w 0x30a45ca87290fe6 0x26742f687f11362 0x27643d44ad991aa 0x1e5c1de49d99852) (w 0x2e8658783ea877b 0x63e070818f0ad9 0x284c08b823906bd 0x5e43e080e1031e)))) (q (q (q (w 0x30ac03884db02ee 0x22643c68ad912ba 0x1ca439e89b30706 0x267446a831b172a) (w 0x1fe439c897b128e 0x1fc44d88c290ff6 0x45e00289910bce 0x2fec4b68a7b14e1)) (q (w 0x25ec4a3899d11aa 0x1e8c1f583831132 0x3da0c7c5e70ff2 0x2574038814b14f6) (w 0x1d741c18381031e 0x1d9c4d8811707d6 0x1fe43f887a30e72 0x267446a831b0bce))) (q (q (w 0xec0028991128e 0x226201dc0051246 0x161c2c7896d054e 0xe0c44c40f78af6) (w 0x45e07b89b30f1a 0xe0c4b68bfb1131 0x22e408b83eb14f6 0x251c4ce88d50bb2)) (q (w 0x3dc2f387f90f46 0x2644321895d1246 0xee002897b0076 0x3de22281670a75) (w 0x24b4279841508e1 0x175429d85cf008e 0x17b208bc4450a0e 0x207c5e8414b94e6))))) (q (q (q (q (w 0x267c1d28a351632 0x300c39d418f934a 0xa643fc84030e72 0x63c4bd42998bd6) (w 0xf9a01dc0050076 0x5e20c7c7330f3a 0xcf401d435f962a 0xbf41e08b7a8077)) (q (w 0x1124317456d860a 0x1d76206845c8e53 0x1e3632886931679 0x146240fc6930ada) (w 0x279c4d886e10c0a 0x29ce34a892c9427 0x24b253dc00d018d 0x248a56cc4e909e6))) (q (q (w 0x1401d8205067a 0x14ac259842a800b 0x82c06a403b8a52 0x124405e84ef0b72) (w 0x2dee36886c0962b 0x1c0a5b1cb6302f1 0x2efe5f08bb5186a 0x12cc5e6c00b0855)) (q (w 0x29725e8c5290a56 0xf9a52ec58f0706 0x29841f14aa99552 0x2f7e2ec88aa97af) (w 0x2f8628385410a51 0x22c25f1c5d91151 0x27c42f34bed8bb2 0x2fce2ec88a497e3)))) (q (q (q (w 0x9f457ecafd02ed 0x2ede2c38bb697eb 0x26ca5fbc58f0bcd 0xc141ad4bf98b0e) (w 0xd6e1d283c0860b 0x17aa002c3430009 0x14ea4d3c179134e 0x11145e04bfb8896)) (q (w 0x141c4e24bc1887a 0x13d420c847897ff 0x19cc3004c0180fe 0x11dc013846e8c03) (w 0x10b6216846e9807 0xff4603c1210a55 0x2ffc283844508ca 0x3026023847088cb))) (q (q (w 0x2aba606c6630d9d 0x2940e44c178d32 0x306e34d86fa9833 0x307634385af1385) (w 0x307e2c783831365 0x2ee17f80bb01b1 0xf5e34d83d70df5 0x10ea612c5570d9d)) (q (w 0x1df417a4c2f8f66 0x1f9e03687e68efb 0x1f22618c4db0bd5 0x19e430547c985d6) (w 0x12d42154407880e 0x30ae4d88c2a8cf3 0x362607cc0f05e9 0x1ab2010c0db0042)))))) (q (q (q (q (q (w 0xfaa619c6530d26 0x9840d24c3785e2 0x8fa61fc6670886 0x19443134c43855a) (w 0x194c5cc4c478d26 0x28ec50986cc9733 0x18a2509c7f10fe6 0x1b8a624c6270c46)) (q (w 0x14e42264c4b86fa 0x672627c053099a 0x1fbc4104c5381da 0x80c27085ea98ab) (w 0x2bfe0ff8afe98af 0x14ba62cc4cd08a1 0x1a043764c5b8b4a 0x1f5e20487d698bb))) (q (q (w 0x15b228fc7db0a3d 0x102422e4c5f8d26 0x318e025844e98c3 0x26ca632c6830d65) (w 0x1bd2633c58f0712 0x279c5a24c698d12 0xb74312826a968b 0x1c6404d4c6b80aa)) (q (w 0x1c6603c83fe8137 0x14ec636c4cd089d 0x23aa638c50f18df 0x189a639c8e10c72) (w 0x1e9c2094c758d26 0x28c06e46fd8dfa 0x1a1412586168f4f 0x189c550862898ef)))) (q (q (q (w 0x31e60f985ea9543 0x185263dc5ff0c2d 0x14ea63ec6490bfe 0x13643574c7f8a0e) (w 0x19242ff8aa09903 0x32163a787c29907 0x141c2934c87847e 0x154420d85269913)) (q (w 0x323629e87729917 0x1bd2647c2d104d5 0x13f43594c918b4a 0x32560b38c7e9927) (w 0x70264bc4090a41 0xfaa0eac1d503ae 0x32661c081d7977a 0x1e1264dc5ff0d81))) (q (q (w 0x327619081a38346 0x327e293802f0a51 0x2ff25d2c1f91749 0x4140b94ca18b0e) (w 0x329610281729947 0x329e08385890a41 0x2cda654c5631819 0x1b14497451f8a3e)) (q (w 0x4bc20e852e9957 0x24dc20d8926995b 0x1a7c21f8626995f 0x32ce320860e9963) (w 0x117265ac0a71379 0x2c1fa4cb788fa 0x44c1904cb98022 0xfe4322845c9977))))) (q (q (q (q (w 0x8dc65943f987ee 0xaf41274cb387ee 0x32fe1d086f4997b 0x1b32660c3a10de1) (w 0x19141fc8cc388fa 0x14aa662c07107f3 0x1b0c49d4cc78836 0x10b6601842c9993)) (q (w 0x1b44665c39f0ddd 0x1b4451f4ccd8d1e 0x333e34386ec947f 0x200a668c6d107ad) (w 0x133429d4cd38e2a 0xc844eb81aa99ab 0x14a4259852a93af 0x1c7e38f852899af))) (q (q (w 0x29aa66cccd3063d 0xc0459e4a6b86fa 0x33760f985e699b7 0x183a66fc2f307d1) (w 0x1b3a670c2370c6e 0x168c2974ce38c9e 0x339e32c86ce99cb 0x1b3a674ca230851)) (q (w 0x14429d4ceb8a8e 0x33be27b85fc99db 0x33c61fb810d0a39 0x320a679c6931891) (w 0xca430b4cf58d26 0x316c30986ce99ef 0x1b40bb46139382 0x316e1bd83209383)))) (q (q (q (w 0x27ea67cc77505e9 0x11e267dc5070a7e 0x111c23a4cfd89d2 0x34060fb83e699ff) (w 0x340e095841b0a5d 0x32e2682c50b0a51 0x1aba65cc941001e 0x142c6634d0785a6)) (q (w 0x342e2e48cb89a13 0x149c686c6b70dd9 0x18b2687c4ab095e 0xdf418f4d118886) (w 0x345628789f69a27 0x13ec68bc0a501b9 0x1b441d38b689a33 0x347627486b09a37))) (q (q (w 0x230e49f88c3181d 0x13a432d841b08dd 0x9b43344c0f887a 0x347e0ff83e68cd3) (w 0x340a690c0790309 0x150c3b94d038ab2 0x106c64447738256 0x17542e78cb89913)) (q (w 0x349635d86149a47 0x24ec2ff8a991a45 0x348e1a789470d86 0xfe61a583f911b9) (w 0x1852661ccc308b9 0x1aec65ec619197a 0xd3c36289469a4f 0x3422691cd23125e))))))) (q (q (q (q (q (q (w 0x19646914d098236 0x348c3238cc89a53 0x3172664cd29128e 0x32844a58d238da2) (w 0x34a640c86cc9943 0x19046598d2b8ff6 0xd2c47b894711ba 0x24dc696c341069e)) (q (w 0x24ba664ccc91a5f 0x34c649986c50b8a 0xdf4659823719b1 0x16942934cb391ba) (w 0x34ce2d289c299b3 0x251a69ac9291a51 0xd2c48788f71966 0x32ce1a38341069e))) (q (q (w 0xc8269bc5431955 0xd0447b837d01ea 0x191436688230e2a 0x106c493834b11ba) (w 0x243c6648cb3126e 0x34e61a78947068e 0x8544998c671109 0x61269dc1df043e)) (q (w 0x211469d80591a72 0xd2c46e83f900de 0x32cc49b841b124e 0x23dc1a789471992) (w 0xd3c4a38d370682 0x12d42df8d0a87f3 0x252c66485a51386 0x173c655484587f2)))) (q (q (q (w 0x1bb426984b51972 0x252c3688cc90df6 0x182c49b4cb387f2 0xdc437986770d1e) (w 0xf5445281f307ce 0x250465983b1146a 0x1fec41187a307ee 0x1b3442289331032)) (q (w 0x1bce1fc894b0da2 0x16cc44281ff0bcd 0x20843f786f30af6 0x252c36688451266) (w 0xd1c48743f987f2 0xd3c4a343f987f2 0x191465743f987f2 0xd2c4a388dd0c82))) (q (q (w 0xfe666483f9069e 0xfe449a84271a5d 0x34c44a343f99992 0x1d5c12d46f3869e) (w 0x14642bd8ca0908b 0x1b3440c89e707ee 0x24ac379834f128e 0xfe6696893707f2)) (q (w 0xfd2379c2bb049d 0x110c5b98b5104d2 0x249c20f863b1276 0xfe432089370c8a) (w 0xd3c4a3834b11ba 0x66407948859992 0x221465541998a22 0x32aa442c34f128e))))) (q (q (q (q (w 0x191449388850a9a 0xd2c4a388dd07f2 0x1a1430b43f9869e 0x22961ea833a910b) (w 0x24d61fc8cc510c5 0x11c2650c37d07cd 0x1b1c4c54cab80fe 0x13b460b4caf92e6)) (q (w 0x443fb4c17890e 0x32ce4b5800f0016 0x2b841e7c3cf1755 0xc1c17f82a11566) (w 0x16ac05281c09757 0x1a5c17c86aa9973 0x1142662c6f5072e 0x11bc23c84cf0096))) (q (q (w 0x2a340f38a969993 0x154c3674a978b12 0x26d62c389b49a17 0xae4696c031049d) (w 0x1ad430b8d2f8c2a 0x34c63408a0d0dda 0x34de10381f31075 0x1c2a537c20514dd)) (q (w 0x2a1269cc101022a 0x444124a858b0e 0x34ee43a800b001e 0xa8269eca351631) (w 0x1bc437682c106c2 0x328e0f08ca29a7f 0x17aa6a0c389149d 0x1b9a6a1c4e103e2)))) (q (q (q (w 0x287c1c3831f055a 0xa741d64d459362 0x8ac68943ad852e 0x63e0c781729a27) (w 0x351e03884351625 0x6de06d81b701ad 0x31026a4c1590a75 0x2342620c22b045a)) (q (w 0x11945a84d4b8d86 0x2ec462044658a7e 0x119407b87ce9763 0x2ec428388c70a7e) (w 0xd0442d86c51196 0x2354318833f117a 0x2ffa232c8c90686 0x1b1446a4bff8a7e))) (q (q (w 0x2ffc4658d4d8686 0x216a232c4651192 0x119446383411762 0x2354318833f117a) (w 0x19446a544658686 0x183a6a7c34311aa 0x354e1158d518812 0x354c46786471a95)) (q (w 0x231c36688190ff6 0xd0c46a86311a9e 0x7941f3446588ca 0x2d6e1338b5a9a9f) (w 0x110c5b94d558d2e 0x355e5d888c696e7 0x17fc36282f71195 0x18ec4688641119e)))))) (q (q (q (q (q (w 0xcfc45e8645118e 0xbda6acc34311aa 0x23546a58d5b8bfe 0x151423c4d5d8686) (w 0x183c466840309fe 0x232c6ae88cf000a 0x1ac463883d1a9a 0x1641a0885b1762)) (q (w 0x20643b387fb04f6 0x8ac11686cd1046 0x22f4232834311aa 0x5e2116cd59067e) (w 0x1a1c4fe446580d6 0x3c00887ce907b 0x1a4c58c47cf8016 0x35662ff81ce9a9b))) (q (q (w 0x146a6aec4b50851 0x13842f64d5f8b0e 0x7d60fa81789ac3 0x358e1168d13117d) (w 0x179a6b2c41b0a59 0x1a6468e4d6783da 0x35a610c83f29a3b 0x1b3a6b5c5571819)) (q (w 0x157c5044d6d8aba 0x231c6a988ce9413 0x28ae5158ab89adf 0xdec37885b310f9) (w 0x149463e4d7186e2 0x35d635b852c9ae7 0x35c61168d71117d 0x23026bbc69b16fd)))) (q (q (q (w 0x1b446b88d79868e 0x35ee26485fc9ae3 0x35f627e85510bf9 0x2c6240dc3171035) (w 0xd2446a4d7f878a 0x1c44634d818d8a 0x7ac21784691356 0x22740d28aa50286)) (q (w 0x1bec1ea8335146a 0x1a4c3678c490d6a 0x1b1c46888d30c9e 0xd3445e8d811182) (w 0x1b1446a834f10b6 0x33ce3278cf29893 0x17f26a9c6431aa5 0x1dea52acc9314aa))) (q (q (w 0x216c463810d040a 0x151c2a7854b119a 0x8b445f8c491196 0x19643318d6e9927) (w 0x1cdc64986cf0c62 0x22f43c1878516ca 0xd3c42d4c93869a 0x22fc6498b0d1adf)) (q (w 0x31046b74b0d845a 0x21f2620c7830ec6 0x235c1bd80f5140a 0x3104689831f0646) (w 0x2ab43188663118e 0x141c11688bf0456 0x232c58688c90a82 0xd3445e422b9892))))) (q (q (q (q (w 0xd24460422b8456 0x161c522422b8456 0x1f3e46987ce845b 0x1f3a43ec14f1a29) (w 0xf4c2ea8d3f095a 0x353469e85cf154a 0x1b0c46886d10d26 0x232c11588d511a6)) (q (w 0xc421447cf9892 0x231c61f88bc917f 0x3124465863f0c82 0x1aca469c22b11aa) (w 0x352a586c68709ee 0x15344fb4c418d26 0x19446ab88bc93ef 0x235436188d10ca6))) (q (q (w 0x324e3e786310456 0xf9c6a98d711191 0x208c40c87a30ff6 0x231c46081f30d9a) (w 0xec41e288bd119e 0x191c32888cd113a 0x17142ec8d4d0ca6 0x312446586c311a2)) (q (w 0x1f3c318822b11aa 0x288a3e7cc9310b6 0x1a6c58c489d8742 0x1f3e3e788d69193) (w 0x356c45e8645118d 0x234446988cf1736 0x312446586cd0d86 0x287c40c822b11aa)))) (q (q (q (w 0x35e43e7c7cf1ac6 0x235462086fa919b 0x19145d848cf8456 0xbdc5cc88c7117a) (w 0x312446586c311a2 0x233c35a822b11aa 0x2304466885b078a 0xfe4431422b8f9e)) (q (w 0x32223e7ccf107f3 0x1564684485b8a7e 0x21f62a6887c90c7 0x343a45ec5511221) (w 0x86c65c48c1895a 0x232e29f8c0e918f 0x30aa24bc59d092d 0x3463848cd8b22))) (q (q (w 0x1f260f787c8919f 0x2f62468c493182d 0x7fc52e48d38c86 0x45e29f811691ab) (w 0x2c5204bc111012d 0x194c6624111890e 0x24c003809491af 0x256246881e8127)) (q (w 0x34c224dc49d0935 0x19044c5481f8cb2 0x22c42949118c76 0x16142424a5d91e2) (w 0x40c5ea4b158afa 0x2d746394bb18456 0x8f611e832297ab 0x2f6612c805f04f5)))))))) (q (q (q (q (q (q (q (w 0x1aca37ec22b0df9 0xc9a607c689060e 0xdc428d8c17944e 0x30ae37686ef0af6) (w 0x724004820f0339 0x9465c48251038e 0x2e2636985a11421 0x17f2620c4b50de9)) (q (w 0x12cc45f44ff89fe 0x2c52638c6171893 0x8ac55c851d1a72 0x3226669860e98e7) (w 0x1b1c4cc4c938646 0x2eb2662c6c51973 0x16642d48bad931e 0x1a1c2df8bac99e3))) (q (q (w 0x1b442e48cf10dda 0x33c63288474975b 0x4e600680070271 0x1462231c4630a51) (w 0x2b5428c4d098b06 0x2b564d889e70b22 0x266a687c6c71125 0x34564be8d138d8e)) (q (w 0x261a3efc7df0a65 0x352e4b88d318d8a 0x21ea6a9c6c512e1 0x20e20fec83b03fa) (w 0x7f60fe81e703e2 0x18bc41cc671169d 0x355e29e8cd8969f 0x32aa61bc201186d)))) (q (q (q (w 0x1aec2964cab883a 0x50c0f581769ac7 0x17ac24e85e69adf 0x2d2e1158b4a9ae3) (w 0x1c0212bc22b04ad 0x8ac38547018456 0x1c0e11587028e17 0x1dc2384c22b0e11)) (q (w 0x8ac0d447718456 0x1db6115876c8353 0x1da2383c22b0e0d 0x8ac14a47698456) (w 0xc561158314852b 0x2e523a1c22b0e85 0x8ac6084b958456 0x2f0e1158bc29823))) (q (q (w 0x2f125dfc22b177d 0x8ac0674bc58456 0x8ae1158d38819f 0x23aa69cc4db0e85) (w 0x150c4bd4d798d86 0x156c4354d8190ee 0x21a26c0cd810a82 0x25226c1c9610a9e)) (q (w 0x1fa26c2c1190246 0x192c6ac47bf8f7e 0x356638487708fd3 0xbc660a82f10e85) (w 0x360e3658d811b05 0x361e4b9823711c9 0xb4014819d038d 0xacc3564d898012))))) (q (q (q (q (w 0x3c4134d8b857a 0x36364c280110016 0x363e34384f30d51 0x34ea6c8c70b0909) (w 0x116a6c9c5b50b42 0x2fda6cac4db0862 0x134c69d4bf783fe 0x276c25c8b190ade)) (q (w 0x21d41ad839b13fa 0xe6e2e48d3a86b7 0x31024edc6810d65 0x1b4c2db4c418966) (w 0x2c626cbc6ef0dea 0x4144454d779aee 0xa741d54d99821a 0x112c315429d852e))) (q (q (w 0x15345294d9b84c6 0x32ee1bd8cba94a7 0x14ba6cec58719b9 0x367e20e81290ab2) (w 0x1074297802308e1 0x1e1e3c388229b43 0x73c6d1c6c512f1 0x161c37a89a2839f)) (q (w 0x18a26d2c66f0af6 0x8dc13f4da78c8e 0x18a402a86269b53 0x265a6d5c6730ce2) (w 0x7a40bb4dad8d86 0x36c608681749b5f 0xc9a6d9c6c3133d 0x88c2fe4db5846e)))) (q (q (q (w 0xcec2178b049b6f 0x73c4ad4b058c5e 0x19c433a86fa9b73 0x34b430a4dbb878a) (w 0x19bc14d8dbd8c2e 0x140c3544dbf8ce6 0x19c455089851b83 0x37026e1c6730cde)) (q (w 0xc3c6e0c66f0ce2 0x37166dd829f0536 0x73c24985350899 0x267c33986711b56) (w 0xa7c14d830f1b86 0x19c431341cf9b76 0x1b144cf4dc78ce6 0x4641fe4dc99b86))) (q (q (w 0x372e10a81850246 0xec46a683831345 0x225c0ff83e907d6 0x1c443a81591b96) (w 0x1e8c3b3827d00b2 0x256c32286cd1046 0x9546e489790886 0x371c0e786291b56)) (q (w 0x370c4cf8dc5130a 0x248417286730ce2 0x36ec14d830f11de 0x2e1436641cf853e) (w 0x26141d881ff170b 0x19c433a85c50df6 0x193c4cf863105ca 0x36ae6dd8921039e)))))) (q (q (q (q (q (w 0xa2648482370511 0x225c6e580590682 0x23bc17281591b56 0x191c4c78631061e) (w 0xa7c14d864f133e 0x370e22581cf1b76 0x263c17280050511 0xa242e289848513)) (q (w 0x23bc6e1887500e2 0x191c328895b0c62 0x14c40e7864f133e 0x25ac2048ac89b87) (w 0x37162a4853d10ea 0x268a144c0710511 0x36944848897074e 0x146463980ff0b0e))) (q (q (w 0x136c242870b0a3a 0x2ecc031806909be 0x25ac204845d08b6 0x261414488750a86) (w 0x20844f387bb1b8a 0x10bc6e186cd1032 0x18c447789410cd6 0x191c4c7865112b6)) (q (w 0x14c40e7864f133e 0x8dc1a0890880d3 0x21d4411876704f2 0x263c17282890d9a) (w 0x2d0c59d40ff8a62 0x36ac2e38799112e 0xc3c249854916a2 0x3fc4c282690d4e)))) (q (q (q (w 0x19c4034862f04aa 0x256c327899f0ce6 0x36ec14d86470ca2 0x23bc0e78631053e) (w 0x21d403881a681ff 0x1a4317825501fe 0x23bc17286730ce2 0x267c328895b0c62)) (q (w 0x267c6d181cf0c9e 0x2e5a034c1cf0c9e 0x355a07fc6730ce2 0x141c64f41a78a0e) (w 0x194c07f41cf8b4a 0x3fe6d6806980d2 0xa2607f834d133d 0x6a22e3c6c712f1))) (q (q (w 0x11da335c37306f2 0x287c18f46a78112 0x225e11b8a368f33 0x1a9a4a0c3810e85) (w 0x102454146a78a9a 0x21d41028a1892d7 0x1aa41d884d9069e 0x261407f899f0df6)) (q (w 0xa6c144830f1b82 0x19bc14f86710cea 0xa266dd892105ca 0x9fc11b83431211) (w 0x263c172879d0ec2 0xb9410283e900e2 0xa6e1d88dbb1242 0xa6c14fc34f10e9))))) (q (q (q (q (w 0x19c433a86590df6 0xfa214dc2890c62 0xa6c6d949a3840a 0x36ca14dc069132e) (w 0x1a44cb829b103a 0x19944cf429b8512 0xa2414d88ef01fe 0xa262c186e081ff)) (q (w 0xa6e33886751795 0x31722e3c5c50b8d 0x171c4c24a198b4a 0x1a6034899701fe) (w 0x2daa07fc07104fd 0x19bc33a837106fa 0x14ec63181848b8f 0x2dae51d86cc9507))) (q (q (w 0xfaa5cbc05519d9 0x19c43554bb3863a 0xc9a5e5c0690cde 0x2af41904ced845e) (w 0x368e086870e9aaf 0x36963058aef08b5 0xf9a6d5cbf107d5 0x143d189090b8e)) (q (w 0x29d42f584350ff2 0x19641d88631040a 0x1abc26c864f132e 0xf1449080690cde) (w 0x1c433886750df6 0x2f2c33288ef103a 0x80421a8ab49b5b 0x17344288979116e)))) (q (q (q (w 0x36b44c285030b8a 0x19bc357881d00e2 0x265c33288ef00d2 0x1bec1e289210c9e) (w 0xa7c33886751796 0xfac530827e853f 0x2076027844e8ceb 0x171422f843512f1)) (q (w 0x1234428850500da 0x12364ad84d90926 0x2482249c3710641 0x310c30545059b76) (w 0x3e46c848b78c1e 0x25e614f8db292b7 0x3562530c37d110d 0x19ec6434ab584de))) (q (q (w 0x310e2048d089797 0x2e52643c7071009 0x2e541f54d098e12 0x8cc176827e9ab3) (w 0x304e60984e48467 0x142c18c815b1665 0x261428188509667 0x265a6c8c2050402)) (q (w 0xa6c1f4497992f2 0x3644281885105e6 0x1a433786710d5e 0x261214dc8230f46) (w 0x1fbc14d88518bd6 0xa7c4cf86cd1042 0x364426c86ab0c62 0x1a433786710d5e))))))) (q (q (q (q (q (q (w 0x1eec281848c8537 0xa7c4cf86cd1042 0x194c4cb86670c62 0x1aac357829b11de) (w 0x2144337867100d2 0x364436688210fde 0x1aac357863109b2 0x1414034866f0ce2)) (q (w 0x1a614f899f10ea 0x137c23084a30bd9 0x18438087768537 0x1182246c2f500ce) (w 0x514385450580e2 0xddc371466f827e 0x21d61028ca090a3 0x17b24c2c58f1601))) (q (q (w 0x9c2974b018b0a 0x2cae0978b2a9943 0x1b326c8c5030d5d 0xd040344945928a) (w 0x25e43238dbe9b5b 0x1c5418f8237131e 0x36b448486cd1046 0x25e6477829f133e)) (q (w 0x25e4034c34b00d1 0x263e29c862e92f3 0x2a42484cdad1211 0x36ce3fd8dad8812) (w 0x248448485c712f1 0x1f2426e87428b8f 0x248620585209213 0x309a2e3cdbb0b8d)))) (q (q (q (w 0x81c66f49798b0e 0x36fe38a8cba9b77 0x265a6e0c9e71519 0x23bc31d86451b72) (w 0x171c31886730ce2 0x1a6034829f133e 0x5d214fc1150e05 0x228a2e3c05f028a)) (q (w 0x96a338c9190b9a 0x19ce13d827f0592 0x23be3368c4b123d 0x265e11b837b064d) (w 0x8ee1bc823b064d 0x21b442b8a3f10f1 0x1734454499f90be 0x194427e846e947f))) (q (q (w 0x370e328846e9b73 0x1db26e2c3750dc5 0x1af419d4845908a 0x217c1ad88789b8f) (w 0x3726134862a86b7 0x9fa1aec01706b9 0x21e26e6c0170036 0x19440d24dcf8682)) (q (w 0x374e3aa86729ba3 0xc9a6eac2e90ed9 0x11ba6ebc23106f2 0x37662af84fd0cb6) (w 0x191c6edc6931701 0x25fc2e688b09bbb 0x378610b8a089bbf 0x28d269ec0691a79))))) (q (q (q (q (w 0x160c3e14a3580d2 0x28d419d45838b22 0xbbe1778dd49bc7 0x1db26eac377063d) (w 0x13926f2c3b3076a 0xe841f947c78f8e 0x37a6691890c9bcf 0x28341b88ced170d)) (q (w 0xa43794b878d02 0x8c41c283268de7 0x33b6252867c870b 0x1a4c6d34deb8dce) (w 0x18c22e4da78bfe 0xd044364ded886e 0x37c61a088609bdf 0x24126f9c6470c29))) (q (q (w 0x1a3c1274df59b4e 0x37e612a8da69bef 0xf026f9c5ff1be5 0x1a415043c180d2) (w 0x290e0348a428543 0xe5a563c069158d 0x1a4570439780d2 0x2d5e0348b5695c3)) (q (w 0x2872557c069155d 0x1a45bf4a1d80d2 0xe56034839496ff 0xc0a005c0690015) (w 0x1a4007430380d2 0x460348010801f 0x15b24a1c0691285 0x1a45e8456d80d2)))) (q (q (q (w 0x2f760348bdc97a3 0xc125e6c0691799 0x1a462f430580d2 0x2f060348bc098bf) (w 0x235a69fc0691a7d 0x1a45d548d780d2 0x1a60348d769757 0x24026bbcc231341)) (q (w 0x2c4154def9bde 0x37f62c986e69bf7 0x99c17f869716cd 0x37fe008880e96cf) (w 0x2c008800f1029 0x380e32b846e9c03 0x37ea702c6530349 0x22126fdc011001e))) (q (q (w 0x443f242438486 0xdf43734e078016 0x2c0078dfe9c13 0xdcc1bc87709bff) (w 0x38361c1887e9c17 0x383e436810d1201 0x217a708c69b0729 0x384e55d88570226)) (q (w 0x5da70ac1ef106d 0xecc3a1405b80b6 0x46409188269c2f 0x28c0ca82a08233) (w 0x38661cb81c90386 0x227a70dc3b50e85 0xf2c1504e1d8b9a 0xd6c4304e1f87a2)))))) (q (q (q (q (q (w 0x2c6426985dc86b7 0x388634489c28bbb 0x1bbc35982d70729 0x388e34384f31b1e) (w 0x38962e985db0f21 0x4a713c69b0d5d 0x38a60058011001e 0x2092715c2b90de9)) (q (w 0x38b642b811d025a 0x363250bc2e5142d 0x1aaa717c5d30bb6 0x38c632986930602) (w 0x3482703c00f1c0d 0x5844134d218abe 0x42c3854e3382b6 0xb5c6c74e3581f6))) (q (q (w 0x116a16bc397161a 0x1c444c8449d893a 0x56c4a447118dca 0x1b1c482415b82c2) (w 0x22640838876961b 0x38e636388149c6f 0x28d271dc3d31a7d 0x10642384e3d856a)) (q (w 0x1b1c48e44f189e2 0xd3419f890a9c7f 0x164c3eb4e418d8a 0x1a5c31447d78706) (w 0xa8455983ce9c87 0x16fc2d5892c879f 0x17f4723c5c91c8b 0x3582724c21b0a06)))) (q (q (q (w 0x140c2fe4e4b840e 0x393e2e5892c9c9b 0x2c22728c69d0d5d 0x21dc44c8e3703ee) (w 0x39562e9892c9ca7 0x395e340865d0c2d 0x394e44c85891ca5 0x12124f4c9e91571)) (q (w 0xbc6ae4e599c6a 0x426aec6190c2e 0x28aa72dc59b0b56 0x105c30e4e5d8af6) (w 0x17244964e5f8d06 0x176c72a4e618b7e 0x398e2b785b69cab 0x17fc6794e658972))) (q (q (w 0x16642d48dfa9ccf 0x39ae1a588769cd3 0x19f2736c4d108e1 0x1b147354c87990e) (w 0x39be3818de49cd7 0x1cc21e8c3d10675 0x39c60b98da39b46 0x50c739c5cd1171)) (q (w 0x22e40f58c9c9ceb 0x261c086837d0b9a 0x1b144c38e411cea 0x1b144918e6b134a) (w 0x39044918e6b1582 0x33ba73ac6c5134a 0x17042e5892d1c8a 0x39de27986b29c8b))))) (q (q (q (q (w 0x24b273ac3451ce9 0xd7c1f34e798b7e 0x39d61a68e7486bf 0x39c60a181eb1ce1) (w 0x255a73dc1eb02e5 0x2adc3ee4e7d8d8e 0x39fe0a18c9c956f 0x702740ca1f1975)) (q (w 0x1b1c4c04197832e 0xc5c41c89b89d07 0x3a1605e80da9073 0x24b2743c1f702f1) (w 0x18ba744c5990b52 0x15845b04e8b889a 0xa82746c98712ba 0x3a4637a8e8f8d12))) (q (q (w 0x32ea749c39713a9 0x16b444c8113157a 0x28d42ee4abd8af6 0x288a74bc5a11d2b) (w 0x1704333892d05ae 0x83c2e58e450ad2 0x5ac73a85310a2a 0xb5e36289871cd6)) (q (w 0x287c190837113a9 0x50c0f581730e62 0x39d42d682d71172 0x261c7208e6b021a) (w 0x17344c342d78d8a 0x328a74cc6c51c8b 0x3a6445c81430efe 0x1b1416b889906f6)))) (q (q (q (w 0xb5e7208e6b021a 0xcea721ce430541 0x235a41cce1f1072 0x353466248d78d12) (w 0x3a6e73a83d51d33 0x15ec74c88d71469 0x50c7298b09198a 0xb5c1028e9b1172)) (q (w 0x39ac086816b1cea 0x2c2216bc6c51c82 0x248a46bc58903f2 0x2c2636282d7068a) (w 0x2c2222fc4e108bd 0x50c73d4b09869a 0x394e1cb86f09c83 0xe5c37885db1b25))) (q (q (w 0x28a21ebc6d107ae 0x2b0a6c9c2370812 0x19644c54ac3846e 0x33341e04e6b8c9e) (w 0x15b6352856c999b 0x39d641e8e6313a9 0x39ee36884d30df5 0x23261cb8a351191)) (q (w 0x15bc3c84e998752 0x3a6e368883d0de2 0x3a761a4834f10c1 0x23d24e6c6031399) (w 0x80c5674e9f8686 0x3a861018464959f 0x23aa751c55d1819 0x1c5441a4ea58d8e)))))))))) (q (q (q (q (q (w 0x1bc2754c7dd1d4f 0x146c441857b1d32 0x3aa63688ea9151a 0x1a7c35083971d35) (w 0x235c4418e3f1906 0x8bc32c861c8d3f 0x1a343768c2b0966 0x1a7c0a188a31c4a)) (q (w 0x236c3688ea91236 0xd3474e810d0692 0x364c75189128d3f 0xd3474e810d11b6) (w 0x235e1a4869f1232 0x2c42641c65f1ad9 0x17fc56b851d0806 0x247450f89e70c92))) (q (q (w 0x1c40ba86c70e62 0x235c48d8c831226 0xd3474e810d11b6 0x235e1a4869f1232) (w 0x1a7c46b81430ce1 0xd2474f83491d3a 0x1a7e34a862c8ce3 0x28d246bc6890781)) (q (w 0x38966a68b118d12 0x93a71fcaed02e9 0x1a543584e9b8572 0x1b544968ad9060a) (w 0x105c6968ccb0da6 0x17fc34086150c2e 0x15bc4964d2d8c96 0x1b144f289989d3f)))) (q (q (q (w 0x37dc30c49e58ce2 0x235c3554df78c2a 0x235e62f86931a9a 0x1862754c0791291) (w 0x25fa20fc41f049a 0x2c62755c8e70c82 0x19044374ead8d42 0x240c32088d89d5f)) (q (w 0x399673289fc9d63 0x1aca4f2c6c713c9 0x1a045068d97095a 0x3ace50f88349b2f) (w 0x3ad63ee87391d41 0x22e246bc65111ad 0x235c4ae4eb78286 0xe7c1e08eac91af))) (q (q (w 0x3c3f64ead96fe 0xc9a75cc0110016 0xf140344ebb95da 0x19c4362892280d3) (w 0x10fc34f467193ca 0x27963448e308d3f 0x34f2718c6870d65 0x16843784ebd8d12)) (q (w 0x3af675e89fc9d7f 0x1a4c69e4ec18d26 0x1b545d78e909d87 0x2572748c6f10d6a) (w 0x2532762c64f0ca2 0x25367618689056a 0x3742763c2ff0d61 0x3b26552833508d2))))) (q (q (w 0x3b2e3498d4d1a7a 0x3b3634482b50d55 0x25325a3c2ff168d 0x3aa2760cec11d8a) (w 0x206c1504ea98106 0x3a5436883d519a2 0x1a2436886f10b42 0x1bc4732881b93fa)) (w 0x177c29885150da2 0x1ccb 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8412530502476195242009),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(12,9887797135016103903245),(16,7674638256168252850309),(29,68916741670855888258367620),(45,10330320810210796642311),(52,16980123837),(73,900812294652559497),(74,127007351972033),(75,250091696365714678103039680517),(77,2150158270771006118234128973406212),(78,981902380337037398),(87,1603340298196131876),(93,7674633752569565028492),(98,113260906021007),(103,207993875794555024665588318212),(123,972895731106521223),(127,89464347903039054343864345),(136,623989487800123290906336002184),(139,9150553451591300604024),(140,8264848494286016135264),(146,689132662241525788),(156,954862087519248519),(165,257520848017045989606123896840),(173,1116980128896811128),(174,968373436358566035),(177,21542936680),(199,19647332235236435579551764),(203,66499000473372251483439244),(204,8080475631340185878675),(208,65893578449967793822720146),(209,1391629878721429524),(210,127558852591782),(211,1139534415213011140),(212,1842030525603495980),(219,62870636581021727692275848),(223,56826191963905616159858828),(226,66497856896837421320347788),(231,9335065929974877429893),(234,8117283551094752051340),(235,940931148534558564588571697184),(250,10330307299411780313096),(254,711654512695975969),(265,9150310206077084893214),(277,15089819494550180372486),(278,4612122914324513988628),(281,89464348029149190027550728),(285,11363649248705133256724),(286,1387164214124249093),(287,10773132750418941878276),(288,10773348927599370608644),(289,1044961022799356073),(296,310374907631947240924395466014091417723028),(299,2150190453584585897409895756611588),(301,1324114368627269638),(311,1711436584655921197),(324,1711436585126027349),(327,174826644299806),(330,1806001728584532012),(332,36558131129543863999906498686470004744),(333,871608923411475771952847912968),(334,864795044384989340),(335,119989023840511190087385094),(336,12483674284),(339,8117535783463566090397),(343,4464580457792821968916),(347,4464580475937112850464),(358,10551758312384275669014),(363,1116985622159597633),(375,14610298719827592028177),(376,144294679032498808326202026140991415001134),(379,127008761372873),(385,106115355779217),(386,12953534641),(394,25994340227052891329839108),(402,11363757328497979400212),(429,684615317376630808),(430,10920940888539839766533),(431,19647332235236435579535368),(434,9298023808193998979227),(435,1017928977191755954),(437,124258908332187),(450,11363433064927097757716),(458,139100905971886),(459,139100905914525),(461,1013429776617242648),(466,16980025517),(470,1135012671898681519),(476,1585320401255964704),(477,257506036793989633953746812936),(478,1801474489457164318),(479,1531274456545304595),(480,12953575596),(483,8006697641899207491636),(487,6936791018916401111197),(488,801736952080752790),(491,1139498127436480536),(506,80273342496835),(508,548888),(509,108311694327940),(510,109411205955716),(511,116008275722372),(512,124804368744580),(515,13134644787616005333065),(520,138551283908638),(521,11953940561512800755716),(527,8560320698774204096645),(532,954875284611965060),(533,1026932878649892996),(534,574473094970082798742581878982),(541,12027736550504854511622),(550,963883583378350214),(551,1035941177416278150),(552,1035945575865442438),(559,99135754568056224639754248),(561,66498779337646440900501652),(562,10330361346455935025169),(574,3088713),(575,1513259508011958288),(576,4464580484184322637832),(577,269902968788186869195566759980),(578,15053020595190753755202),(580,112709740839044),(582,12130544221903226470881691335905116169),(583,113809252466820),(585,169337474686996),(586,120406322233476),(587,1139531116745236680),(589,229253879308365),(590,99135754550044025355288644),(592,24483625863555102978187268),(608,5030552625516973389041000359534712),(610,86441184830787891767754774),(625,1603340298196131908),(632,68010047270111171421732997),(639,8302025743848065728657),(642,99135754491495030840434713),(649,981902380739747986),(655,3394583752918306299924),(688,977347096280104984),(694,15637946545),(705,119688268305299409180672066),(739,10330568516986596392967),(750,9335061427474694389918),(752,968378385436033183),(768,15436906723),(776,235851754471456),(777,626472923960295646400991633556),(785,136904701436071),(820,9150634525732254580777),(821,15089914069593136472110),(823,15089828501747556081668),(824,139094060081216),(825,732949363142068955020605325318),(826,257511175429753319072771342344),(828,1067478469435760772),(830,1639370194458083372),(831,1639378441399271468),(840,1135037413527748780),(847,1044962121036144806),(851,70125630574459423940616337),(868,222109402710102),(889,98967322140813),(894,247610980104290664207699984388),(895,154484940767252),(896,1769950938648330244),(897,1787965337157812228),(898,563000535318700052),(899,1751958533056086060),(900,1823994134176776196),(901,1842008532686258180),(902,7748447747163028619411),(903,229252201357332),(904,614087172869493151178835959868),(905,3514653),(906,3547445),(907,154487222747158),(908,7785431306752970793092),(909,1585320400450224143),(910,3318029),(911,623989487689483388551901184148),(912,3350799),(913,3547409),(914,544992736026787872),(915,1040449725718405270),(916,8781690634858913194150),(917,3252503),(918,1337626270712234020),(921,3449113),(923,3514649),(924,3547417),(925,990910129817288852),(926,3318043),(927,3416349),(928,127005606879398),(929,262470492037476332793191841836),(930,3547421),(931,3383583),(933,3547423),(934,4464580493531446517785),(935,3252517),(937,1040435979474034838),(939,3252519),(940,3285287),(942,99135754586070623149162501),(944,3449129),(945,3481897),(947,3547433),(948,1769972931565568044),(949,14352044320389790793794),(950,1783483730447679532),(951,14499618272979467206722),(952,1819512527466643500),(953,990910129817165977),(956,8117535783463230546077),(957,10330505466592283009044),(958,17614096554156082120596519043035627536),(959,154485410668564),(960,3121461),(963,207261498900500),(966,127007351972016),(968,981897982156210240),(970,4464580495730469937225),(972,229252201357348),(977,3547457),(978,3219821),(979,62870636653085369849487496),(980,11806479192865621934111),(981,3252549),(982,3318085),(984,3252551),(987,3449161),(988,3481929),(989,3514697),(991,12876304794493026664514),(992,14942340130748496445506),(993,14610298737421724516418),(994,1071986467646316689),(995,14942295089804420415504),(996,1441187618040832017),(999,186922681524277),(1000,80273342496875),(1001,7637744768021773295756),(1002,229254349103124),(1003,4612140928723895984157),(1005,3514709),(1007,194069641347094),(1010,756685010740740136),(1011,99135754568056224505602065),(1012,1071983720276877513),(1013,1026900988382969956),(1014,900800198816596040),(1015,3514721),(1018,15827743314989084311569),(1019,954843394345042004),(1021,3416421),(1022,3449189),(1023,37782658488106155097006109),(1027,864771401797632064),(1031,1134987379439861884),(1032,3121529),(1033,963850593599782998),(1034,1035908187637710950),(1037,1139533865389883549),(1038,1035941177416278159),(1039,9335174023513095176360),(1042,684627416702812184),(1043,1008886589873487968),(1044,229256563753020),(1045,810728206269186100),(1050,1387164214124421140),(1052,8560329676284295897238),(1054,16980222140),(1058,32040297616812779986280454),(1064,1711436585125765173),(1069,1031445275377049801),(1073,1031441426146336915),(1074,107598382910851808959569961),(1082,96718677692073663508422681),(1086,1040449724912705683),(1090,1044961022799356068),(1091,1387164214594281513),(1099,30527775292244086824968224),(1102,139101979811997),(1106,97867676246166),(1107,711649014467035166),(1115,881501563393400291938766487556),(1118,1031448024021803144),(1119,954875284611965093),(1120,1139529467276435661),(1121,20251647521559262446026768),(1122,1134992872366907445),(1123,8301958157414907936913),(1124,139100905898141),(1125,1031442526463713481),(1126,1878069770868924493),(1127,8486475169636828758163),(1128,1135034664748851407),(1129,99135643833552435346219033),(1130,563003284097843229),(1131,9335169521011167002696),(1135,1026930674324283433),(1143,1711473419906539573),(1148,8449581680390435315848),(1156,3568263527607189246879915393821370851401130001),(1160,1035953266741813289),(1168,12544200348022356475909),(1172,1878056573977665577),(1174,1117012568181407864),(1176,1878060425221546020),(1178,66525352976425),(1180,1116976830361927800),(1182,1071984270032773325),(1184,20771337592410081520240230993746149422),(1185,15101165703),(1186,4464580475937247166496),(1188,1116972980930379896),(1190,139103792062653),(1197,17614096554156082120614521895129235460),(1205,107598235323379624643567657),(1212,15385147562959034818633),(1218,1585335794820947993),(1223,8781690634858912858263),(1227,93091014645392451370721300),(1231,5608368697541545656344),(1233,11806353092076257017881),(1235,3579028655863706583048),(1236,154487894016032),(1237,3210048738393241862152),(1238,1387155418501259289),(1239,3383639),(1240,3416445),(1241,563003285909766176),(1242,563009333559468064),(1243,563005485268705312),(1244,1071984270166614182),(1245,129757875667113),(1246,544759509646406076895413289100),(1247,1130524467246309524),(1248,10330505461644010897425),(1249,16980476124),(1250,7969952822025367494789),(1251,1387141674135953433),(1252,1540278906014392345),(1253,1062970470419103796),(1254,1067479017848799284),(1255,8006751685094735937600),(1256,977365239832674376),(1257,977347095474798616),(1258,16980345020),(1259,27807507699133690547486740),(1260,4612100385331193577503),(1261,1139538264443191472),(1262,118209580007454),(1263,98961818288158),(1264,1585335794821406752),(1265,16779108542),(1266,139103724478633),(1267,3416405),(1268,1589826199973699657),(1269,1139538264443338948),(1270,8707894651363880632489),(1271,4295295000),(1272,2892097),(1273,2629941),(1274,30527332484806378459922440),(1275,8523364151435908554902),(1276,3449173),(1277,9335025395928628043977),(1278,16980476092),(1279,8412724170455587283040),(1280,1445688469291827220),(1281,160950945671151468505186172948),(1282,9335025395928627650708),(1283,8117540287063462060180),(1284,1013430875927609497),(1285,68009641365164960433545370),(1286,139103590645948),(1287,968384434159108228),(1288,1139548159443640477),(1289,13023964332519596982357),(1290,10921224683490514436137),(1291,1441256895997812768),(1292,1139548160047980757),(1293,10268082216),(1294,105015844151461),(1295,3416373),(1296,10268532776),(1297,139101979771037),(1298,3579060207452397240342),(1299,2793781),(1300,382843355278901268),(1301,1607840598483181641),(1302,29319845709414273399390228),(1303,7969952819276588228755),(1304,117659891580992),(1305,1071984270166769833),(1306,1564844),(1307,2398346974700163596320),(1308,9297843613625530097688),(1309,3449209),(1310,1932112966128934944),(1311,123708480487454),(1312,1071984268623323333),(1313,8302007725051375820960),(1314,563000534983155732),(1315,563003283292266521),(1316,66497856896837421320347796),(1317,169882935853116),(1318,4612100382582011887636),(1319,1711436584387575837),(1320,7969952819276588228756),(1321,64987179116064012466552977),(1322,53173907054535285133682388721201586236),(1323,1071984266475053137),(1324,16710533144),(1325,136903425425432),(1326,9150490359409638965264),(1327,209460992057380),(1328,11363757354888204820521),(1329,8560320698775009566884),(1330,1017933926738911410),(1331,8560262140434176311432),(1332,8560262144832491298952),(1333,563000535318700068),(1334,563003283292323869),(1335,711652310518341665),(1336,136353871233054),(1337,9150661547879103561848),(1338,31435650338658765257310216),(1339,1071984268623077543),(1340,76471494859125663271723153),(1341,927837191354343567),(1342,208923115102268),(1343,959382182504931349),(1344,62871706505693199774892168),(1345,38219686411668413205998678092641648788),(1346,1878069770600489028),(1347,137454121795771),(1348,89464348029142593159110694),(1349,1139534965237235890),(1350,1531277205324603421),(1351,169335864074260),(1352,13134536684180303421481),(1353,19647258394216945212899348),(1354,3579082717203660242976),(1355,436895896656142365),(1356,1044961022799618244),(1357,869299193498804257),(1358,2398355985748044546068),(1359,8781695134059420057773),(1360,9187550532977523703905),(1361,4612122918173140230176),(1362,130857454665901),(1363,188572754477088),(1364,4612172442925433061408),(1365,972895731307806868),(1366,136904768676053),(1367,9298230997419579539660),(1368,1071984268556165296),(1369,16845750444),(1370,517249969057446105599272303691146228449284),(1371,1535745066797269000),(1372,1531279404817883209),(1373,810733700538114069),(1374,626472621581248720771138199605),(1375,563009333223923732),(1376,4612122914324849532953),(1377,3726656680787848798228),(1378,3579082699059235029000),(1379,9298230997419579277484),(1380,99135643779503741924089881),(1381,208923115102300),(1382,208919893876828),(1383,10330613552982870114321),(1384,8412616116498780954676),(1385,1531292599292960836),(1386,229256563695693),(1387,1387155418031357977),(1388,1117012568382709880),(1389,1044961022799282245),(1390,1044961022798503973),(1391,99135754459968184181399577),(1392,103915996954781),(1393,257520848017045989606124191776),(1394,139103389237435),(1395,1261083214357930004),(1396,1139538264443338916),(1397,30528513130475239671799816),(1398,2531609),(1399,2924873),(1400,1071986469257322701),(1401,756683907134595081),(1402,9335097462319832473764),(1403,864776896871931929),(1404,27808430103891370167140360),(1405,1531277205324406804),(1406,1337586683192983560),(1407,1585320400853147677),(1408,12986944723789992796192),(1409,16779165889),(1410,846822926480880858502045941847),(1411,105015440474142),(1412,11342110805),(1413,154487558414356),(1414,126455917502516),(1415,176480005619772),(1416,16980484287),(1417,3579060201952221798408),(1418,123314344747336099095494722),(1419,68725181423645),(1420,16980492478),(1421,136903559659584),(1422,8560320698775009263749),(1423,10330505466592283009046),(1424,10330415389651463372805),(1425,89464237222577360865640456),(1426,62870636653085369849487502),(1427,10330415389651463487507),(1428,7674624745369370738828),(1429,8449599696438547423365),(1430,990909030104334357),(1431,89464237222577360865640473),(1432,137454121820307),(1433,117108659953811),(1434,1040437078246555688),(1435,235299515310100),(1436,1445708812874547232),(1437,7674552683927042113669),(1438,130857454641328),(1439,11806208974137992675345),(1440,16711360564),(1441,113260906135695),(1442,1878069769794920477),(1443,7674633752569565028488),(1444,68010047252095123510665352),(1445,2150128559605231334346751075393563),(1446,963857191877664901),(1447,8523413684433733386406),(1448,118761685827731),(1449,1531279404348022804),(1450,1117010915222388856),(1451,106115557081245),(1452,8560302678878136598664),(1453,1071984270167023791),(1454,1035937873579024425),(1455,8302025743848334500000),(1456,9335065929974206242976),(1457,1607802660835196936),(1458,3481957),(1459,127005338362001),(1460,139105000005820),(1461,28253823080),(1462,7969952822025031950489),(1463,15973769406),(1464,1071983718196297894),(1465,1040457422434017446),(1466,126458199482454),(1467,9298023808193663434908),(1468,8301827554674377588872),(1469,139103389237426),(1470,1044961022799618249),(1471,139101174472878),(1472,1071984270167023814),(1473,7969952822021810364549),(1474,4464580475937247068192),(1475,93096623194273017586163732),(1476,139102919237789),(1477,8412616104406569263134),(1478,8412670170691841892436),(1479,810733703222796349),(1480,8412616116501197168692),(1481,9298185943824139755625),(1482,14905446628855839596585),(1483,972895731106242695),(1484,15503999145),(1485,15504023721),(1486,1391671665465532452),(1487,1139540462392541341),(1488,4612100385331260817440),(1489,37783396443450692686323737),(1490,3579051193653321211912),(1491,3394583733124747919368),(1492,10330320812410021150725),(1493,815248850004713617),(1494,139103523577956),(1495,127558852821167),(1496,14942159953224739758086),(1497,96716463884617087231197205),(1498,10330559504839942021139),(1499,563003285439774740),(1500,1117010918913966200),(1501,9335169512215812751480),(1502,1711436584051941421),(1503,983009019136208714960300400665),(1504,8043748802220925706372),(1505,307041168527758110209454997532),(1506,207993875794555023565875363844),(1507,193528878342176),(1508,1589788262325731336),(1509,1393944955634461165888940487110925186152833028),(1510,8412697195593711812805),(1511,8117540287063797440669),(1512,564566552341255224669725327508),(1513,1117010918779379832),(1514,1035937876733272169),(1515,10957658747848140128288),(1516,89464348038143194538647559),(1517,62871559003799854209179781),(1518,539803519761609985081052635269),(1519,118211727753246),(1520,1121517267924459668),(1521,118210922348574),(1522,968379483134885918),(1523,7932996253789706584092),(1524,208924121587772),(1525,138553901154425),(1526,125358754791454),(1527,4624934147632914851794182187778205),(1528,176478126571552),(1529,14428954654),(1530,257506036793998641153001570312),(1531,1585335794821242909),(1532,563003285440004128),(1533,8523368657784918950023),(1534,186923151433795),(1535,968391031363379333),(1536,8560262140434175893637),(1537,8560262142083443769477),(1538,103366241058964),(1539,7969952822025031950483),(1540,65289669010057028514799751),(1541,37480722203628425615786028),(1542,16711876809),(1543,1139538263033618577),(1544,32038895664264827462058000),(1545,262472305868950137102397882384),(1546,262470492148165809933201719312),(1547,1535760461839237140),(1548,66498484090639526938181777),(1549,16778772655),(1550,16980287693),(1551,563003284097597469),(1552,1135025313731870844),(1553,208915598762076),(1554,136904768659657),(1555,1878056576125411401),(1556,1711436584052072507),(1557,76473782525558394936655892),(1558,118210385412126),(1559,15053002578593220976646),(1560,1585320400450560032),(1561,1062976519612530857),(1562,10330559509787811454981),(1563,11806208974138261053457),(1564,18858582120),(1565,138552894521374),(1566,127558852673712),(1567,127008023060649),(1568,139101979844796),(1569,12544348975607361216585),(1570,139104060186805),(1571,127008761258182),(1572,995412079304810661),(1573,1711436585125814325),(1574,990910129817329812),(1575,13423403159),(1576,9335043396581295685780),(1577,981886983952621719),(1578,3088737),(1579,1585320400047513617),(1580,126458200121478),(1581,1387144422915022868),(1582,139105000005852),(1583,15503728817),(1584,99135754586077220420763656),(1585,1035941177416278153),(1586,1044961021591658672),(1587,563003283292291101),(1588,139102986404013),(1589,131404995559591),(1590,126457260597382),(1591,69521204589670402100478086),(1592,584377824689863859029543551173),(1593,462801633332184016474497205829285567700998),(1594,127558852821190),(1595,1044961022799421613),(1596,1585320400517603359),(1597,1062977070912282788),(1598,1121526065091354820),(1599,972895731307823254),(1600,130857722839121),(1601,136904567431369),(1602,10810269458237556883522),(1603,32947139744644019507281964),(1604,1391669466240679972),(1605,8449622216635707965641),(1606,1013430876867567764),(1607,1035925232349929606),(1608,1139540463198052540),(1609,3837377668280903565332),(1610,972895731307823239),(1611,12544240884268099248148),(1612,114859759342597481028755488),(1613,1126026915805282482),(1614,2213847997219260776468),(1615,990910679573217413),(1616,8117540287059636330629),(1617,10330415389101976133654),(1618,10330613566177009647636),(1619,12544222866020157857817),(1620,16711753881),(1621,65289853509024612403519621),(1622,8117540287063193264261),(1623,126459139768420),(1624,1044962122311262409),(1625,981901280825409620),(1626,4462669916623847844076646281920645),(1627,13909313446075121041416),(1628,136354877866071),(1629,1387155418836803613),(1630,70126147164355531113824388),(1631,1139540462862344349),(1632,1139548159443738781),(1633,4464580480335830614024),(1634,16644882519),(1635,8449581680390569533588),(1636,591805464962424588981524570308),(1637,1139548160517480621),(1638,139103590424767),(1639,139104999932109),(1640,16979976351),(1641,2924853),(1642,972895731106570390),(1643,972894631594926228),(1644,9335065929974743187652),(1645,1071984268421734569),(1646,1585320401322909727),(1647,11806208975237504303121),(1648,13134545706772720951337),(1649,16711999704),(1650,8302007727800557535380),(1651,16711983320),(1652,76472380410940788137238660),(1653,136904768757975),(1654,1639370194458026028),(1655,1013430876934611104),(1656,8523368650087532626056),(1657,16711999714),(1658,136904701681761),(1659,8707908163813707849909),(1660,14314894102872073764880),(1661,1139528917520589001),(1662,8560262141533687939208),(1663,70126220906298579530875015),(1664,11806208975238779346969),(1665,8449599694788474871961),(1666,990910679572709523),(1667,1071986467646464175),(1668,2150098845719447346883892655210500),(1669,136904768757973),(1670,139104060408019),(1671,126454306889756),(1672,8781695141207319584934),(1673,138553901154391),(1674,138553901891708),(1675,62871706577752443885592712),(1676,7563957791726800871560),(1677,139103590326429),(1678,127557242003632),(1679,11806353092076257116189),(1680,68009493665100585403318407),(1681,16980418780),(1682,1062977070777917636),(1683,70126147096801536703266948),(1684,27918278760),(1685,23958855784),(1686,5132063717807273762735238409420920),(1687,584377824689863841435209760933),(1688,136354475016279),(1689,139104060448981),(1690,4464580495728322191401),(1691,711647912471830561),(1692,17614238560735380151456110419145769004),(1693,981897982155882520),(1694,16980492460),(1695,1139548159443722414),(1696,1711436584387518493),(1697,1585320400047562769),(1698,1878069770264682541),(1699,31133418915280303409061913),(1700,972895731106496665),(1701,136354475982944),(1702,16980435134),(1703,11806208975238779363357),(1704,13134550210373489336356),(1705,123159664599136),(1706,127558852845743),(1707,414377898989232148),(1708,1000352269719158943043914375200),(1709,127008962699465),(1710,70126147164364328548991125),(1711,1531292599292960788),(1712,12986944727637813362705),(1713,1022438075987951764),(1714,8449599694789079015572),(1715,1585320401322631193),(1716,7121298999746992775313),(1717,16711852233),(1718,136904768757961),(1719,10330568530181138620424),(1720,193520556679200),(1721,75264340174670879870623957),(1722,1130524467044843668),(1723,208924121587804),(1724,126455112474664),(1725,1013430876934627488),(1726,1013430876733251744),(1727,16980492481),(1728,977398225181523992),(1729,1121515609998917656),(1730,9150292209824074612856),(1731,8412679160296561352741),(1732,544759510679549850211432243333),(1733,1071984268623061157),(1734,1008926177124515936),(1735,1139541563179376841),(1736,1071986468787191953),(1737,3726625148993387438100),(1738,99135754568063921825587268),(1739,626467786025557776227445899420),(1740,954848886466486293),(1741,8560329705974398263431),(1742,12987070831176964382751),(1743,990909029500002437),(1744,66498890031625530464845957),(1745,1265558228562255897),(1746,32644834507269867032854596),(1747,15504023718),(1748,89464348029142593159110664),(1749,3579082717203525926944),(1750,13134536690777708732457),(1751,10330316306611169271816),(1752,10330559516384411435016),(1753,15385039467770274029609),(1754,11363649245956354154516),(1755,8302025743848535761041),(1756,8523409190730717511876),(1757,11806353092076256960529),(1758,71335183677961894102401192),(1759,1950105372258115613),(1760,1878054376632131613),(1761,8523368653936024666308),(1762,1711436585125814331),(1763,124807321796758),(1764,1044962122311188615),(1765,534850246823776878918754173062),(1766,10920940892388331790341),(1767,138550612819992),(1768,127007083511974),(1769,970634455147771775115824529414),(1770,1387177408666705956),(1771,11363487112520941248532),(1772,8449622206189340754073),(1773,127558852845766),(1774,15504023750),(1775,125351037239326),(1776,1013430875927584921),(1777,97868078956694),(1778,14610298723676822274079),(1779,9334921800490532733085),(1780,1031445273027510324),(1781,940944446718610369150523506732),(1782,99135754523020228232028167),(1783,123151745187864),(1784,105565263495192),(1785,129757876101316),(1786,1031423281855250484),(1787,626467786025566774630070681732),(1788,15504023591),(1789,981897982156111924),(1790,14020088505352013185053),(1791,1135026966690889852),(1792,1035947774888738918),(1793,69823436013043914066395305),(1794,127006881947814),(1795,981897982156013608),(1796,14020088505352482988085),(1797,14905446628856040955950),(1798,6198808639032118452264),(1799,8264952076524132671509),(1800,139104261480629),(1801,810733705034899477),(1802,5608458752490387791896),(1803,17614096554156082120668585983056642079),(1804,626464157218668824716580651153),(1805,17614096554156082120668585983861948447),(1806,123706332741662),(1807,12819202207),(1808,16980345005),(1809,9335178528760983527605),(1810,16980484327),(1811,129756332163247),(1812,981897982155915292),(1813,1139540462862180517),(1814,6678405983748827086872),(1815,123158993821792),(1816,1139538263033880752),(1817,1008893737839919200),(1818,15089819494548301324294),(1819,9150287705672744869909),(1820,1035908187637710935),(1821,139104999932095),(1822,12819341489),(1823,1391626030229389320),(1824,10330568530181138620436),(1825,8560329705972452130982),(1826,136350113136736),(1827,1117016417478353016),(1828,9150598489233889042552),(1829,12986944727637813633041),(1830,1013430876934242449),(1831,9150598490336554901624),(1832,1062963875161702575),(1833,1139548159443583133),(1834,136353133355128),(1835,1139536614974103716),(1836,2150158272886700134584116373004294),(1837,1013431426018943123),(1838,1607906569784827977),(1839,1044961021390299300),(1840,136354543009912),(1841,1008927826794610844),(1842,1139514066328019029),(1843,16711999717),(1844,9335065932723052249140),(1845,136904834859108),(1846,65289669037080275546398856),(1847,2150098845719631791801134055735300),(1848,215427258907669953401432776724),(1849,136354542321694),(1850,1139533865255665820),(1851,1062977069167222960),(1852,1117016416472105080),(1853,16980238526),(1854,126457259679816),(1855,26296350424615404213313556),(1856,1878047778220187677),(1857,126458870366295),(1858,62871780364728738858016904),(1859,10330469431197724475400),(1860,9335169517714511872120),(1861,589329282504815960586917822598),(1862,626472620843104238246224789528),(1863,139104127238318),(1864,1139538264577507516),(1865,139102986289309),(1866,9335061427474694242462),(1867,76472823227383494116360349),(1868,16980091037),(1869,851279296895164548),(1870,16710631448),(1871,1117014217448849528),(1872,10330613552982870097937),(1873,16711950537),(1874,126455112196136),(1875,1950114167545733140),(1876,9150490368207477612664),(1877,8412724196295184293984),(1878,139103724642493),(1879,8412399911282416099352),(1880,8412526037911579992116),(1881,1878056573507805204),(1882,12581116329975435395089),(1883,9150296695277598482455),(1884,981897982156275784),(1885,1265544484197007380),(1886,16980492476),(1887,1139548159376588957),(1888,139103724044360),(1889,16980435116),(1890,128108607766600),(1891,1071984268623077521),(1892,71939646596771461551612077),(1893,1139538264577482953),(1894,1139541563179245741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755209,get4 s2755209 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755209 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8e34486a31a79 0x15744c04ecf93fa 0x390441a8dde9da3 0x146c3ee87390e2a) (w 0x43436886f10af6 0x399433886cf0ac2 0x206c7314ddf9d9e 0x1b3c41e86f10aba)) (q (w 0x377c47d86630da2 0x29da40dc5310a2a 0xa8470f833b05ba 0xf5c1d48e9685bb) (w 0x1bac615810d1c26 0x2a3444943d78a62 0x1a6c3c283970fb6 0x21c40868d3d064e))) (q (q (w 0x232470946eb86e2 0x18344018715064e 0x19dc34486eb0c6e 0x1bb2375c23706e2) (w 0x8dc37586d107ae 0x14c41a78caf0bbe 0x1bae31b860c87af 0x1baa464ced112ad)) (q (w 0x30ac3c1867716ca 0x25fa53bc237064e 0x232453b8ddf975a 0x23262b086d1021a) (w 0x255c08686d114ed 0xd3c331886712aa 0x3b041eb88c90d9e 0x3b04586881b06e2)))) (q (q (q (w 0x206e34c8e9e87af 0x1bc434486871a7a 0x3312464c6d113fa 0x1aca1ebcec107ae) (w 0x185c2368a778566 0x19642ff8c7d1b7a 0x15bc72f85b688db 0x27f46158e99045e)) (q (w 0x14c428a85670da2 0x19641a786cf0d02 0x39042b045b7903e 0x16dc2ef8c83147e) (w 0x1ce432c86cf0ce2 0x207c2bd851b0fba 0x21c423688668b6f 0x1b3c1a785b7021a))) (q (q (w 0x31c22dbc6590d02 0x17fc63e86cf08da 0x7dc447446d8cb2 0xf5c36385b6947f) (w 0x145440f846d161a 0x33122dbc3d70d02 0x196c34089fd129a 0x36f453b8616929b)) (q (w 0x36f4159861698e3 0x16dc4a6895c9ccb 0x3b2c75243d787ae 0x23c447086630d9e) (w 0xd3c2b343d787ae 0x364c65745b78d9e 0x16da4a6c64f0a62 0x114c2ef8caf9d9e))))) (q (q (q (q (w 0x343a74bc5150a62 0x25340898e971d32 0x114c2ef85b70c9e 0x193c58685150a62) (w 0x114c29885150b6e 0x36924a6c5df07ae 0x69426c8677085e 0xb4c16c86b10d56)) (q (w 0x353476683610542 0x2752169c64f0d26 0xb661a78e130b5a 0x32bc16c8d931759) (w 0xb6622985310a2a 0xa825d6c34f10e1 0x1ad436a8caf975e 0x146c0fb8ab69a1f))) (q (q (w 0xd3c74c8e12956f 0xf5c16c8ddf1b26 0xb4c4ea42d9929a 0x24042e48e69161a) (w 0x240c321845315a2 0xb4e1eb894d05b2 0x185430b8c41117d 0x19643408b690d6a)) (q (w 0x2c26b80d485b3 0x1874214802b004e 0x30ac15a830f045e 0x384c14e86a90d66) (w 0x16642d685f90bf6 0x14c42db834f0b52 0x1b3c340867107b2 0x145416c86e90cb2)))) (q (q (q (w 0x2c3422985f9903e 0xb4c340881f08da 0x3a92169c3d70a2a 0x14542ef85b70c9e) (w 0x38722fdc4530a62 0x19c43ee87391c82 0x2174204810d0a3a 0x23642fd88e7069e)) (q (w 0x17ec2fc88e88bf7 0xf5c22982d311b2 0x36546f68c7285a7 0x102432187bb0fb6) (w 0x17e44008a908bf3 0x17e62048947133a 0x17ee2d68e991d21 0x364c0898e991131))) (q (q (w 0x1ba435186f48dd3 0x17e44c385ad0bf6 0x33146c981131132 0xc46748d968bf3) (w 0x185430b8e650572 0x1a0432385ff1b7a 0x23c42fc8991198a 0x114c16985151216)) (q (w 0x191c63d45fb87ae 0x17ec55e8d228dd3 0x242c47885f91322 0xb4e33883d705a6) (w 0x34f21ebc3350c59 0x8041dd45f98d42 0x1e6c1f245fb80d6 0x1a342da86ec8d43)))))) (q (q (q (q (q (w 0x22fe02f81769003 0xf424a6c3610755 0x38ac57a43d184ce 0x29425f4abd8d1e) (w 0x30ae118831e95eb 0x144a0cec5750339 0x2a1c1b780f10aee 0x18c13e40f1862e)) (q (w 0x15de03989488aeb 0x30c06082e11d15 0x73e29e81ce9883 0x1a7a639c65b1cbd) (w 0x1944658469f8ca2 0xfde1fb86fc9963 0x38ba1e7cae1079d 0xb6c62046fd8b9a))) (q (q (w 0x33a603883ba9883 0x36561a6834305a5 0x1bc437a86d51d1d 0x13a434e86b09b2f) (w 0x36f61228e569b4b 0x377e100806d02f1 0xb4c3388d9505ad 0xb5e35c833a85a7)) (q (w 0x27aa338c5c11c9d 0x1dec4784e1d8cb6 0x23247088d3c9c57 0x36541698e11874a) (w 0x36560fb817285a7 0x3a22717cd7b1cf1 0x261c7468e2f0b92 0x7fc10288569c5f)))) (q (q (q (w 0x395e02484729c9f 0x11ca72fc9290ebd 0x398a734c17700b2 0x346c62e865b1c46) (w 0x1f40c24d1b8da2 0x1b5415e82509c47 0x9465c486f518a2 0x2e2642e810710fd)) (q (w 0x2842628c1131125 0x9461d385ad04a2 0x23aa1d3c8df11c1 0x284648888e90c66) (w 0xb4a73cceaf10b9 0xe9476142d38d8a 0xe9c31f88e89d13 0x3b3437743a791be))) (q (q (w 0x35343498a350d12 0x1a6c35446ef8da2 0x346c5b484fd072a 0x1ba268dc6810da2) (w 0x28d2697c5ff1a5e 0x24124f2cd4d13ca 0x2602745c9030c66 0x18cc44849ff93fe)) (q (w 0x18fc31989569d1b 0x255431c898a9d1f 0x16fc1cd4e8f9d1e 0x4400584008737) (w 0x1ad43784e97801e 0x3abe03588529d3f 0x1cc2760c6510ddd 0x1c44fa4ec39d66))))) (q (q (q (q (w 0x3b3e22a85ea9d97 0x3b462d98b671d25 0xf64377864f06ad 0x3b5632786ee9da7) (w 0x3b5e09f81a30645 0x96a38bc71702e5 0x35cc2b34037806e 0x35ce6718681103e)) (q (w 0x11b276cc2e70e85 0x1a0440f8d731a16 0x34bc506446d8c92 0x381a697c6470d02) (w 0x11b26b9c59d0b5e 0xd2448a446d984a 0x47c2858a049db7 0xb4c6128eda9dbb))) (q (q (w 0x246a32aced30caa 0x3b7e1a489131d96 0x2bdc4518ed11085 0x3b7c1a4820303da) (w 0x23d2768c2d31db6 0x3b467688edf8692 0x3b42770c3c51cf5 0x246232aced30caa)) (q (w 0x3b6c6858ed18692 0x3b4c16986550c9e 0x3b8e1a488da8cab 0x1954324846d1db5) (w 0x3b4c16985311dc6 0x195675689d488db 0x3b4c236834910c1 0x3ab634b86b088db)))) (q (q (q (w 0x29ca46bcecb11ad 0x399435584970842 0x191c340856b0c2a 0x379a539c5ff1a5a) (w 0x214c44c83c3061a 0x7b410181f91172 0x29cc4c888d703be 0x242c169896d0a62)) (q (w 0x235e2ef88f110ee 0x109c58e802d0a5d 0x3b4c46b892294e7 0xfc475648d788da) (w 0x35f43288e9116fe 0x38aa1f8c5a509fa 0xfc44ae8eb30e62 0x23c44858d2f1322))) (q (q (w 0x34b6169896d0b4a 0x1544429821309fd 0x5cc4ae806b0286 0x261c4788e2b02f2) (w 0x261c169896d0b4a 0x248c696898689ff 0x1a5c62082e29a5b 0xcec1f986bd16fe)) (q (w 0x95417288b90786 0x2c8c13f813b0286 0x3acc398875f02ea 0x257411b80710c86) (w 0x14c469783f11322 0x25b42d288f11216 0x261c69681df05a6 0x11b443b892311ae))))))) (q (q (q (q (q (q (w 0x30e40bc43f19da6 0x235e038864508db 0xfc261cc3731729 0x4bc0e443f18d8a) (w 0x16a46594d2d813e 0x192c5314d2f8b32 0xa541de4de78bfe 0xfc64f283f0877b)) (q (w 0x38ae2ce85af1259 0x38a2732c7391641 0x16cc714c59d0b5e 0x17fc1238b1c9d23) (w 0x6d60da80d29d5b 0x27ea769c4ab0855 0x4d24fdc6871a1a 0x14bc35b850b1982))) (q (q (w 0x106c2a885a51916 0x3b9608f882a9db7 0xfaa773c11f1291 0x3ba61bc8327054a) (w 0x394a045c08b1d09 0xbcc13f4e538b66 0x3c00883fa9d0b 0x14b2775c4270842)) (q (w 0x2c5e6801107fe 0x99c7494bcd801e 0x3bbe10289449ddb 0x3bc603084371355) (w 0x22fa6e9c7011ba5 0x5147784ef3828a 0x3bd60f688a09de3 0x27025d9cbb304fd)))) (q (q (q (w 0x17e472949c18402 0x17e636885b31c42 0x25b277bce991445 0x10542964ef98d8a) (w 0x1b142fc88989df7 0xb4c77c83f1020a 0x1e8c3b38bb287e3 0xfc676a83f09767)) (q (w 0x242a77cc5af1bf5 0xfc61f88efd8d8a 0xfc277cc59d1df1 0x82c70c43f19daa) (w 0x3bfe36288769c33 0x3521f8ced507e2 0x132c0074f01816e 0xfec66c44cb8956))) (q (q (w 0x3c005801107fe 0x17f46bd849709ee 0x3c0e2aa85a51412 0x3362782c2370c19) (w 0x34946634f078856 0x3496340841b0cb6 0x3c262ce85090a4d 0x1aba785c0691191)) (q (w 0xad471586990992 0x1b4451a8d3f0d12 0x2472464c3d31192 0x41464e4f0d8d86) (w 0x3c463bf81789e1f 0x2dea787c1431e1d 0x388430083ab06c6 0x3c4e2ce85091a46))))) (q (q (q (q (w 0x257278ac8c91a99 0x177278bc85300da 0x229a789cd4d1e26 0x3c69d81ff1e1e) (w 0x38a43c880110016 0xa747898d3f0b3a 0xd3c2ef85311d32 0x38a61b886d1183a)) (q (w 0x19e21b1c3630d81 0x167474a4f0f8012 0x38a44fe86f10d12 0x38a636885df0a62) (w 0x3a5634482b50d5d 0xd8474a8e990755 0x38a434c84c91cf6 0x1bc47298f129e33))) (q (q (w 0x177458c859d0d36 0x132474a45dd8da2 0xa841ff83629ca7 0x1804008800b001e) (w 0x1b446a685db0ba6 0x38843788d3f19a2 0x334460e86d11a46 0x176c3638e0086c7)) (q (w 0xd8c2ce8c1d1a9a 0x4d4296436387aa 0x44005800f07fe 0x149a668c68d1dd6) (w 0x3c4e3768c9f0cf2 0x5e278dc2c91821 0x3c760828ebb9d76 0x16cc6604f1f86f6)))) (q (q (q (w 0x4143bf8ca49983 0x4409a4ca586f6 0x3c8e1108f029e43 0x19dc296840310c9) (w 0xdc464886f10d6e 0x169475980f51252 0x2c7904f258ff6 0x35ec24b84f7179a)) (q (w 0xe841f78d7d0bfa 0xc9a1f7cf230b4a 0xc14728449799a6 0x17721c8c39116fe) (w 0x388460e86fd146a 0x394c69e46fd8a62 0x1c46b74cd38d32 0x183a729c95d1ca3))) (q (q (w 0x3c863218239081a 0x3c1a6cbcb7f1b2d 0x4d2783c5a5193e 0x1a44ea4f2381ce) (w 0x6860d081c69e4f 0x3c7a37ec3430df9 0x33da794c1f7046e 0x3174506881f0d6a)) (q (w 0x3c1a40fc6590d02 0x324437886870d6e 0x34ca1f7c5a507de 0x393442746a38d46) (w 0x9fc45982f3041e 0x1cc43af88931ade 0x1c411b8f251e52 0x1694363895711d6)))))) (q (q (q (q (q (w 0x184a107c55319c6 0x3362309c5530b4a 0x16947758cd11a1a 0x200400783fe9923) (w 0x336476e8b2b0d6e 0x32462d28eeb1922 0x3b1a668c4ed0721 0x2a9451a4cd98d36)) (q (w 0x34361b88ebc99ef 0x1f02699c7c11729 0x16342f64ebd89b6 0x1bc742458d89be) (w 0x3b1e17286ae9d0b 0x11c276ec2ff0541 0x22423c4f078112 0x15642934f258ab2))) (q (q (w 0x15646634f2b8836 0xa5614a87969e5b 0x19ba2cac7bf0b29 0x1945d447bf80ca) (w 0x3cbe0328b209753 0xdfe1bf82ed07d5 0x2652798c5810bcd 0x31543664f339a9a)) (q (w 0x42407c870a9e6b 0x198420d84729e6f 0x3cee3308a629e73 0x3cf648e86391225) (w 0x3cfe482863911f5 0x3d06438863910cd 0x27ea56fc43515bd 0x349a4fdc5510b4a)))) (q (q (q (w 0x12c2374f438252 0x58419d4f4588f2 0x353e1bd8d4e82c3 0x2a7a3c1331049) (w 0x1d727a4c4e909e6 0x3b344a6475d80ce 0x9a40b04ecd8d32 0x2a4e1728a9282c3)) (q (w 0x23c27a5c34f1989 0x248a771c6c51dc6 0x228a785c6c51e16 0xd2443083631a8e) (w 0x351e7718f4b1e16 0x2472771ced1130d 0x351c4cc8f0b8692 0x244a6a3c6c51dc6))) (q (q (w 0x1b146a3895d0692 0x177458889fc9a8f 0x177629883631e32 0xec42bd8d0d1529) (w 0x29bc73d869913aa 0x33141b18e291e32 0xd8e7a58d4707b2 0x3ca444785b30df9)) (q (w 0x239c4c3886d00e2 0x3d2c362836312fe 0x17721b1cd4707b2 0x254c362895d07b2) (w 0xd8e5868d4706c6 0xfbc48e820f1759 0x262c47585530c86 0xd8c36286c71332))))) (q (q (q (q (w 0xd3c10788668bbb 0x154c31b83ef1226 0x25744ab895511c2 0x2c341b186c50bba) (w 0x1b141a18998841f 0x3c52107c6c7041e 0x38621b1c20f0d8a 0xd0c1f845dd96ce)) (q (w 0xd8e1078363069e 0x25da34cc9f3110d 0x23b44ca8959187e 0x1bf636286c30c82) (w 0xa824f9c15913ed 0x1b645d78627153e 0x317c37d86b50dae 0x18c436bc3c50d26))) (q (q (w 0x8dc2c7838a93ef 0x26c43068be91846 0x260c36688190ff6 0x194c2e2898d11da) (w 0x3ccc36b89a10c8e 0x19b41ec83c513ee 0x26544bb828d0526 0x146fc827a8527)) (q (w 0x2564439822f00e2 0x1dcc09888ed180a 0x22544b4833f054e 0xe0c2bd8587120e) (w 0x2fa46bb8c4b06e2 0x25dc3368f331342 0x369a1c5c91f132a 0xd0443949f7866a)))) (q (q (q (w 0xa34483823f000a 0x26844f288ec847f 0x7c11f8c4b046e 0x27dc4c684e30c1a) (w 0x1d9c4ca866d0716 0x1b3440c87fb1046 0x19144ac401f923e 0x1a4c5cd87e911da)) (q (w 0x263431f86fc847f 0x204400f423f847e 0x17144c1401f8d9a 0xa4c271c01f051b) (w 0x1e3c364823f12ee 0x1b264ca89770ea2 0x138e19e84e312ed 0x4344d081cf12d1))) (q (q (w 0x1ce44d881731896 0x260c36688231032 0x19b448f801f03d6 0x21cc0b288b50276) (w 0x57c0b387d102b2 0xce45b8401f92ee 0x7c1e286930a72 0x265411f84e3120e)) (q (w 0x31344ac401f92ee 0x25a438485b300c2 0x43407c88951342 0x5dc6518c4b01ea) (w 0x206439c89b102e6 0x24fc33686cd1046 0x256200ac01503d6 0x1c400286930fd2)))))))) (q (q (q (q (q (q (q (w 0x1ce40bb833f11da 0x17144c186cd1046 0x247c0f58015120e 0x7c3a7878b0526) (w 0x59c45a88730fa2 0x4ec0b2815902be 0x25dc4ca823f0d92 0x21cc3b98968802b)) (q (w 0x35dc002857b0b0e 0xe2c74489f71342 0x208c40c87671362 0x23b42e289830d9a) (w 0x25dc4ca833d067e 0x27dc782898c803f 0x1d9c3fd89b10716 0x260c36688231032))) (q (q (w 0x25dc4ca866d0b8a 0x8dc69580ae8527 0xa4c36b8647131a 0x1d0419d4293932a) (w 0x26821c5c8ed04c2 0xa34777837d13ca 0xd1448f8a2110e6 0xa4c1c583b111da)) (q (w 0x8fc00a801f120e 0x2f4200ac99512ee 0x175428385410b3e 0x4144b48be1112a) (w 0x8dc41a8ad701ea 0x2b7200fc8ed131a 0x7c56b851d0bfe 0x4342a58a1f13ce)))) (q (q (q (w 0x247a00fc54112d2 0x1cc40bc82050692 0x260c038810d003e 0x15042a3895912d2) (w 0x1b3c1a688ed0a96 0x25dc327834f10e6 0x7e00a899d132a 0x43411fc587157d)) (q (w 0x7c1a189068527 0xff200ac015133a 0x14ec005800f0022 0x141c2a08cd70b9e) (w 0x3d408689690baa 0x2d944178c4a803f 0xe2e3368237015e 0x27f2271c6c30029))) (q (q (w 0x1f42364c68f0752 0x173c007800b0022 0x20043648a351cf6 0x1cc450f8cbb112a) (w 0x364c038898d02f2 0x2684368810d040a 0x152c60646c99582 0x1b2636489590dfb)) (q (w 0xccc401801f1d4d 0x180411b8b7b015e 0x241c1a688ed131a 0xe2c4d0401f8686) (w 0x18c432c898d003e 0x1b244b48507155a 0xd244768907123e 0x267200fc34d0686))))) (q (q (q (q (w 0x187c00f80af8d86 0xa34439801512ee 0xd3c057401f92ee 0xada00ac015003e) (w 0x2e0200fc20705e6 0x300c1fd40af8d2a 0xcce0868172851b 0x149a1c5c6771895)) (q (w 0xcea364c52f1e86 0x81c2f5474182b2 0x14ec2eb844e8e9f 0x1e2e1a7897a8ee7) (w 0x245a3c7c6c512c1 0x50438547e98d8a 0x20ea408c485027a 0x210a417c20103d6))) (q (q (w 0x20be41788a303d2 0xa8244ac0550675 0x31a23a9c3c10ea6 0xb4c47f439f873e) (w 0x368c0bc491f91fa 0x263676f8efc927f 0x83e2d28d7d041d 0x83c362834912d9)) (q (w 0x83e1a2833d07e2 0x34bc5b4868119a1 0x28641078c5d041e 0x3682107c6d1041e) (w 0x169476d84e7099a 0x1b421a89aa89cf 0x32444cc84e712ba 0x21dc2df833d07e2)))) (q (q (q (w 0x13fa273c6c50692 0x4141a288f11d86 0x264410e8899131a 0x84c0a185f509ce) (w 0x214c43b85df07b2 0x1b1410781df0446 0x259a107c33d0692 0x83c19e83f10d8e)) (q (w 0x88e2e28960841f 0x2d441fd44e7841e 0xfbc67d80f71782 0x141c29e81a7039e) (w 0x19544ba41cf8b7e 0x73c4bd83ef8d86 0x9fa0e7c3490b4a 0x8dc0388b230592))) (q (q (w 0xcf40e782228593 0x170c64841cf841e 0xfbc4bd82238a7a 0x16942df82230692) (w 0x83c19e81cf09ce 0x83e3108600839f 0x23fa111c4090c15 0x20d2273c10d067a)) (q (w 0x3b8404e44ff973a 0x73c16985bf0b52 0xb4c1a4897b07de 0x173445641cf839e) (w 0x17d61a4897a87df 0x73a310c10d1b25 0x1ac6d741cf8b8a 0x73e1a381ce8cab)))))) (q (q (q (q (q (w 0x263604e82d31965 0x2f224fbc4f71bf5 0x57c1fd4a1980e2 0xe244e34a2182ce) (w 0x5dc00b8172938f 0xbb41c08674802f 0x30a43b64675840a 0x22447d4a9f9932)) (q (w 0x1546d34abf9082 0xe1c61540559bba 0x2b7635f8cd695af 0x3232175c2eb1829) (w 0x57c0794b118262 0x18625b3c50f0632 0x2f5c13f4b818c92 0x33ca5cec2f300de))) (q (q (w 0x1ac25e4c9e30d6a 0x193c3498503060e 0xdf40f58b9d108e 0xec41e28a35122a) (w 0x8dc321834f10d2 0x25bc5e485cd1156 0x2e761a7831b07e2 0x23f25e4c0e702d1)) (q (w 0xd344718b9d0686 0x2e764b286c712ce 0x14c4229864f0b6d 0x16de5ce86c712ce) (w 0x37ea5cec201167d 0x300e2ea8bd78b9e 0x15342378b970519 0x23fa146c44310fa)))) (q (q (q (w 0x196465e487d8d8a 0x1ba634086e8972f 0x1272602ceeb0855 0x7cc4a2449d8946) (w 0x141c0ac8c6e8947 0x10cc22d4c2b8a86 0x31be3688b6898d3 0x146a14fc101053d)) (q (w 0x1e046a04c8d8202 0x2d7e2d18b5e8f03 0x14ba648c6c31291 0x5944524ca38b4e) (w 0x119610084649967 0x2dea588c5a71621 0x42c3844b7b8622 0x14f42954cbd81f6))) (q (q (w 0x34362a0852a99a3 0x149a695c0711b61 0x169c2934d418a7a 0x328e2aa8ca29a8f) (w 0x14aa6bbc5031b6d 0x5544094d7d8252 0x3e43804155829a 0x368e03b8f008e03)) (q (w 0x36be3cd89b10dcd 0xfaa59fc207167d 0x17b26d8c2f303de 0x2ba6dbc4df0b16) (w 0x196468540af8892 0x38660fb8f1e9bf3 0x349a714c37d1051 0xdf475d4ea78836))))) (q (q (q (q (w 0x196454c4edb840a 0x3a9e7538cc69dbf 0x2ce62708b39167d 0x2892771cf4908f1) (w 0x141c6864efd89b6 0xa841b4833a9a1b 0x2ebc18c8b3104c2 0x13347754f0582be)) (q (w 0x3c56283853b0ade 0x3c66030803f02ed 0x2bf60388afd1645 0x3c7e2d8859f0015) (w 0xc92677c5a319dd 0x142c6034325820a 0x51402d82f4980f 0x1dc43b487090eee))) (q (q (w 0x16e1f583e70596 0x7223b4cbb11729 0x179a1b2c1c106ca 0x7ec1f5477783ce) (w 0x8dc64941fb8706 0x2e062ff8b809763 0x14a26bec41d1af9 0x49c6514f338b3e)) (q (w 0x36fe6df87f89947 0x17c03884a707ed 0x5e40d78521077e 0x1cdc38987db1752) (w 0x3a41fe43bf820e 0x7bc66f44a7805a 0x379417389a29753 0x1ea464c8bbf0eda)))) (q (q (q (w 0x1fc43d187391362 0x17644f088a10ff2 0x161c102890711ee 0x3d0e6f283e899bf) (w 0xfdc304860504f1 0x14644d88ad50dc2 0x2a7c1f482cf13ce 0x8143fc87a30ece)) (q (w 0x146c65e8b9501f6 0x30a448388f713ce 0x3bcc4f085871362 0x9b41ab854b11fe) (w 0x30d4229816b07b2 0x146c07d8703040a 0x30d447b88ff1de6 0xfde2c389e7040a))) (q (q (w 0x16e2304c68b1ced 0x2a54fc4870922 0x37ea5e0cbc1087a 0x30d62b784c9095a) (w 0x339250cca190bd5 0x16ac65a4ce58842 0xb840634cb58916 0x1ff63fe822285c3)) (q (w 0x20aa73bc21f1c99 0x2cea0a7c157029e 0x13ae04184eb1cda 0x14ea59dc6591559) (w 0xcc419b86c1041e 0x15044868aad0da2 0x3c4a107cb3b0a0e 0x173c6fd8cfb0b5e))))))) (q (q (q (q (q (q (w 0x141c59d820f1cf6 0x83e48686d10a82 0x23fc2ad83f11619 0xd8a198c90d041e) (w 0xcc43678c0d0cca 0x83e10788ff121a 0x3b345b443319bd2 0x3be473d8ccd0cb2)) (q (w 0x243436883310b66 0x39ec5eb420f841e 0xcc6346868f146a 0x18f452c8abb19d1) (w 0x187447d82e5045e 0x79c32c86fd0d66 0x16d463e8881120a 0x30d44508dfb0966))) (q (q (w 0x240473d85d90b9e 0xcc41a688d90b8a 0x1a3e0388ba48663 0x196430e8a590806) (w 0xd3446c88fd11f6 0x152c32f86ce9577 0x2434107891f1576 0x16842ea8dfa8cbf)) (q (w 0x272c32f88811002 0x2434107891f0da2 0x200616f82a08cbf 0x23f45bf894d0661) (w 0x197c15c8c030b6a 0x2434107891f13fa 0xa72198c9cd1396 0x300c2da833100d2)))) (q (q (q (w 0x247c4e689cb13fa 0x2402198c90d041e 0x247c198865f8b8a 0x247a198c90d041e) (w 0x272e486820f0b8a 0x29624e6c5b51805 0x23ec56888810d1e 0x1b4469f86fd139a)) (q (w 0x2434107891f11fa 0x23644e589010662 0x20f24e5c3d3069a 0x83c48f8c0300d2) (w 0xd3446c49cd921a 0x2be455dc07114b3 0x7cc19889030812 0x176445089cd11ea))) (q (q (w 0x247c2e289010b12 0x384c10788fd121a 0xe5c44088fd10be 0x1bf447d8c03107a) (w 0x2d04486820f123e 0x24344e58b190d36 0xcc627d8e30841f 0x27da4e5c0070269)) (q (w 0xb0440049cd89da 0xd861b086b30d62 0x2a82400c9e90bcd 0x2d5c1f949e996de) (w 0x2a861a4890a93ef 0x2b1a57ccce31619 0x2b1e5ab839d0d2e 0x300a59dc6c51541))))) (q (q (q (q (w 0x26ca5b7cc5f0f1a 0x1b0c4824ba586e2 0x278263ecaa117af 0x2434509c5871426) (w 0x2b443478881113a 0x2cf40f686471206 0x176460189011142 0x2a841a3885f0b8a)) (q (w 0x2dbc47d869318be 0x1a3e59d88ff18fa 0x7ea59dc4f318c9 0x2dbe4408b8f161e) (w 0x3a607485730d81 0x15c478a80ef0d81 0x141c07485290a56 0x1a0c6f940ef8bfe))) (q (q (w 0x37ec632ceeb0ae7 0x3ab441580ef015e 0x19142ff88d91b36 0x31f631888fb1e7e) (w 0x2f5c2218c3508dd 0x18c463e841b10b6 0x380c20a8c0298fb 0x13cc6014ccd8886)) (q (w 0x2e447458eb1199a 0x90c7824c7d98fa 0x17fc6cd8ead1056 0x23ec32288d90c62) (w 0x31f429f8b911e7e 0xb8626b82e08487 0x135e03380610e05 0x3cea63ecf350bd9)))) (q (q (q (w 0x1542264247848e 0x50c5834ccd9bba 0x33a63428df2960f 0x12fa38cc0830e31) (w 0x2f5a69fc419014e 0x83c4858d8f0d26 0x19445eb4d8f8dba 0x242c43e8c031b1e)) (q (w 0x35a26c7c6dd041e 0x6c28e4d9b861a 0x2ba120c2410816 0x1cc78040af8c8e) (w 0x242c2e2887c8817 0x380e36e820f1bd3 0x21f460186d1199d 0x333e36e820f1216))) (q (q (w 0x16d444081e71001 0x23ec2ec8c031142 0x242c2bd887d1b1e 0x3be447e86dd041e) (w 0x240c7018901199e 0x118401c843a9003 0x110479c403988b6 0x47c2964ccf80f6)) (q (w 0x3da701c41b0a16 0x38c628388fb0a7e 0x32825c1c1291705 0x32862a1814f02f6) (w 0x13840f8864518f9 0x236442088fb1216 0x9c4508d0d0af6 0x3284040807d0106)))))) (q (q (q (q (q (w 0x2060a7815302f6 0x16c447a82f316dd 0x2d442b78bc1068e 0x236408d8c4d0af6) (w 0x234041882b121a 0x23ec7188abf1b1e 0x2e3c4d9414f8a86 0xd1c2d888f503e6)) (q (w 0x15bc77c8dfb121a 0x15ec6158b510892 0x54e0a784530a86 0x100c29d842f1985) (w 0x20ac08d81530a5e 0x90c02c85430a0e 0x12c29d4153829e 0x2afe2a1817b8a0e))) (q (q (w 0x7c429d842f14e9 0x54c03e884109c2 0x150c283814f157e 0x277c32f824300b2) (w 0x119c602414f8a62 0x2f846868cd70ade 0x3354025882b0236 0x53c4858b830a76)) (q (w 0x197a0a7c5430a0e 0x2432040c14f0102 0x79c2f3858f1002 0x350c4208dcb1102) (w 0x2414221844b11f6 0x277c04086030d86 0x240466a853b0a62 0x56428385430b8a)))) (q (q (q (w 0x1dda040c8210fde 0x14ac29381250af6 0x1fbc04089031dd6 0x145429889df1042) (w 0x173c2e2890119aa 0x2060ac85070a86 0x20604082430d99 0x206040834f1215)) (q (w 0x272a092c12f1dc9 0x167c0cb414f801a 0x65e05b80d882a7 0xbec1818b570389) (w 0x24040f689dc838b 0xbee040885f0b8a 0x15ec2c78f271219 0x109c39d43039102))) (q (q (w 0x1dde00489bc88cf 0xe740af83190ea5 0x2940e489bd071e 0x3cd462b47538432) (w 0x241442f87531082 0x176460185cf0d86 0x20412185c51202 0xd1446c47539542)) (q (w 0xbec3a980f511ae 0xbee550808110be 0x14fc20a81250a5d 0xbec3a9c8fb1c62) (w 0x171448083031806 0x163c48642fb8af6 0x23ec3a98d8f1102 0x17144808c030af6))))) (q (q (q (q (w 0x1d746188bca8607 0x1fe4305860f1592 0x1cd439c87fb0f72 0x5e23a9c6350e62) (w 0x24143a980f51576 0x32544818bfb085e 0x49420184211442 0x150464f8be10a4e)) (q (w 0x81424c890711ee 0x20442f857b1806 0x23d42bf83030a0e 0x24042c7888105f6) (w 0x30cc46c47538b8a 0x23d448382e5172a 0xfac1da89409003 0x20ae10287a91346))) (q (q (w 0x12d40d285350a4d 0x136440082610ca6 0x1f044158b9511b2 0x20843f785eb09b6) (w 0x15fc47b84990606 0x208c3d187a9120e 0x141c2bd8c030d9a 0x8142ec88a10486)) (q (w 0x242c47a85c51202 0x20442f82fb0ea6 0xc0e3a9890b17ae 0x300c1818c1d1219) (w 0x1d4e26b87c28607 0x14a2400cdc10fe1 0x288439349419b02 0x42438049cb883a)))) (q (q (q (w 0x14ec2358c628e03 0x13d46d1446b99aa 0x277e32286cc93bb 0x26e43168c4f0675) (w 0x2afe32982611577 0x65419d80c503b9 0x41444640c5862e 0x7fc60f4b6f90d6)) (q (w 0x2f2e2e08dfe9707 0x12fa602c4cd0899 0x39ba60fc4230142 0xbb4615c13d0282) (w 0x1e8c39c83eb02ee 0x7ac4ef89451046 0x5043814c338c8a 0xecc3834c63827a))) (q (q (w 0x111c6e44c95876a 0xce619c870c9943 0x99c5ad82df0675 0x445be844c85bf) (w 0x17fc31584cf0e1b 0x2df6288850f001a 0x10a4661ccb10021 0xca430c8617096a)) (q (w 0x1adc00485ff01e2 0x3c6288850f0a16 0x3c419a8b7d0c51 0x57c38640f18bfe) (w 0x18ac314833b099e 0x1b041b486db001a 0x362ff831101e2 0x186430b84b51985))))))))) (q (q (q (q (q (q (q (q (w 0xce4090832d1aba 0x1b041b586db001a 0x3618885ff01e2 0x17fc1338c770541) (w 0xcb444240f1801a 0xc4407382df0542 0xcba0afc5ff001a 0xb0612586170582)) (q (w 0x34078815f1c86 0xd9a006c3110bfe 0x124419782a10a26 0x185c2268d5d0d0a) (w 0x3c6003824d083e 0x25220afc6c512f9 0xca640982df8d8a 0x2d6c13480f107f9))) (q (q (w 0xc442ff86290c4e 0xfea078c693001a 0x18640178d5d1942 0xc442ff824b0582) (w 0x2a64007402f801a 0xda436085091dd6 0x189422680530676 0x2ebc63b82a10622)) (q (w 0xb0634a80f10bfe 0xca6134824d0651 0xce630c8b1d07f5 0x9a419c83430651) (w 0x17fc00682c10c56 0x93419c42c181e2 0x18a4313826907fa 0x3c6078800d0bfe)))) (q (q (q (w 0x107c409834305bd 0x17fc07882c11942 0xff463a40f1801a 0x3419c824d0583) (w 0x32dc4ef43298bfe 0x372219cc0710c8a 0x299465743678896 0x93430c84250016)) (q (w 0x34188802f07fa 0x11242ff83670652 0x2a2a006c0f11bb6 0x191c006402f8a1a) (w 0x3c617383bc801b 0x21aa194c1eb10f5 0x23921b4c86905a6 0xcea1b5c8e305a6))) (q (q (w 0x22ba212c62f0df2 0x1852267c84b03de 0x2c5c446450d9dd6 0x144643e890a8a1f) (w 0x144e4b682d312f5 0x53a30bc6f3097d 0x1afc56e85270b62 0x149c2cf814e8c4b)) (q (w 0x2392313c5090a56 0x1b1447846958d8a 0x1b6e0908f468d83 0x33a20fdc2f303f5) (w 0xfec678470d8836 0x127c3a1488587fa 0xfac1f386e70596 0x7d224fcc991852))))) (q (q (q (q (w 0x312437441f5820a 0x34e2532c6811be6 0x35c42f385eb0afe 0x2a6660b851c9517) (w 0x2b762cb85a31259 0x55258ec5a51a5d 0x4c4092415582b2 0x1b6e09586da824b)) (q (w 0x2cea5adc5531a8d 0x141c6684b3b8cb6 0x2ebe31f8c6096fb 0x2b7a60bc0091969) (w 0x38f41b04adf8c7a 0x31262b08e2e86c3 0x3bf2630c65b1a35 0x18dc5d84c778862))) (q (q (w 0x71610c81c49943 0x3b5a2fdc2f30bf5 0xa441754caf81f2 0xbae66a8a828523) (w 0xbc2541c2071671 0x1c461942918522 0x127e611849e85e3 0x31a59cc11f140d)) (q (w 0xb5606e80d505aa 0x308e4af86391335 0x30ce4cd86331325 0x243265ac4fd1879) (w 0x20a265bc879021a 0x31ca28bc37d0a2e 0x15ca30bc6830c2e 0xff46ee4cc3882e)))) (q (q (q (w 0x66618c819899a3 0x30da045c30b0115 0x29045574ce98702 0x2abe62f8c3c9483) (w 0x1ad455982d10c51 0x1ff631f87fc85a3 0x26925bbc29716ed 0xffc6a44cf18d8a)) (q (w 0x137c5804d1b87fa 0x2a434584be9603 0x277605289dc8153 0x33aa682c11f1a09) (w 0x16b47264d2f8cb2 0x35ec2df8e009a73 0x1b144cc85530b5a 0x17dc4ba82d312ce))) (q (q (w 0x1b144cc85531182 0x23064ba82d312ce 0x23042fe81b913a9 0x1b144cc85530b5a) (w 0x6e64ba82d312ce 0x35ac1b186651a15 0x259c4cc81b90c26 0x17144ba82d30d8a)) (q (w 0x184e0b3833a8373 0x23ca460c66319d5 0x190c6d44d47869a 0x1b1c327899a9a93) (w 0x368e6c989929abb 0x83a6d4c6211325 0x151c68a4dc18686 0x37fc3418c709a2b)))))) (q (q (q (q (q (w 0x351c13685030b82 0x34542ff86490636 0x215445d85cb1b82 0xd3c43c820103d6) (w 0x31c61a489248c93 0x14742018a8f1701 0x5e43988a1f13ce 0x1c468a8c710c92)) (q (w 0x21e40868d4712be 0x154c4b78dc1069e 0x25bc6e0810d1b46 0xd3c43c8d470aa6) (w 0x18846e0464992be 0xd3c43c8d4712be 0x2bbc56f4a8f9326 0x14bc4be84031522))) (q (q (w 0x41444d85a717c2 0x338c1a1899b121a 0x257c1a788791a8e 0x2a3c4b789930c92) (w 0x13e45e54a9181ea 0x169c2fe8d7b1176 0x226c0ef81eb10aa 0x8dc79483bb0bf6)) (q (w 0x21e40388343121a 0x351c4c98643069e 0x2a3c4b78c7112be 0x17f21ddca910c92) (w 0x226c10d85030b4e 0x24341798f2910aa 0x257c03883430776 0x264c1a788791a8e)))) (q (q (q (w 0x1924547896f18e2 0xeee751864919ce 0x165e28485971915 0x2622324c3bb19e1) (w 0x2a3e678864919ea 0x2a463498ec91469 0x257c671869313d2 0x262454789930c86)) (q (w 0x18c44798cf10c92 0xd246784a8f9a26 0x37046784adf924a 0x377441a899295df) (w 0x10bc398899b143e 0x1c5e38b81730d8e 0xb725c0c69313d1 0x1b646ff84f3154a))) (q (q (w 0x176c37d85d30d72 0x395c13542dd87aa 0xc1c3044bcb98d6 0x2f2c19d83170542) (w 0x28a42fd840310aa 0x182627988f3046e 0x105c30a8bcb1b8d 0x13cc30489930d06)) (q (w 0xb7434d85d31bfe 0x198c1ea85db1702 0x1c5c09d81431176 0x262443c8cb7040a) (w 0x2bbc18d8a8f0c92 0x32a467888f315be 0x12406942dd99e2 0x182602683070146))))) (q (q (q (q (w 0x1b3a38bc34f19e1 0x145429887170ace 0x357416e8cf10c92 0x159e58482dd99e2) (w 0x1a9a324c65108a1 0x3d2423847178886 0x2a3e2d987789453 0x15a4310834311fd)) (q (w 0x2b7e229851502d6 0x38d2273c4e7122d 0x80423281770082 0x234c26184851826) (w 0x279c46687bb1886 0x1b3419c88191042 0x25ec03884090c86 0x144bb892f0686))) (q (q (w 0x1ce4301862111fe 0x212469c888c8673 0x5e423281df03ee 0x144b8807115be) (w 0x1ce4301862111fe 0x223256fc33912fa 0x2b7c07a810704a2 0x25c4136833912fa)) (q (w 0x180c31088ff000a 0x1412889708673 0x43408388ff111a 0x41e301826d01ea) (w 0x23fc00281cf12e1 0x946301897d0c42 0x2b7e19c87dd16a5 0x25f40838251122e)))) (q (q (q (w 0x23fc56f8a30820f 0x160c55c42518c42 0x2b2426180410e06 0xce43de87dd11a6) (w 0x24bc07d810b09ce 0x106083840912ee 0x3ee21c84071cb1 0x2fd2085ce35185d)) (q (w 0x1f34272820105e6 0x42c02184070ede 0x2b2462184c301f6 0x1ef43ee880311a6) (w 0x139c0208339000a 0x188447f810704a2 0x180c4bb892f00e2 0x1c92020c4090c86))) (q (q (w 0x242c47e83030486 0x1c456240fb840a 0x41c37e88fa820f 0x15046018cd701ea) (w 0x23f4283830301f6 0xfdc67140fb840a 0x90413b410b91f6 0x241408580711572)) (q (w 0x1fc4362890b0d8e 0x2e544d185e7059e 0x3bcc65e87510ee2 0x1e8c39c87671932) (w 0x146c10288f7120e 0x247c47e85671852 0x1fe44f0410b91fe 0x247c2b382050216))))))) (q (q (q (q (q (q (w 0x20c2085c8fd11fe 0x159c102810b147a 0x42e47e88ff123e 0x279c120c7f113c1) (w 0x23f448f85670216 0x5e2085c8ff040a 0xfaa128c1730f7e 0xbb41c0867b1b5e)) (q (w 0xb0c25e86908673 0xfde79a8aa08587 0x101e2ec8ef50bcd 0x13963728b6b1059) (w 0xbec040840710bd 0xbee550824307ee 0x42e28a85870215 0x37921fbcbbf1e85))) (q (q (w 0xc0c47e44e7977e 0x33dc37d45838b0e 0x1a4c2df86b5139a 0x108c297467b99e6) (w 0x1d461838edc8d23 0x19ee586864f0cf5 0x19ee33d85c511fd 0x1e82079c18701e5)) (q (w 0xc2c1f488410fea 0xd5442f820505ca 0x2a8447a867b1202 0x160c10741878d96) (w 0x83a1aac67b1202 0x1b2c55088f519be 0x217c07d867b1202 0x19ec480834d11b2)))) (q (q (q (w 0xd3c3658aa111ea 0x11140448dca8b07 0x349c0128a628edf 0x167c6fd47bf8d76) (w 0x160c57c88fe8f9b 0x1f7e3ef8cdc8feb 0x29d2420c4d91549 0x2862469c4db0862)) (q (w 0x2e045838a351082 0x8141a688d90d26 0x23d433d890110be 0x23fc32786cb1542) (w 0x2cf40c388d89083 0x2e046018cdf0762 0x2a8447a820f0d26 0x193c33d89010d96))) (q (q (w 0x1fd42a088fd06aa 0x2d0442f88fb1082 0x136c2198ae2830f 0x2106778870a86ab) (w 0x179a0c3c1871619 0x160c47f48f78fe2 0x19f41444187830e 0x29622c1c80d090a)) (q (w 0x158c1e3885f0216 0x1fd40c384530a96 0x2a8447a867b1202 0xcea085c6cb041e) (w 0x2e3c68041879372 0x2ca2107c8f51102 0x313c5a743c78146 0x144608585108ac7))))) (q (q (q (q (w 0x42c4858c3f10f9 0x182c52b845a8cf7 0x358c2d887cc8c17 0x100c56888fd024a) (w 0x28d410783010c16 0x2afc48188fb0762 0x20843d187fb0f76 0x243436688231032)) (q (w 0x2794217844b0892 0x2e643498e050ca6 0x217c33d834504c2 0x42c485826d1436) (w 0x49630f82611bea 0x42c4858da71721 0x83c092887c841f 0x42c48582610cf6))) (q (q (w 0x83e32386d6824b 0x11261508ab3150d 0x240417d80fb11e9 0x20442f85150b8a) (w 0x337c42f40fb91b2 0x1aec48088f513e6 0x194417b85c50dae 0x243447e812511b2)) (q (w 0x182e47d82fb9b1e 0x23d46ce8c5513bd 0x176448088a10d1e 0x182c6a6890d0b8a) (w 0x42c48580fb11fa 0x3ee288812511b2 0x1b3441087ef080d 0x20442f83030486)))) (q (q (q (w 0x21f432f810b1216 0x206085890b11fa 0x1a2437a8c350d5d 0xdc43498d9d121a) (w 0x1fbc1f483e705ca 0x7cc41188210f46 0x23ec17d88fe8487 0x236412189df0d8a)) (q (w 0xf5445080810a2a 0xec451a83c511ea 0x42c485812501f6 0x24040858de88103) (w 0x50471a40818102 0x1f0c26b817902ee 0x2f5a07dcbb5090a 0x206085890b0102))) (q (q (w 0xee45808c3101f5 0x42e0918e2281f7 0x732091c42f0fbd 0x3ea05ac0b501c6) (w 0x29406c40fb83da 0x90e34186ac824b 0xbee18486531879 0x2072181ccc91279)) (q (w 0x38f4357440789a2 0x14462e4809c89a3 0x1b4462e85990b52 0x1a1c26886f48c17) (w 0x197e6a6897489a3 0x19ee27e8651155d 0x2742fb85f109a1 0x35342df86930b92)))))) (q (q (q (q (q (w 0x16642d4809c89a3 0x14462df85108b33 0x2f12020c04112c1 0x7b450c45a986ba) (w 0x1a3e36289508bef 0x1e423e6c5d51771 0x168c34847f598ca 0x55e0ab8bfa901b)) (q (w 0x20764be856712dd 0x8b242fc33d0101 0x3ad46af422d821a 0x1486676852090fb) (w 0x2b1a440c0f904ad 0x2bb40fa48a187da 0x12c5ac41f5938e 0x12e27e8a4318b2))) (q (q (w 0x2c2a0d1c1a3138d 0xd4404048d9821a 0x1e063c0832486a3 0x11ba47ac5a3140d) (w 0x2acc1b744418882 0x357a47dc2a1078a 0x20644f388fd821a 0x24064f38d5e91ff)) (q (w 0x224a0eec4d503b9 0x1b0c43844d58d86 0x24163628b749207 0x143e362850f12c1) (w 0x259c0e486511141 0x8dc27f86c301ea 0x25ca450c8e312ca 0x4346c388e509fe)))) (q (q (q (w 0x13fe10e88a10d8a 0x19dc27f867b1421 0x16ac0538d3f0c2e 0x106427e83450a1e) (w 0xc6c0e785c5103a 0x143e362886a89ff 0x20c5ac864909e1 0x106424380070abe)) (q (w 0x143c27f885e8107 0x1142041c5c50106 0x15442d18da1012a 0x1c27e84870106) (w 0x172400540838b8a 0x10fc6dc44198b7e 0x13fe086878689e3 0x2232041c0830831))) (q (q (w 0x1b1404e44198d8a 0x11ba30bc5bf0b92 0x2f04007801107f6 0x22862a285c30b7a) (w 0x15145a885bd1781 0x16f42e1800e8a8b 0x242e3618814920f 0x13f445085450ca2)) (q (w 0x20e0418617120e 0x25d22a2c55111e9 0x25448246178d8a 0x20e34780830b8a) (w 0x20a450c6c312ad 0x3c3c0d040838b8a 0x1adc2bc836d0a5a 0x2e417141a1838e))))) (q (q (q (q (w 0x2d5c52441c784ca 0xbf610682fd060a 0x256a1b6c6c512e5 0xdcc4d645798212) (w 0x241e1a7887891eb 0x2622486cd550891 0x1c470c43bb8776 0x256e2db894e923f)) (q (w 0x21024d6caa70a65 0x24c2420c10901f2 0x13e42fe49cd846e 0x6a61c081a893cb) (w 0x281e44582d31119 0xda44b0862112a1 0x244a508c36b12e6 0x286e48d89150c42))) (q (q (w 0x3674518c9290fe1 0xb9c5454a4386fa 0x1ea41f582ed1493 0x21041284a5783e6) (w 0x35c42bf84db090a 0x2ae2420c5e70bd6 0x29663c287db0b0e 0x24a439887f11081)) (q (w 0x2a861be89289083 0x22421ebc3d713d1 0x2024f4c8890c42 0x50c2fb4005800a) (w 0x188437e89528bef 0x2abe1a7886c954f 0x2ab44b14aa7954e 0x193c733897f154e)))) (q (q (q (w 0x4345008b9c954f 0x2804654886c9403 0x258c16982dd06fa 0x9b4280884b1ad6) (w 0x15846714ab992a6 0x31ac41c45618d96 0x38cc16180a30d5a 0x2b1e1058bdb01ba)) (q (w 0x38cc311c6231071 0x193c31148398c9e 0x20e404f80d503b2 0x399c2398ac7060e) (w 0x82c4a9864f05a6 0x19cc3028c4a81ab 0x5d409f87090eb6 0x171c45780d500b2))) (q (q (w 0x1d8c39b88331c82 0x1c544478403081e 0x2a6442587830f0a 0x4345008327162e) (w 0xb4c16e837d0ac2 0x9b4499861f12c6 0x8dc55389711572 0x254c6128e6712fe)) (q (w 0xdf45ce40d58c9e 0xd3c1b1886d0776 0x2a8416e41d984da 0x1e7c0ec85b705a6) (w 0x1bc13f875f0ec6 0x114c136823705e6 0x2aba0ecc97f0c86 0x1c0464942dd8c42)))))))) (q (q (q (q (q (q (q (w 0x187c6f686730eaa 0x1586321823700e2 0x5d42e3813f1ba5 0x3c7c6b1862a82eb) (w 0x209c04f87d3089a 0x3d407c8dd30066 0x1584201840d02ea 0xb9412a820b1666)) (q (w 0x35bc07f827b115e 0x187c398875f0f6a 0x190c22982371266 0x212c494807112e2) (w 0x193c1a7886d03b2 0x258c1b183bb06fa 0x2a9c4b8897f05ba 0x9b406a84531cce))) (q (q (w 0x21b40388e19111e 0x25fc11b80d5069e 0x239a06aced11cce 0x20206ac0d5069a) (w 0x35606a81758686 0x7520ecca1b10c1 0x170400585ab014e 0x7564ad8960814f)) (q (w 0x25cc4a8862110d5 0x16ac2cd800a85bb 0xdf45258996889b 0x16de0ec88da8ac3) (w 0x312c2bd867714a9 0x1c543cd88330dca 0x171e1be84fd143e 0x1ad437d85f319ed)))) (q (q (q (w 0x193c6718cf30d26 0x2b840e440d581aa 0x18166ea8d088be7 0x23cc483862112dd) (w 0x338c2a086ef1326 0x193c1a18081069a 0x1bbc4af46239cce 0x2542311c64f0c46)) (q (w 0x22ea315c95f07e2 0xf5c1ea842f1626 0x25f403886931702 0x18ac76a88f3120e) (w 0x193c1a180d50c46 0x2baa311c34f069a 0x1e1441a4839840a 0x3bb434b8186920f))) (q (q (w 0x1bc4503839706c2 0x4ec28d857b0b12 0x241c39b87db0666 0x21242808c0f1a1e) (w 0x434102883900d6 0xdac4b989611636 0x152c40e83f106d2 0x35473386231ad6)) (q (w 0xd3432783430102 0x1cc20c3c34f19c6 0x188e1be83339252 0x190c5918f191ba5) (w 0x30ac1de483980e2 0x375443a83eb0596 0x1d7c3b18a1f0f3e 0x4243118b1f1072))))) (q (q (q (q (w 0x1c433a8ebb01f2 0x35ac4a888398c86 0xdf4560820512c2 0x25cc4978d871636) (w 0x354733861f11ca 0xd0c0408187069a 0x8dc41c4907802a 0x259449588e3129e)) (q (w 0x16dc1be8ac1040a 0x187c48385410a96 0x338c1a680d51cce 0x2040c38349069e) (w 0x221a2dbc0150686 0x152c1be886714b2 0x21bc6c1886b1d3a 0x35473385b710ba))) (q (q (w 0x61c1a78ce3069a 0x3a722dbc3430102 0x61c1a1808114c2 0xd3442e8e6710de) (w 0xf545c04839869e 0x256e06a864f120f 0x1e6c52b8a0190b2 0x20e43c28a1f0fde)) (q (w 0x21cc1a6885d07f2 0x3a741be80d5069e 0x20e60c383430102 0x20e44e98a431401) (w 0x1b2c42e886f1d3a 0xd0c04080d51cce 0x61c1a78ce3069a 0x193c48388a2830f)))) (q (q (q (w 0x287c6ea483981aa 0x1c43218a74920f 0x227c458842f09b2 0xf5c5488aa51152) (w 0x1a4c5c08a3512b6 0x193c7338839040a 0xd24671834d01aa 0x13645124839830e)) (q (w 0x28d41eb8aa5085e 0x50c32786931702 0x61c41c81ed0b6e 0x3c7c64f40d581aa) (w 0xf5e5608004830f 0x614085807307fd 0x141c2a0852680e7 0x16de5ca89a28217))) (q (q (w 0xea327c7ef166d 0x3c7c3484187830e 0x1e840eb46918016 0xe0439887371362) (w 0x18b4265847683af 0x142479944cb88ea 0x102e108840a9073 0x256e470840911c5)) (q (w 0x23ca500c00b07fd 0x1442654a1b9c1a 0x286c46d44cb808e 0x245c1c1888c9437) (w 0x10602089729487 0x245a4f2c21b13c9 0x28022a3c9190a8e 0x152c4af4a01801e)))))) (q (q (q (q (q (w 0x15044a84a55903a 0x152c4b04a598aae 0x257a52cca59129e 0x8f252aca550aae) (w 0x4240338b2115da 0x298671f8834847b 0x135a548cac112c1 0x298254cc17701f2)) (q (w 0x3547524a6180e2 0x27962d589e4954f 0x117a010c7510041 0x1bc222fc83f15e6) (w 0x176444f4aaf9ae6 0x2b1e36388e49573 0x381a1ccc3990101 0xe2428f4ac98b9e))) (q (q (w 0x2a9c4724ad18226 0x2b8e775852695bf 0x381a575c069155d 0x16d42d08aed8baa) (w 0x2b2e56586ae8b6b 0x345a577c12714a1 0x2ce257cc219061a 0x34a583c5b10a7e)) (q (w 0x318c59340d385c2 0x18c436b8bd49613 0xf640f689ee961b 0x1a6c53e86ae964f) (w 0x21fc6cd837116ae 0x2baa594c30d0b1e 0x2ca447986d11dc2 0xd1c42e80fb11c6)))) (q (q (q (w 0x20fc59385eb09b2 0xf1447688dd1a86 0x20644d888230e72 0x2c3436688210fde) (w 0x2bae1a488f111c2 0xd2447885d90d29 0x1b061a486c0964f 0x227a594c5d911c9)) (q (w 0xdaa575caeb164e 0x1bd455786871592 0x3b84557c6d100d2 0x173c5e04b398af6) (w 0x32b43f28b51160e 0x2d3e283853f01ee 0x21fc47186c111ca 0x2ce4479858f0b0e))) (q (q (w 0x23aa360c57b15d6 0x1b3436186310dae 0x2bae47f834911e2 0xcf4040834710ba) (w 0x27ba19ecb4f11c6 0x2bac42f4b3987b2 0x16c42cf8aec95d7 0x2ce457588e316b3)) (q (w 0x1fbc6b3433d867a 0xd2447886cd1042 0x2c3436083d913de 0x2ae41a488f1067a) (w 0x173c5118e06867b 0xcf44798ee10742 0x311454b8080867b 0x227c2d784b911c6))))) (q (q (q (q (w 0x173c7038aaf164e 0x291c42f46c19dc2 0x1b04479834710ba 0x173c57646c190fe) (w 0x1a5419e86c093df 0x335c77d856a867b 0xd2419e88f08d2b 0x1b062e288e4867b)) (q (w 0x2bae4788aaf8d8a 0xcf619e88e70692 0x2bb643f8b8915f5 0xe9a57dc6511a21) (w 0x2d2586cbd5015e 0x135c6318173059a 0x318a030c06700c2 0x11740bc8177003a))) (q (q (w 0x1f0c415872100c2 0x1e8c1028595090a 0x1274411874b0e72 0x67c28a88210f76) (w 0x108c0a98bcc80c3 0x3c7c04f873b08ce 0x307456440b58416 0xa9473742cd8baa)) (q (w 0xc8418f80f90212 0xf6c01983430102 0x23ac06a88f0854b 0x156420d86c8893b) (w 0x1b263288cb48b2b 0x202390cb110101 0x286c1be8ac98262 0x1bea588c8db0dba)))) (q (q (q (w 0x2532593c69b1a0e 0x253636886fb1d2a 0x236c560834f10b9 0x22da59cc8e30692) (w 0x2ce40ba48b7990a 0x2dae3278cdc9673 0x1c5443a82a507d5 0x2a4a152c1f30f46)) (q (w 0x117c3e181b718c6 0x1ef43fc8c310eba 0x1f942178407054a 0x28846828c7f08d6) (w 0x327c085887f1da6 0x2dac2bd857f0b1e 0xd0c1a7808110ba 0x3d4588889f03e6))) (q (q (w 0x335c47085d911d2 0x141c6b586310cb2 0x237459c8aad0a82 0xd2446d80d511da) (w 0x23ac56388f30932 0x135c59041b781aa 0xd0e1be877e854b 0x239222fc5871c51)) (q (w 0x6de0db8aa713de 0x1ce467807305d5 0x26ca235c5d71c0d 0x4c42f9477f8afe) (w 0x113472d81368263 0x4a440641378b4e 0xe8c040444d8aaa 0x92612480808747))))))) (q (q (q (q (q (w 0x202095c12b0101 0x6fc040432f865e 0x4d618d8134837f 0x202096c12d0101) (w 0x484040411d823a 0xcae19580808243 0x202099c1330101 0xcfc040432d865a)) (q (w 0xd061a08080867f 0xeaa188c3110101 0xc4c04043ab8636 0xe4e1c980808627) (w 0x202122c2450101 0x934040424b8496 0xd5e18d8356849b 0x94a127c31b049d))) (q (q (w 0x2b8404042538636 0x1ef65b680808be7 0x2021cac3950101 0xe94040415d82ba) (w 0x1de63bc8080874b 0x202406cbef0101 0xa9c04048cf938a 0x27166818080854f)) (q (w 0x349a1d6c31b0759 0x2ffc04049ef8636 0x2a4e5d580809443 0xa7209cc31b0271) (w 0x37c4040429d8636 0x2c4618d8e0e95c3 0x202590c31b1c25 0xf3c0404b399c5a)))) (q (q (q (w 0x2dae7088080879f 0x2025b6c31b1bed 0x36f4040441f883e 0x2e3e74480809703) (w 0x2e5a5c8cc610101 0xc6c1f84b978636 0x2e6618d8f2287e3 0x3a6a1b2c31b06c9)) (q (w 0x301c0404bab8636 0x1bce18d86f2976b 0x2025bdcb7b0101 0xc6c65b400d801a) (w 0x189618d8624979b 0x202313c31b0c4d 0xc6c0a746db8db6 0x2a3e5478080829f))) (q (q (w 0x2023dfc31b0f7d 0xc6c7534bd79b9e 0x18ae18d862a97df 0x16525e7cbcf0101) (w 0xc6c4a645958636 0x2060988080929b 0x259a098c31b026d 0x217a09bc96d01aa)) (q (w 0x207410e8419162e 0x1c3a18dc961039e 0x22b25fdc819022a 0x13dc0f4809d0b82) (w 0x35dc2fe8d7b1092 0x17242d5809c8b83 0x191423685c10b7e 0x15a44728071021a))))) (q (q (q (q (w 0x10641a3834510d6 0x20c42f8453162e 0x25840e7881d0636 0x124c6cd431b8d96) (w 0x124e46b81e91092 0xfb65ab83ed1c4d 0x15b407f861d1b0d 0x1bcc1f683f305ca)) (q (w 0x3fe47284b7097a 0x142c34186790a59 0x3fc0e489bd07da 0x22b424980f5182e) (w 0x172404e84f70b9a 0x169c22983c50b7e 0x23941a3886b0636 0x1c543b3821d068a))) (q (q (w 0x3fe04186cd1046 0x25f444689c710d5 0x155467743ed839e 0x1c5428883ed0442) (w 0xc6c07f86cd1046 0x19141a288e481ff 0x3fe42f808301fe 0x25c21f6c5b312c1)) (q (w 0x3a5a249c78b01fe 0xcba25ec629167a 0x2b8a1c9c3130726 0x25722b6c53d0a0e) (w 0xdd40d445c18ef6 0x15bc256892c8353 0x19e66568ee68bfb 0x1bce656811f0911)))) (q (q (w 0x31fa3bdcd1b1049 0x35c43e14ae39812 0x5b6084816d0e06 0x122b3c2d30acd) (w 0x1fd448d4bff801a 0x1fd606a89230c7e 0x195e22186571465 0x374a519c4191131)) (w 0x16ec6bd4c038ece 0x3b622ddc4870922 0x1fc41f48c310772 0x603c1f30f36)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8412152194057900466201),(5,119860593524869),(6,15504023604),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,876630),(11,1261025489527685125),(12,9887797135016103903245),(15,36573843402994766131306513),(16,7674683292164526555269),(23,1139534965237276850),(27,1324114368627269641),(28,6653437518339196800118881595760708),(29,68916741670855888258367620),(32,68916667879307815548166169),(37,574473699765052017080784183456),(42,15504023687),(45,239478005721006349672821270983615739864671376789094404),(48,18933044637618078144361474956838343467840006752307481013329936),(52,16980123837),(57,38219686411665389194155528105957163153),(64,66498779175494311507755060),(65,123708011126856),(69,62871780477323677411827857),(73,900812294652559497),(74,127007351972033),(75,250091696365714678103039680517),(77,2150158270771006118234128973406212),(78,981902380337037398),(83,68009678128039921961828485),(84,8117504253867792375965),(87,127008962699471),(90,4361245489508903837087314719416453),(93,7674633752569565028492),(98,510088727061811315073701036176),(103,207993875794555024665588318212),(105,591788537418144567137638875270),(106,2040039),(116,1017933926403055763),(119,69823915677937673894011027),(120,262462935697620345009482309662),(121,7748434234164989026331),(123,972895731106521223),(125,7140101458947501073167453675315225),(127,1013427576855535702),(131,29319845655349634978226196),(133,1121517267924459716),(136,623989487800123290906336002184),(139,9150553451591300604024),(140,8264848494286016135264),(142,86321663205428),(144,117107988783156),(145,60147638608557099930869782),(146,62871706577752443885592718),(149,117108257234996),(150,86321663090740),(152,68010231742031315801907253),(153,117107988668468),(154,5756068780064155664437),(155,116556286443604),(156,954848892909838389),(165,257520848017045989606123896840),(167,702645114753835061),(169,66196547657539709675143308),(170,84122774044758),(171,8523368657784918974599),(173,1116980128896811128),(174,968361341596360756),(175,138552827412601),(176,1040435979473903751),(177,21542936680),(182,3925075450783679209713823856126917268625047558),(186,2039860),(189,7969961830870466764935),(195,564565947767651439914572292244),(199,19647332235236435579551764),(203,62870636594538024132509831),(204,986374640124461203),(206,102265185853586),(208,2799066147986894791331911815439690567355891852),(209,37780887361960107594399764),(210,127558852591782),(211,1139534415213011140),(212,15089999660526313381934),(218,467994533489602041545992814728),(219,1135044006570106920),(220,1139537164662710374),(223,56825417196149820548546612),(226,66498041319241612252029068),(227,8781505959783715446919),(231,16980385985),(234,9187505487084370067540),(235,10367633169960086642720),(236,564564738362135384879714967593),(238,7637807818416556556438),(250,4611924725152235003912),(253,11806479192864413949969),(254,711654512695975969),(263,15504023745),(265,9150310206077084893214),(273,13134568226422340100169),(277,15089819494550180372486),(278,4612122914324513988633),(281,89464348029149190027550728),(285,11363649248705133256724),(286,3726571094801333297157),(287,563009333559468052),(288,1873566170973118496),(289,8781695140107338227888),(290,125905424130100),(291,8449626716386238996613),(292,95118829854772),(293,125905692565556),(294,125905155432500),(295,774711505958502453),(296,1012719580152844817852717539348),(297,1026913085091250229),(299,2150190453584585897409895756611588),(301,1324114368627269638),(311,1711436584655921197),(324,1711436585126027349),(326,574474001627545014367587459225),(327,174826644299806),(328,17614096561584327188257083269163991089),(329,4612172460519162552345),(330,1436706559140151340),(332,36558131129543863999906498686470004744),(333,871608923411475771952847912968),(334,864795044049289269),(335,14647097636781151133702),(336,12483674284),(338,8052809881137044388154088483864581),(339,8117535783463565893684),(343,4464580457792821968916),(347,4464580475937112850464),(352,8560329705969767465092),(353,138554371768461),(356,732891939054826197901163962393),(358,1139528917520285736),(360,9261337509272361509036),(361,16979255381),(362,515045321926098099812703469702),(363,138001461330070),(364,9335174023512558469308),(366,564565342824865011926733070377),(367,1116972980930379863),(368,131402243891334),(373,4665489063924366819391797042790548),(375,14610298719827592028177),(376,20106723552424035064771149813984206852),(379,127008761372873),(381,127007553233065),(382,8117436684477735870612),(385,38552277399015948238422725936553730244),(386,12953534641),(392,1466420),(393,12550823988),(394,25994340227052891329839108),(397,8301998720050741059670),(402,11363757328497979400217),(404,5829873724570430832665),(405,12684795956),(406,11074183220),(407,846774597487591476),(408,1139538262832316561),(409,1265567024655278121),(412,37782658519626953905217568),(414,12953387048),(415,1384500),(416,1253428),(417,1265580219130355732),(424,16711688244),(426,257522661590296898781246423072),(427,1116998271979683893),(429,684615317376630808),(430,10920940888539839766533),(431,19647332235236435579535368),(432,127557309030589),(433,9335079439123485098071),(434,5111711971772292256281481385705525),(435,1044962122311327879),(436,1139528367697231896),(437,1139528367697362984),(438,125358687854692),(447,11806208965891655467037),(450,11363433064927097757716),(453,1711498158917820469),(456,9335115465172194959549),(457,842263300809064500),(458,139100905914420),(459,139100905914525),(460,106115556941876),(461,123708749578264),(463,139102986444973),(465,103915459944500),(466,16979959860),(467,1026930677478531177),(469,7084401006900166230069),(470,1135012671898640437),(476,1585320401255964704),(477,138555176222816),(478,3910993502291873857566),(479,8701401335782853755795872046882841),(480,12953575596),(483,7674624745370176069774),(487,783720903834050612),(488,1040429382202810518),(491,564538440425052069116923682841),(502,9335047914472962965588),(503,123709420126238),(504,1139537709519003701),(506,80273342496835),(507,3568500365629846266118971612470086499058311193),(508,548888),(509,108311694327940),(510,109411205955716),(511,116008275722372),(512,124804368744580),(515,126457260597391),(517,7674561691126296838279),(520,138551283908638),(521,11953940561512800755716),(524,117658214146076),(527,8560320698774203703348),(530,8523413684433196466326),(532,954875284611965060),(533,1026932878649892996),(534,574473094970082798742581878982),(541,12027736550504854511622),(544,70125667467950870096281735),(548,124258908225708),(550,1013427027905290373),(551,1035941177416278150),(552,1035945575865442438),(559,15385147560759206092853),(561,66498779337646440900501652),(562,10330469437794794242065),(563,8449599695888791535749),(565,8043748802218710786088),(566,4464580457792821952520),(574,3088713),(575,1513259508011958288),(576,4464580484184322637832),(577,269902968788186869195566759980),(578,15053020595190753755202),(580,112709740839044),(582,12130544221903226470881691335905116169),(583,113809252466820),(585,963876433397809238),(586,120406322233476),(587,1607818055877165076),(589,229253879308365),(590,92367030632488),(591,517282369375186869726752533728843304239136),(592,24483625863555102978187268),(593,36573843402994766265679903),(595,896314743211597958),(606,71939646596772011642847398),(608,5030552625516973389041000359534712),(610,86441184830787891767754774),(613,574474001738252496559116836999),(615,8264852992934283845665),(616,9335092956520376442966),(618,126454307168284),(619,14647043593583743614985),(625,8121049174),(626,563016480854868028),(627,381133864946563473257242248670869387993113),(629,534852666298923245296348700805),(632,8523409190731120189636),(639,1697903792319922201),(642,99135754491495030840434713),(646,71335183677961896652873934),(647,117657945710616),(648,123709421092950),(649,1139547059529613432),(651,126035128763687424691183637),(655,3394583752918306299924),(656,901323111316264702221071253524),(674,1013427027905683604),(675,9187455935386055524416),(688,309515538592784010789588803604),(689,69823804911888343156179095),(691,8322211925),(694,69219305198682468769243342),(697,127008962617540),(698,89464347903039054343880711),(699,74959046177398833338679416),(700,2150158270771006118239077379776518),(705,67798335410197147198151780023988142124),(710,12986944719391476154397),(714,574473397349116154738472329269),(715,1031448024424554697),(716,9335065932723589333078),(724,402911604102222175156457729655256865980422),(730,9335047915023457558568),(731,8194885793540530675556662273974297),(733,76170628643448888942133404),(736,693321382779867144933582512148),(739,765117070277910379577909714997),(750,76473081477266688846233745),(752,968378385436033183),(761,103915527053364),(762,117660697165910),(763,29319661219451688064376857),(764,139103724806301),(765,31434469571377318393446417),(766,1117014217650192504),(768,15436906723),(770,3434484919370786177160433809689903797452718084),(772,6383325638612743233671),(773,1139536614907363414),(776,235851754471456),(777,968378385436033159),(779,126458199482470),(784,3726625148993387438105),(785,10367633174907889033257),(786,534854479835226631924347887669),(787,66196658576715272812552245),(789,69823362190011879207272501),(804,8597146621932096512134),(807,194067829268500),(810,10330361345906179227665),(811,1071983719337238697),(815,1139528366220427350),(820,9150634525732254580777),(821,15089914069593136472110),(823,15089828501747556081668),(824,1117016416337518712),(825,732949363142068955020605325318),(826,2535558721303479567159450793091080),(828,5030582340612753309935096401281144),(829,127008694149313),(830,1639370194458083372),(831,1639378441399271468),(839,117661166936136),(840,65894427121817113412665477),(842,5030592245342030360152408532910228),(844,1445711009750097961),(847,127007486189734),(848,1873533183275270192),(849,139103859122389),(851,70125630574459423940616337),(864,123706333118504),(868,127008694149296),(875,15571148993),(877,959348643239198744),(884,139103724937380),(885,13134568225872583925796),(887,16980443367),(889,544758907139062834766384636038),(894,16711868617),(895,154484940767252),(896,14499438108649850052614),(897,1787965337157812228),(898,563000535318700052),(899,1751958533056086060),(900,1823994134176776196),(901,1842008532686258180),(902,1040457422299799725),(903,229252201357332),(904,614087172869493151178835959868),(905,3514653),(906,3547445),(907,70126220901798828529885329),(908,950370032562618505),(909,1585320400450224143),(910,3318029),(911,623989487689483388551901184148),(912,1013428127953821748),(913,3547409),(914,544992736026787872),(915,1040449725718405270),(916,8781690634858913194150),(917,3252503),(918,1337626270712234020),(921,3449113),(923,3514649),(924,3547417),(925,990910129817288852),(926,3318043),(927,3416349),(928,968378385436033177),(929,262470492037476332793191841836),(930,3547421),(931,3383583),(933,3547423),(934,4464580493531446517785),(935,1585320400517603345),(936,12483698833),(937,2150158270771006149771421596925961),(939,3252519),(940,3285287),(942,99135754586070623149301765),(944,3449129),(945,3481897),(947,3547433),(948,17613609744133712665672854680073576454),(949,14352044320389790793794),(950,1783483730447679532),(951,534855084150575985353580265617),(952,1819512527466643500),(953,569517707998579934007720591494),(955,544759509646406076895413239941),(956,8117535783463230349364),(957,7969961794035753451544),(958,17614096554156082120596519043035627536),(959,563003285842657312),(960,4612122896730717134873),(963,207261498900500),(965,117658012811350),(966,127007351972016),(967,117661972242516),(968,981897982156210240),(970,4464580495730469937225),(972,229252201357348),(977,3547457),(978,3219821),(979,62870636653085369849487496),(980,11806479192865621934111),(981,3252549),(982,3318085),(984,3252551),(987,3449161),(988,3481929),(989,3514697),(990,7969952822025031721012),(991,4706086068968265568331063597539381),(992,14942340130748496445506),(993,14610298737421724516418),(994,1071986467646316689),(995,14942295089804420415504),(996,1441187618040832017),(998,136353871921272),(999,186922681524277),(1000,80273342496875),(1001,7637744768021773295756),(1002,229254349103124),(1003,4612140928723895984157),(1005,3514709),(1007,29319845718415974894657558),(1010,756685010740740136),(1011,99135754568056224505602065),(1012,117660630065216),(1013,1026900988382969956),(1014,900800198816596040),(1015,3514721),(1018,571994192466255506777087483968),(1019,954843394345042004),(1021,3416421),(1022,15532703504998760882249),(1023,37782658488106155097006109),(1024,1589824000480419869),(1027,864771401797632064),(1030,4624934147632914851794180778467380),(1031,1134987379439861884),(1032,2150158270771006118226982751887364),(1033,963850593599782998),(1034,1035908187637710950),(1037,1117024114060132472),(1038,138552828133500),(1039,1139547610292125864),(1042,684627416702812184),(1043,1008886589873487968),(1044,229256563753020),(1045,3568289390562598732611920067987327424508715033),(1047,864777999537676313),(1050,1387164214124421140),(1052,986407079945412756),(1054,16980222140),(1056,1393940871415209480194240137420358345258434585),(1058,32040297616812779986280454),(1064,1711436585125765173),(1069,1031445275377049801),(1071,1581108),(1073,1031441426146336915),(1074,107598382910851808959569961),(1082,96718677692073663508422681),(1086,37782510914135971355328529),(1088,144296838723706290205792430200727596605444),(1090,69823435981488475943780484),(1091,1387164214594281513),(1098,896320791397974151),(1099,30527775292244086824968224),(1102,139101979811997),(1104,126457259958344),(1106,97867676246166),(1107,711649014467035166),(1115,3969676942344038088528525418889584890446413828),(1118,1031448024021803144),(1119,10330361346455935041543),(1120,136904298913993),(1121,20251647521559262446026768),(1122,1134992872366907445),(1123,8301958157414907936913),(1124,1139547059462332536),(1125,1031442526463713481),(1126,1878069770868924493),(1127,7969952822025367101492),(1128,1135034664748851407),(1129,31435650370187261385113608),(1130,563003284097843229),(1131,4464440851152645595156),(1132,1265562078530674713),(1135,1026930674324283433),(1143,1711473419906539573),(1146,11363577191111498047513),(1147,228704928890912),(1148,8449581680390435315848),(1149,7121289987050045800602),(1150,12544348973407935045657),(1151,13909408034862441865241),(1152,1878069770600488980),(1153,126454038732824),(1154,15436791929),(1155,1878069768050090020),(1156,3568263527607189246879915393821370851401130001),(1157,1035908187637710969),(1158,8560329707624404238508),(1160,1035953266741813289),(1167,22065294523409887335260185),(1168,12544200348022356475909),(1172,1878056573977665577),(1174,1117012568181407864),(1176,1878060425221546020),(1178,66525352976425),(1180,1116976830361927800),(1182,1071984270032773325),(1183,25691887514808089223266312),(1184,66498779337617298539855896),(1185,15101165703),(1186,4464580475937247166496),(1188,1116972980930379896),(1190,76473339677658669340917813),(1197,7822320299544079278120),(1205,107598235323379624643567657),(1212,15385147562959034818633),(1218,1585335794820947993),(1222,9335034403677772824780),(1223,8781690634858912858263),(1227,93091014645392451370721300),(1231,5608368697541545656344),(1233,11806353092076257017881),(1235,3579028655863706583048),(1236,154487894016032),(1237,3210048738393241862152),(1238,3579082729298824790038),(1239,3383639),(1240,3416445),(1241,563003285909766176),(1242,563009333559468064),(1243,563005485268705312),(1244,1071984270166614182),(1245,129757875667113),(1246,544759509646406076895413289100),(1247,1130524467246309524),(1248,10330505479785952755729),(1249,16980476124),(1250,8449599694788474642484),(1251,1387177408263856153),(1252,1540278906014392345),(1253,1040449725718405317),(1254,15385071003414905135145),(1255,8006751685094735937600),(1256,977365239832674376),(1257,977347095474798616),(1258,16980345020),(1259,27807507699133690547486740),(1260,4612100385331193577503),(1261,1139538264443191472),(1262,61964864567030738534408327),(1263,206716306792489),(1264,1585335794821406752),(1265,16779108542),(1266,1013428677172764817),(1267,3416405),(1268,564561109960881122918252380185),(1269,1139538264443338948),(1270,8707894651363880632489),(1271,70126147096801535897665589),(1272,2892097),(1273,1040449725517078681),(1274,30527332484806378459922440),(1275,7121298993149788815517),(1276,3449173),(1277,1139534415078727881),(1278,16980476092),(1279,8486529217774857560160),(1280,981900731069595794),(1281,160950945671151468505186172948),(1282,9335025395928627650708),(1283,1139528367697264668),(1284,1013430875927609497),(1285,68009641365164960433545370),(1286,139103590645948),(1287,968384434159108228),(1288,5132014195067140420346216924758069),(1289,4612231009514147192864),(1290,10921224683490514436137),(1291,1441256895997812768),(1292,29319402933491865948987414),(1293,9298023796647515365416),(1294,105015844151461),(1295,3416373),(1296,968391031362986036),(1297,139101979771037),(1298,3579060207452397240342),(1299,2793781),(1300,65894427067769522454855813),(1301,1607840598483181641),(1302,29319845709414273399390228),(1303,7969952819276588228755),(1304,1589826197825953833),(1305,136353804419100),(1306,1564844),(1307,2398346974700163596320),(1308,9297843613625530097688),(1309,3449209),(1310,1932112966128934944),(1311,8264843959344669401113),(1312,9298230997419579539653),(1313,7896071240446439505981),(1314,563000534983155732),(1315,563003283292266521),(1316,3925101313739088660782903041323520759519584288),(1317,169882935853116),(1318,4612100382582011887636),(1319,1711436584387575837),(1320,7969952819276588228756),(1321,64987179116064012466552977),(1322,1135044009858662472),(1323,479170744280076426255279550720858522984479),(1324,1121515609998917704),(1325,136903425425432),(1326,9150490359409638965264),(1327,209460992057380),(1328,30528070408617470172774420),(1329,8560320698775009566884),(1330,9335092958719869878472),(1331,8560262140434176311432),(1332,8560262144832491298952),(1333,563000535318700068),(1334,563003283292323869),(1335,711652310518341665),(1336,136353871233054),(1337,70126147164368727669645445),(1338,31435650338658765257310216),(1339,1062977069368320165),(1340,76471494859125663271723153),(1341,927837191354343567),(1342,208923115102268),(1343,959382182504931349),(1344,62871706505693199774892168),(1345,29319845655362830996938769),(1346,1878069770600489028),(1347,137454121795771),(1348,89464348029142593159110694),(1349,58488567378209362339718681320772436000),(1350,1531277205324603421),(1351,9335020892328060756020),(1352,529902414494705247877689942041),(1353,797224555756265524),(1354,3579082717203660242976),(1355,436895896656142365),(1356,8052809881137044388154088483897365),(1357,869299193498804257),(1358,2398355985748044546068),(1359,1135030266232430748),(1360,15385147562956887072809),(1361,4612122918173140230176),(1362,130857454665901),(1363,136900472660008),(1364,4612172442925433061408),(1365,972895731307806868),(1366,136904768676053),(1367,123706333405224),(1368,1071984268556165296),(1369,16845750444),(1370,517249969057446105599272303691146228449284),(1371,27808430090378922017587208),(1372,118208774602782),(1373,8781695141206312861862),(1374,9335097462319832858797),(1375,1071983718330515625),(1376,4612122914324849532953),(1377,3726656680787848798228),(1378,3579082699059235029000),(1379,117659019305000),(1380,117108525670452),(1381,14020597467091594879068),(1382,208919893876828),(1383,10330613552982870114321),(1384,4612100396326914007069),(1385,1531292599292960836),(1386,229256563695693),(1387,1387177408263987241),(1388,1117012568382709880),(1389,1044961022799282245),(1390,9150598491986426708088),(1391,136903560331304),(1392,105557411659800),(1393,534855084593338399711531925639),(1394,139103389237435),(1395,1261083214357930004),(1396,1139538264443338916),(1397,136354542714920),(1398,102764893475897357523132456),(1399,7969952819276588228761),(1400,1071986469257322701),(1401,756683907134595081),(1402,71334740861516989099909265),(1403,864776896871931929),(1404,7674768878700193783944),(1405,1071983719337238694),(1406,250085952787394322802864758806),(1407,1585320400853147677),(1408,12986944723789791436832),(1409,16779165889),(1410,846822926480880858502045941847),(1411,7933059331129169125523),(1412,8052809879020944493906429049200644),(1413,154487558414356),(1414,7933032306780410945641),(1415,176480005619772),(1416,8264825944947502260245),(1417,3579060201952221798408),(1418,123314344747336099095494722),(1419,68725181423645),(1420,16980492478),(1421,136903559659584),(1422,1139534415615606868),(1423,10330505466592283009046),(1424,702645110458195989),(1425,89464237222577360865640456),(1426,62870636653085369849487502),(1427,137454792868015),(1428,92369647747112),(1429,8449599696438547423365),(1430,990909030104334357),(1431,89464237222577360865640473),(1432,137454121820307),(1433,117108659953811),(1434,1040437078246555688),(1435,235299515310100),(1436,5608481308422950846488),(1437,125907840344240),(1438,130857454641328),(1439,11806353092076122742801),(1440,16711360564),(1441,113260906135695),(1442,1878069769794920477),(1443,7674633752569565028488),(1444,68010047252095123510665352),(1445,2150128559605231334346751075393563),(1446,963857191877664901),(1447,66498853138133532540117032),(1448,118761685827731),(1449,1531279404348022804),(1450,1117010915222388856),(1451,106115557081245),(1452,8154429271608770404392),(1453,9187491975735597891741),(1454,1035937873579024425),(1455,8302007727800557576352),(1456,9335065929974206242976),(1457,1607802660835196936),(1458,3481957),(1459,118207835963539),(1460,139105000005820),(1461,139104864895028),(1462,626467786025566774629265080373),(1463,7895909108658213396501),(1464,1071983718196297894),(1465,1040457422434017446),(1466,126458199482454),(1467,1135012671898640540),(1468,8301827554674377588872),(1469,139103389237300),(1470,1013428127954141332),(1471,139101174472878),(1472,1139536614974103604),(1473,68725986828317),(1474,4464580475937247068192),(1475,93096623194273017586163732),(1476,6198808653876867432469),(1477,8412616104406569263134),(1478,8412670170691841892436),(1479,16980434996),(1480,1139536614034841652),(1481,9298185943824139755625),(1482,14905446628855839596585),(1483,75264081897717704300724277),(1484,5756068781163868618805),(1485,15504023721),(1486,11806208974137992618001),(1487,1139540462392541341),(1488,4612100385331260817440),(1489,37783396443450692686323737),(1490,851249055560073248),(1491,3394583733124747919368),(1492,11806208975237504294929),(1493,851272699623800885),(1494,136904633532440),(1495,99136381775375726545518600),(1496,3837377668280903606292),(1497,8782540869556344792471200375939080),(1498,972894630654926900),(1499,563003285439774740),(1500,1117010918913966200),(1501,9335169512215812751480),(1502,1711436584051941421),(1503,983009019136208714960300400665),(1504,981902929958609095),(1505,307041168527758110209454997532),(1506,207993875794555023565875363844),(1507,193528878342176),(1508,7895918115861831000198),(1509,4848070368971887026478075889385639),(1510,9297843628468399939605),(1511,8117540287063797243956),(1512,564566552341255224669725327508),(1513,1117010918779379832),(1514,1035937876733272169),(1515,138546787024920),(1516,89464348038143194538647559),(1517,62871559003799854209179781),(1518,539803519761609985081052635269),(1519,118211727753246),(1520,1121517267924459668),(1521,118210922348574),(1522,968379483134885918),(1523,7932996253789706584092),(1524,208924121587772),(1525,138553901154425),(1526,125358754791454),(1527,4706086069875033720002935811768373),(1528,176478126571552),(1529,14428954654),(1530,257506036793998641153001570312),(1531,1585335794821242909),(1532,563003285440004128),(1533,1697903792789823493),(1534,186923151433795),(1535,8522832658500157775897),(1536,8560262140434175893637),(1537,71946574895017068197679018639521529860),(1538,117661167575174),(1539,38000224642142680950745534671567756873911289323551),(1541,37480722203628425615786028),(1542,16711876809),(1543,1139538263033618577),(1544,32038895664264827462058000),(1546,262470492148165809933201719312),(1548,66498484090639526938181777),(1549,16778772655),(1550,16980287693),(1551,71334740884036637108084869),(1552,1135025313731870844),(1553,9298194951023394496617),(1555,1878056576125411401),(1556,1711436584052072507),(1557,2150098845719631791801134525636612),(1558,118210385412126),(1560,1585320400450560032),(1561,9298194966416557285481),(1563,11806208974138261053457),(1564,122105418783588687511167017),(1565,138552894521374),(1566,127558852673712),(1568,69823804974946434722029711),(1571,127008761258182),(1572,76473708396327772757753880),(1573,1711436585125814325),(1574,990910129817329812),(1575,13423403159),(1576,8486204891529061244949),(1577,981886983952621719),(1579,1585320400047513617),(1580,126458200121478),(1581,1387144422915022868),(1582,139105000005852),(1583,15503728817),(1585,14647012049144898576388),(1586,8523427206229543993549),(1587,563003283292291101),(1588,99135754595081671299113028),(1590,126457260597382),(1591,16980418748),(1593,125907840344228),(1594,127558852821190),(1595,3579060206902842753046),(1596,1585320400517603359),(1597,1062977070912282788),(1598,4464580493531446640672),(1599,972895731307823254),(1600,130857722839121),(1601,136904567431369),(1603,32947139744644019507281964),(1604,1391669466240679972),(1606,1531274456545533971),(1607,1035925232349929606),(1608,1116972980930379879),(1610,14352044306644888551455),(1611,12544240884268099248148),(1612,114859759342597481028755488),(1613,1126026915805282482),(1614,2213847997219260776468),(1615,990910679573217413),(1616,3800484180133484503060),(1617,1013427027301343385),(1618,3578961113414436593686),(1619,12544222866020157857817),(1621,65289853509024612403519621),(1622,8117540287063193264261),(1623,3209972179399069605907),(1624,127008761307337),(1625,118209446723743),(1628,136354877866071),(1629,1387155418836803613),(1630,14942245541958624911366),(1631,1139540462862344349),(1632,1139548158973976733),(1633,127008962617545),(1634,16644882519),(1635,8449581680390569533588),(1637,1139548160517480621),(1638,1040457422366949576),(1639,69218862422775455957721223),(1640,1040457417802956932),(1641,16980238525),(1642,972895731106570390),(1643,972894631594926228),(1644,127557308899473),(1645,1071984268421734569),(1648,13134545706772720951337),(1650,8449622214436684669076),(1651,16711983320),(1652,11806479192864682352657),(1653,136904768757975),(1655,1013428677710028960),(1659,130857454665919),(1660,14314894102872073764880),(1661,1139528917520589001),(1662,8560262141533687939208),(1663,70126220906298579530875015),(1666,990910679572783251),(1668,2150098845719447346883892655210500),(1669,136904768757973),(1670,1121514519011033236),(1676,7563957791726800871560),(1677,7969961797884849471620),(1678,127557242003632),(1679,11806353092076257116189),(1680,68009493665100585403318407),(1681,16980418780),(1682,9335083944373252595860),(1684,27918278760),(1685,84627943648308485461057558),(1686,66498779238544706290983045),(1687,136904567431383),(1688,136354475016279),(1689,2150158270771006118245676664365097),(1690,4464580495728322191401),(1691,711647912471830561),(1693,981897982155882520),(1694,16980492460),(1696,8302025743299115630788),(1697,1585320400047562769),(1698,1878069770264682541),(1700,89464237222577361335427080),(1701,136354475982944),(1702,16980435134),(1703,11806208975238309601309),(1704,13134550210373489336356),(1705,123159664599136),(1707,414377898989232148),(1708,1000352269719158943043914375200),(1709,127008962699465),(1711,1531292599292960788),(1712,12986944727637813362705),(1713,1022438075987951764),(1714,8449599694789079015572),(1716,7121298999746992775313),(1717,16711852233),(1718,136904768757961),(1719,10330568530181138620424),(1720,193520556679200),(1722,1130524467044843668),(1723,1013430876934512785),(1724,126455112474664),(1726,7969952822025367265413),(1727,16980492481),(1728,977398225181523992),(1729,1121515609998917656),(1730,9150292209824074612856),(1731,8412679160296561352741),(1732,544759510679549850211432243333),(1733,1071984268623061157),(1734,1008926177124515936),(1736,1071986468787191953),(1737,3726625148993387438100),(1738,10330469431197724491796),(1739,139102986444974),(1740,954848886466486293),(1741,869299194304897169),(1742,12987070831176964382751),(1743,990909029500002437),(1746,1044948926493753519),(1747,15504023718),(1748,623990693146725068796143673369),(1749,3579082717203525926944),(1750,13134536690777708732457),(1752,11806208974137992667153),(1753,15385039467770274029609),(1754,11363649245956354154516),(1755,12987070831176427577376),(1757,11806353092076256960529),(1759,1589817402068475933),(1761,8523368653936024666308),(1762,1711436585125814331),(1765,534850246823776878918754173062),(1766,10920940892388331790341),(1768,127007083511974),(1769,49183545467200383874201322732220628996),(1770,1387177408666705956),(1771,11363487112520941248532),(1772,8449622206189340754073),(1774,15504023750),(1775,10330505479785952739345),(1776,1013430875927584921),(1777,97868078956694),(1778,14610298723676822274079),(1779,1040457422299799716),(1781,940944446718610369150523506732),(1782,99135754523020228232028167),(1783,123151745187864),(1785,129757876101316),(1788,136904567431381),(1790,14020088505352013185053),(1791,1135026966690889852),(1792,1035947774888738918),(1793,8449599694788474675347),(1794,127006881947814),(1795,981897982156013608),(1796,14020088505352482988085),(1797,14905446628856040955950),(1802,5608458752490387791896),(1803,17614096554156082120668585983056642079),(1804,2398315440155648008200),(1805,17614096554156082120668585983861948447),(1806,1139536614974365892),(1807,12819202207),(1808,16980345005),(1810,16980484327),(1813,9335169515514951745656),(1819,9150287705672744869909),(1820,1035908187637710935),(1821,139104999932095),(1822,12819341489),(1824,10330568530181138620436),(1826,136350113136736),(1827,1117016417478353016),(1828,9150598489233889042552),(1829,12986944727637813633041),(1831,702645111263600673),(1832,84628017435291377369079833),(1833,5679688767732671858479633814249497),(1834,136353133355128),(1838,1607906569784827977),(1839,1337624618693206057),(1840,136354543009912),(1841,1008927826794610844),(1842,15975119076206586167301),(1844,5679649156072255238051612384763926),(1845,136904834859108),(1848,215427258907669953401432776724),(1849,136354542321694),(1850,1139533865255665820),(1851,1013430876934185105),(1852,8412471985919958523928),(1853,16980238526),(1854,126457259679816),(1855,26296350424615404213313556),(1856,1878047778220187677),(1857,126458870366295),(1858,89464347903048400192700433),(1859,10330469431197724475400),(1862,8412417925680926089244),(1863,1035953272043544681),(1864,1139532216055480348),(1865,139102986289309),(1867,124809201172684),(1868,16980091037),(1871,139103456428220),(1872,10330613552982870097937),(1876,9150490368207477612664),(1877,8412724196295184293984),(1879,9150233644879728287753),(1881,1878056573507805204),(1883,9150296695277598482455),(1884,981897982156275784),(1885,18135842811238431282331656),(1886,1002763471934451529142858489922),(1887,1139548159376588957),(1888,16980435145),(1889,1265567024185417748),(1890,128108607766600),(1891,130857723101233),(1893,30528070408617470642561044),(1895,12986944717192318681097),(1896,136904230830144),(1901,309514328670786163637647212552),(1903,1121522216464916676),(1905,70125741290952663082532997),(1908,96725429056282854917668884),(1909,1031444175731146949),(1910,1139537714083061917),(1911,36573843402994766265679897),(1912,391853301903335431),(1913,10330568516987066195975),(1915,16980222109),(1919,136349643104280),(1920,62870046294216368882516103),(1921,1139534415078359193),(1923,65289669010057028514816145),(1924,1139531116745236676),(1925,136904633532480),(1926,126456723087424),(1928,2213847997219260760072),(1931,9150485859658302169097),(1932,10330505465492771381255),(1933,32038895664264827327799312),(1934,18135842811238431550808072),(1935,995412629462950021),(1936,1603336997580382213),(1938,70125556787483128968192145),(1940,30527775260712291088408584),(1941,8449599694789079015577),(1942,8449568167941815607444),(1943,10330415394599735599109),(1944,1585320401255530525),(1946,23690420328),(1947,15089733919008555704326),(1950,8486403099393105141824),(1952,8486403077402872586264),(1954,8560262142083443753095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755209 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105c341865b0c29 0x12a6254867c9813 0x19f61be86e51896 0xea609c65b1dc5) (w 0x38f4355403b8a16 0x12cc1b24c179632 0x1a0c05283070c3a 0x31bc4b94c259a32)) (q (w 0x214411b84a8985f 0x208c38a828b1baa 0x245a254c8191362 0x291c4464851868e) (w 0x2dfe5bf8b5712fa 0x315a61ac6931209 0x366c41088490fde 0x194444686cd12a2))) (q (q (w 0x1b5c5bf8a470c62 0x2c644be8b7517fe 0x21ac47283c5186a 0x313c16b4b7592e2) (w 0x1b5c13386510c5e 0x1bec35a86c312ea 0x3fc4288b750d36 0x245c1a28917078a)) (q (w 0x3cb207fc9170bea 0x156447c45f5824e 0x16e2317c8630e32 0x196c2ca4851895a) (w 0x12b42748a008b2b 0x218c284862f11f3 0x2dfe1c4870e96eb 0x28022cacb750b29)))) (q (q (q (w 0x27b423a84af098e 0x1aec2ac841b0cc2 0x18bc43187190a12 0x23e44e244c78b2a) (w 0x218c284862f098e 0x16563258cfe898f 0x11e4237807907f9 0x11d40468b968c5f)) (q (w 0x218c1fe89490802 0x131c6be841b0f7a 0x1e2a325c65b0ab2 0x11d4222834f198a) (w 0x196c32580790b2a 0x2412325c41b0ab2 0x1e42ca8475088a 0x106c2ac864b0cb6))) (q (q (w 0x16e40468b6c80f3 0xff424a840108ea 0x18bc25684fd00f2 0x17d47958d7d0cb6) (w 0x218c2ac84c70f7a 0x1a0428640798836 0x21aa046c5b91d2e 0x131e446897d148e)) (q (w 0x13f4274856f0119 0x196c20d846f095a 0x331c2538c9a8b2b 0x16e42b8c5090ae2) (w 0x2a7c2288de71986 0x18be52389028beb 0x3c24046464b80f2 0x232c32d841b19f6))))) (q (q (q (q (w 0x13543258beb0cc3 0x241226ac5df0886 0x135426386811be6 0x165403c841b0d8a) (w 0x192e2d28d5289ab 0x135432585f50b29 0x27427889048beb 0x168c36285970836)) (q (w 0x1efc66344f18bea 0x165e20d80850046 0x110c2fac6c31301 0x165426a84f10b8a) (w 0x31cc117878089ab 0x1714330856f0b72 0x21dc4d28899130e 0x1e42e28661181a))) (q (q (w 0x330c22844f189aa 0x31642ca464b890e 0x15c4046466189e2 0x196c330843f15ba) (w 0x13c426a85950c96 0x13546f38c5889ab 0x13566b584f10b2a 0x1ec60488bd0b71)) (q (w 0x331c6928bef0d76 0x1354003814f0c4e 0x135632d80790836 0x1aec2858a730269) (w 0x106c26a85270a5e 0x3a26ac65b00f2 0xffc604807b19fa 0x341435d850913de)))) (q (q (q (w 0x196c20d85271656 0x13a466744f189aa 0x142c50089ef07fe 0x11022b8c65b0836) (w 0x2522220c00f09d2 0xa1c04745959216 0x11d42378a630a02 0x331c08f83fd0802)) (q (w 0x167c22080790ae2 0x196c26a84f10b62 0x165c609408f8836 0x1354278859f011e) (w 0x123a047c65b0836 0x1aec5008441083e 0x2b245288cc71072 0x106c0478bb50cb6))) (q (q (w 0x149c27e808c89ab 0x122424783ff08de 0x23c5da865b07fa 0x3d1226ac4d50836) (w 0x233a220c44109e6 0x135220fc41f0d76 0x23c20f841b0882 0x15bc293408f8cb6)) (q (w 0x23e20d808f0a12 0x3774047853f1209 0x23220fc08f08d2 0x2802046c5b30b3a) (w 0x354a220c50b0a12 0xc2459d44698a7e 0x23c2a8846889ab 0x124023833a88d3)))))) (q (q (q (q (q (w 0x14c44a44f188e6 0x1a14125861c8b2f 0x1aa4269808c8c4f 0x196c3408c1d1a46) (w 0x15c2269c08f0aa2 0x1b1407f45098a12 0x14fc5cd89048ae3 0x379c4824661811e)) (q (w 0x241238cc08f0a7e 0x192c2b7800b087e 0x93c003802508e6 0x107c29f865b0836) (w 0x963308719011e 0x14fc012870d1209 0x344824025811e 0x94047853f087f))) (q (q (w 0x1a1453b861c804b 0x192e20f865b0836 0x4bc40980551209 0x1e436284c71666) (w 0x134c234808f0a7e 0x165c2784469883e 0xb8c0278472898f 0x1a6c17c825d00f6)) (q (w 0xc5c53182a1049e 0x196c20d84c70d7a 0x13e3258a35083e 0xa0423984a70675) (w 0x196c20d824f050e 0x2f243258a35083e 0x23c29f8469009e 0x306c135407b80f2)))) (q (q (q (w 0xcec62c84730506 0x1ec53186b50d7a 0x1e420d804f1792 0x107c047853f0cb6) (w 0x13e3258a3508d2 0x1c0118c5908e5 0x14fc32d841b009e 0x2432027c41f011e)) (q (w 0x196c325804f0bfe 0x2412027c08f0a46 0x359460484411962 0x14fc20d804f1ac6) (w 0x14fc21f8025011e 0x379c6624025811e 0x155c29f802512f6 0x28d437d404f811e))) (q (q (w 0x9760068cc480f7 0x155c012853f12f6 0x33144bd4281811e 0x10bc39c8e688507) (w 0xa1e2f389ad0ff2 0x9471584e909a5 0x20c220fc08f0aae 0x19dc1028e090c22)) (q (w 0xf0440d86fa887f 0x1ad4342843f1246 0x106c6398a630c3a 0x145422989d30cb6) (w 0x26942bd8551130e 0x23c2ab8025083e 0x2f74127443f8502 0x214c45c808b061a))))) (q (q (q (q (w 0x2b640ef820303da 0x34742fe408b925a 0x10fc34282b30d66 0x196c0478557004a) (w 0xc347578eba8567 0x41426a8b3b11e2 0x22642dc81f90712 0xa1a234c9a5130e)) (q (w 0x24b42ed88b90286 0x2b6423485b10116 0x196c20d82b30ade 0x261c28a845313a6) (w 0xa0429f897b0aa2 0x155c012841f0af6 0x22e21f822f011e 0x273c1be82051365))) (q (q (w 0x15ec20f89a50116 0x261c28a845313a6 0x23c2ab80250aa2 0x1374241408b8502) (w 0x1fbc41985eb1b8a 0xa2c6ea87850e2a 0x17ac14883ea850f 0x1e1450f87ef0f36)) (q (w 0xa2e102837d063e 0x30dc193810900b5 0x1e8c39c8715173a 0xa2c26e85eb0ff2) (w 0x814657837d050e 0x358c604844080b7 0xa1e045841b1aca 0x47c64e84c11d6d)))) (q (q (q (w 0x91c1ab428b81ea 0x35946b18c090a12 0x162c02d88530516 0x106c3018aa30afe) (w 0x25ec4ce894700f2 0x274c102808b0a7e 0xdf42a88557130e 0x9428a89cf0502)) (q (w 0x17aa02dc453011e 0x3d419387850fde 0xdf426c84e9050e 0x114c4e989cf040a) (w 0x942a889870a2a 0x91e140808f0aae 0x2262145c7990501 0xfac172805b0f02))) (q (q (w 0xdf4123828b0f36 0x274c4e782050502 0x944c3851508a6 0x16e04785510aae) (w 0x9402d8d231349 0x8bc045808f0aae 0x3a82123c34500b7 0x131c28088530dfe)) (q (w 0x380c4a488f1078a 0x93c34286150d7a 0x91c4f78d6501ea 0x16c20d865b0116) (w 0x15444c38281045e 0x9428a845313a6 0xcea145c08f0aae 0xa2c0a78b9904d6))))))) (q (q (q (q (q (q (w 0x1a1430a86bd078a 0x93c6b282970e1a 0x196c045805b13de 0x91c14080790836) (w 0xa1c6588cc480b7 0x106c02d802d1ac6 0x14fc2ab802512f6 0x96027808b011e)) (q (w 0xb61288ef31e6d 0x23aa027c6d11c75 0x3194703405b801a 0x22e5ea83a7161a) (w 0xcba047c249065d 0x13843a742478496 0x94626e82f48493 0xdf45578a4f11cd))) (q (q (w 0x2382140c33d11b6 0x15fc3a18b4f1862 0x1b94154857b0b16 0xfac1f382cb1896) (w 0x237447681f30f52 0x1b144728aaf11ce 0x21fc19e88db06fa 0x2ae43f8879b0502)) (q (w 0x23a2143c6c511ca 0x8bc303867718f6 0x18c418f8c4b11d6 0x236c1be86cd0d86) (w 0xa1e1438a1f067a 0x17542e78cd71c0d 0x23942838543024e 0xaa4625428b8d8a)))) (q (q (q (w 0x2a2a154c37d07d6 0xfac16588dd11da 0x814154887506fa 0xace19e88db11ce) (w 0xf9e46d87a91571 0x17ac6b882510521 0x1c1c15987750efe 0xfac16582a907ce)) (q (w 0xa2c42e820510ea 0x208c41087a30fde 0xdf4140887f050e 0x2374476833d11b6) (w 0x1b144728aaf11ce 0xa062e8846a84a3 0x3062143c2510681 0xa04472428b8b62))) (q (q (w 0x1f9c41f42818d8a 0x208417287bb01b2 0xdc436682b70182 0x20341d387e50102) (w 0x108421184b70956 0xa9c3bc88e10806 0x81428382810b62 0xa1c42e833d11b6)) (q (w 0x9440ae8aaf11ce 0x1202040c6c511ca 0x108457984e1074e 0xa9c3bc88e10806) (w 0x239c36288e50b62 0x1f9a0aec83f155e 0x100c04586cd08fa 0x239c153877911c2))))) (q (q (q (q (w 0xace36288e5155e 0x204105815d0501 0x206143885d04a2 0x57636285cf11c9) (w 0x22e362808b11c9 0x5dc0a086c30875 0x1843e184550f62 0x179c6b885eb0afe)) (q (w 0x208439c87ef1862 0x57404586cd1046 0x20444f82050d8a 0xa1c42e833d11b6) (w 0x23b446e8aaf11ce 0x31f2030c0c911c2 0x239c2bd859f0116 0x5741594081955e))) (q (q (w 0x18441f84e10102 0x236c102825111c2 0x239c143885d067a 0x2d641534061955e) (w 0x94436288e500c2 0x21fc50d8a4e80c3 0x2abc473833d00c2 0x2e0c46d40618dba)) (q (w 0x20655788e7067a 0x110c78f8b510fc9 0x141c29f8b4f01ee 0x5742e7808a82bb) (w 0x1b0c47586cd0baa 0x20b451d808110fe 0x18636288e500c2 0x23cc36282cd11c9)))) (q (q (q (w 0x1714473406180c2 0x23c416681b70103 0x1844788adf00c2 0x1b3c32c836280c3) (w 0x1a34703408b9ad6 0xdac4e185d50b9e 0x18436188f1036e 0x34bc36188f082bb)) (q (w 0x23c20aec15d11ce 0x2b1a128c6c5154e 0xcf446d415d82ba 0x16fc49e8e068503) (w 0x239405786470d26 0xa1e06a88f10d8a 0x36743628b29113d 0x239c006845f0fe2))) (q (q (w 0x348c14388db11e6 0x23ac06a88f1067a 0x57603088e302ba 0xa1e20284df08b5) (w 0xa9e0308aed11c5 0x159a148c2911055 0x2c5c0ba42b3962e 0x238c69788e50ace)) (q (w 0x2392166c87f00c2 0xd8e47886c5015e 0xcba166c2cd15d5 0xd8c703436b849a) (w 0x35e40ae85ab0b36 0x2b7c166c2cd11e2 0x2b6a166c2cd1a5e 0x1b3428c822f0c62)))))) (q (q (q (q (q (w 0x1c5451d89f9063e 0x23ac419882d0bfe 0x238c1be86c30dca 0x1b740db88f100c2) (w 0x5742bd82cd11ce 0x16a1b1c33d11b6 0x23c41b1805b8d86 0xb3447386dd036e)) (q (w 0xe5434d8c1686c7 0x1b4432c8b690d02 0x10161b188f307cf 0x16e202805b11e1) (w 0x238c0ff8dbf0bcd 0x101619e88db00c2 0x16c20285b510fd 0xb34473815d0af6))) (q (q (w 0xd8c2b388e511e6 0xa3202dc06111c6 0x175435d8e9709e6 0x110c2e78dd105ee) (w 0x23c46bc815d8ca2 0x288c5938396859b 0xd8e70384f30d0e 0xd8a166c6fd0599)) (q (w 0x23a21b1c5d50da2 0x23c4102805b1426 0x238c19e88db0dfa 0x173c1b1433d80c2) (w 0xb3442e833d11e6 0x1684703433d8102 0x175474c89d51446 0x23ca202c1b706c7)))) (q (q (q (w 0x1b3440c8363150a 0x256c20288f1074e 0x238c19e805b11d2 0x18d424e433d80c2) (w 0x238402d88e9074e 0x20619e808086c7 0xcf623084c3175d 0x32e06580cd07d5)) (q (w 0x206040825111c9 0x2d02066c2510d81 0x1844718b890226 0x302a1d3c08110fe) (w 0x88c6a882ad0772 0x279c26f8b650fe2 0xe9c64b8a2d0fb2 0x16240ff86dd06aa))) (q (q (w 0xd8c06688e7036e 0x238c46e88e112b6 0x236c040887f00c2 0x23a406a88eb0692) (w 0x94447286fd00b6 0x23841b18794836f 0x23c42c4805b11d2 0x21fc03088e3036e)) (q (w 0xb34153405b8102 0x16c040825111ca 0x2bfa02dc0cd11ce 0x238c040887f0fe2) (w 0x279c02d406180c2 0xa0406688e700c2 0x186322857480b7 0x3802040c3d901fd))))) (q (q (q (q (w 0x144a066c92d01aa 0x2c8443441b79e06 0x4bc05a42239b32 0x21bc31f8866816b) (w 0xe0c0f28aa884a3 0x219c221850e8503 0x39e431f82611c0a 0x191443342a790de)) (q (w 0x2e6c435805b05ee 0x240c15386c50bfe 0x7242bd8aca854f 0x3740228b3905c2) (w 0x28c281821b164a 0x14046c542ad90ae 0x29241f442cd8ca2 0x208c41087a30fde))) (q (q (w 0x128c0f983750d9a 0x21a433b87fc85c3 0xab439086af105a 0x16c170886d0a06) (w 0x21cc1fc8857067e 0x21641e288610762 0xa9c51a82a307aa 0x240c006886f0d26)) (q (w 0xf343a886c510d6 0x19dc6c8886c855b 0x2bea140c28111aa 0x17cc1568867066a) (w 0xec43a8828110ae 0xf341e983c510c2 0x240c34983d510b2 0x2ea2140c6c510d6)))) (q (q (q (w 0xcfc02d42ad82c6 0xa0441b82ad05c3 0x21641e288610762 0x21b2140c2a707aa) (w 0x21ac25182ad8b8a 0xa9c140837d0d8a 0x21841d883d510b2 0x1cc47434281878a)) (q (w 0x15ec2d687d5111a 0x28444a8881f00e2 0x1b3c4b0855d021a 0x1e2c43581751a16) (w 0x245c1a6805b0d96 0x1a8c02042a7839e 0xa9c32c866312a2 0x1e2c435834d00b6))) (q (q (w 0x3a6444642a78d96 0x254403889731e52 0x21ac32c80050cc6 0xa9c4b886cb0f16) (w 0x3ca444685b313aa 0x198c4a880711422 0xa9c4b8800504da 0x1e2c435865912e6)) (q (w 0x220459143358d96 0x200c39c876702f2 0x1c45cf86770c1a 0x21ac49789770082) (w 0x18dc30186cb0f16 0x10611b80d512ea 0x21ac0868d6b12c1 0xd564a886cb0f16)))))))) (q (q (q (q (q (q (q (w 0x1b4c17f8da50139 0xbfe51186f11d26 0x212417f857b1585 0x29641aa895108ca) (w 0x223402083350d9e 0xdc41b9837906f6 0x1b2c3c5886b040a 0xd5476182a712e2)) (q (w 0xa9c4b882050082 0xdc4365878b10d6 0xdec446837906e6 0x4247618f2e8083) (w 0xdc463789730082 0x21ac1538971040a 0x3aea020c6cb0f16 0x296217fc10900ca))) (q (q (w 0x1e1403887db0a36 0x25c410283271d76 0x1e2c367886b054e 0x31bc6c380410d96) (w 0x2dba1aac26d066a 0x15ec1aa810d07da 0x2754365878b10d6 0x1e2c74c8b6e86ab)) (q (w 0x2f2a1b1c3550d96 0xc5c653833b0806 0x2c641cb82a1111a 0x4ec1b08c0f19b2) (w 0x254452c81730a02 0x1c439b87db1092 0xc9c75d878500d6 0xa9c4b8820501aa)))) (q (q (q (w 0x9b419a86cf10d6 0xd5402086cb0f16 0x147c4b0417386c6 0x18742bd84030a4a) (w 0x8bc6c38681103e 0x1b3c020836302e6 0x1060ba833504da 0x1040b9c34d00b5)) (q (w 0x10c22e40419636 0x334c04e404380c6 0x16942df89d5183a 0xcd610f8a08854f) (w 0xd364a8863f0d99 0xd563c584d11209 0x2d8421684cd0b31 0x19441aa8f031412))) (q (q (w 0x182c48284fd0abe 0x25cc40c834d0f16 0x14421a6c78b0c16 0x3a044468e991446) (w 0xd041538961069a 0xc26184805a854f 0x2222122c24500b5 0xdba1a6c94f0b12)) (q (w 0x2b4c2b343138626 0x2a4c3d383ce86ab 0x78c4254361968e 0xd8e0fe88af111e) (w 0x16a1b7ca5b12d9 0x317c55843978cca 0x191c6ee8693199a 0x191c59e8d8c874f))))) (q (q (q (q (w 0x17546c643d3815e 0x317c4dd82fb095e 0x3c7443642fb8b9e 0xe744478363068e) (w 0x3624113436386e2 0xfcc162834704a6 0x13ec425806f06c6 0x1a2c35784ad0962)) (q (w 0x89e4bf805b046e 0x1124133898f0675 0x1ae436c885f044e 0xf4c37d86b50d6e) (w 0x363404a895318be 0x1a4c2e782fb0baa 0x34c2113c3c50bb2 0x94e113897101aa))) (q (q (w 0x2afc6c68cdb1469 0x175434986570b9e 0x3544c38d530ca6 0x1bec50b8b3c85f7) (w 0x1b3441187a306c7 0x173c4578d8d03d6 0x246434985d50bb2 0xbec75586b504a6)) (q (w 0x21b406a89870bfe 0xbee06a89871aa6 0x332a1e9c6871b19 0x17344b843ed8d12) (w 0x10160f58205115a 0x106e2b784b90139 0x18042208ae50541 0x107e6a686870d36)))) (q (q (q (w 0x2762b785af0139 0x143a216c34110e1 0x29bc0ba88770bb2 0x1734436443b8682) (w 0x13e4092443f8876 0xb6c2df85c91a76 0xc4419d8c8f04d6 0x11560ba8876824b)) (q (w 0x215c092845b8502 0x140c540800e824b 0xa84189819b0b92 0x9942f986091566) (w 0x116c19d8049009a 0x13642b8311024a 0x59c43586c508a9 0x267c0f78837009a))) (q (q (w 0x21b421f885903ca 0x21da092c1df0876 0x17145a641678a1e 0x3b4463839a8337) (w 0x49459c819b104a 0x267c43681df009a 0x20dc0f288570876 0xcfc21f885903de)) (q (w 0x22b436288b8809b 0x1361a0804c824b 0x22e42e286c50809 0x66e0f585cd02ea) (w 0x17646a541ef809a 0x8140f788af02ea 0x250a026c04d03d6 0xf341d18c531416)))))) (q (q (q (q (q (w 0x1440298b71146a 0x1a4c2df834102d2 0x1462e6804d03be 0x231c4178e1510b1) (w 0x3b42df85c90022 0xf6402880e7029a 0x79442c40518b9a 0xca442b40e783ee)) (q (w 0x79451940e781ce 0x494028804d01aa 0x17142e6804d01aa 0x22bc0f5886c80a3) (w 0x5640b280ed94de 0x3541028d4a824b 0x59c0268051024a 0x144092804d01aa))) (q (q (w 0x7cc43d40518682 0x28fc436414d83fe 0x39e07385cd1c9e 0x21dc36285c510d5) (w 0x59e02680d50336 0x28c0df808f1049 0x21b459c8207106e 0x3b41e781df033e)) (q (w 0x4b404741698be6 0x212c05181bf104e 0x17cc0b48201040a 0xf540b083d1079e) (w 0xc44073816701da 0xd04026805103be 0x2124362885280a3 0x39e69b84ce811f)))) (q (q (q (w 0x59e45c81eb10ed 0x21da0b4c0a51e01 0x70a0cdc89903ee 0x22ca0e1c193023a) (w 0x5d445c86c3171e 0x39ec20d41ef9176 0xe9451a89d513fa 0x235c08182f08403)) (q (w 0x173c00283d28207 0x175463789fd0b8a 0x24d449342658a62 0xca65df876c8627) (w 0x27aa19fc12d06d5 0x38944e1436b8cba 0x125424786c31c02 0x10243078e5d0912))) (q (q (w 0x1b14409854d0fda 0x16c3f582370c82 0xe6e36288131a36 0x1fdc1d2c5431a35) (w 0xe6e36288130736 0x38e21e9c5011e0d 0x1b1c409441b81aa 0x10fe20d88128877)) (q (w 0x27f222acec31d41 0x1a458c8c6f083e 0x123c36883ed0782 0x1402d43ed901e) (w 0xd2c2ad808a883f 0xe9440986c5125a 0x203c2448495091e 0x1b1436380cc8117))))) (q (q (q (q (w 0x336244848f092a 0xe9629385b30269 0x1964332841f0a56 0x3ae220fcaad0a82) (w 0x81400288d71c3a 0x16426c89a688b7 0x380475c888508de 0x1c9431886330c7e)) (q (w 0x116c02d8b810fd6 0x2aac29380f50af6 0x125424783fd0802 0x107c4a482050912) (w 0x209c1ff808b104a 0xfec1f68807034e 0x11960668813101e 0x160426d8457116d))) (q (q (w 0x1fbc2c685e70bd6 0x206441080670ff6 0x1fac31f86cd08da 0x1f4422d805b1702) (w 0x125424783f50802 0x107c4a482050912 0x209c1ff808b104a 0x4c1f68807034e)) (q (w 0x1fb440783fb151e 0x33440984650a7e 0x107c3a689488027 0xfb440381a7104e) (w 0x334409808b104a 0x4c07a852d0af6 0x115e1fd83ff101e 0x18c431f808d0fd5)))) (q (q (q (w 0x4c07a852d08ae 0x123c232853f0fda 0x209c20f89490912 0x20940668813034e) (w 0xfec40783ff0116 0x186c5d58c6e8027 0xfec200836b0d02 0x414748852c811b)) (q (w 0x3a444ea445781ea 0x1c54190837106f6 0x1fac31f86cd1046 0x209c20f8949011a) (w 0x201c0668813034e 0x2094009845707da 0x203c1ff848f0116 0xe94555408d87f6))) (q (q (w 0x4c0468eb90a7e 0xfec04580cd1026 0x125424783ff101e 0xbdc48540138912) (w 0x263437e89490802 0x123c24484950026 0x199c02d408b901e 0x123c0458eb8811b)) (q (w 0x2632045c4950912 0x203c24a80130bb2 0x3ec453848f0912 0x208c41087390fde) (w 0x1fdc1fa87d10d9a 0x1faa0d3c08b0026 0x191431f805b06d6 0x22c0d383fb0802))))))) (q (q (q (q (q (q (w 0x37cc48541a7901e 0xbde40783fb0d02 0x69c69d839b101d 0xbdc2478489092a) (w 0x12540d38d3b0696 0x26320d3c48f0912 0x123c24484950b8a 0x203c0d388270026)) (q (w 0x24b42a78d1a834f 0x1254009898d034e 0xbde2478489101e 0x69c496862102e5) (w 0x22c2478489092a 0xbdc41280130fee 0x22e1b58b968027 0x24b404580130fd5))) (q (q (w 0x12541fd8401034e 0x4e2478489101e 0x1442045c57b13a9 0x13242fe41a78b8a) (w 0xdae10589dc85ef 0x1a421cdc8fd0acd 0x121c63243a5825e 0x107e2a88b5e87db)) (q (w 0x306a22bc4fb15f1 0x27842b343c98792 0x11960128b9088b7 0x29e2164c6430591) (w 0x19b464344698752 0x3a607580e888d7 0x1dba075c66d0905 0xdf4387447d8a9a)))) (q (q (q (w 0x3161e580c48903 0x72219ec63f0679 0xc0402d41a18342 0xf2e32e805a8603) (w 0x16a241c64d00b5 0xd4c02d449d8ca6 0xd161a2805a86a7 0x16a185c30b00b5)) (q (w 0x21c02d42f985f2 0x1d603a805a810f 0x16a1a5c34b00b5 0x98c02d4285850a) (w 0x986130805a84c7 0x16a042c08500b5 0x9b4135405b84be 0x93e136824e84bf))) (q (q (w 0xc3a049c26d0125 0x9b4048426b84da 0x9b613683568123 0x4c1ff840116f5) (w 0x4c42934013901e 0x4c65be853d026a 0x1652187c57f0bcd 0x242a1abc6590c8e)) (q (w 0x91430c43ff99a2 0x20945608806848b 0x2ab42a783530fee 0x363400982450d9e) (w 0x122424784951a5e 0xfec20083ff1292 0x8144da424586ae 0xcb468644a78026))))) (q (q (q (q (w 0x209440384a70fee 0x9141278b4106a2 0x18646c68677057a 0xffc4a48d2f0c2a) (w 0x125424483fb0802 0x93a122c357091e 0xaf630a8619057a 0xd464148a7f064d)) (q (w 0x10043618c751029 0xd5e485849d07fa 0xff63628d1b1025 0x19143f580250fd9) (w 0x150c1fe44898c82 0x29f430d43fd9026 0xd464d88351045e 0x34221fec6c507f9))) (q (q (w 0x15243bd448f80c6 0x1256362881302d6 0x346a1ffc3ff0fd5 0x206461387ed0a9a) (w 0x125441385870d9a 0xffc32086c51026 0xd5c1fe87f70026 0x20542a7843a87fb)) (q (w 0xffe1fe894901aa 0x106e1fe841b1291 0xffc20d8d1b0f15 0x171c41343fd87fa) (w 0x198c2a588071582 0xff441280130692 0x188441a8c910fda 0xffe1fe8825021a)))) (q (q (q (w 0x324420dc6590579 0x10041fd83ff0fd6 0x190427f86cc87ff 0x205406a8949046e) (w 0xffe1fe882507fe 0xffc122c2450fd5 0xb0221dc35707ff 0xd2440342c18802)) (q (w 0x25241ff8172892b 0x2ab43fb43ff8876 0x3b6c24a443b87fe 0x10ec33187ed00e2) (w 0x5cc20d87eb046e 0x3d409a8b5b104e 0x10041fd80131a1a 0x1fdc28383fd104a))) (q (q (w 0xfc55a441b87fe 0x2cbc1648d491baa 0x205221dc071046e 0xc74323827b04ae) (w 0xd4415e838706ee 0x2c7c07c843b0fd6 0x1f441fa807111ae 0x1d9c283840107f6)) (q (w 0x3cbc40c89b10e2a 0x122436688230e72 0x252400983ff0fee 0xaf61fe88250836) (w 0x24a44e686df0bcd 0x1fb401287eb06a3 0x206441087ef057a 0xffc3fb84890d9a)))))) (q (q (q (q (q (w 0xaf620d89490026 0x9bc78d43f5868a 0x20d2137c27f04f6 0x26c46ea826f02de) (w 0x208c40c87670e2a 0x1f4424482370d9a 0x252400983ff0fee 0x20941fa82030836)) (q (w 0xd14403824507fa 0x12741604013900e 0x81415e835682df 0x209420d89490026) (w 0x170c098401387fa 0x209c1fe850707f6 0x4e1ff87f70026 0x10fa098c237123d))) (q (q (w 0x4c40982df0026 0x9164a481750027 0x1b0c40a8bff02dd 0x209400982450a62) (w 0x9be2e2882707fa 0x33613780cd1025 0x2de2137c1f911ad 0x81415b42bd8436)) (q (w 0xb7e2a88b488583 0xd5e5c98da71845 0x9440e8b7317d5 0x21461043f586ae) (w 0x272c29f872708ea 0x30cc1ab815f0886 0xfee1fa89930c82 0xfec40e869315f5)))) (q (q (q (w 0x9841ab83f51866 0xfac36682750c62 0x1cdc3cd881902f2 0x316c4cd8785143e) (w 0x4141bd81f70d86 0x1b4c1d08ebe83ef 0xd5e06a8bac84eb 0xbe618082f90541)) (q (w 0x1fc46038c311c35 0x26742ee88b903e6 0x2c8c2478a8887eb 0x15f41fa43fb8c86) (w 0x44c44c80f50af6 0x190c11b8e8510a6 0x95c4cc837d134a 0xdcc1bc875f07f6))) (q (q (w 0x364c08a899d0202 0x2d9433f886487eb 0x10241fa85190fb2 0x20241bc837d0c86) (w 0xe21facd93053e 0x1ecc1fa847b09be 0x1ed432184090456 0xde43af83fb04ae)) (q (w 0x4544ce810106e6 0xdcc1fd80431b26 0x4043218409133a 0x1ed43af8d93022a) (w 0x1e0c5b28dac8073 0xfe401c8237063e 0x382201ccdb302d6 0x3dc33c40438b0e))))) (q (q (q (q (w 0x141c2d9853f140a 0x108c097852c8457 0x108430e43f58a0e 0x141c6a043fb8d06) (w 0x100624583ec87ff 0xa0a0cbc1c5032d 0x154c2d1842107fe 0x173475b89aa838b)) (q (w 0x37402280d887ff 0x71620081c48837 0x93a0adc12f02b5 0x186c25f82bb0052) (w 0xaee27b86830053 0x332011c0230121 0x32b2200c12f023e 0x1aec212443f9e3e))) (q (q (w 0x5644f984430d7e 0x11ee673897e884b 0x12262d884210a5d 0x18b2245c4ad0de9) (w 0x31fa131c44704c6 0x94c2fa444798da 0x109e2138aaa84a7 0x299a247c30b01cd)) (q (w 0x36b224ac4170cb6 0x5a2253c237092e 0x5ec3b9416989f6 0x5ea257c0d50a0e) (w 0x76c1e3417b808e 0x944a941db9c3e 0x34c406a8e828973 0x131e3208a888983)))) (q (q (q (w 0x25fa266c2610c51 0x1a9437d44cf9b4e 0x2464113898089a3 0x27fc31c84b8844f) (w 0x305c24544b99302 0x173c6c686870d52 0x2602245c5d50d26 0x134e4c486c3171e)) (q (w 0x1bb41ca84ad164d 0xe563688687107a 0x254a26ac5cf1aa5 0x191c328897f1b26) (w 0x44c36189810916 0x13546c68c1d12c6 0x223a26ecd530baa 0x13546c684dd1dee))) (q (q (w 0x26246a985d509a6 0x17d424e848a89a7 0x122e4c48d5309a6 0xe5426ac5cf0f21) (w 0x3c3226ec0690baa 0x173c3c884b31be6 0x1a42ea8d230d02 0x1a1c57844e998de)) (q (w 0x1a4c24e85cf0f22 0x13c62ea86c3123a 0x1e443438c170de9 0x1754349849d0b9e) (w 0x2b0a278c4f11e1a 0x220a27cc1130b12 0xe5448a84f91dee 0x13c42e78791183a))))))))) (q (q (q (q (q (q (q (q (w 0x13c627485d51236 0x127459a82f90979 0xf3477b888309f2 0x24541ca8d4d0d26) (w 0x173c2ea891b183a 0x1426361898a897b 0x2f5a288c3c51b35 0x1a4c1314519800a)) (q (w 0x173c6ff4263811a 0x17545f5851f812a 0x12ac596452392be 0x1cdc3578179095a) (w 0x9ec55987650d16 0x954133807103da 0xd1c16b823710f2 0x264c62f864510be))) (q (q (w 0x1a4c1e286fb041e 0x149612a8afc85af 0x21e45b88bff03da 0xb5c09d81590a72) (w 0x264c2ea8c3b1bfe 0x141c29883c5041e 0x148c5f586930b9e 0x83c5f542d792de)) (q (w 0x266c32886d68a47 0x148c4c9452b8d86 0x2ffc5f545238c42 0x14ac4af85230a5b) (w 0x9461145238ace 0x12c4357452b9866 0x682162c68b058a 0x19a417c402b8056)))) (q (q (q (w 0x93a0d0c6a90d5e 0xc0435940318062 0x2ac15d83cb0d0a 0x149c25f812b0d76) (w 0x39dc7758ce50d06 0x33bc10b84f7089a 0x191c49e40ab8aaa 0xb4655282d08577)) (q (w 0xf2e4b78da910f1 0x332226c21d13ed 0x2e008800f0016 0x1a2c357400f89da) (w 0x33bc005401189ee 0x12c629e85c30b7a 0x4c19d812f014d 0x310406180c10d7a))) (q (q (w 0x113434b826705c6 0x2a053c3c31666 0x30620f85bf0b92 0x2fe2061c4c112e1) (w 0x161c414441f86fa 0x13b62ed800a8983 0x222229ec8ef1341 0x174c27645499dee)) (q (w 0x153e4568ef709db 0x173c2abc3950015 0x100c542455b8baa 0x15d656089028adf) (w 0x178a2bec6c312cd 0x7dc44d458d89b6 0xa541db41f790f2 0xede343800a852b))))) (q (q (q (q (w 0x3ea05ec0bd0015 0x20843f788230e72 0x16662ec88ae8b2b 0x2a2cdc7c90ee1) (w 0x3bdc2d0c5d50b9e 0x24922d6c8790b4b 0x169444944f189e2 0x16e665d85b59336)) (q (w 0x2a342da45dd8d86 0x17743c287db0d86 0x17d478689031582 0x17762be85c50696) (w 0xdf42b38c2f1039 0x177448245fd86e2 0x2c188802e8bbb 0x11941ca8601005f))) (q (q (w 0x290c6fe46078baa 0xb82304c6cb1466 0x18cc4b945dd8bba 0xb4e169861708ca) (w 0xc6a306c1ff1e61 0xd142ee431b8d8a 0x246c4bc89248bbb 0x299469146119226)) (q (w 0x17741308da68c33 0x2cf424783628c5b 0x17542e785d90016 0x21e431f81630da2) (w 0x1a4c1a5886710de 0xcea0b1c5dd093a 0xa040d289b90a72 0x18b40b182610696)))) (q (q (q (w 0x58e2ee849d0d26 0x2e4c45d85950d99 0x32cc377894b12be 0x98431489b905f6) (w 0x14c424e8693002a 0xbec266428182d6 0x5ac31682811582 0x177424e869302c6)) (q (w 0x177459a8da682c7 0x175425e84d48503 0x25e469442fb924a 0xa0448d863f05f6) (w 0x17740b189131232 0x1a4c1308afa82c7 0x143a0b1c5dd02c6 0x1bba140cac10696))) (q (q (w 0xbee2ee881d093a 0x58c17d82811aa5 0x420b1c1630fd2 0x1ad403d81a70602) (w 0x127434982610c52 0x17740b186c50503 0x16841ec857082c7 0xc2424e8693167a)) (q (w 0x58e17081630bba 0x1a4c24e8b3d0b41 0x17242ab42fb8612 0x30c43bf8e1a8603) (w 0xaa46db88750f52 0x1e8c4d887ef06fa 0x208c40c882112de 0x81436686ef1156)))))) (q (q (q (q (q (w 0x21a44a78b8d1966 0xd2c6d38afb1372 0x258c495896904c2 0xbec48a849d0d26) (w 0x58c3c781630bba 0xd8e2e2878e8613 0x58e17081630612 0xc265c28c391289)) (q (w 0xfda247c25900c1 0x30621fbc1cb01da 0xa7c19044bd842a 0x109413482d4899b) (w 0x244c42180a50112 0x379418444259106 0x1c5438187091dd2 0x4f40a080650f46))) (q (q (w 0x1b34157846d1046 0x7b4430406583da 0x24416a44d5985a 0x91e1d182468a1f) (w 0x1c0a1d1cdcd1241 0x379407c8bb300be 0x3cbc3d189a300ca 0x1b344118739040a)) (q (w 0x1f0202fc2c106f2 0x155e1dc8b011862 0x165644485a512bd 0xc28e88350825) (w 0xfc6b88149053e 0x1c543d5872b07f2 0x1fbc40c89e71046 0x1614209403f9042)))) (q (q (q (w 0x404646851d106a 0x279c41187150006 0xf40e640039032 0x208c3a5803f0e12) (w 0xfe441087ef0aae 0x96a01ec567002a 0x543b8803d0002 0x2602000c7570ace)) (q (w 0x147201ec9891a9a 0x8d418e8d710826 0x1d9c00084c704f2 0x64440c89e71046) (w 0x1eac1fc85570006 0x20843f783b91bca 0x7cc15b837b0d9a 0xed43b8873d02c6))) (q (q (w 0x62b380150766 0x257a01fc65f1039 0x58c3228b5d1a9a 0x31442d2899a8293) (w 0x35344c9425b8d86 0x104e0b186411222 0x2a5c2098d5b0b69 0xf401f80010292)) (q (w 0x62b383b10d86 0x1fbc15b8aff0719 0x1b34269882103e6 0x181c169438d82c6) (w 0x35341c682d38292 0x32543c4800117ae 0xecc2b380150762 0x122c0f982b68003))))) (q (q (q (q (w 0xf40f98a36871b 0xde4118838d0c76 0xdc4045437982c6 0x7cc3f782b70bce) (w 0x58c36684d31042 0xde45eb8d4d05a6 0x1f3a000c3b10002 0x1b3402f881913ce)) (q (w 0x224a02fc1630916 0x356c4cd85a5152e 0x524209803d007e 0x159c00a805f0c76) (w 0x16245fe403d82c6 0x5ac1fb8bc31266 0xfac40c89e70e72 0x17e0f588230f46))) (q (q (w 0xc4419d833f1841 0x22e637881d1136 0x144b882651311 0xaac13c82550116) (w 0xfac1b8805f06fe 0x1b3441187a30ece 0x7ac0b18567002a 0x356c4cd405f807a)) (q (w 0x104c045c03f08ca 0xf402f863b0292 0x58c1d983b50002 0x21ea000c5670762) (w 0x30ec01ec5d90b4a 0x20742a7888c80bf 0x7fc15b405f80be 0x22ca155c37b0916)))) (q (q (q (w 0xfc6ad82d38bb2 0x58c31d81490826 0xaac02f433f8ace 0x42b383b1067e) (w 0x36ac1b88e7486f3 0x2f5c2c481ff033e 0xe362b38def00be 0xb041b88c6f0a59)) (q (w 0x11960b18567000a 0x522263c59912e1 0x14232863b0116 0x41bc838d098e) (w 0x62b383b102c6 0x22e2b384f101fd 0x22c44e834710ad 0x17542e78a970016))) (q (q (w 0x24921bcc56701fe 0x122c1bc8879068e 0x356c274899a86f3 0x58c31d81490826) (w 0x11962d28890871b 0x131e0b184e91d66 0x131c28ec5231249 0x20642b380ff152e)) (q (w 0x122c0b186cd021a 0x159c07f838d06f2 0xd6a263c3b10002 0x13a428e435b8682) (w 0x159c07f835b000a 0x1374132451d82c6 0x58c1ad851d1312 0x22c2132c56701fe))))))) (q (q (q (q (q (q (w 0x13a42ec803d09f2 0x131c2cc8c3b02c6 0x159c00080ff04ca 0x46452989528003) (w 0x379201ec033091e 0x954267435b899a 0x254c03180611a92 0xf408c898114a6)) (q (w 0x56456b835b0066 0x7cc07680e7111e 0x279c1f587cf03be 0x20643d187670e2a) (w 0x58c58b86cd1046 0x540e5800106fa 0x161c5d0403d8a62 0x25fa08cc37d03e6))) (q (q (w 0x2604247c9531ab6 0xf431d86450c82 0x30c00081630232 0x139201ec0010232) (w 0x2e8208cc37d0b0e 0x294c45444c786fa 0x176442c81df01ce 0xf408c8645024a)) (q (w 0xdf452280f51582 0x40b18587098e 0x1b941178a5e81cf 0x25cc04484ed184a) (w 0x21ac44688ad12a2 0xdf41ec86dd1092 0x19043628ac10b0e 0x39c08c86310c8a)))) (q (q (q (w 0x3d426381df040e 0x58c58b8587148a 0x39e01e800106fa 0x39c061803d0b32) (w 0x20843f78d9c807b 0x18ec21640e78d9a 0x237c0ae886e8233 0x190408c800d024b)) (q (w 0x1fe46ce411982c6 0xe046f28bbf0e72 0x4645ff893b1742 0x58c0f980e70c76) (w 0x39e29880150b0e 0x1fbc263c0510bcd 0xf42c386cd1042 0x2ffc16944cd8002))) (q (q (w 0x39c266863b0232 0x401e81630a62 0x2e8c1a0886a81cf 0xd0443744cd8d8a) (w 0x185a216c42d001a 0x2ffa267c1630c76 0x190421684cf0d8a 0x407384cd0c76)) (q (w 0xfda073c03d02c6 0xd041f5886d0702 0x260c49987a30e72 0x344bf442d80a2) (w 0x1b3436186411302 0x25c42168598899b 0x39c26688230d8a 0xf60008163007a))))) (q (q (q (q (w 0x39e62f8acd07e5 0x10b648e834710e1 0x357a260c4c11031 0xa541678279063a) (w 0x1d9c260838706ee 0x1b3440c89e71046 0x246c6ad891284f3 0x7b45db42958dae)) (q (w 0x190414a842d021a 0x9e4318863b0c8a 0x9e6298801502c6 0x2b82266c1ed13c1) (w 0x1fbc26684cf90be 0x2472266c6cd1042 0x1914320885f052a 0x9e426686310c76))) (q (q (w 0x83c5f6427982c6 0xb3c01b420f985a 0xde11b8a8904fe 0x1482107c20f0859) (w 0x8b4149810d070e 0x279c3618037041e 0x1b3441188190ece 0x1d643c987a50b0e)) (q (w 0xf413c828f0f2e 0xb4a107c00102c6 0x18ec3228641052a 0x9e40b1820f0c62) (w 0x3c32000c001007a 0x58c42f8ae117fe 0xf40008531041f 0x2462000c03d0ae2)))) (q (q (q (w 0xf4000827984a6 0xf6252846a8003 0x161c4d88deb1509 0x161c290823e851f) (w 0x1b8c2c8846a847f 0x356c06142938dca 0x2169c95312fe 0x1b0c01f44a58b8a)) (q (w 0x137636283b1094a 0x1b3440c89b10525 0x21aa149c3b50766 0xdf41ee8341177e) (w 0x24bc6f2829307bb 0x1b3441187390d8a 0x436283ef02c6 0xf7649783dc8527))) (q (q (w 0x2a2401b825906b5 0x1d5c1ee83eb00a2 0xfbc49780151bca 0x1e8c39c87670e2a) (w 0xa4c0b186cd1046 0x1b1400a84dd094a 0x194416840378002 0x13f434989e30d92)) (q (w 0xa4e2e280fe84b3 0x401b82d18d8a 0x185c12c8950806f 0x58c31d86450b8a) (w 0x25cc590823a87bb 0x182c15383011dee 0x8ee0d385bf01fe 0x16ac05280f506c9)))))) (q (q (q (q (q (w 0x14404784191bae 0xfac6d881df03ca 0x1c5411d881d0702 0x3fc0b186cb0f46) (w 0x173445681a70636 0xf7401b82a30b8a 0x208c1d880010d8a 0x436283dd0d9a)) (q (w 0x7cc02f40018762 0x122c1f481ff006f 0x8ee1be805083cb 0x7961f483e503ca) (w 0x436688230f46 0xde461d43018d8a 0x58c4c489250a46 0x13c448c431b84ca))) (q (q (w 0x224454b88b086f3 0x2c843c3823712fe 0xde4034834718de 0x1b3418d85d90b4a) (w 0x10b2132c16304ca 0xc6e36686c311fe 0x369c385825500c1 0xe8c2c686110b06)) (q (w 0x2474212845312f2 0x77c0f884d90d86 0x218464685e70bc6 0x1d9c4f389b10fde) (w 0x208c40c882111fe 0x161c2668b170d9a 0x58c48c890f185a 0x99436e86c5002a)))) (q (q (q (w 0x2c24c85d90602 0x10b2030c5cf0baa 0x39c18d43798d86 0x26c43f785e703be) (w 0x161c36688191042 0x994030825310be 0x16940a640618602 0x122c0f984110bb2)) (q (w 0x1b3441187a307d2 0x22a073c0610002 0x58c07384d3078a 0x8ec1f2408b80c2) (w 0x1b3441187a307d2 0x1a2c3e2884281cf 0x1be46168a3503e2 0xf142e785d50016))) (q (q (w 0x3cd42f185e709b2 0x22c07382790b0e 0x1462030c0610002 0x79407f408b8ab6) (w 0x18436688230f46 0x3fa030c6c50002 0x35120f2c6c504ca 0x1b3440c81e50b0e)) (q (w 0xc043628279041e 0x83e2e2806180c2 0xa9c43584051709 0x1b14000820f103a) (w 0xa4c00080e700c2 0x3c32030c0610d8a 0xdf435040e7878a 0xdc454e420f88be))))) (q (q (q (q (w 0x266c12d81f318de 0x2444000820f067e 0x58c030863b1302 0x266c51e87a08477) (w 0x4642ad804d1346 0x18ec4c080010476 0x104a11dc16300c2 0x4620a4c1491ab6)) (q (w 0x524247820f17fe 0x190429880010476 0x4660b180610c8a 0x266a0a4c20f0b71) (w 0x52430386270ade 0x7cc1f4879b143e 0x24445ae89811166 0x18431d86310002))) (q (q (w 0x18644af414982c6 0x1bbc4c9423b9ab6 0x190432286310476 0x2ffc092425b82c6) (w 0x123c12d820f001a 0x4641ea8a350292 0x190432280010a62 0x207208cc16300c2)) (q (w 0x25cc117845f0dd2 0x287c362831f12e2 0x42fe83e50f36 0x60b180610c82) (w 0xdb2092cb8f1039 0x4644828001001a 0x60b180610c82 0xdc46cd887d109d)))) (q (q (q (w 0x224c216810d045a 0xf1442f838d162e 0x18c41138295123a 0x58c32086450c76) (w 0x40a4c5710233 0x171430b400180c2 0x1840b1863b041f 0x13f467b42958002)) (q (w 0xa5434985c512a2 0xf740b186450c62 0x600080610d8a 0x1dc2030cbc71a45) (w 0x11da14ac3b30aae 0x14040ac854d1b96 0x16542d6865b0112 0xd6c14a8bbf0066))) (q (q (w 0x226c42a805f1bca 0x541ef83db00c2 0x1ce417682e705e6 0x32ec3e788210fde) (w 0x208c38a881913ce 0x17640a680608603 0x155c18440618b4a 0x20843f786c5002a)) (q (w 0x1b3440c89e70f9e 0x11f4353430982c6 0x1845f5431b82b2 0x1b3441087ef09a6) (w 0x30a401e406182c6 0x26c42c38043150a 0xbb417386030bea 0x403086cd1032)))))))) (q (q (q (q (q (q (w 0x1c6c0e8403d82c6 0x20843f788230e96 0xf42ad8bea8087 0xa3c1f085e680c3) (w 0x161c6148707100a 0x1ea419441d19362 0xd0443685d9115e 0x208c39c87a3063f)) (q (w 0x20843f781d11266 0xb9c17686cd1032 0x13400081630c06 0x1b1400a803d00c2) (w 0x1861bb86e4807b 0x10b412b805d04f5 0x43408a831d053e 0x3044402823f051e))) (q (q (w 0x208c3b3876d0e0e 0x2ef44f38c8d0f9e 0x20644d880610002 0x7462c381630d9a) (w 0x247211fc5870dc9 0x1b0c42788931ad2 0x744174823f06e2 0x1b1400a800105ca)) (q (w 0x1b3440c89b1162e 0x3c32073c0e702c6 0x99430180e710be 0xf601e8279007a) (w 0x17b20e8c4651325 0x10c3e08b150936 0x1fbc40c83b90322 0x17c021c73d1042)))) (q (q (q (w 0x32ec01b83090006 0xdcc1ed89e70f9e 0x221c33587af1c16 0x1b3440c88230e2a) (w 0x54000816305ce 0x1c5465d81d10d8a 0xba02fc6cd1046 0x145eb85d5072a)) (q (w 0x1b140b184d300be 0x131a017c03d0c02 0x1fbc40c858708be 0x25fa02fc6cd1042) (w 0xb9c18f41919542 0x208c39c87a305da 0x40b189330d9a 0xbc02f8191009a))) (q (q (w 0x540b186cd1032 0xde2017c03d0d8a 0x39c366823709fe 0x1426740e782c6) (w 0x1b140b180e70323 0xf4017826504f2 0xc6c449402f920a 0x1b8201ecb170aea)) (q (w 0x26c456a8c2908d6 0x136026824081cf 0x132073c58701cd 0x266c0738905007a) (w 0xbb4427850113b6 0x5244c082f305ce 0x18ec320891116ba 0xb940b1802f0c62))))) (q (q (q (q (w 0xdc184402f8002 0x8ec0068cbb0602 0x1c54362802f0002 0xde0b186cd1046) (w 0xdc01ec6ef1039 0x213201bc02f0c8e 0x1abc2a484fb12d6 0x173c00586870f1a)) (q (w 0x417281630baa 0x10c61d404d8d26 0xf6c3e783090006 0x1eb4335837307c2) (w 0x1344c988871c16 0xbcc3fd89e71976 0x208c38a8037005e 0x1b1400a86cd1032))) (q (q (w 0x22c000816305ce 0xe01b86c502c6 0x25ac23482cd12a1 0x25cc51a8aff140e) (w 0xfc40e81251092 0x1fec3f780370006 0xbcc36688191042 0x187c00082e502c6)) (q (w 0x134c362802f0d26 0x90a001c16303ca 0x173c2f1800b09b2 0x191c05788210fde) (w 0xb9401786930b0e 0x17c07f86cd0002 0x130201bc6c50006 0x246c1e285e71536)))) (q (q (q (w 0xfe41087ef0b0e 0x10e489815d10c1 0x1aac328834710cd 0x24c427f86770086) (w 0x206401f8979046e 0xbc34982e50d9a 0x4001805f01fe 0x64401b86c502c6)) (q (w 0x1b140b1805f006e 0x18c30240378006 0x40428b845d04e2 0x10bc1be8bfb0902) (w 0x180c6ee800d091e 0x187c11389831266 0x1eec41187151032 0x24cc18f403f9042))) (q (q (w 0x1e8c17682e71306 0x25fc55080510e72 0x20644118001007e 0x89c0b180030d9a) (w 0xdc4b8802f0c3e 0x96c01e40038d8a 0xc01780378c62 0x21bc2808716807b)) (q (w 0x345ff88df109a 0x14c408c82f314d6 0x9cc3208631005e 0x161c0b180010006) (w 0x161c535403f807a 0xc139802f001a 0xdb401e81630002 0xfc0b180030c82)))))) (q (q (w 0x190416980030292 0x58c01780030c8a 0x802017c5c50007 0x1db44a288f506e2) (w 0x1ce438a8bbf09ce 0x22b420286cd1046 0x207415385cd06d2 0xb9c176802f125e)) (w 0x1b1400a81630002 0x3d8006 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,116556353413168),(1,123159530381397),(2,8412152194057900466201),(5,14631420108),(6,15504023604),(7,123709689569484),(8,1071980420131061933),(9,80273342496821),(10,876630),(11,1261025489527685125),(12,9887797135016103903245),(15,36573843402994766131306513),(16,7674683292164526555269),(17,7379382258549992243241),(18,15369674953),(20,4787215711312213236697871264686121),(21,2799066147986894791331911963036175998576132229),(22,1012719580152844824450391343129),(23,118211728056405),(24,887303695665373225),(27,1040448070477619305),(28,337585531905129587917497342053082097688617),(29,68916741670850387210559620),(30,7821978000134077325377),(32,139104932773974),(37,574473699765052017080784183456),(39,16980345023),(40,4362502177),(42,15504023687),(45,11208286248),(48,1711436584052023349),(50,164714279970289145548658712388655036702740),(52,16980123837),(57,38219686411665389194155528105957163153),(58,79723788034088),(60,125908377215129),(61,16779165868),(64,14362878038),(65,123708011126856),(66,110510113595432),(67,84122371432488),(70,15638011944),(71,136353804320784),(72,7379382251952721133609),(73,900803498022608937),(74,127007351972033),(75,250091696365714678103039680517),(77,2150158270771006118234128973406212),(78,9335047914476722045014),(83,38386022450352986949546974637110566965),(84,8117504253867792375965),(85,567044548187606783057660059801),(87,127008962699471),(90,532378599793567362925697572997),(93,7674633752569565028492),(94,981896879624298639),(96,123709353959584),(97,15034138720),(98,62266579513100331960680592),(101,11806281034482084618249),(102,9798992004),(103,207993875794555024665588318212),(105,591788537418144567137638875270),(106,2040039),(116,124259512000659),(117,32946918338680239438708780),(118,1008893188150665249),(119,69823915677937673894011027),(120,262462935697620345009482309662),(121,7748434234164989026331),(123,972895731106521223),(125,7140101458947501073167453675315225),(127,14362001472),(129,164714279341457695250605259276708781203481),(131,29319845655349634978226196),(133,1121517267924459716),(136,623989487800123290906336002184),(139,9150553451591300604024),(142,86321663205428),(144,117107988783156),(145,60147638608557099930869782),(149,117108257234996),(150,86321663090740),(152,30528070462667263844786201),(153,117107988668468),(154,5756068780064155664437),(155,116556286443604),(156,954848892909838389),(165,257520848017045989606123896840),(166,711654509541597217),(167,702645114753835061),(169,66196547657539709675143308),(170,84122774044758),(171,8523368657784918974599),(173,74961259845241071650119800),(175,138552827412601),(176,1040435979473903751),(177,14228070440),(179,9150296712871999447073),(180,61963351929511994406797447),(182,3925075450783679209713823856126917268625047558),(183,1040411787265081384),(185,2039848),(186,2039860),(189,972895731307323527),(195,564565947767651439914572292244),(199,19647332235236435579551764),(203,4462645154196284682130860201312391),(204,986374640124461203),(205,9150287705672744706081),(206,102265185853586),(208,614090199279714842849350058170),(209,37780887361960107594399764),(210,127558852591782),(211,15101165654),(212,15089999660526313381934),(218,467994533489602041545992814728),(219,76473708689113429878972536),(220,1139537164662710374),(223,56825417196149820548546612),(225,66497856775239681491230772),(226,8449622214986440482936),(227,8781505959783715446919),(231,16980385985),(232,1026938920862777372),(234,9187505487084370067540),(235,10367633169960086642720),(236,564564738362135384879714967593),(237,7674705810163603054737),(238,7637807818416556556438),(247,86869740519454),(250,4611924725152235003912),(251,76168082704487956588535861),(253,11806479192864413949969),(254,711654512695975969),(263,126458937679974),(265,9150310206077084893214),(273,954848893110493205),(277,76473708644076886600949880),(278,4612122914324513988633),(281,89464348029149190027550728),(286,3726571094801333297157),(290,80273342496888),(291,8449410521610939695156),(292,1585320400047841297),(293,125905692565556),(294,125905155432500),(295,774709854475821097),(296,8412616101108034379800),(297,123158255312992),(299,2150190453584585897409895756611588),(300,127008694149310),(302,136354810486836),(303,1035923583015108649),(304,15503515688),(305,127007082995752),(309,7084346957107567919145),(310,1116998270905131049),(311,36573585040478146920652820),(314,139102919336093),(316,123153423269952),(320,127008693207080),(321,136354878636152),(322,15637733416),(323,99135754568062822179741766),(324,1711436585126027349),(325,64382863906313925882445969),(326,574474001627545014367587459225),(328,239463847423908321833486560805025994892155657390383129),(329,15100198976),(330,3925075450783577785286405647814001984174030879),(332,36558131129543863999906498686470004744),(333,871608923411475771952847912968),(334,864795044049289269),(336,12483674284),(338,8052809881137044388154088483864581),(339,9335065928871204012097),(340,114859759342582636816474144),(341,554634618764838892595866632221),(342,118207701319704),(343,4464580457792821968916),(345,47834460495901),(347,4464580475937112850464),(349,1071983720276959437),(350,8301827553025110147208),(352,36573843402994766131363865),(353,138554371768461),(354,8781573520375263109284),(356,89464237222577361268318233),(360,15100485696),(362,515045321926098099812703469702),(363,623986766683637670199943659561),(364,9335174023512558469308),(366,564565342824865011926733070377),(367,68009936571630681253355656),(368,426024),(373,4665489063924366819391797042790548),(375,14610298719827592028177),(376,20106723552424035064771149813984206852),(379,136354274615416),(380,12483698728),(381,127008022994984),(382,8117436684477735870612),(383,18135842833758628912242693),(385,38552277399015948238422725936553730244),(386,12953534641),(389,11879456808),(391,1585335794821455904),(392,1466420),(393,109959283499049),(394,25994340227052891329839108),(402,11363757328497979400217),(405,12684795956),(406,11074183220),(407,846774597487591476),(408,1139538262832316561),(409,1265567024655278121),(410,1013430875927552145),(412,37782658519626953905217568),(414,812125239503877955159625072648),(416,1253428),(417,1265580219130355732),(418,1581096),(421,1253416),(422,7822320292946741272648),(424,8458636352293172715140918301499424),(425,16711688232),(426,1531277205459083332),(427,16710942744),(430,10920940888539839766533),(431,19647332235236435579535368),(432,62870046294222966287826996),(433,123709286195284),(434,5111711971772292256281481385705525),(435,1044962122311327879),(437,7564070381167729320071),(438,125358687854692),(439,116556286296088),(447,11806208965891655467037),(450,11363433064927097757716),(453,1711498158917820469),(456,9335115465172194959549),(457,842263300809064500),(459,16712015912),(460,106115556941876),(461,12544222867120810532889),(463,139102986444973),(466,8043753310768690602117),(467,1040457422366900417),(469,7084401006900166230069),(470,1135012671898640437),(475,139104127500494),(477,138555176222816),(478,3910993502291873857566),(479,8701401335782853755795872046882841),(480,12953575596),(483,7674624745370176069774),(484,16778797231),(485,623990696393653794982947364905),(487,783720903834050612),(488,1040429382202810518),(489,7969898772232433508497),(491,564538440425052069116923682841),(499,139104932896820),(502,1040457422635442381),(504,1139537709519003701),(506,8117535783463834329221),(507,29233155155864110894540176063082547909818365239321),(508,548888),(509,1044961021927202980),(510,84122438516868),(511,614086265990512368583971119112),(512,117108525670534),(515,126457260597391),(517,7674561691126296838279),(525,7674638256168252833927),(527,4612122914324849532960),(531,8449581681490282053765),(532,954875284611965060),(533,1026932878649892996),(541,284377895766299539827196684444626906325016880376594436),(543,7969952819826344042629),(544,117112150016204),(547,69521204589672051367919750),(548,124258908225708),(550,8301904132362797957277),(551,1035941177416278150),(552,1035945575865442438),(554,30528955852333008231235601),(555,923344037020311688),(557,1585320400987529248),(559,15385147560759206092853),(561,66498779337646440900501652),(563,8449599695888791535749),(565,4021840609816753848364),(566,4464580457792821952520),(573,1121519467013898336),(575,1513259508011958288),(576,1878069768452743188),(577,128108608659496),(578,15053020595190753755202),(580,8449581680390233628820),(582,12130544221903226470881691335905116169),(585,963876433397809238),(586,1031443075682607240),(587,1607818055877165076),(590,15638257704),(591,517282369375186869726752533728843304239136),(592,24483625863555102978187268),(593,36573843402994766265679903),(595,30528513220557678989090836),(596,113954688291365544941494313),(599,616559429491437895252769423497),(600,123709488275616),(604,8486511197329034125408),(606,66498484090637877402304657),(610,86441184830787891767754774),(613,574474001738252496559116836999),(616,137454591393969),(617,1008874494372872233),(618,7932964726392956125217),(619,14647043593583743614985),(625,8121049174),(629,534852666298923245296348700805),(630,1671327),(642,99135754491495030840434713),(644,126459139006564),(646,71335183677961896652873934),(647,283149160955990372486338690967632228679721),(648,106115489833105),(649,1139547059529613432),(655,76170849999870874892116092),(658,413502501191725629286950051862),(661,9298194958170220077161),(670,1711506409751666741),(674,1013427027905683604),(675,9187455935386055524416),(683,1002837821204430749560088313888),(685,16980303924),(688,309515538592784010789588803604),(689,69823804911888343156179095),(691,8322211925),(694,69219305198682468769243342),(696,14362288192),(697,127008962617540),(699,74959046177398833338679416),(700,2150158270771006118239077379776518),(702,126458065264724),(715,109414159106183),(717,1000352269719158941943463141393),(720,1761484),(722,16980304029),(724,402911604102222175156457729655256865980422),(731,8194885793540530675556662273974297),(733,76170628643448888942133404),(736,693321382779867144933582512148),(739,765117070277910379577909714997),(752,968378385436033183),(761,103915527053364),(762,126458870571104),(763,29319661219451688064376857),(764,139103724806301),(765,31434469571377318393446417),(768,15436906723),(772,7707845545758644192527291203108949),(773,1139536614907363414),(774,1585320401255800861),(777,968378385436033159),(779,126458199482470),(780,1139537714687410376),(784,3726625148993387438105),(785,10367633174907889033257),(786,534854479835226631924347887669),(789,69823362190011879207272501),(791,69518843001056065634082845),(804,8597146621932096512134),(807,194067829268500),(810,10330361345906179227665),(820,9150634525732254580777),(823,15089828501747556081668),(824,1117016416337518712),(825,732949363142068955020605325318),(826,2535558721303479567159450793091080),(828,5030582340612753309935096401281144),(829,127008694149313),(830,114861382656080365515874348),(831,1639378441399271468),(839,117661166936136),(842,5030592245342030360152408532910228),(844,1445711009750097961),(847,127007486189734),(868,127008694149296),(875,15571148993),(877,959348643239198744),(885,13134568225872583925796),(887,16980443367),(889,544758907139062834766384636038),(894,16711868617),(896,14499438108649850052614),(897,1787965337157812228),(898,563000535318700052),(899,1751958533056086060),(900,1823994134176776196),(903,229252201357332),(904,614087172869493151178835959868),(905,3514653),(906,3547445),(910,3318029),(911,623989487689483388551901184148),(913,3547409),(915,1040449725718405270),(916,8781690634858913194150),(918,1337626270712234020),(921,3449113),(923,3514649),(924,3547417),(925,990910129817288852),(927,3416349),(928,968378385436033177),(929,262470492037476332793191841836),(930,3547421),(931,3383583),(933,3547423),(936,12483698833),(937,2150158270771006149771421596925961),(942,99135754586070623149301765),(944,3449129),(945,3481897),(947,3547433),(948,17613609744133712665672854680073576454),(949,14352044320389790793794),(950,1783483730447679532),(952,1819512527466643500),(953,569517707998579934007720591494),(955,544759509646406076895413239941),(956,8117535783463230349364),(958,17614096554156082120596519043035627536),(959,563003285842657312),(965,117658012811350),(967,117661972242516),(977,3547457),(980,11806479192865621934111),(987,3449161),(988,3481929),(989,3514697),(992,14942340130748496445506),(993,14610298737421724516418),(995,14942295089804420415504),(998,136353871921272),(1001,7637744768021773295756),(1002,229254349103124),(1003,4612140928723895984157),(1007,29319845718415974894657558),(1015,3514721),(1018,571994192466255506777087483968),(1021,3416421),(1023,37782658488106155097006109),(1024,1589824000480419869),(1032,2150158270771006118226982751887364),(1033,963850593599782998),(1038,138552828133500),(1044,229256563753020),(1045,3568289390562598732611920067987327424508715033),(1056,1393940871415209480194240137420358345258434585),(1058,32040297616812779986280454),(1064,9298167940976811319452),(1069,1031445275377049801),(1071,1581108),(1082,96718677692073663508422681),(1091,1387164214594281513),(1099,30527775292244086824968224),(1102,139101979811997),(1104,126457259958344),(1106,97867676246166),(1119,10330361346455935041543),(1120,136904298913993),(1121,20251647521559262446026768),(1122,1134992872366907445),(1124,1139547059462332536),(1126,1878069770868924493),(1128,1135034664748851407),(1129,31435650370187261385113608),(1130,563003284097843229),(1131,4464440851152645595156),(1132,1265562078530674713),(1135,1026930674324283433),(1143,1711473419906539573),(1146,11363577191111498047513),(1147,228704928890912),(1149,7121289987050045800602),(1152,1878069770600488980),(1153,126454038732824),(1154,15436791929),(1155,1878069768050090020),(1156,3568263527607189246879915393821370851401130001),(1160,1035953266741813289),(1172,1878056573977665577),(1174,1117012568181407864),(1180,1116976830361927800),(1183,25691887514808089223266312),(1184,66498779337617298539855896),(1186,4464580475937247166496),(1188,1116972980930379896),(1190,76473339677658669340917813),(1218,1585335794820947993),(1227,93091014645392451370721300),(1235,3579028655863706583048),(1236,154487894016032),(1237,3210048738393241862152),(1239,3383639),(1240,3416445),(1241,563003285909766176),(1243,563005485268705312),(1244,1071984270166614182),(1246,544759509646406076895413289100),(1247,1130524467246309524),(1248,10330505479785952755729),(1249,16980476124),(1251,1387177408263856153),(1252,1540278906014392345),(1253,1040449725718405317),(1256,977365239832674376),(1258,16980345020),(1259,27807507699133690547486740),(1260,4612100385331193577503),(1263,206716306792489),(1265,16779108542),(1266,1013428677172764817),(1267,3416405),(1268,564561109960881122918252380185),(1272,2892097),(1273,1040449725517078681),(1274,30527332484806378459922440),(1277,1139534415078727881),(1281,160950945671151468505186172948),(1284,1013430875927609497),(1286,139103590645948),(1287,968384434159108228),(1290,10921224683490514436137),(1291,1441256895997812768),(1292,29319402933491865948987414),(1294,105015844151461),(1295,3416373),(1296,968391031362986036),(1298,3579060207452397240342),(1299,2793781),(1300,65894427067769522454855813),(1301,1607840598483181641),(1303,7969952819276588228755),(1304,1589826197825953833),(1305,136353804419100),(1306,1564844),(1307,2398346974700163596320),(1308,9297843613625530097688),(1312,9298230997419579539653),(1315,563003283292266521),(1317,169882935853116),(1318,4612100382582011887636),(1320,7969952819276588228756),(1322,1135044009858662472),(1323,479170744280076426255279550720858522984479),(1325,136903425425432),(1326,9150490359409638965264),(1328,30528070408617470172774420),(1332,8560262144832491298952),(1333,563000535318700068),(1334,563003283292323869),(1335,711652310518341665),(1336,136353871233054),(1338,31435650338658765257310216),(1341,927837191354343567),(1345,29319845655362830996938769),(1347,137454121795771),(1348,89464348029142593159110694),(1349,58488567378209362339718681320772436000),(1352,529902414494705247877689942041),(1354,3579082717203660242976),(1356,8052809881137044388154088483897365),(1358,2398355985748044546068),(1359,1135030266232430748),(1366,136904768676053),(1369,16845750444),(1371,27808430090378922017587208),(1373,8781695141206312861862),(1374,9335097462319832858797),(1376,4612122914324849532953),(1377,3726656680787848798228),(1378,3579082699059235029000),(1380,117108525670452),(1383,10330613552982870114321),(1384,4612100396326914007069),(1387,1387177408263987241),(1388,1117012568382709880),(1390,9150598491986426708088),(1393,534855084593338399711531925639),(1394,139103389237435),(1395,1261083214357930004),(1396,1139538264443338916),(1399,7969952819276588228761),(1402,71334740861516989099909265),(1403,864776896871931929),(1409,16779165889),(1410,846822926480880858502045941847),(1411,7933059331129169125523),(1412,8052809879020944493906429049200644),(1413,154487558414356),(1415,176480005619772),(1416,8264825944947502260245),(1417,3579060201952221798408),(1419,68725181423645),(1420,16980492478),(1422,1139534415615606868),(1423,10330505466592283009046),(1425,89464237222577360865640456),(1426,62870636653085369849487502),(1427,137454792868015),(1431,89464237222577360865640473),(1432,137454121820307),(1433,117108659953811),(1435,235299515310100),(1437,125907840344240),(1438,130857454641328),(1439,11806353092076122742801),(1441,113260906135695),(1442,1878069769794920477),(1443,7674633752569565028488),(1445,2150128559605231334346751075393563),(1449,1531279404348022804),(1450,1117010915222388856),(1451,106115557081245),(1454,1035937873579024425),(1457,1607802660835196936),(1458,3481957),(1459,118207835963539),(1461,139104864895028),(1464,1071983718196297894),(1467,1135012671898640540),(1471,1878069767647240212),(1473,68725986828317),(1475,93096623194273017586163732),(1477,8412616104406569263134),(1482,14905446628855839596585),(1484,5756068781163868618805),(1487,1139540462392541341),(1490,851249055560073248),(1491,3394583733124747919368),(1496,3837377668280903606292),(1497,8782540869556344792471200375939080),(1498,972894630654926900),(1500,1117010918913966200),(1501,9335169512215812751480),(1503,983009019136208714960300400665),(1504,981902929958609095),(1506,207993875794555023565875363844),(1510,9297843628468399939605),(1511,8117540287063797243956),(1512,564566552341255224669725327508),(1513,1117010918779379832),(1515,138546787024920),(1516,89464348038143194538647559),(1517,62871559003799854209179781),(1519,118211727753246),(1520,1121517267924459668),(1521,118210922348574),(1522,968379483134885918),(1523,7932996253789706584092),(1524,208924121587772),(1525,138553901154425),(1528,176478126571552),(1529,14428954654),(1530,257506036793998641153001570312),(1531,1585335794821242909),(1535,8522832658500157775897),(1536,8560262140434175893637),(1537,71946574895017068197679018639521529860),(1538,117661167575174),(1546,262470492148165809933201719312),(1547,1139541563448033469),(1550,16980287693),(1551,71334740884036637108084869),(1554,2810209715104670895458106916153251977264955445),(1557,2150098845719631791801134525636612),(1558,118210385412126),(1560,1585320400450560032),(1565,138552894521374),(1566,127558852673712),(1568,69823804974946434722029711),(1571,127008761258182),(1572,76473708396327772757753880),(1573,1711436585125814325),(1574,990910129817329812),(1579,1585320400047513617),(1582,139105000005852),(1583,15503728817),(1585,14647012049144898576388),(1587,563003283292291101),(1588,99135754595081671299113028),(1591,16980418748),(1593,125907840344228),(1595,3579060206902842753046),(1596,1585320400517603359),(1599,972895731307823254),(1600,130857722839121),(1601,136904567431369),(1604,1391669466240679972),(1610,14352044306644888551455),(1612,114859759342597481028755488),(1614,2213847997219260776468),(1615,990910679573217413),(1616,3800484180133484503060),(1617,1013427027301343385),(1618,3578961113414436593686),(1621,65289853509024612403519621),(1623,3209972179399069605907),(1628,136354877866071),(1629,1387155418836803613),(1630,14942245541958624911366),(1631,1139540462862344349),(1632,1139548158973976733),(1634,16644882519),(1638,1040457422366949576),(1641,16980238525),(1642,972895731106570390),(1643,972894631594926228),(1648,13134545706772720951337),(1650,8449622214436684669076),(1651,16711983320),(1652,11806479192864682352657),(1653,136904768757975),(1655,1013428677710028960),(1659,130857454665919),(1660,14314894102872073764880),(1661,1139528917520589001),(1666,990910679572783251),(1669,136904768757973),(1676,7563957791726800871560),(1679,11806353092076257116189),(1680,68009493665100585403318407),(1681,16980418780),(1685,84627943648308485461057558),(1686,66498779238544706290983045),(1687,136904567431383),(1689,2150158270771006118245676664365097),(1690,4464580495728322191401),(1694,16980492460),(1697,1585320400047562769),(1700,89464237222577361335427080),(1702,16980435134),(1703,11806208975238309601309),(1705,123159664599136),(1707,414377898989232148),(1708,1000352269719158943043914375200),(1709,127008962699465),(1712,12986944727637813362705),(1713,1022438075987951764),(1717,16711852233),(1718,136904768757961),(1719,10330568530181138620424),(1720,193520556679200),(1722,1130524467044843668),(1723,1013430876934512785),(1727,16980492481),(1728,977398225181523992),(1729,1121515609998917656),(1730,9150292209824074612856),(1733,1071984268623061157),(1737,3726625148993387438100),(1738,10330469431197724491796),(1739,139102986444974),(1741,869299194304897169),(1743,990909029500002437),(1749,3579082717203525926944),(1750,13134536690777708732457),(1752,11806208974137992667153),(1754,11363649245956354154516),(1755,12987070831176427577376),(1757,11806353092076256960529),(1759,1589817402068475933),(1761,8523368653936024666308),(1762,1711436585125814331),(1768,127007083511974),(1769,49183545467200383874201322732220628996),(1770,1387177408666705956),(1772,8449622206189340754073),(1774,15504023750),(1775,10330505479785952739345),(1776,1013430875927584921),(1777,97868078956694),(1778,14610298723676822274079),(1782,99135754523020228232028167),(1788,136904567431381),(1803,17614096554156082120668585983056642079),(1804,2398315440155648008200),(1808,16980345005),(1810,16980484327),(1813,9335169515514951745656),(1819,9150287705672744869909),(1822,12819341489),(1824,10330568530181138620436),(1826,136350113136736),(1827,1117016417478353016),(1828,9150598489233889042552),(1829,12986944727637813633041),(1832,84628017435291377369079833),(1833,5679688767732671858479633814249497),(1834,136353133355128),(1839,1337624618693206057),(1840,136354543009912),(1841,1008927826794610844),(1842,15975119076206586167301),(1845,136904834859108),(1848,215427258907669953401432776724),(1849,136354542321694),(1851,1013430876934185105),(1853,16980238526),(1854,126457259679816),(1855,26296350424615404213313556),(1857,126458870366295),(1858,89464347903048400192700433),(1862,8412417925680926089244),(1863,1035953272043544681),(1868,16980091037),(1871,139103456428220),(1872,10330613552982870097937),(1876,9150490368207477612664),(1881,1878056573507805204),(1885,18135842811238431282331656),(1886,1002763471934451529142858489922),(1888,16980435145),(1889,1265567024185417748),(1890,128108607766600),(1891,130857723101233),(1893,30528070408617470642561044),(1895,12986944717192318681097),(1896,136904230830144),(1901,309514328670786163637647212552),(1903,1121522216464916676),(1908,96725429056282854917668884),(1909,1031444175731146949),(1910,1139537714083061917),(1911,36573843402994766265679897),(1912,391853301903335431),(1913,10330568516987066195975),(1915,16980222109),(1919,136349643104280),(1925,136904633532480),(1928,2213847997219260760072),(1931,9150485859658302169097),(1932,10330505465492771381255),(1936,1603336997580382213),(1938,70125556787483128968192145),(1940,30527775260712291088408584),(1943,10330415394599735599109),(1947,15089733919008555704326),(1950,8486403099393105141824),(1952,8486403077402872586264),(1954,8560262142083443753095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755209 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83a01fc2d10005 0xfc01e863b006e 0x69a01bc00302c6 0xbc482403d93ca) (w 0x1d0c02c833c807f 0x371415e88cd0812 0xb0c4b986090512 0x1abc4a886470cee)) (q (w 0xfc34986c9187a 0x206441089b10f76 0xdc36e82e50d9a 0x25dc17682e707b2) (w 0x23c28186c5125e 0x58c17986cb005e 0x185a01bc0030002 0xdc318863b187a))) (q (q (w 0xbcc017808f0a06 0x417281630d96 0xc36282930006 0x3202001c57d0003) (w 0x22ac4238c790ea2 0x28d41ea8dbb0d12 0x35341d883cd0df2 0xde1d98a8a805f)) (q (w 0x253c328838b0d59 0x13ec1da82e51516 0x2c1548945056e 0x17542e781f30f52) (w 0x1a4c495896917be 0x1fbc40c89b10006 0xdf459f88471042 0x1b3441187a312c6)))) (q (q (q (w 0x25bc3c7800102c6 0x1e8c41087ef005e 0x258c36680031046 0x21a2017c00102c6) (w 0x58c0008bff0682 0xc4b1802f0d8a 0x38f437a402f8002 0x34f458e800b0022)) (q (w 0x1a4c2e48d4d1c4a 0x41b1403f8b7e 0x356c3c7402f805e 0x19144a7864112ca) (w 0x58c017863b12ce 0xaec005402f8002 0x2042021c6930b7e 0x1ce458f8c311b6e))) (q (q (w 0x1fbc0f6830f1046 0xd1c48a404d9042 0x13202fc001005e 0x7b441180711cca) (w 0x2f7c366894f0117 0x2ffc318865112de 0x17c43486d71afe 0x245449589690a62)) (q (w 0x44b18163005e 0x43c780030d26 0x1232000c00106c6 0x1674005400380da) (w 0x20843f78bf6805f 0x1b62118d7480bf 0x173c5078a2f1781 0x39e2ea853f087e))))) (q (q (q (q (w 0x39c5238e8d1125 0x318c45f87028233 0x379408480f90e72 0x3bbc032882305da) (w 0x19610286cd0582 0x18bc092c6c317cd 0x57679782f08293 0xadc1f483b50351)) (q (w 0x30c424287c1172a 0x1e8c322830f0f52 0x20843f78db71046 0x3074000416393be) (w 0x6a609384bc8323 0x2a0f2c12907f9 0x6462ea85cf0322 0x5ba100ceeb0e75))) (q (q (w 0x14d422583a51a0a 0x2fac24e8261034a 0x41a581f70b62 0x6442ea85cf0016) (w 0x249417d8bea82df 0x2a0b7c19102de 0x5bc1704191983a 0x83e10a8d1882df)) (q (w 0x26c43f782a91515 0x20841da83b30f46 0x1b3425188231032 0x8ee076822786fa) (w 0x8ec7a083ed04a1 0x1714000834b10c2 0x17542e7800b0bb2 0x14c400a816f08a6)))) (q (q (q (w 0x319c441423b87f2 0xd2c42c423f844e 0x230a11dc5d90476 0xadc3d482a9076a) (w 0x1e8c1be82270946 0x1b3440c89b11046 0x3a3c341850c844f 0x173c005800106ce)) (q (w 0x2cf2120c6310baa 0x184c37c83cd05f2 0x2c31882410d7a 0x90602d85d50b9e) (w 0x1dfc16584db0ef9 0x3bbc15b82a90bd6 0x2fcc616837d01da 0x2c24c85d90b8a))) (q (q (w 0x540b785d50b9e 0x208c3d1816b0a62 0x1fbc62b88191362 0x90e11d86cd1042) (w 0x5dc07c814102d9 0x135a0b6c1ed02f2 0x1f0c0b680671612 0x30c41878227121e)) (q (w 0x208439c87ef18ae 0x89e0f686cd1046 0x26c43d082a90cf9 0x5b440287310e6e) (w 0x17ac61884590ed6 0x7b41be877f0c7e 0x312c1da846a82db 0x26c443a87a90552)))))) (q (q (q (q (q (w 0x7b43fc87f10f46 0x24ec1f6893684a3 0x18fc128816c84b7 0x5b43fa8f3c82db) (w 0x89c31c863f04b6 0x5b6229800b0932 0x18e45c583ed1165 0x411d816d0486)) (q (w 0x17542e7800b0bb2 0x14c400a816f08a6 0x17141a5886c82db 0x27040848c62844f) (w 0x32543ba82f51bbe 0x26c41f582a91bca 0x20641da87a30e72 0xdf436689451046))) (q (q (w 0xfb44bf423b83d6 0x89c11d84b90c7e 0x5b449988af1232 0x2c2ec85c50002) (w 0x540b785d50b9e 0x335a0b6c3450a62 0x4ae28385430256 0x13520b6c16d05c1)) (q (w 0x24a44c9416f840a 0x49c0d4820106e2 0x2b241cc828a844f 0x94641b88570487) (w 0x385a113c2270015 0xaac6a7837f05ce 0x96e36688230f46 0x307428a82d71249)))) (q (q (q (w 0x42ea85cf0016 0x226c2c0825a84cb 0x179c618857b044e 0x350c42a826503e6) (w 0x171443c8c3b1342 0x173c0058c1d0932 0x20641fc80010baa 0x191436688210fde)) (q (w 0x24a448d422782da 0x49c0d4820106e2 0x13840b1823f1086 0x1fbc2f3857b0bd6) (w 0x20644d8853d1042 0x30740b686450d9a 0x42ea85cf0016 0xdf45ca82b68353))) (q (q (w 0x228c0d48860847f 0x1f0440284a9047e 0x12642ec853d0ed6 0x17542e7800b183a) (w 0x20644d883f90002 0x179c2bf85eb09b6 0x191436688210fde 0x335a0d4c22702da)) (q (w 0x1b41e4423f824e 0x106c06380910046 0x864052806d81b2 0x215c41b830d08ae) (w 0x13842bd81a9068e 0x17ac2f38c6709b2 0x173c00585d90002 0x20843f784530baa))))) (q (q (q (q (w 0x89c0b686450d9a 0xa5c53d83c68353 0x16c40938365137a 0x210c44184fb014a) (w 0x2c6a181e703e6 0x804458425b83be 0x53449485b1024e 0x2c12d8c2d06fa)) (q (w 0x5340768860829b 0x2942d8806c829b 0x215c27d830d08ae 0x21646a181e7106e) (w 0x6a40ef814d068e 0x206441087ef044e 0x114c2ec85c50d9a 0x2c60e816d0c8a))) (q (q (w 0x1b600085d50b9e 0x21cc1fc816310c1 0x4ac42c816d10be 0x30740368bd70bb2) (w 0x42ea85cf0016 0x79c1288860829b 0x5340ef80ed03e2 0x4036812b10b2)) (q (w 0x173c00585d90b8a 0x187c6e9406d8baa 0x264c5f58141046e 0x114c18980711876) (w 0x1ce47978b1f0ece 0x3d410080f91046 0x1fbc2f3857b11ae 0x191403686cd1042)))) (q (q (q (w 0x173c0058c1d02da 0x22c20a6c0010baa 0x53402681a98876 0x2c60e85d90a7a) (w 0x1c543b384530626 0x3cbc58f88191362 0x80407c88230e72 0x179c2bd88d701ea)) (q (w 0x1b436688210fde 0x17542e7816d0c8a 0x54045404d8002 0x22c45a81a88117) (w 0x80402683d904ca 0x179c07a80f90af6 0x14c446b8b1f1e5e 0x17642e785d50002))) (q (q (w 0x1d9c39c84530626 0x20644d888230e2a 0x1b436688210fde 0x1dda026c16d0c8a) (w 0x16c420d850f0046 0x13ec1868457014a 0x7b40b7883b10f6 0x5ac00581df03f2)) (q (w 0x15ec10080048047 0x235c2f3804d01ea 0x20843f78c570046 0x4298806d0d9a) (w 0x114c2ec85cf0baa 0x335a011c16d0c8a 0x2464269848101ea 0x1b3440c85430a0e))))))) (q (q (q (q (q (q (w 0x17542e7800b0256 0x8c0b686450002 0x8c129404d8b8a 0x8c436804d0b8a) (w 0x1b0c339404d8b8a 0x1d54100897f046e 0x50444787010b62 0x235c0bb80f5020a)) (q (w 0x17542e7800b0002 0x1c42ec88af1266 0x1b3441187670e72 0x8c0b68645009a) (w 0x7ac13c406d8b8a 0x1342ec88af00da 0x25fa036c5c50046 0x804201801b0c1e))) (q (q (w 0x67c2d88779178a 0x3d4499800b0a2a 0x223c1c181028037 0x217c48c84d30036) (w 0x235c0bb80e10282 0x260c2e785d50002 0x1c42ec88af1266 0x20643fd88230e72)) (q (w 0x5b4322804d0d9a 0x6e03685c50046 0x246444782431095 0x77c0f581e103d2) (w 0x22bc026806d0036 0x17642e280010046 0x6e2ea85cf0016 0x25141da8c9519f1)))) (q (q (q (w 0x1ea41548909056e 0x26c441187a306fa 0x20843f7830f1032 0x110c48140238d9a) (w 0x14fc20a84f308de 0x41a58867011a 0x6c2ea85cf0016 0x1b660e895e809b)) (q (w 0x1b467d89f317d5 0x17542e7800b0a0e 0x221a045c0010036 0x100c081c2371912) (w 0x49c244852f12aa 0x29b20a6c37d0b62 0x319c44441a9846e 0x17542e7800b029a))) (q (q (w 0x53600085430036 0x7a65ae83ed11bd 0x2c0008913029a 0x22c00d85d50b9e) (w 0x4940d48508829b 0x6c28381590a76 0x150c0a68aef00f2 0x42ea85cf0016)) (q (w 0x110c6e1408b8116 0x1054279808b0353 0x173c0058543029a 0x240a045c0010baa) (w 0x105429f84f30352 0x173c005801b10ce 0x13404580010baa 0x14aa045c347009b))))) (q (q (q (q (w 0x1754000895f0a3e 0x254481414d8036 0x6c0458867009a 0x1362ea85cf0016) (w 0x2f8c0f3823f1111 0x2c2a1801b0a0e 0x22e00085d50b9e 0x614050811b0025)) (q (w 0x11c4222853905aa 0x2bbc0fe808909ea 0x42a1808b082a 0x17542e7800b0bb2) (w 0x11c009408b83be 0x2c1c1d28c7f08e2 0x20dc42b84f501ce 0x7c40f3853f082a))) (q (q (w 0x134045885910ce 0x173c00585d90002 0x2b8a009c01b0baa 0x2b2436d8a0f10a2) (w 0x105466b8bb50a4e 0x219c29f8a2119f6 0x428380130256 0x17542e7800b0b8a)) (q (w 0x8c03640138036 0x1b3441087ef0bd6 0x17542e7800b0932 0x25644938be30002) (w 0x9840d240238036 0x8c31888a1008f 0x332026c01b0a6a 0x22242d883a51a0a)))) (q (q (q (w 0x30744af8a470482 0x2c489804d0046 0x400d85d50b9e 0x23423c40238026) (w 0x14bc07a846d00b2 0x179c2f5857b09b2 0x4c36688210fde 0x2c026c4150a7e)) (q (w 0x22e00085d50b9e 0x12b429486f31731 0x11d423784cb010a 0x14fc28384430e4e) (w 0x46423740a1882a 0x28427980250a56 0x33ec20a808b0c62 0x2c00080230a7e))) (q (q (w 0x4c0b585d50b9e 0x1941be806c8047 0x7a44ac89270002 0x173c0058be31226) (w 0x4009801b0baa 0x5240fb892480cb 0x4ec393853b01ce 0x15ec29780f5055e)) (q (w 0x1b3441087ef0bce 0x4c0b5801b0a0e 0x19420a8cfb0a7e 0x17542e7800b0046) (w 0x6a4488408b8002 0x105404584f3004a 0x401180650a7e 0x8e2ea85cf0016)))))) (q (q (q (q (q (w 0x6c01182fb1141 0x173c005804d00cb 0x2f9a026c0010baa 0x291c23780e71d1a) (w 0x18c40a684f3004a 0x14fc67d8415009a 0x173c005800100ca 0x8c009801b0baa)) (q (w 0x6cc1e488fa809b 0x12fc35a86bd037a 0x1a0c10080a90052 0x173c00580011dd6) (w 0x35d458140298baa 0x1a4c62f86af096a 0xc8c36180f512ae 0x22240148955046e))) (q (q (w 0x15ec26c8265148e 0x1c543f785e70bd6 0x2c36688231042 0x400d85d50b9e) (w 0x13401183d90026 0x173c005800103d2 0x492014c04d0baa 0x14ec0738265148e)) (q (w 0x14bc07a82af0276 0x20843f785e70af6 0x4c00d85070d9a 0x14fc026802307b2) (w 0x173c0058029082a 0x2442032c0010baa 0xa40328095004a 0x2c0008023009a)))) (q (q (q (w 0x2b8a011c5d50b9e 0x39c52886f309ea 0x20ec29f84150b62 0x80c0f68be310f6) (w 0x173c00585d903f2 0x8c17040298baa 0x400d80130052 0x22244c2806c809b)) (q (w 0x1fbc2f3857b0ef2 0x3bac00586cd1042 0x8c298804d000a 0x173c00d80130052) (w 0x1340f485d50002 0x17542e7800b0002 0x283c57180cc809b 0x149c5da8ac910a2))) (q (q (w 0x288467d841519ae 0xa4011804d0a7e 0x171400085070026 0x6c2ea85cf0016) (w 0x13cc0d485f48027 0x4c4a984150a7e 0x173c00585c50036 0x36a009c0010baa)) (q (w 0x6e1058d19017a 0x6a011c3a11b35 0x13bc00540298616 0x1361858d190036) (w 0x1e8439987ef01f5 0x3ba414a40658f3a 0xed4102810d00ca 0x1ce43fc8731143e))))) (q (q (q (q (w 0x1e8c38a8ee880cb 0x136105804c80db 0x2b6452e802910a5 0x22e60e87cc8053) (w 0x214c78b84e10531 0x22c4b6409592ba 0x2862d288990b12 0x17544e185cf076d)) (q (w 0x2860b980a0817b 0x39e005860101d1 0x111c66a8cfb10b6 0x141c5cc814f026a) (w 0x21dc093894081d3 0x141c44c853101f7 0x1be40d0411992da 0xa145204125879a))) (q (q (w 0xc64598833b0dee 0x2a746158c9c8257 0x5364f888748293 0x1c0c3e18de51862) (w 0x8f4151814901f2 0xcec05c83170542 0xcc03a805b01ae 0xc2c092812b048a)) (q (w 0x26443008635012a 0x80425a84ab096e 0xdf44a3899d0e76 0x25744cc8205134a) (w 0x16e2ea85cf0f9a 0x1fbc0bc8c310ea5 0x32743c2813d0e6e 0xfd402d80f50642)))) (q (q (q (w 0x251c4ce87cd0a6e 0x257410289a506fa 0x2a640c7405b9172 0x4f41528c6280eb) (w 0x1fbc61887c300ea 0x21d43ce87a10e66 0x16a03ac20506fa 0x22644b6857f0b16)) (q (w 0x26942c3858f0232 0x25202dc57b0142 0x12ac06b89910c6a 0x189417c84b70842) (w 0x101c0bd8597062e 0xe945aa8c7f088e 0x26640b587cd0baa 0x1d41d885cf12ba))) (q (q (w 0x25742ec88b900b6 0x15fc2c58947133a 0x464102896d1132 0x2844d285870b1e) (w 0x2944496405b8af6 0x45c2ea85cf0cf2 0x98455d40958a7e 0x251c4ce80750762)) (q (w 0x2e6349849d12ba 0x9840b289b91149 0x127434980b91172 0x15ec08c809500b6) (w 0x161c4b6857f0b16 0x2844d2858f1132 0x3cbc615405b82e6 0x1fe426d87391432)))))))) (q (q (q (q (q (q (q (w 0xed410280370e86 0x28da01bc0750766 0xdf401b82ed0462 0x1d61028947133a) (w 0x28605783ed1259 0x29c2057c2310ce9 0x119c4c8407580ea 0xcc78c8245165e)) (q (w 0x5e407a80f9062a 0x1d843998f2f163e 0x2e603889470a62 0x14c407d807512b9) (w 0x25b444c80950a0e 0xdc673893680eb 0x1c476d8231046e 0x8dc24b8ce081f7))) (q (q (w 0x17547758955022f 0x5407d89570b9e 0x150406a837d0a62 0xd0c0bc40fb8806) (w 0x3ec45480710233 0x8140858be101ea 0x1c4057803681f7 0x24ac4a788ab0c7a)) (q (w 0x176407d813712d2 0x163c2c5857f00ea 0x1bf42bd805b0b0e 0x163c2c5857f00ea) (w 0x3ee2bd805b0b0e 0x496449812710e1 0x339c43781271121 0x100c07a8125022e)))) (q (q (q (w 0x3541be810b17c2 0x3ec6c1836f024b 0x163c2c5857f00ea 0x16c2bd85310b0e) (w 0x1d404589a480eb 0x4ae201811681f7 0x25b42c485a51131 0x3ee03a89a501f6)) (q (w 0x269201cc5310071 0x15ec05e41378b4a 0x2ba40188614827b 0xc63408c5d0d6a) (w 0x35403a813d1335 0x2f44b7414981f6 0x196465081d082cb 0x2f84556840301ea))) (q (q (w 0x5960cf81650216 0x1d407d81490af6 0x327c074417b80b6 0x354283854117c2) (w 0x1b5455e82a0831f 0x196462e829d0d6a 0x1bf40c7896505b2 0x53c5cc84468343)) (q (w 0x15045f08c9f004a 0x6844b789930a0e 0x6861ec834f01aa 0x21a444581310699) (w 0x4c62bd86fd031e 0x21e408581050255 0x4c44b7889b118a 0x2ec2095c57b0342))))) (q (q (q (q (w 0x42c5f0840301ea 0x4ac0b58a5b0c6e 0x16c2bd817b0342 0x4ae0a480fb00ea) (w 0x16da018c6590061 0x1e84102855700ca 0x23d439c87f90e6e 0x19645d8731143e)) (q (w 0x295403881790bb2 0x21e432c82050d9e 0x252c4d08bcd1326 0x1644fa4131827a) (w 0x1404650840308f2 0x257c52a88550cc6 0x21e41e582050bf6 0x8dc31b813d179a))) (q (q (w 0xd3c28a81310c06 0x1d407d81490256 0x1b740b2405b80b6 0x3ee0dc898080eb) (w 0xe5c5568ceb12c5 0x35407d80750257 0x11ea03ac05b0af6 0x213a098c5410b8a)) (q (w 0x255c318821b1d0a 0x230467584b10ec6 0x45c19389810f06 0x100c07a8131046e) (w 0xdf406a810b17c2 0x5262e289628263 0x1d41dd812b0262 0x25fa03ac05b0af6)))) (q (q (q (w 0x1782095c0310c42 0x97c066831903b6 0x294600836b0176 0x14042eb820b0016) (w 0x4c633180d50ba2 0x1cdc0768ae708f1 0x1e1409886630a02 0xc9c20189531096)) (q (w 0x18dc08b84a70bf6 0xeec1be847b046e 0x21b458880d51302 0x17640768f108263) (w 0x4c42a5895300e2 0x21b458883bb06fa 0x16c03a813d02e6 0x39a03ac5c5069e))) (q (q (w 0x111c66a885b082a 0x327c0a78b99026a 0x141c085854117c2 0x2af2073c14901aa) (w 0x25fc37686590d6a 0x254c09586210d12 0x164c1dd81730dfa 0x4ae2bd888f10da)) (q (w 0x4aa098c5c71b69 0x16c2bd80e70b8a 0x261a03ac34f00ea 0x16e02d80750b8a) (w 0x245448c85871249 0x39e51c886880eb 0x5cc670807116c5 0x2c48d84151226)))))) (q (q (q (q (q (w 0x175420180f51dd6 0x42c5f0816f0b9e 0x3542bd891d00ea 0x10cc21c857880eb) (w 0x1d61a480748257 0x3bac3188bb110dd 0x175420180f50d9e 0x15045f083530b9e)) (q (w 0x1d443080e70216 0x3b4402d857b027a 0xe84506407580b6 0x1ac2073c57b1246) (w 0x42e30f86690992 0x42c4cc8eed0e51 0x2274182892d0d3a 0xe8474f82751b2e))) (q (q (w 0x39c1158cc10daa 0x39e02d89230af6 0x1b4c77584c90721 0x28343408c5d170e) (w 0x5e43988a1f0af6 0x248c012895d00e2 0x3b2c4ae410b80b6 0x327c4e580e8826b)) (q (w 0x3a629f8c4d0a4e 0x4140858991026a 0x15ec073889903f2 0x1d42838877130e) (w 0x3a628380e881cf 0x16c085c3451245 0x248c0738344826b 0x214a073c05b00ea)))) (q (q (q (w 0xd141e0802308aa 0x15ec1cf8a0d1322 0x22641d08877021a 0x261c073896d0b12) (w 0x8e02d80751246 0x39e34184fb15e9 0x83427d80a5032d 0xe3c0ce81c0827b)) (q (w 0x2410c8d2d013e 0x6645e04009825e 0x4d603a8134825f 0x1c410080f5134d) (w 0x161c4b6809512ba 0x176445c81ed0af6 0x300a0a4c58f1132 0x29d43fc81410256))) (q (q (w 0x7b403885eb1432 0x8dc4d380f90212 0x251c4ce81491322 0x2574038857f0b16) (w 0x15ec2c3896d012a 0x22642ec88b903da 0x114048412b8b1e 0x2422b80a501b2)) (q (w 0x13844298219061a 0x173c2ea812b09b2 0x16c49185d90f9a 0x21dc09a809512ba) (w 0x161c4b6858f1132 0x15ec4c38023134a 0x317c59e400980ea 0x18f44cc86930b42))))) (q (q (q (q (w 0x2544ae80090c62 0x163c4b68899026a 0x248c01189a50b0e 0x16c2bd8075130e) (w 0x16f42e1856c8013 0x262e280088047 0xd3c02d8923068e 0x167c00540098012)) (q (w 0xe1c3b640458b62 0x1f4c496405b86ee 0x173c2d8800a80eb 0x28a204ac0950baa) (w 0x21420e8491087a 0x3944eb4085887e 0x244d440d9862a 0x2429880d881cb))) (q (q (w 0x30ac68f40d9928e 0x179c3fc87a300da 0x5e401a806701b2 0x267400480e51b2a) (w 0x4141bd8205128e 0x21dc1a288991246 0x23da01ac95d130e 0x19e102837d0e1e)) (q (w 0x8142f3406d8012 0xc615817681b3 0x21d41f58c99076a 0x1fe43f887a31362) (w 0x3e42ec88b901b2 0xdf44d4806d0212 0x267400485a5134a 0x261c4918205128e)))) (q (q (q (w 0x2b0409b400392ba 0xd2095c96d00db 0xe43b83450006 0x5e402c8a690f99) (w 0x248c102853f01ca 0x355c4b64035820a 0x248c1bd8009006a 0x4d60468035820a)) (q (w 0x14ec08f8b07025d 0x21407b8b55019a 0x4d444c85070a7e 0x4d444c89230256) (w 0xd144c388770006 0x1c407281788007 0x261c0fc800312ba 0x2642042c877020a))) (q (q (w 0x38aa072c0251d86 0x141c09d80e919aa 0x32ac5aa411f8a7e 0x16747158bc119aa) (w 0x1ac429850101d2 0xc08f80e502e2 0x4144c381f90a0e 0x21467d853f10ee)) (q (w 0x292c19240e59132 0x8dc07289a50712 0x226404280251322 0x21600188770012) (w 0x9145e985b10279 0x214c59985d7016a 0x41a072c203016b 0x25742ec88b903da))))))) (q (q (q (q (q (q (w 0xc4c388770012 0x175c21f80cc81d3 0x14fc2838b3301ee 0x21404a80e881ef) (w 0x2e42d88bd281d3 0x257400485ed0fe6 0x2d205ccb330396 0x248c4ae80b909c2)) (q (w 0x10aa05ac92301ca 0x32fc39d8cc10056 0x22742d983a1141a 0x2c402d88288057) (w 0x18463182ef01a2 0x1ce439189b1163e 0x13842f687f90fe2 0x16e0f680710212))) (q (q (w 0x16c4298ba51b35 0x7b401589a5078a 0x244ae80b51172 0x248c07a8947133a) (w 0x3562015c987012a 0x1e8c384805b8f52 0x36458f87f90282 0x22c4d289a906fa)) (q (w 0x244ae85d91172 0x2541028947133a 0x3a408480f90056 0xc4c38877010a) (w 0x43458585c08057 0x3acc47b406183f2 0x248c0348c6f1322 0x26940fc810d0012)))) (q (q (q (w 0xc43b8987162e 0x265a034c02b12da 0x196c4c8851b144e 0x18403483d9006a) (w 0x4344c380030012 0xd643b802b12da 0x1862eb85d10015 0x434750851110a5)) (q (w 0x2694116837111b2 0xc00489230b4a 0x21dc015896d130e 0x226403680351132) (w 0x21dc015896d006a 0x63404d4003930e 0x3aec0d581af046a 0x1cc450f83850e7e))) (q (q (w 0xa015c10502f2 0x3bc12240038b8a 0x1a60948426806b 0xd2036cd931321) (w 0x36040ab80a100d2 0xd6283853102d6 0xa034cb1712d9 0x2d2a042c923068e)) (q (w 0x6ac2f4837f09b6 0x1c4c3f7879b076a 0xdec59b8b7f11aa 0x3d438f409583fe) (w 0x22e424c834b012a 0x26942ec85cf0f9a 0x14c42838d810116 0x5ac4a3899d0012))))) (q (q (q (q (w 0xc042895d1132 0x136c634409b930e 0x2c61a580028143 0x93c06b86a50c39) (w 0x97c42980070092 0x17943a084e11686 0xbdc18b84b30976 0x28d403d82a11776)) (q (w 0x175436880030012 0x12669186810bb2 0x60c06e84ad1771 0x165c227407b8302) (w 0x1af435d853b0df2 0x12cc256861b129a 0x17540ac85cf0016 0x1ec6378d230d02))) (q (q (w 0xafc15c8d6110a6 0x31bc14e8049056a 0x7fc1ec85d51a46 0x129c4c888010006) (w 0x261c4ae80090162 0x25b4089808506f6 0x2692024c8990136 0x26c4b68049162e)) (q (w 0x44c03640499132 0x2264045896d0c32 0x126058804912ba 0x1244d2809b00d1) (w 0x2692024c5c51132 0xdec004808b1366 0x9aa036c89903fe 0x31bc59d80890572)))) (q (q (q (w 0x2a2203dc49518e6 0x201412b870705ce 0xac433f818b0312 0x1c4c37581ab035e) (w 0x1e14207876316ca 0x18dc4cb81170f06 0x2c9c03d8991046e 0x251c36e86d10d0e)) (q (w 0x12641bd83d9133a 0x1c7400c407b8226 0x36c41bf8771035e 0x1e6c1d983b50e26) (w 0x2b445a288d5166e 0x25b4089807b134a 0x2b64496849900da 0x17642ea85cf1172))) (q (q (w 0x2141bd81ff0162 0x22644ce80091332 0x261c00180490a9a 0x1aec56c828c8033) (w 0x110c6238dd10b9e 0x12400c806d8ca2 0x1f5200cc5c50006 0x392c3fc87f11766)) (q (w 0x18f403782f3040e 0x20a43cd805a8093 0x3af202dc37d03e6 0x1edc143814b0efe) (w 0x1c243f9843900c6 0x40408a805b0aae 0x7cc09b837d0e0a 0x2c431e85d91172)))))) (q (q (q (q (q (w 0x251c004854312da 0x266400c8003133a 0x225a031c08512ba 0x1224429899105e6) (w 0x56417587cd042a 0x269445c837d03e6 0x22c09385070bb2 0x21400c800312da)) (q (w 0x1ca03dc0b100c6 0x3d44298159042a 0x1ec09b87050092 0x257404280630162) (w 0x266400c80030012 0xb941074049930e 0x1e6c59f83eb10a6 0xdf424a89911252))) (q (q (w 0x214c5878db080c7 0x6400480630112 0x7cc1be80030a9a 0x26942ec88b90f9a) (w 0x12404280b10b4a 0x1262e28019130e 0x257405880390005 0x17540c34039930e)) (q (w 0x49c2a18507006a 0x6602480190006 0x16c22f87f10aad 0x251c30c89a5006b) (w 0x25b40f9895d133a 0x644b680391322 0x2c44c380490012 0x171404285d91172)))) (q (q (q (w 0xe001804900da 0x170c01185a30015 0x8e0868ab68033 0x258a01cc1730005) (w 0x182024c97f0c42 0x210c3b984af02d2 0x80c57b88a317ca 0x141c06a81df03da)) (q (w 0x17540c8405b8a82 0x18e0f68eca80c3 0x22aa036c3490005 0x2e9a031c96500c6) (w 0x2454451810d03da 0x339c2a085470bb2 0x244c43080710a62 0x3d402d8eca80e7))) (q (q (w 0x17542e28bd11232 0x76428385410b9e 0x244c43080731236 0xc004803900da) (w 0x253c560895e8073 0x3ec794889280b7 0xdf4526406d9316 0x41c4aa895f046e)) (q (w 0x25fc765895280e7 0x2f4407680f500e6 0x1842ec85d50b8a 0x2ab467385cf072e) (w 0x266a039c5070a82 0xaa03dc9671582 0x100c28280a109be 0x1ee43fc861d1ac2))))) (q (q (q (q (w 0x3aec39a8739045e 0x222c038863d02f2 0x253c4b3892b1156 0x1e1465d402b840a) (w 0x5e40388889077e 0x88c01587d50e62 0xb6434085a506e2 0x180c039820501aa)) (q (w 0x5cc00a85d90cb2 0x1ea45ca402b8a62 0x1fe438487a31766 0x3e458f80d90282) (w 0x22ac03389a90212 0x1c4102892b12de 0x5e44a5806480cf 0x18f4033810d1582))) (q (q (w 0xac02d807b00e2 0x35429885d9002a 0xae0b98073040a 0x2552031c063129d) (w 0x27a401180711586 0x17642d2822300c6 0xe4015817300e6 0x19a011c0090006)) (q (w 0x18f41eb85d912d2 0x8c02d807b0796 0x35429881730056 0x24001803900e6) (w 0x17640768ba68047 0x254c588817300e2 0xae0398d2f12c6 0x5cc2e2804912a5)))) (q (q (q (w 0x2403980230056 0x492011c0030072 0x126404a88570b62 0x2f44005886d01ea) (w 0x175443c88590b8a 0x173c1cb80610bb2 0x141c2a08aad19ce 0xae433887307f2)) (q (w 0xcec1728a150c39 0x398c18b83310966 0x1a0451a83ab0a6e 0x9c06940498b4a) (w 0xcc430e8429000e 0x12415a82b9057e 0x36fc3af8d61106e 0x88c42b82290faa))) (q (q (w 0xb6434085a5182e 0xac2ef8869017a 0x35443888670c7a 0x1764537865919ce) (w 0x21e2003c3d902e6 0x21645378007006a 0x219c43983f90bb2 0x1e0b9802b10d2)) (q (w 0x1c4378a2b1b59 0xac434886702e6 0x2401c8023055a 0xd3c00186fd0006) (w 0x3cdc64e40038006 0x1e7788c77090a 0x17fc13084830c51 0x8e00182828013))))))))) (q (q (q (q (q (q (q (q (w 0x2982013c4870ce1 0x127435b8bd101ea 0x1b5c2e986fb1322 0xf0c1d385db0d26) (w 0x257449185df0ad6 0xae01188770006 0xbf4013815b0189 0x29c2d3830d060a)) (q (w 0xac72240278006 0x1b5c695849c8057 0x1b1c3ee89990e72 0xc4bd88770736) (w 0x248c015896d1c8a 0xe9c4c8402b92ba 0x7e475d8237006b 0xfc44d281050712))) (q (q (w 0x2574038800312f6 0x1af4620403990ee 0x1a5c13383d105c6 0x8341e183f316ae) (w 0x6540ee80c48093 0x8341e1830d060a 0xd1401c88990092 0xc015813b0046)) (q (w 0x7d442940399246 0x10c43e3404990ee 0x10343ae875b08c2 0x1d8c3dc8dd30ce6) (w 0x8dc32183250f06 0x19c424c81c51322 0x2b7402480c91aee 0x187c01388990b96)))) (q (q (q (w 0x26941a280710046 0xe44c38213039e 0x5144ae81cb128e 0x25ec43b802b027e) (w 0xd2013c9230006 0x25b401183450c42 0x21dc001895d004e 0x3b1436b40279246)) (q (w 0x114c491802b8046 0x14944c84027804e 0xe9c34983c516e2 0x42c0388b13085e) (w 0x50c491895d0046 0x9c45c887703da 0xaa01ac00312f6 0xae491803508a6))) (q (q (w 0x50c08281e10345 0x25ec01388b9006b 0x261c0e789a50006 0x9e43b89230056) (w 0xb2421b8ad71089 0x1d8c6ea85331646 0x1cbc39a8a1f135e 0xe611b80710e62)) (q (w 0xe7413385631bc5 0x113435a86b90db2 0x1a4c1e286fb07e6 0x9c44c821d0046) (w 0x317c01589871246 0x8a013c9230046 0xac4c380270cf6 0x307472a40279246))))) (q (q (q (q (w 0x26e42cb8c048057 0x9841ea81a50093 0x16e001849d0d26 0x9842c581230349) (w 0x22e40a1877f000e 0x12744d2837d00b6 0x26744a3802307e2 0x814001895d12f6)) (q (w 0x1e43b8027130e 0x32e202dce9913a9 0xc4bd89a507e2 0x4142c78ac480c3) (w 0x1546024063840a 0x81442089911bba 0x8c4bd837d133a 0x261c4ae800700c2))) (q (q (w 0x251c43b80270006 0x1cc450f89c6800f 0x1734003405582f2 0x266424e804680cb) (w 0x50c4d5842f086a 0x25ec03288b902ce 0x9c43b800312ba 0xe46ee899080cf)) (q (w 0x26ac21784351332 0x22e40b381431ca2 0x25ec4ce806700ca 0x21dc001895d004e) (w 0xd4739403980c2 0xc4bd8899006b 0x196003887700c2 0x19410d8d191cc1)))) (q (q (q (w 0x16478b80710616 0x21dc4ae80070072 0x22e40158512800f 0x9c44c8ca50286) (w 0xe643b800312f6 0xe44d2864f17ed 0x2264082802706f6 0x27ec730403990ee)) (q (w 0x261c00380030a26 0xd44bd40658072 0x261c44c88770006 0xd603289a50072) (w 0x17aa01cc2050231 0x287c3f7879b0196 0xa401c83210f0a 0x22e401a85d3000e))) (q (q (w 0xdf41028c9d0286 0xc4bd802700c2 0x9c1ec826d10ee 0x19659980cc8053) (w 0x173445c81671cfd 0xdf443b800312f6 0xa44c3802700c2 0x16e2d9805a8053)) (q (w 0xa4086896d006a 0x1aec34a403590ee 0x15ec34f8629125a 0x33144d9869304c2) (w 0x3d4046897b0bbe 0xdf40038003040a 0x174c0138035134a 0x21dc014810d12da)))))) (q (q (q (q (q (w 0x1841ec826c80c3 0x118c6b14061804e 0x9846e886290d76 0x3312033c08d0d26) (w 0x3312039c42f008e 0x1cc3ef857b00ce 0x4344b680f5011a 0x22e40a180070052)) (q (w 0x25ec013887700c2 0x24a43f040738006 0x1ec26189c880f7 0xb42428a310bd6) (w 0x1cc4d9858b0666 0x8143bf80611172 0xc4bd899d128e 0x4344b680251322))) (q (q (w 0xdf400388770052 0x9e0138035134a 0x261c016c5451cc1 0x3d4086896d004e) (w 0x1e43b80070052 0xa64918027868e 0xd605b811b03c9 0x18612489f1167d)) (q (w 0x112039c07d0aed 0x346403a407b8222 0x49c0a98365060e 0xf642ef807b000e) (w 0x3aa40c240758052 0x25b44e88b33024e 0x1ee104815108a6 0xa82042c34b000d)))) (q (q (q (w 0x348c7108601150e 0x2c6471584410d36 0x30743688d4d1cf6 0x13c2bd8a948117) (w 0x2e0c4d2808b0762 0x7fc1bd82b312da 0x13e001897b0052 0x1d2026c0870099)) (q (w 0x77c003807d013e 0x22e4015820710a6 0x13c44c802903e6 0x1cc05280748057) (w 0x2ccc030885309da 0xdf44ae80070412 0x13c44c805b134a 0x11aa03ac029010a))) (q (q (w 0x221c56b86e305ce 0x1c544d887a907d6 0xdf43fc87f10f46 0x221c56b867c80fb) (w 0x1f0450f89b11016 0x1f452b8c310f36 0xdf43bf89b30b16 0x21403a88b900fb)) (q (w 0x26744a3805b134a 0x13c44c895d0052 0x21e20f856680eb 0x25ec014807512da) (w 0xac03240758006 0x13b427d80a50816 0x13c44c81f31172 0xa403a820710a6))))) (q (q (q (q (w 0x15cc388402b800e 0x70445284b304be 0x61403981930632 0xac4b685650b0e) (w 0x102c05d837d1b0a 0x3bdc05284fb134a 0x5442e984ed009a 0x81c0f988531172)) (q (w 0x13c44c807503be 0xa42ef800712ba 0x2324045402b8006 0x61401a80da809b) (w 0x3c9201ac1510422 0x10746558a9f0c92 0x13e28085591b3e 0x128441987450359))) (q (q (w 0x1960e680b3093e 0xc64032893901e5 0x51c02780cd0a16 0x3f408787030066) (w 0x1f2c23f856101ea 0x22e46f28c950bd2 0xb940448501006a 0x7ec68f83eb10a6)) (q (w 0x20a43cd87490fe2 0x7fc1bd858f0672 0x177c4ce89471132 0x1564229800312f6) (w 0x26440428029000e 0x1344d2802b004a 0x944948990806b 0x1344d2837d010a)))) (q (q (q (w 0x612027c02b0052 0x2242808bdb1272 0xfac42982e5042a 0x7cc027879b167e) (w 0xdf4093807b1172 0x21402689a5006a 0xa400385150ab2 0x30944c840358056)) (q (w 0x1344535822f046e 0x6c5a383071566 0x81c429808909da 0x8242e98ad9010e) (w 0xac1ec800707aa 0x161c38280f50a26 0x159c0428b171132 0x25ec014803512da))) (q (q (w 0x7cc043401b8006 0xd44b6801b1172 0x6e001897b0052 0x31a014ccef1cc1) (w 0xad40518b250836 0xae0e48365075a 0x2aa01ace5f1a91 0xd44c88e610b7e)) (q (w 0x1bc44c837b000e 0x248c04282f312ba 0x6c4c385c9004e 0x13e0268512804f) (w 0xa610f85550051 0x19600d85c9130d 0x1ffc4b68add004d 0x21403280431322))))))) (q (q (q (q (q (q (w 0x22644ae801b130e 0x8c001804f134a 0x214c01480688047 0x226402789a50046) (w 0x6c4c380070006 0x26446668cb88047 0x25ec03782f3006a 0x26941be895d010a)) (q (w 0xd1c4918003036e 0x261c01182170b92 0xaa013c0070036 0x39dc49680a502fe) (w 0x9c42985030b7e 0x85c0db83470b92 0x8c2e68003000e 0x8c723801b130e))) (q (q (w 0x3312011c01b130e 0x44c50183b104b2 0x8dc0be854512da 0x39841bd81e312f6) (w 0x88449182f30006 0x8c2e688b9010a 0x1c44c801b130e 0x105c0218302804f)) (q (w 0x172401389910cb6 0x1c2af80031cc2 0x6c4c3802309fa 0x10c0258dd8804f) (w 0xae2e4855f0cb6 0x1744cc863704fd 0x37941d8870304b2 0xd1c49182f307c6)))) (q (q (q (w 0x6bc0d580990312 0x287c3b187130f36 0x25c19387830f0a 0x44c0158991046e) (w 0x15ec4b683890966 0x282406089a51cc2 0x251c0f180271892 0x2140b58003133a)) (q (w 0x8c2e688b908a6 0x226400d8987000e 0x4e40298d20804f 0x12ec25982d507a6) (w 0xcd462485bb1cc2 0x214c044821f0052 0x157c229816b004e 0x1c01185cd09fa))) (q (q (w 0x3782013c01b130e 0x261c01180271c8e 0x152003c0070036 0x6e0fc810500e2) (w 0x21aa011c23505fd 0x1044be40278f16 0xae06a8f0a8053 0x1a021ca9112e1)) (q (w 0xc07f404b82e6 0xe60388038809f 0x2c7758d631dbd 0x2f62029c5d30bb6) (w 0x188c58f83151cbe 0x22b40298973046e 0x15ec2c5857f006e 0x3d4102837d0046))))) (q (q (q (q (w 0x24bc4bb803901f2 0x254431e8071015e 0x3544ba89611ad6 0x1c014804b009e) (w 0x1a2c1b240378006 0x13ec0528813183e 0xc5400580450066 0x174c59985db0416)) (q (w 0x1c020892f0396 0x30ac0a640418006 0x212402088ad01b2 0xdc4d48a83163e) (w 0xe407a80f9015e 0x1c4011801b111a 0x8146b589510c7a 0x3544ba8977125e))) (q (q (w 0xdf41ec804b12c2 0xc0038029009e 0xbcc01e88488037 0x154c014837d006a) (w 0x223201ac003000e 0x8dc03880351c32 0x13c685865912e6 0x1c4b0801b12e2)) (q (w 0x254200dc04b0006 0x1c4b0801b1ad6 0x7ac49f401b8006 0x43403885cd115a) (w 0x13c021837d0096 0x1c014801b0a2a 0x4c44b940358006 0x2544331855d1906)))) (q (q (q (w 0x13c1be8043006a 0x6c28a810d0096 0x6e00380030052 0xd60868e711165) (w 0xde0058eeb1dbd 0x16cc5cf83a90061 0x1a018c681000e 0xae00d86c70056)) (q (w 0x224c07a80451ac5 0x266c11780631db6 0xdc7758c1d07f6 0xac2ed85d30016) (w 0x1c06a898b1cd6 0xc403e899a806f 0x22cc0a18ca51126 0x1c400d898b006e))) (q (q (w 0x24ec01582050096 0xc600380d5132a 0x1c243af89071729 0x1a647798dd307d6) (w 0x266c1be86230046 0x3ca4657889300b6 0x259c01882370c86 0x1c06a893b132a)) (q (w 0x81402580710036 0x8e00d86c70056 0x22cc49487311ca1 0x262c1dd837d0b9a) (w 0x259c4c08df900da 0xac003801b01aa 0x1b1c011804b00e2 0x173401a40238036)))))) (q (q (q (q (q (w 0xdf400380d51302 0x8c00d85671582 0x8e00d86c70056 0x3544b38d6b12ad) (w 0x1c01186c70063 0x35473e40358036 0x8e00d8023000e 0x8c3318d6d1d05)) (q (w 0x6c2b38ac101aa 0x6e00380350056 0xc01386c706ad 0x332001c0070036) (w 0x3d1422840078076 0x414137401b88de 0x73c48b40238006 0x1b14001402792fa))) (q (q (w 0xd60b689748057 0xa01bc0010005 0x1bbc4be40398026 0xc01a849d0072) (w 0xee0098974806b 0x25f201ec5150001 0x1b1401a40418026 0x17e444640358006)) (q (w 0xdc01c8d530046 0xc020803b006a 0x182c16e803e8047 0xec02080230072) (w 0xac01a84530006 0xd600988ac8047 0x3fa01bc013122d 0x12201fc0030026)))) (q (q (q (w 0x4c349804707aa 0xec24e845304c2 0x4c4b840478006 0x18fc00489728093) (w 0x25dc497823b0d26 0x11c01a80130006 0x3332004c0030076 0xe449489730bb6)) (q (w 0xdf401d8453006a 0xfc00489df1032 0x572023c0030046 0x26c4477804703d6) (w 0x277c41188190e72 0xf641be80090626 0x8c0018453007e 0x7b476781768013))) (q (q (w 0x22011c1431392 0x3a004c0030d8a 0x1b0c004400f89ee 0x4c43540098006) (w 0x1b140018009008f 0x16bc01740098006 0x12e2e48ccc805f 0x25ca013c02712e1)) (q (w 0x1004033404f8026 0x98434f8263008a 0x185c760862a80a7 0x57c00480030072) (w 0xc36180030072 0x176009895080ab 0xda031c0131119 0x10a032c003068a))))) (q (q (q (q (w 0x18c032801300a6 0x177c004803b00ba 0x1b140018055148e 0x10e00186c30006) (w 0x69a01dc6c30075 0x2344140801b082a 0x171404684fd004a 0x17402a86dd0aa2)) (q (w 0x10c01580490012 0x6e00180010006 0x9402786411a69 0xc1be80010006) (w 0xac04180368057 0x6c02a800300ba 0xaa4078402b8012 0xdf410288750582))) (q (q (w 0x375440c89b10f46 0x190436688230e2a 0x3fa021c2370006 0x94027804301ee) (w 0xd4523806309c6 0xc02e80010006 0x20843f78350806b 0x13c32086cd1032)) (q (w 0x7b4001805d004a 0x1240018001006a 0x15400180090056 0x11c00186c50036) (w 0x107406640098006 0xc36280088037 0x25f415380268013 0xd2c00440278186)))) (q (q (q (w 0x9e01380088057 0x38841d5860115c9 0x27437884411a46 0xdec68f83b11cf6) (w 0x245c60e805b111a 0xe401340358da2 0x1e8c6a68034804f 0x1b344a288230762)) (q (w 0x16c44681ff06f6 0x25f400180ff0102 0xd601c80c312c2 0x9a021c07906d9) (w 0xc01e80350bbe 0xc00f802a804f 0x254200fc02706fa 0x240b583f902c6))) (q (q (w 0xe44bb80030056 0x13ac21f403583e6 0x2240c28155083a 0xf610a81270ab2) (w 0x13b40228eeb01cd 0xd445685db0ba6 0x223400f8849007a 0x7e0048039004e)) (q (w 0x206400f892912e5 0xe4001802b0d9a 0xc000802706fa 0x7e01c80c301fe) (w 0x14a401ac5c90881 0x15542d3812719ca 0x40c015403d8012 0xf44b9404f86fa)))))))) (q (q (w 0x9c6518403009e 0x177c2498917111a 0x401c8009003e 0x17c366401f8006) (w 0xf600f80270006 0xe4001804b1209 0x2401e80c300f2 0x39dc424404b8072)) (q (w 0x1e6c53581fb0af6 0x12c4b982371252 0x9c00f83890056 0xe401e80c30aaa) (w 0xc000803f0012 0x3f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1736825),(1,983093),(2,8412152194057900466201),(3,68916741670850387210453124),(4,1245237),(5,14631420108),(6,15504023604),(7,15101280465),(8,1071980420131061933),(9,1761401),(10,876630),(11,1261025489527685125),(12,1031448024357462229),(13,959377234770149510),(15,6980026421),(16,7674683292164526555269),(17,871613161145098342598279684121),(18,15369674953),(20,136903559970902),(21,434216),(22,9150598487587574415480),(23,139103053717710),(24,136896043450440),(26,123709354041548),(27,105561237143616),(28,1761333),(29,15436030038),(32,138546787590230),(33,7896165840779505246308),(34,121510330744989),(35,83571004588056),(36,123153423269974),(38,139104865656952),(40,4362502177),(46,109959283654728),(47,1697925785505505309),(48,3578997148810605830161),(71,136353804320784),(72,7379382251952721133609),(73,900803498022608937),(84,8117504253867792375965),(93,7674633752569565028492),(96,123709353959584),(102,9798992004),(103,207993875794555024665588318212),(117,32946918338680239438708780),(131,29319845655349634978226196),(142,86321663205428),(144,117107988783156),(150,86321663090740),(153,117107988668468),(176,1040435979473903751),(186,2039860),(205,9150287705672744706081),(211,15101165654),(218,467994533489602041545992814728),(223,56825417196149820548546612),(225,66497856775239681491230772),(227,8781505959783715446919),(234,9187505487084370067540),(235,10367633169960086642720),(247,86869740519454),(281,89464348029149190027550728),(291,8449410521610939695156),(293,125905692565556),(294,125905155432500),(300,127008694149310),(302,136354810486836),(303,1035923583015108649),(328,239463847423908321833486560805025994892155657390383129),(333,871608923411475771952847912968),(336,12483674284),(354,8781573520375263109284),(367,68009936571630681253355656),(368,426024),(391,1585335794821455904),(392,1466420),(393,109959283499049),(405,12684795956),(406,11074183220),(407,846774597487591476),(412,37782658519626953905217568),(416,1253428),(426,1531277205459083332),(430,10920940888539839766533),(431,19647332235236435579535368),(432,62870046294222966287826996),(457,842263300809064500),(466,8043753310768690602117),(478,3910993502291873857566),(487,783720903834050612),(488,1040429382202810518),(499,139104932896820),(507,29233155155864110894540176063082547909818365239321),(511,614086265990512368583971119112),(525,7674638256168252833927),(531,8449581681490282053765),(548,124258908225708),(557,1585320400987529248),(563,8449599695888791535749),(566,4464580457792821952520),(578,15053020595190753755202),(610,86441184830787891767754774),(630,1671327),(649,1139547059529613432),(674,1013427027905683604),(685,16980303924),(691,8322211925),(696,14362288192),(715,109414159106183),(717,1000352269719158941943463141393),(724,402911604102222175156457729655256865980422),(761,103915527053364),(763,29319661219451688064376857),(774,1585320401255800861),(810,10330361345906179227665),(823,15089828501747556081668),(826,2535558721303479567159450793091080),(839,117661166936136),(868,127008694149296),(918,1337626270712234020),(923,3514649),(924,3547417),(931,3383583),(933,3547423),(936,12483698833),(945,3481897),(947,3547433),(948,17613609744133712665672854680073576454),(950,1783483730447679532),(977,3547457),(980,11806479192865621934111),(988,3481929),(989,3514697),(1003,4612140928723895984157),(1007,29319845718415974894657558),(1015,3514721),(1021,3416421),(1038,138552828133500),(1045,3568289390562598732611920067987327424508715033),(1071,1581108),(1106,97867676246166),(1129,31435650370187261385113608),(1131,4464440851152645595156),(1135,1026930674324283433),(1147,228704928890912),(1152,1878069770600488980),(1154,15436791929),(1188,1116972980930379896),(1236,154487894016032),(1239,3383639),(1240,3416445),(1243,563005485268705312),(1247,1130524467246309524),(1252,1540278906014392345),(1260,4612100385331193577503),(1263,206716306792489),(1265,16779108542),(1267,3416405),(1291,1441256895997812768),(1294,105015844151461),(1298,3579060207452397240342),(1305,136353804419100),(1306,1564844),(1325,136903425425432),(1336,136353871233054),(1345,29319845655362830996938769),(1349,58488567378209362339718681320772436000),(1354,3579082717203660242976),(1380,117108525670452),(1383,10330613552982870114321),(1388,1117012568382709880),(1410,846822926480880858502045941847),(1433,117108659953811),(1439,11806353092076122742801),(1449,1531279404348022804),(1450,1117010915222388856),(1459,118207835963539),(1461,139104864895028),(1467,1135012671898640540),(1473,68725986828317),(1500,1117010918913966200),(1503,983009019136208714960300400665),(1506,207993875794555023565875363844),(1511,8117540287063797243956),(1524,208924121587772),(1528,176478126571552),(1530,257506036793998641153001570312),(1546,262470492148165809933201719312),(1550,16980287693),(1560,1585320400450560032),(1591,16980418748),(1596,1585320400517603359),(1628,136354877866071),(1630,14942245541958624911366),(1634,16644882519),(1641,16980238525),(1652,11806479192864682352657),(1655,1013428677710028960),(1659,130857454665919),(1681,16980418780),(1689,2150158270771006118245676664365097),(1717,16711852233),(1719,10330568530181138620424),(1720,193520556679200),(1722,1130524467044843668),(1733,1071984268623061157),(1749,3579082717203525926944),(1757,11806353092076256960529),(1768,127007083511974),(1782,99135754523020228232028167),(1819,9150287705672744869909),(1822,12819341489),(1824,10330568530181138620436),(1828,9150598489233889042552),(1832,84628017435291377369079833),(1833,5679688767732671858479633814249497),(1840,136354543009912),(1872,10330613552982870097937),(1891,130857723101233),(1913,10330568516987066195975),(1919,136349643104280),(1936,1603336997580382213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755209 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x172467785bf0015 0xc362801e804f 0x24021868e803f 0x7c32086450072) (w 0xc000802b0006 0x2636280408007 0xba00fc6c500b9 0x246918c6f19a6)) (q (w 0x240ba89a48013 0x4cc213402b8006 0x2402689a4805f 0x2400183e68013) (w 0xc01740098056 0x662de80188057 0xea017c0030b51 0xe63628003001a))) (q (q (w 0x21dc01dc0030681 0xb8201fc039007b 0x2fc01040418006 0x119c02281bb09de) (w 0x6d2010c0031592 0xcec5b382db0362 0x845aa89490122 0x1844298751038e)) (q (w 0xcbc15083710d36 0x1040b5895d0726 0x9401f8019130e 0x2b241888247146a) (w 0x20aa010c0030072 0xc3c61887a91a66 0x1eec3f7879f0536 0x95413d87650ec6)))) (q (q (q (w 0x8bc1268b550676 0x1c44a3899d0042 0x26644ae80410c7a 0x144012803f001a) (w 0x28d40048019130e 0xe45648311048e 0x8601c8a710006 0xd6408387691b55)) (q (w 0xcc02883d9075e 0x13ec5dc40338006 0xc1c15f841b09de 0x22644a3899d0066) (w 0x2a2a019ca8310a6 0xec454a40438ff2 0xc02883110676 0x2d5429b802a8097))) (q (q (w 0x2ddc019825f0096 0xe0c2c7800d0dba 0x1044ae80091132 0x72c1148025130e) (w 0x5ac01c80190042 0xae00183d9007e 0x75c1da83b30085 0xe0c0bc835f0e72)) (q (w 0xac19740338b1e 0x226401980f50622 0x644c380510042 0x257401f804100e2) (w 0xe44ce8947004a 0x3aa015c0030012 0x1b9c14d830f1862 0x1d944d887bb0fde))))) (q (q (q (q (w 0xcec12a827b0ebe 0x93433a8a3516aa 0x180c015822f0496 0x18f40388311128e) (w 0x344cc895d0082 0xe0c0288025007e 0x2401088990b1e 0xc01c8019130e)) (q (w 0xe44bd85d91172 0x2442f89228013 0xc12e80030072 0xc2d38bce8013) (w 0xc0ba80088033 0x8600181748013 0x96001820b06c1 0x332014c5670051))) (q (q (w 0x217a015c07700fe 0xc19740338006 0x10e00181be807f 0x482025c0031591) (w 0xc195404d8006 0x14e0018132809f 0xc4202ac0030659 0xc2f9405b8006)) (q (w 0x1860018bc480bb 0x12031c003019d 0xc1e740058006 0x19e0018b6a80cb) (w 0x472006c0030019 0xc09640698006 0x1be00181ee80db 0x142039c0030385)))) (q (q (q (w 0xc2ad40518006 0x1b603680cc8007 0xa640e80290a25 0x261a03ac00112d9) (w 0x44bd40798092 0xde01b892280f7 0x1f6010800900e9 0xe01c80031349)) (q (w 0x161c3b689a9177d 0x161c4ec82ed05ce 0x1440208a7100ff 0xc03e8531002a) (w 0x21dc4c38039128e 0xfda040c0390076 0x161c1f583811352 0x29c4041c58717e2))) (q (q (w 0x261c01d88770102 0x14c400a80510082 0xe44a3807d0006 0x1ea001c0210b8a) (w 0xc0068009198a 0x174c56c40038042 0xc01980368013 0xe010800d198a)) (q (w 0x3602680530199 0x13b200ac06900d9 0x151401a4037983a 0x662a8804b0032) (w 0x38dc0cd890111ed 0x1d444c859302d6 0xec0238876806b 0x140401580248073)))))) (q (q (q (q (q (w 0xe401d8efe804b 0x1b14002402b8042 0x11e6b589868073 0x11420a84f30151) (w 0xf442ed84ed00ca 0xe4015404580b6 0x12201cc0030082 0xe601c804d8d8a)) (q (w 0x14e6b580671349 0x374423982690035 0x1d2c262401b8ca2 0x28942bf87e3182a) (w 0x6c21787df1392 0x37c0718cc5136e 0x214c03080590a02 0x19547208d6f002e))) (q (q (w 0x267402982051de6 0x50c6b589471322 0xc020802b000a 0x35c42618290802f) (w 0x27243d48c79061e 0x1ce44d787a10ff2 0x81400b872f0e6e 0x2674029802b000a)) (q (w 0xc0208d6b128e 0x9dc31b872c802f 0x8e400e82551332 0x4ec03188a5008a) (w 0x16c7798acf1d42 0x1ac0cf89471322 0x35ac599802510a6 0x9da00dc0030082)))) (q (q (q (w 0xfc1de822f059e 0x2cfc674837106ea 0x1cdc3b187a11b76 0x1ac179801b0e6a) (w 0x22e4599802510a6 0x16c0cf804b002e 0x26740158005040a 0xc02080531ad6)) (q (w 0x6e5c18898802f 0xe40298d6b002e 0x35ac0198922802f 0x7400b8046803b) (w 0xe600f80178072 0x254c01586c70009 0x5c01c895d0062 0x1d4200bc0030082))) (q (q (w 0x241412c86c9079a 0xac1ec816b044a 0x173400c80c10b8a 0x840164031802e) (w 0xe620a8e60805b 0x398437c87510589 0xf3451a804f00aa 0x1dc01c82df0b2e)) (q (w 0x894018802d001a 0x5ac06080190b9a 0x5c010805b0056 0x15c400e401987b2) (w 0x5e00b85c50032 0x5c010801f12b9 0x660108074802f 0x3c840304017802e))))) (q (q (q (q (w 0x140118ef31162 0x20643fd84530626 0x20843f78817135e 0x208c39c817701c2) (w 0x5c46b807113be 0x76001804100a2 0x1ce40248e51115d 0x7e02089df1046)) (q (w 0x8c037805f0039 0x208c39c801f000a 0x20843f78817135e 0xc015801713be) (w 0x1834242401d8082 0xa6c779866f005e 0x1eec189800511a6 0x5dc07088210fde))) (q (q (w 0x1d9c1ae80710e72 0x237c46b89df1046 0x134001804108a6 0x8bc01f837117d2) (w 0xdc452825504f6 0x26c40bb813b003a 0x206407a87390ece 0x237c4ef88d71046)) (q (w 0xac00b807108a6 0xc020805100b6 0x2a2c173882a803b 0x1fe411987a9061e) (w 0x1ce426f87630f42 0x17dc46987350e6e 0x22e44d286431ade 0x1c44ce8991128e)))) (q (q (q (w 0x840018041000a 0x84033401f80a2 0xb601089868047 0xe9200fc023003e) (w 0x12c2e980070bb6 0xc1ea805b02c2 0x15ac4d28cc50036 0x7c011816b08a6)) (q (w 0xc02080050a62 0xac00e802d0042 0x4c2b84007802e 0xcc01089228037) (w 0x1e003801b8036 0x296c0ea85310009 0x114c003807512c6 0x1e0208003002e))) (q (q (w 0x12d44f18a170d5d 0x17c40d389bf0a5e 0x16fc0078693004e 0x12d4763827c803b) (w 0x278c19d8d7504aa 0x7e020869300b6 0xfa4011c2e50021 0x17bc00f83b1146a)) (q (w 0x16fc007801d034e 0x3d400989050d26 0x1e8c22988df08da 0x1ce40bb813b0ece) (w 0x1c402889df1046 0x10400380170056 0x32e2007c6c50006 0x8c22440138042))))))) (q (q (q (q (q (w 0x2c1412a826717ea 0x278c00586b50d6e 0x16fc349805b0b92 0x15c006401d8082) (w 0x24c01f8255066e 0x1d4450e8e3d17ea 0x4421780ad05ca 0x28d473083ff03a6)) (q (w 0x26bc00e83b1079a 0x50c6b7872f0e8e 0x4c34985cd1172 0x264432185c512f6) (w 0x5ac2298021001e 0x1c00b802b00e2 0xc020805100b6 0x1e2003c01b0032))) (q (q (w 0x160208003000a 0x1ca006c515000d 0x172007c0430976 0x3e052800f0176) (w 0x3400080050079 0x159c03f8082800b 0x116a008c041000e 0x9f43b280138fde)) (q (w 0x36ec1ba83bd059e 0x159c03582f3167e 0x3a00bc041000e 0x1e82007c0250416) (w 0x214c00b80138026 0x174c2ed800b001e 0xec43b8339133a 0x159c4c8858700a2)))) (q (q (q (w 0x1c00088b90012 0x5e001800d0082 0xb1c0328d8b007d 0x36ec1b88375077a) (w 0x542c38339167e 0x3c429805b02c2 0x174c31885db0016 0x5c31b89990d26)) (q (w 0x4445c800907aa 0xd44ce894700a2 0x26444c3803b10ee 0x248c4ae80050ace) (w 0x3400380410002 0x248c02880130006 0x1c0008987000a 0x1fc422d4009801a))) (q (q (w 0x144002835513ce 0x244c884091246 0x340038001130e 0x262e280058006) (w 0x2e00680011c91 0x964349865119ed 0x1ec4ae8cc509fa 0x3400080050012)) (q (w 0x23c65e859a801f 0x2d4c1198ded0f52 0x1d8c3dc87a10016 0x1cc439a873713ce) (w 0x21dc2b480711ca6 0x26742e688b90076 0x190c2048453128e 0x1ec00080291322))))) (q (q (w 0x104006800700a2 0x400289230006 0x16006800f0012 0xa400287d71465) (w 0x2644491800f0012 0xc00680070002 0x330042 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h58 h59 h64 h81 h91 h92 h111 h120 h122 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3782,(R u1 Z3 1),(R u1 Z3 1)⟩,Z794,(R u101 (R u65 Z1704 65) 101),(R Z2537 u81 81)⟩,⟨⟨Z181,Z3944,Z181,Z181⟩,(R u92 Z1017 92),(R u37 Z1879 37),(R u120 Z2790 120)⟩,⟨⟨Z469,Z4041,Z469,Z469⟩,(R u120 Z1221 120),(R u120 Z2056 120),Z3319⟩,⟨⟨(R u92 Z610 92),Z4134,(R u92 Z610 92),(R u92 Z610 92)⟩,Z1515,Z2333,Z3566⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R u65 Z62 65),(R u65 Z62 65)⟩,Z822,Z1755,Z2623⟩,⟨⟨Z286,Z3964,Z286,Z286⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1909 37),(R u127 Z2850 127)⟩,⟨⟨Z495,Z4074,Z495,Z495⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R Z2143 u44 44) u58 58),Z3390⟩,⟨⟨Z681,Z4158,Z681,Z681⟩,Z1542,Z2365,Z3618⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3901,(R u1 Z103 1),(R u1 Z103 1)⟩,Z908,Z1798,Z2662⟩,⟨⟨Z343,Z3987,Z343,Z343⟩,(R u85 Z1111 85),Z1958,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z517,Z4092,Z517,Z517⟩,(R u92 (R u91 Z1423 91) 92),Z2252,Z3454⟩,⟨Z719,(R u127 Z1583 127),(R u111 Z2412 111),Z3663⟩⟩,⟨⟨⟨Z150,Z3925,Z150,Z150⟩,(R u91 Z971 91),(R Z1844 u44 44),Z2689⟩,⟨⟨(R u1 Z408 1),Z4022,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1171 85),Z2029,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u91 Z555 91),Z4114,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u85 Z1475 85),Z2268,Z3510⟩,⟨Z778,Z1620,Z2450,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R u65 Z21 65),(R u65 Z21 65)⟩,Z804,Z1726,Z2560⟩,⟨⟨Z185,Z3949,Z185,Z185⟩,(R u21 Z1044 21),(R u101 Z1890 101),(R u120 Z2794 120)⟩,⟨⟨Z473,Z4045,Z473,Z473⟩,(R u120 Z1226 120),(R u121 Z2096 121),Z3325⟩,⟨⟨Z619,Z4139,Z619,Z619⟩,Z1519,Z2342,Z3598⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,Z826,Z1760,(R Z2642 u123 123)⟩,⟨⟨Z293,Z3969,Z293,Z293⟩,(R u21 Z1080 21),(R u37 Z1913 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z500,Z4080,Z500,Z500⟩,(R u92 Z1325 92),(R Z2166 u122 122),Z3418⟩,⟨Z693,Z1546,Z2369,Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3908,(R u65 Z117 65),(R u65 Z117 65)⟩,Z926,Z1808,Z2675⟩,⟨⟨Z353,Z3995,Z353,Z353⟩,(R u21 Z1130 21),(R u111 (R u101 Z1986 101) 111),(R (R u59 (R Z3024 u27 27) 59) u63 63)⟩,⟨⟨(R Z536 u27 27),Z4098,(R Z536 u27 27),(R Z536 u27 27)⟩,(R u92 (R u91 Z1427 91) 92),Z2256,Z3462⟩,⟨Z723,(R u127 Z1588 127),(R u127 (R u111 Z2416 111) 127),Z3670⟩⟩,⟨⟨⟨Z157,Z3929,Z157,Z157⟩,(R u91 Z982 91),Z1849,Z2697⟩,⟨⟨(R u65 Z440 65),Z4026,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1188,(R u120 Z2043 120),Z3194⟩,⟨⟨Z560,Z4118,Z560,Z560⟩,(R u85 Z1488 85),Z2273,Z3517⟩,⟨Z782,(R (R Z1631 u28 28) u64 64),(R (R Z2459 u47 47) u64 64),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,Z808,Z1734,(R Z2567 u58 58)⟩,⟨⟨Z191,Z3953,Z191,Z191⟩,(R u21 Z1052 21),(R u101 Z1895 101),Z2804⟩,⟨⟨Z477,Z4066,Z477,Z477⟩,(R u121 (R u91 Z1265 91) 121),(R u121 Z2109 121),Z3333⟩,⟨⟨(R Z643 u5 5),Z4145,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1530,Z2346,Z3606⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,Z894,Z1770,Z2647⟩,⟨⟨Z308,Z3973,Z308,Z308⟩,(R u21 Z1086 21),(R u101 Z1935 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z504,Z4084,Z504,Z504⟩,(R u92 (R u91 Z1368 91) 92),Z2170,Z3433⟩,⟨Z700,Z1553,Z2373,Z3645⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3913,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z932 u81 81),Z1817,(R u120 Z2679 120)⟩,⟨⟨Z378,Z4003,Z378,Z378⟩,(R u85 Z1156 85),(R u101 Z1997 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u91 Z544 91),Z4104,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u92 Z1433 92),Z2260,Z3495⟩,⟨(R Z748 u47 47),(R u91 Z1596 91),(R u111 Z2421 111),Z3694⟩⟩,⟨⟨⟨Z161,Z3933,Z161,Z161⟩,Z1001,Z1866,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z450 65),Z4031,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1196,Z2048,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R Z586 u28 28),Z4124,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1500,(R u101 Z2310 101),Z3524⟩,⟨Z786,Z1646,(R u111 Z2465 111),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,Z817,Z1751,(R Z2591 u122 122)⟩,⟨⟨Z261,Z3958,Z261,Z261⟩,(R u85 Z1062 85),Z1905,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z486,Z4070,Z486,Z486⟩,(R u121 (R u91 Z1277 91) 121),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3372⟩,⟨⟨Z651,Z4151,Z651,Z651⟩,Z1538,Z2358,Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3896,(R u1 Z92 1),(R u1 Z92 1)⟩,Z899,Z1775,Z2655⟩,⟨⟨Z332,Z3978,Z332,Z332⟩,(R u85 Z1107 85),(R u101 Z1939 101),(R u121 Z2941 121)⟩,⟨⟨Z510,Z4088,Z510,Z510⟩,(R u92 (R u91 Z1375 91) 92),(R u111 Z2214 111),Z3439⟩,⟨Z709,(R (R Z1576 u27 27) u63 63),Z2379,Z3656⟩⟩,⟨⟨⟨Z141,Z3919,Z141,Z141⟩,Z946,Z1837,(R u120 Z2684 120)⟩,⟨⟨Z403,Z4017,Z403,Z403⟩,(R u85 Z1166 85),Z2011,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u91 Z548 91),Z4108,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1447,Z2264,Z3503⟩,⟨(R u111 Z768 111),Z1606,(R u127 (R u111 Z2427 111) 127),Z3712⟩⟩,⟨⟨⟨Z176,Z3938,Z176,Z176⟩,(R Z1011 u28 28),Z1870,Z2770⟩,⟨⟨Z462,Z4037,Z462,Z462⟩,(R u120 Z1215 120),Z2052,(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4128,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1511,(R u101 Z2322 101),Z3547⟩,⟨Z790,(R u37 (R u1 Z1672 1) 37),Z2472,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,(R u1 Z5 1),(R u1 Z5 1)⟩,Z795,Z1712,Z2541⟩,⟨⟨Z182,Z3946,Z182,Z182⟩,(R u92 Z1023 92),(R u37 Z1880 37),(R u120 Z2791 120)⟩,⟨⟨Z470,Z4042,Z470,Z470⟩,Z1222,(R u120 Z2057 120),Z3321⟩,⟨⟨(R u92 Z611 92),Z4135,(R u92 Z611 92),(R u92 Z611 92)⟩,Z1516,Z2335,Z3568⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,Z823,Z1756,Z2630⟩,⟨⟨Z287,Z3966,Z287,Z287⟩,Z1076,(R u37 Z1910 37),(R u120 Z2886 120)⟩,⟨⟨Z496,Z4076,Z496,Z496⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2147,Z3399⟩,⟨⟨Z690,Z4159,Z690,Z690⟩,Z1543,Z2366,Z3619⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3903,(R u1 Z104 1),(R u1 Z104 1)⟩,Z922,Z1799,Z2663⟩,⟨⟨Z346,Z3989,Z346,Z346⟩,(R u85 Z1112 85),(R u37 Z1959 37),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z519,Z4093,Z519,Z519⟩,(R u92 (R u91 Z1424 91) 92),Z2253,Z3456⟩,⟨Z720,(R u91 Z1585 91),(R u111 Z2413 111),Z3665⟩⟩,⟨⟨⟨Z151,Z3926,Z151,Z151⟩,Z972,Z1846,(R u120 Z2690 120)⟩,⟨⟨(R u1 Z411 1),Z4023,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1180,(R Z2034 u56 56),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z556,Z4115,Z556,Z556⟩,(R u85 Z1478 85),Z2269,Z3512⟩,⟨Z779,(R Z1627 u28 28),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R u65 Z23 65),(R u65 Z23 65)⟩,Z805,Z1727,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z186,Z3950,Z186,Z186⟩,(R u21 Z1046 21),(R u101 Z1891 101),(R u120 Z2795 120)⟩,⟨⟨Z474,Z4047,Z474,Z474⟩,(R u120 Z1227 120),(R u121 Z2100 121),Z3327⟩,⟨⟨Z621,Z4141,Z621,Z621⟩,Z1521,Z2343,Z3601⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R u1 Z836 1) 21),Z1761,(R Z2644 u123 123)⟩,⟨⟨(R Z294 u69 69),Z3970,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1081 21),(R u101 Z1932 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z501,Z4081,Z501,Z501⟩,(R u92 Z1326 92),(R Z2167 u122 122),Z3425⟩,⟨Z694,Z1547,Z2370,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3909,(R u65 Z118 65),(R u65 Z118 65)⟩,Z927,Z1811,Z2676⟩,⟨⟨Z371,Z3997,Z371,Z371⟩,(R u21 Z1131 21),(R u101 Z1987 101),Z3052⟩,⟨⟨(R Z538 u27 27),Z4099,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u92 (R u91 Z1428 91) 92),Z2257,Z3467⟩,⟨Z724,(R u91 Z1591 91),(R u111 Z2417 111),Z3689⟩⟩,⟨⟨⟨Z158,Z3930,Z158,Z158⟩,(R Z985 u81 81),Z1854,Z2700⟩,⟨⟨(R u65 Z441 65),Z4027,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1190,Z2044,Z3204⟩,⟨⟨Z565,Z4119,Z565,Z565⟩,(R u85 Z1490 85),Z2274,Z3519⟩,⟨Z783,(R (R Z1632 u28 28) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3747⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3854,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z813,Z1735,Z2579⟩,⟨⟨Z192,Z3954,Z192,Z192⟩,(R u21 Z1057 21),(R u101 Z1896 101),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z478,Z4067,Z478,Z478⟩,(R u121 Z1268 121),Z2112,Z3337⟩,⟨⟨Z645,Z4146,Z645,Z645⟩,Z1532,Z2348,Z3608⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,Z896,Z1771,Z2649⟩,⟨⟨Z318,Z3974,Z318,Z318⟩,(R u85 Z1103 85),(R u101 Z1936 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z505,Z4085,Z505,Z505⟩,(R u92 (R u91 Z1370 91) 92),(R (R (R Z2192 u41 41) u44 44) u47 47),Z3434⟩,⟨Z702,Z1556,Z2374,Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3915,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z933 u81 81),Z1818,(R u120 Z2680 120)⟩,⟨⟨Z400,Z4006,Z400,Z400⟩,(R u85 Z1157 85),(R u111 (R u101 Z1998 101) 111),(R u121 Z3137 121)⟩,⟨⟨Z545,Z4105,Z545,Z545⟩,(R u92 Z1438 92),Z2261,Z3498⟩,⟨(R Z749 u47 47),(R u127 (R u91 Z1597 91) 127),(R u127 (R u111 Z2424 111) 127),Z3696⟩⟩,⟨⟨⟨Z172,Z3934,Z172,Z172⟩,Z1002,Z1867,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z455,Z4032,Z455,Z455⟩,Z1199,(R u120 Z2049 120),(R Z3209 u122 122)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4125,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1501,(R u111 (R u101 Z2316 101) 111),Z3525⟩,⟨Z787,(R Z1656 u128 128),(R u111 Z2466 111),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,Z818,Z1752,(R Z2592 u122 122)⟩,⟨⟨(R Z270 u5 5),Z3959,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1064 85),(R u37 Z1906 37),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z489,Z4071,Z489,Z489⟩,Z1288,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3376⟩,⟨⟨Z654,Z4152,Z654,Z654⟩,Z1539,Z2359,Z3615⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3897,(R u1 Z99 1),(R u1 Z99 1)⟩,Z901,Z1791,Z2656⟩,⟨⟨Z334,Z3979,Z334,Z334⟩,(R u85 Z1108 85),(R u101 Z1940 101),(R u121 Z2942 121)⟩,⟨⟨Z512,Z4089,Z512,Z512⟩,(R (R u91 Z1393 91) u123 123),(R Z2220 u123 123),Z3445⟩,⟨Z713,(R (R Z1578 u27 27) u63 63),Z2380,Z3658⟩⟩,⟨⟨⟨Z146,Z3920,Z146,Z146⟩,(R Z962 u27 27),(R Z1839 u44 44),(R u120 Z2685 120)⟩,⟨⟨Z404,Z4019,Z404,Z404⟩,(R u85 Z1167 85),Z2016,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z550 91),Z4109,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u21 Z1449 21),Z2265,Z3505⟩,⟨(R u111 Z770 111),Z1608,(R u127 (R u111 Z2428 111) 127),Z3713⟩⟩,⟨⟨⟨Z177,Z3940,Z177,Z177⟩,(R Z1013 u28 28),(R u37 Z1873 37),Z2771⟩,⟨⟨Z463,Z4038,Z463,Z463⟩,Z1216,(R u120 Z2053 120),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z593,Z4130,Z593,Z593⟩,Z1512,Z2329,Z3548⟩,⟨Z791,(R u101 (R u65 Z1692 65) 101),Z2474,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3810,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z796,Z1723,Z2553⟩,⟨⟨Z183,Z3947,Z183,Z183⟩,(R u92 Z1024 92),(R u37 (R Z1888 u5 5) 37),(R u120 Z2792 120)⟩,⟨⟨Z471,Z4043,Z471,Z471⟩,(R u120 Z1223 120),Z2059,Z3322⟩,⟨⟨Z613,Z4136,Z613,Z613⟩,Z1517,Z2340,Z3569⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,Z824,Z1757,Z2639⟩,⟨⟨Z288,Z3967,Z288,Z288⟩,(R u21 Z1077 21),(R u37 Z1911 37),(R u120 Z2892 120)⟩,⟨⟨Z497,Z4077,Z497,Z497⟩,(R (R Z1313 u25 25) u58 58),Z2154,Z3412⟩,⟨⟨Z691,Z4165,Z691,Z691⟩,Z1544,Z2367,Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3904,(R u65 Z115 65),(R u65 Z115 65)⟩,Z924,Z1800,Z2667⟩,⟨⟨(R Z349 u69 69),Z3990,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1128,(R u37 Z1962 37),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z521,Z4094,Z521,Z521⟩,(R u92 (R u91 Z1425 91) 92),Z2254,Z3458⟩,⟨Z721,(R u127 (R u91 Z1586 91) 127),(R u127 (R u111 Z2414 111) 127),Z3666⟩⟩,⟨⟨⟨Z155,Z3927,Z155,Z155⟩,(R u91 Z979 91),Z1847,(R u120 Z2691 120)⟩,⟨⟨(R u1 Z417 1),Z4024,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1182,(R Z2035 u56 56),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u91 Z557 91),Z4116,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u85 Z1481 85),Z2270,Z3514⟩,⟨Z780,(R (R Z1628 u28 28) u64 64),(R (R Z2457 u44 44) u47 47),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,Z806,Z1728,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z187,Z3951,Z187,Z187⟩,(R u21 Z1048 21),(R u101 Z1892 101),Z2796⟩,⟨⟨Z475,Z4048,Z475,Z475⟩,(R u120 Z1228 120),(R u121 Z2102 121),Z3328⟩,⟨⟨Z622,Z4142,Z622,Z622⟩,Z1525,Z2344,Z3602⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R u1 Z842 1) 21),Z1763,(R Z2645 u123 123)⟩,⟨⟨Z300,Z3971,Z300,Z300⟩,(R u21 Z1083 21),(R u101 Z1933 101),(R u120 Z2908 120)⟩,⟨⟨Z502,Z4082,Z502,Z502⟩,(R u92 Z1328 92),(R Z2168 u122 122),Z3427⟩,⟨Z695,Z1548,Z2371,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3910,(R u65 Z126 65),(R u65 Z126 65)⟩,Z929,Z1813,Z2677⟩,⟨⟨Z372,Z3999,Z372,Z372⟩,(R u21 Z1132 21),(R u111 (R u101 Z1995 101) 111),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u91 Z541 91),Z4100,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u92 (R u91 Z1429 91) 92),Z2258,Z3488⟩,⟨(R Z746 u47 47),(R u127 (R u91 Z1592 91) 127),(R u127 (R u111 Z2418 111) 127),Z3690⟩⟩,⟨⟨⟨Z159,Z3931,Z159,Z159⟩,Z989,Z1855,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z443 65),Z4028,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1193,(R u120 Z2045 120),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z566,Z4121,Z566,Z566⟩,(R u85 Z1493 85),(R (R (R Z2299 u41 41) u47 47) u61 61),Z3521⟩,⟨Z784,(R u92 Z1643 92),(R (R Z2461 u44 44) u64 64),Z3756⟩⟩⟩,⟨⟨⟨⟨Z35,Z3856,Z35,Z35⟩,Z814,Z1749,(R Z2588 u122 122)⟩,⟨⟨Z193,Z3955,Z193,Z193⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),(R u120 Z2838 120)⟩,⟨⟨Z479,Z4068,Z479,Z479⟩,(R u121 Z1271 121),Z2117,Z3339⟩,⟨⟨Z647,Z4148,Z647,Z647⟩,Z1533,Z2354,Z3609⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,(R u1 Z90 1),(R u1 Z90 1)⟩,Z897,Z1773,Z2650⟩,⟨⟨(R Z323 u5 5),Z3975,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1104 85),(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨⟨Z506,Z4086,Z506,Z506⟩,(R u92 (R u91 Z1372 91) 92),(R u111 Z2201 111),Z3436⟩,⟨Z705,Z1561,Z2375,Z3653⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3916,(R u65 Z130 65),(R u65 Z130 65)⟩,Z936,Z1825,Z2681⟩,⟨⟨Z401,Z4011,Z401,Z401⟩,(R u85 Z1158 85),(R u111 (R u101 Z1999 101) 111),(R u121 Z3138 121)⟩,⟨⟨(R u91 Z546 91),Z4106,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u92 Z1440 92),Z2262,Z3500⟩,⟨(R u111 Z757 111),(R u127 (R u91 Z1598 91) 127),(R u127 (R u111 Z2425 111) 127),Z3708⟩⟩,⟨⟨⟨Z173,Z3935,Z173,Z173⟩,Z1008,Z1868,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z459,Z4035,Z459,Z459⟩,(R Z1205 u56 56),Z2050,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4126,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1504,(R u111 (R u101 Z2317 101) 111),Z3545⟩,⟨Z788,Z1659,(R u111 Z2468 111),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,Z819,Z1753,(R Z2593 u122 122)⟩,⟨⟨(R Z272 u5 5),Z3961,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1066 85),(R u37 Z1907 37),(R u120 Z2842 120)⟩,⟨⟨Z491,Z4072,Z491,Z491⟩,Z1305,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3378⟩,⟨⟨(R Z670 u69 69),Z4156,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1540,Z2361,Z3616⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3898,(R u1 Z100 1),(R u1 Z100 1)⟩,Z903,Z1796,Z2657⟩,⟨⟨Z335,Z3981,Z335,Z335⟩,(R u85 Z1109 85),(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨⟨Z513,Z4090,Z513,Z513⟩,(R u92 (R u91 Z1421 91) 92),Z2250,Z3447⟩,⟨Z714,(R (R Z1579 u27 27) u63 63),(R u111 Z2409 111),Z3660⟩⟩,⟨⟨⟨Z147,Z3922,Z147,Z147⟩,(R u91 Z967 91),(R Z1842 u44 44),(R u120 Z2686 120)⟩,⟨⟨Z405,Z4020,Z405,Z405⟩,(R u85 Z1168 85),Z2020,Z3158⟩,⟨⟨Z551,Z4111,Z551,Z551⟩,(R u21 Z1455 21),Z2266,Z3506⟩,⟨Z771,Z1609,(R u111 Z2430 111),Z3715⟩⟩,⟨⟨⟨Z178,Z3941,Z178,Z178⟩,(R Z1014 u28 28),(R u37 Z1874 37),(R Z2776 u56 56)⟩,⟨⟨Z465,Z4039,Z465,Z465⟩,(R u120 Z1217 120),(R u120 Z2054 120),Z3317⟩,⟨⟨(R u92 Z603 92),Z4131,(R u92 Z603 92),(R u92 Z603 92)⟩,Z1513,Z2330,Z3551⟩,⟨Z792,(R u101 (R u65 Z1698 65) 101),(R Z2487 u128 128),Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R u65 Z19 65),(R u65 Z19 65)⟩,Z797,Z1724,Z2554⟩,⟨⟨Z184,Z3948,Z184,Z184⟩,(R u92 Z1029 92),(R u101 Z1889 101),(R u120 Z2793 120)⟩,⟨⟨Z472,Z4044,Z472,Z472⟩,(R u120 Z1224 120),(R u121 Z2093 121),Z3323⟩,⟨⟨Z618,Z4138,Z618,Z618⟩,Z1518,Z2341,Z3570⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,Z825,Z1758,(R Z2641 u123 123)⟩,⟨⟨Z291,Z3968,Z291,Z291⟩,(R u21 Z1078 21),(R u37 Z1912 37),(R u120 Z2904 120)⟩,⟨⟨Z498,Z4079,Z498,Z498⟩,(R (R Z1314 u28 28) u58 58),(R Z2164 u122 122),Z3417⟩,⟨Z692,Z1545,Z2368,Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3907,(R u65 Z116 65),(R u65 Z116 65)⟩,Z925,Z1801,(R u120 Z2674 120)⟩,⟨⟨(R Z352 u69 69),Z3993,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1129,(R u101 Z1985 101),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z530,Z4097,Z530,Z530⟩,(R u92 (R u91 Z1426 91) 92),Z2255,Z3460⟩,⟨Z722,Z1587,(R u111 Z2415 111),Z3668⟩⟩,⟨⟨⟨Z156,Z3928,Z156,Z156⟩,(R u91 Z980 91),Z1848,(R u120 Z2692 120)⟩,⟨⟨(R u65 Z434 65),Z4025,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1187,Z2042,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u91 Z558 91),Z4117,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u85 Z1482 85),Z2271,Z3515⟩,⟨Z781,(R (R Z1629 u28 28) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,Z807,Z1732,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z188,Z3952,Z188,Z188⟩,(R u21 Z1050 21),(R u101 Z1894 101),Z2797⟩,⟨⟨Z476,Z4065,Z476,Z476⟩,Z1229,(R u121 Z2106 121),Z3331⟩,⟨⟨(R Z639 u5 5),Z4143,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1529,Z2345,Z3603⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R u65 Z70 65),(R u65 Z70 65)⟩,Z883,Z1765,(R Z2646 u123 123)⟩,⟨⟨Z305,Z3972,Z305,Z305⟩,(R u21 Z1085 21),(R u101 Z1934 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z503,Z4083,Z503,Z503⟩,(R Z1339 u122 122),(R Z2169 u122 122),Z3432⟩,⟨Z697,Z1550,Z2372,Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3911,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z930 u81 81),Z1814,(R u120 Z2678 120)⟩,⟨⟨Z375,Z4001,Z375,Z375⟩,(R u21 Z1140 21),(R u101 Z1996 101),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z542,Z4103,Z542,Z542⟩,(R u92 (R u91 Z1430 91) 92),Z2259,Z3491⟩,⟨(R Z747 u47 47),(R u127 Z1595 127),(R u127 (R u111 Z2420 111) 127),Z3692⟩⟩,⟨⟨⟨Z160,Z3932,Z160,Z160⟩,Z995,Z1865,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z446 65),Z4029,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1194,(R u120 Z2047 120),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z576,Z4122,Z576,Z576⟩,Z1496,(R u111 (R u101 Z2304 101) 111),Z3522⟩,⟨Z785,(R u92 Z1644 92),(R u111 Z2462 111),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3858,(R u1 Z37 1),(R u1 Z37 1)⟩,Z816,Z1750,(R Z2589 u122 122)⟩,⟨⟨Z258,Z3956,Z258,Z258⟩,(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2839 120)⟩,⟨⟨Z484,Z4069,Z484,Z484⟩,(R u121 (R u91 Z1274 91) 121),Z2135,Z3341⟩,⟨⟨Z648,Z4149,Z648,Z648⟩,Z1536,Z2356,Z3610⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3895,(R u1 Z91 1),(R u1 Z91 1)⟩,Z898,Z1774,Z2651⟩,⟨⟨Z331,Z3976,Z331,Z331⟩,(R u85 Z1106 85),(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨⟨Z509,Z4087,Z509,Z509⟩,(R u92 (R u91 Z1373 91) 92),(R u111 Z2203 111),Z3437⟩,⟨Z708,(R (R Z1575 u27 27) u63 63),Z2377,Z3654⟩⟩,⟨⟨⟨Z139,Z3918,Z139,Z139⟩,Z943,Z1831,Z2683⟩,⟨⟨Z402,Z4013,Z402,Z402⟩,(R u85 Z1159 85),(R u101 Z2000 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z547,Z4107,Z547,Z547⟩,(R u92 Z1446 92),Z2263,Z3501⟩,⟨(R u111 Z763 111),(R u127 Z1599 127),(R u111 Z2426 111),Z3710⟩⟩,⟨⟨⟨Z174,Z3937,Z174,Z174⟩,(R Z1010 u28 28),Z1869,Z2753⟩,⟨⟨Z460,Z4036,Z460,Z460⟩,(R Z1206 u56 56),(R u120 Z2051 120),(R u127 (R u111 Z3251 111) 127)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4127,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1507,(R u101 Z2320 101),Z3546⟩,⟨Z789,(R u37 (R u1 Z1666 1) 37),(R u111 Z2470 111),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,Z821,Z1754,Z2594⟩,⟨⟨Z284,Z3963,Z284,Z284⟩,(R u85 Z1068 85),(R u37 Z1908 37),(R u127 Z2849 127)⟩,⟨⟨Z492,Z4073,Z492,Z492⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R Z2142 u41 41) u58 58),Z3380⟩,⟨⟨Z671,Z4157,Z671,Z671⟩,Z1541,Z2362,Z3617⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3900,(R u1 Z102 1),(R u1 Z102 1)⟩,Z904,Z1797,Z2661⟩,⟨⟨Z336,Z3983,Z336,Z336⟩,(R u85 Z1110 85),Z1957,(R u121 Z2944 121)⟩,⟨⟨Z516,Z4091,Z516,Z516⟩,(R u92 (R u91 Z1422 91) 92),Z2251,Z3452⟩,⟨Z718,Z1582,(R u127 (R u111 Z2411 111) 127),Z3661⟩⟩,⟨⟨⟨Z149,Z3923,Z149,Z149⟩,(R u91 Z970 91),(R Z1843 u44 44),Z2687⟩,⟨⟨Z406,Z4021,Z406,Z406⟩,(R u85 Z1170 85),Z2022,Z3178⟩,⟨⟨(R u91 Z554 91),Z4112,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u21 Z1461 21),Z2267,Z3509⟩,⟨Z777,Z1614,Z2435,Z3716⟩⟩,⟨⟨⟨Z180,Z3943,Z180,Z180⟩,(R Z1015 u28 28),(R u37 Z1875 37),(R Z2777 u56 56)⟩,⟨⟨Z466,Z4040,Z466,Z466⟩,(R u120 Z1218 120),Z2055,Z3318⟩,⟨⟨(R u92 Z607 92),Z4133,(R u92 Z607 92),(R u92 Z607 92)⟩,Z1514,Z2332,Z3564⟩,⟨Z793,(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121),Z3780⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
