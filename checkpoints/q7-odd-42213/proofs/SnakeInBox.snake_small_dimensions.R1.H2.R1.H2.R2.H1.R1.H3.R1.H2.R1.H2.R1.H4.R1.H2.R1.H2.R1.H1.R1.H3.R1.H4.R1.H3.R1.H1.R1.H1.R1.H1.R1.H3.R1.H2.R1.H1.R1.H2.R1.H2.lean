import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2346089 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 105015911309471) (lf 1720444884026638398) (lf 9518817198302440767492)) (node (lf 1812127763) (lf 5436448837) (lf 3350935) (lf 1812127763)) (node (lf 1302559) (lf 121510733455517) (lf 139648178307096) (lf 1302559)) (node (lf 11879702695) (lf 1071983720075411622) (lf 16913186902) (lf 11879702695))) (node (node (lf 1543577607) (lf 1630403) (lf 3162371) (lf 1543577607)) (node (lf 30238650343447) (lf 16040845519) (lf 3342667) (lf 30238650343447)) (node (lf 123705863938193) (lf 53332690001999) (lf 10604077086) (lf 123705863938193)) (node (lf 11879686313) (lf 69826438291503) (lf 17046683755) (lf 11879686313))) (node (node (lf 40133852274697) (lf 47833655336967) (lf 3522833) (lf 40133852274697)) (node (lf 100615582834823) (lf 14430150867) (lf 3424615) (lf 100615582834823)) (node (lf 56628540137479) (lf 122610245099679) (lf 13087719478) (lf 56628540137479)) (node (lf 855785096552431766) (lf 140753461969072) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 95118293082253) (lf 12101532526851584983048) (lf 3326247) (lf 95118293082253)) (node (lf 101165808427158) (lf 122060220809414) (lf 85771570872336) (lf 101165808427158)) (node (lf 1053944579064430754) (lf 9445746397716005126304) (lf 17046683715) (lf 1053944579064430754)) (node (lf 499741) (lf 16980598971) (lf 499741) (lf 499741)))) (node (node (node (lf 1597575) (lf 140200551833775) (lf 1153061709118423230) (lf 1597575)) (node (lf 1677893651) (lf 15906513101) (lf 3506497) (lf 1677893651)) (node (lf 7010483411371519295630) (lf 123709890928797) (lf 13087506460) (lf 7010483411371519295630)) (node (lf 16040452263) (lf 1958123) (lf 15772418144) (lf 16040452263))) (node (node (lf 10134560903) (lf 1459208065340948484) (lf 3252619) (lf 10134560903)) (node (lf 47832447000599) (lf 53331750363153) (lf 3473751) (lf 47832447000599)) (node (lf 1368227) (lf 53332689936415) (lf 12215148598) (lf 1368227)) (node (lf 12282388627) (lf 16040911023) (lf 12282388627) (lf 12282388627))) (node (node (lf 92918464454791) (lf 113812943986823) (lf 3408153) (lf 92918464454791)) (node (lf 118208171532435) (lf 14430134419) (lf 3285391) (lf 118208171532435)) (node (lf 127004935774343) (lf 140202699579551) (lf 12214689846) (lf 127004935774343)) (node (lf 136901614297241) (lf 2056371) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 25840603766799) (lf 936859236700815496) (lf 3309867) (lf 25840603766799)) (node (lf 32437673631771) (lf 6241869851) (lf 16644177936) (lf 32437673631771)) (node (lf 12685025453) (lf 15839543460) (lf 16913072200) (lf 12685025453)) (node (lf 138551150198956) (lf 9372081034554964132026) (lf 138551150198956) (lf 138551150198956)))) (node (node (node (lf 1409359877) (lf 175926021685296) (lf 17249067261) (lf 1409359877)) (node (lf 1677893637) (lf 15906480269) (lf 3375433) (lf 1677893637)) (node (lf 88521357631641) (lf 139103053717709) (lf 16912711708) (lf 88521357631641)) (node (lf 3288719401) (lf 1941677) (lf 15435915366) (lf 3288719401))) (node (node (lf 13356032135) (lf 13490495621) (lf 3350935) (lf 13356032135)) (node (lf 84023517438318590189256710) (lf 123709085573265) (lf 3277149) (lf 84023517438318590189256710)) (node (lf 3020234789) (lf 123710025195735) (lf 1925283) (lf 3020234789)) (node (lf 170428463505446) (lf 140203773452463) (lf 170428463505446) (lf 170428463505446))) (node (node (lf 84122371432581) (lf 127008023044231) (lf 3522841) (lf 84122371432581)) (node (lf 118209782210711) (lf 120960574963908) (lf 3449251) (lf 118209782210711)) (node (lf 101716168319113) (lf 1843297) (lf 1736771) (lf 101716168319113)) (node (lf 136351858360472) (lf 137454121795762) (lf 136351858360472) (lf 136351858360472))) (node (node (lf 113810124972175) (lf 745549) (lf 3375413) (lf 113810124972175)) (node (lf 120407194837147) (lf 9224371956933029675162) (lf 100065759117336) (lf 120407194837147)) (node (lf 12684992653) (lf 1612349146718330950) (lf 15436775526) (lf 12684992653)) (node (lf 8523341883) (lf 1153060609606910140) (lf 8523341883) (lf 8523341883)))) (node (node (node (lf 13221568645) (lf 21475328048) (lf 17249067233) (lf 13221568645)) (node (lf 17044108140563) (lf 16040730831) (lf 3195211) (lf 17044108140563)) (node (lf 123705863954585) (lf 9298167940976811278492) (lf 14228373534) (lf 123705863954585)) (node (lf 3288670225) (lf 16980484269) (lf 2031723) (lf 3288670225))) (node (node (lf 40133852209159) (lf 7822338331541218279556) (lf 3514795) (lf 40133852209159)) (node (lf 118207768879251) (lf 14027432081) (lf 3490145) (lf 118207768879251)) (node (lf 774711505958748292) (lf 140202833862863) (lf 2064547) (lf 774711505958748292)) (node (lf 105015777091751) (lf 140753462198480) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 92919001391241) (lf 8486466157489704943750) (lf 3440925) (lf 92919001391241)) (node (lf 153933305790472) (lf 188022797295638) (lf 3359103) (lf 153933305790472)) (node (lf 10994736881380318609442) (lf 193520556802128) (lf 2031683) (lf 10994736881380318609442)) (node (lf 9224227824150620029082) (lf 2039992) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 7674566190327676371080) (lf 1794253) (lf 3359031) (lf 7674566190327676371080)) (node (lf 103914386186381) (lf 1567303803656044572) (lf 126454038577176) (lf 103914386186381)) (node (lf 4228259887) (lf 130857387704518) (lf 2064596) (lf 4228259887)) (node (lf 4228243487) (lf 2089087) (lf 4228243487) (lf 4228243487))))) (node (node (node (node (lf 1106053) (lf 140200551866551) (lf 141304358756543) (lf 1106053)) (node (lf 12013723795) (lf 6241787981) (lf 3375425) (lf 12013723795)) (node (lf 10551960965571011592206) (lf 139103053766813) (lf 86871887822876) (lf 10551960965571011592206)) (node (lf 12819243183) (lf 57731273269289) (lf 139652339056726) (lf 12819243183))) (node (node (lf 2617434119) (lf 1728707) (lf 3187075) (lf 2617434119)) (node (lf 47830836387863) (lf 1712209) (lf 3178833) (lf 47830836387863)) (node (lf 123705863905425) (lf 69825498701911) (lf 16644292638) (lf 123705863905425)) (node (lf 11879686289) (lf 13503516619794991923246) (lf 2064632) (lf 11879686289))) (node (node (lf 40134926016521) (lf 56630687883271) (lf 3178773) (lf 40134926016521)) (node (lf 118207768879239) (lf 14698586323) (lf 3457383) (lf 118207768879239)) (node (lf 88859811084653856798556166) (lf 140202699612319) (lf 109963377180726) (lf 88859811084653856798556166)) (node (lf 855784546461073558) (lf 140753327751344) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 112710479126669) (lf 12101532530700077023240) (lf 3162411) (lf 112710479126669)) (node (lf 101165338640520) (lf 122060220809366) (lf 86871082516496) (lf 101165338640520)) (node (lf 1417261) (lf 1153045214430625952) (lf 14228717640) (lf 1417261)) (node (lf 4094009373) (lf 17114816731) (lf 4094009373) (lf 4094009373)))) (node (node (node (lf 1597587) (lf 140200551833759) (lf 1153061708313116862) (lf 1597587)) (node (lf 1946329107) (lf 14832738501) (lf 3522881) (lf 1946329107)) (node (lf 8191210140627843104918) (lf 139103322218701) (lf 14228357148) (lf 8191210140627843104918)) (node (lf 16040583343) (lf 2056427) (lf 16644833376) (lf 16040583343))) (node (node (lf 11208302727) (lf 117111747322053) (lf 3260675) (lf 11208302727)) (node (lf 47832446984211) (lf 12396576851988690042896) (lf 3490135) (lf 47832446984211)) (node (lf 1466531) (lf 69825498701855) (lf 1597603) (lf 1466531)) (node (lf 837769598262853778) (lf 17114718415) (lf 837769598262853778) (lf 837769598262853778))) (node (node (lf 92919001325703) (lf 127008023060679) (lf 3424537) (lf 92919001325703)) (node (lf 118209782145171) (lf 120960574963908) (lf 3342703) (lf 118209782145171)) (node (lf 127005875364007) (lf 140202699514015) (lf 16644489270) (lf 127005875364007)) (node (lf 136901614182553) (lf 1859795) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 9961593105863934074886) (lf 110514207752328) (lf 3326251) (lf 9961593105863934074886)) (node (lf 10404369013426501148690) (lf 14967087323) (lf 16912613392) (lf 10404369013426501148690)) (node (lf 12684992677) (lf 15168209060) (lf 139651399532616) (lf 12684992677)) (node (lf 1564735) (lf 141304224768221) (lf 1564735) (lf 1564735)))) (node (node (node (lf 2483134469) (lf 21475344444) (lf 141304359002337) (lf 2483134469)) (node (lf 1946329093) (lf 7449747535) (lf 3424585) (lf 1946329093)) (node (lf 88521357631633) (lf 121510330736797) (lf 139648446742556) (lf 88521357631633)) (node (lf 3288719377) (lf 16980484301) (lf 16644882534) (lf 3288719377))) (node (node (lf 7305658333200028598407) (lf 14295867589) (lf 3416479) (lf 7305658333200028598407)) (node (lf 84023517546408279781031942) (lf 14027448465) (lf 3318163) (lf 84023517546408279781031942)) (node (lf 2751766533) (lf 140202833862875) (lf 2031651) (lf 2751766533)) (node (lf 170428463505430) (lf 9372022478413690945710) (lf 170428463505430) (lf 170428463505430))) (node (node (lf 92919001325701) (lf 8486466157489772093634) (lf 3293467) (lf 92919001325701)) (node (lf 118209782145159) (lf 14765695172) (lf 3187075) (lf 118209782145159)) (node (lf 792726454291169416) (lf 1585320401457348688) (lf 1736899) (lf 792726454291169416)) (node (lf 12819341499) (lf 2097401) (lf 12819341499) (lf 12819341499))) (node (node (lf 96217938911367) (lf 745551) (lf 3391797) (lf 96217938911367)) (node (lf 1286173) (lf 1810525) (lf 109961363914776) (lf 1286173)) (node (lf 15906349229) (lf 1612345848116068390) (lf 1736811) (lf 15906349229)) (node (lf 4228309039) (lf 1153060609606779068) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 11074117765) (lf 565315) (lf 17249050873) (lf 11074117765)) (node (lf 30238247673875) (lf 14966972615) (lf 3244363) (lf 30238247673875)) (node (lf 123705863954577) (lf 1826911) (lf 117658348077086) (lf 123705863954577)) (node (lf 11215841098488869093392) (lf 15906480301) (lf 2031851) (lf 11215841098488869093392))) (node (node (lf 22541666164741) (lf 1630279) (lf 3547567) (lf 22541666164741)) (node (lf 87421443301511) (lf 15101206729) (lf 3514795) (lf 87421443301511)) (node (lf 1368103) (lf 123710025097375) (lf 14228455464) (lf 1368103)) (node (lf 855785096552530086) (lf 140753462198448) (lf 855785096552530086) (lf 855785096552530086))) (node (node (lf 110511187435657) (lf 1646665) (lf 3522847) (lf 110511187435657)) (node (lf 153933305774088) (lf 188022327394326) (lf 3383707) (lf 153933305774088)) (node (lf 1433773) (lf 1153045214564942032) (lf 2031811) (lf 1433773)) (node (lf 1548349) (lf 17181909176) (lf 1548349) (lf 1548349))) (node (node (lf 7674638256168252850316) (lf 1695939) (lf 3424567) (lf 7674638256168252850316)) (node (lf 990879889489084556) (lf 123709890978005) (lf 10201423896) (lf 990879889489084556)) (node (lf 7449485359) (lf 130857387704486) (lf 17047388286) (lf 7449485359)) (node (lf 8523341871) (lf 210015244632158) (lf 8523341871) (lf 8523341871))))) (node (node (node (node (lf 1204357) (lf 140200551866527) (lf 1153061709118554334) (lf 1204357)) (node (lf 945853788618670227) (lf 14027432133) (lf 3408193) (lf 945853788618670227)) (node (lf 10551960982613777399830) (lf 123709890928845) (lf 10940022812) (lf 10551960982613777399830)) (node (lf 12819226791) (lf 197919140266024) (lf 126458870415456) (lf 12819226791))) (node (node (lf 4764917767) (lf 1859779) (lf 3195139) (lf 4764917767)) (node (lf 30238247673863) (lf 53331750412361) (lf 3359063) (lf 30238247673863)) (node (lf 319523) (lf 53332690001951) (lf 16912728094) (lf 319523)) (node (lf 11879653521) (lf 17114718439) (lf 17047683198) (lf 11879653521))) (node (node (lf 40134926082057) (lf 118211393167559) (lf 3277079) (lf 40134926082057)) (node (lf 118209782161559) (lf 14295916691) (lf 3342697) (lf 118209782161559)) (node (lf 100617059377319) (lf 140202699579599) (lf 14228570166) (lf 100617059377319)) (node (lf 101717107875993) (lf 2056419) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 918828892453707908) (lf 114912455614601) (lf 3195179) (lf 918828892453707908)) (node (lf 101165808427144) (lf 118211594469526) (lf 100065222246416) (lf 101165808427144)) (node (lf 3288703013) (lf 1892579) (lf 126457259802696) (lf 3288703013)) (node (lf 139100906021021) (lf 17114816699) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 873787397950718084) (lf 140200551768223) (lf 1148555359906676926) (lf 873787397950718084)) (node (lf 15944596496389) (lf 15906480325) (lf 3547567) (lf 15944596496389)) (node (lf 8191210140627843072142) (lf 123709890863261) (lf 126454307012636) (lf 8191210140627843072142)) (node (lf 16040452239) (lf 2072813) (lf 16913268832) (lf 16040452239))) (node (node (lf 11208417415) (lf 13758963909) (lf 3293443) (lf 11208417415)) (node (lf 47832447049751) (lf 14027448521) (lf 3539287) (lf 47832447049751)) (node (lf 1859747) (lf 69825364451415) (lf 1736867) (lf 1859747)) (node (lf 169328817504276) (lf 17114718383) (lf 169328817504276) (lf 169328817504276))) (node (node (lf 110511187370119) (lf 127008023109831) (lf 3473689) (lf 110511187370119)) (node (lf 100615985488007) (lf 14765695186) (lf 3482023) (lf 100615985488007)) (node (lf 6715398561535624495238) (lf 9371954918371161194702) (lf 16912924726) (lf 6715398561535624495238)) (node (lf 101717040758936) (lf 1859763) (lf 101717040758936) (lf 101717040758936))) (node (node (lf 87420906365063) (lf 114362699792520) (lf 3178801) (lf 87420906365063)) (node (lf 87421711769747) (lf 16846135515) (lf 85772107743256) (lf 87421711769747)) (node (lf 11611185293) (lf 1892455) (lf 14363033686) (lf 11611185293)) (node (lf 4228341815) (lf 141304224653533) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 9463472261) (lf 175926021685296) (lf 17249067257) (lf 9463472261)) (node (lf 10182728842672787832836) (lf 14027448519) (lf 3457353) (lf 10182728842672787832836)) (node (lf 123705863954589) (lf 139103053717661) (lf 100066161770526) (lf 123705863954589)) (node (lf 3288703017) (lf 16980484269) (lf 16913317990) (lf 3288703017))) (node (node (lf 1122313) (lf 117111747289221) (lf 3449251) (lf 1122313)) (node (lf 87421443301523) (lf 14027432137) (lf 3375457) (lf 87421443301523)) (node (lf 11611218085) (lf 123710025195679) (lf 2031779) (lf 11611218085)) (node (lf 170427993604118) (lf 17248936173) (lf 170427993604118) (lf 170427993604118))) (node (node (lf 110511187370117) (lf 7896134315035445444742) (lf 3375389) (lf 110511187370117)) (node (lf 1253401) (lf 1761367) (lf 3219847) (lf 1253401)) (node (lf 828755251310133384) (lf 193520556818524) (lf 15033983072) (lf 828755251310133384)) (node (lf 12685107355) (lf 17181909176) (lf 12685107355) (lf 12685107355))) (node (node (lf 10035389090457605734408) (lf 12175328519692063703106) (lf 3424565) (lf 10035389090457605734408)) (node (lf 10478020865789331144716) (lf 53332555816989) (lf 14228324376) (lf 10478020865789331144716)) (node (lf 1433647) (lf 127008828350631) (lf 1925332) (lf 1433647)) (node (lf 4228309023) (lf 1139548160517701820) (lf 4228309023) (lf 4228309023)))) (node (node (node (lf 13221601413) (lf 581699) (lf 17249050849) (lf 13221601413)) (node (lf 47830433718291) (lf 16040714439) (lf 3260747) (lf 47830433718291)) (node (lf 88521223381137) (lf 69825498701915) (lf 123155906297886) (lf 88521223381137)) (node (lf 11879702697) (lf 1957999) (lf 2064491) (lf 11879702697))) (node (node (lf 40133852209157) (lf 47834058006599) (lf 3383707) (lf 40133852209157)) (node (lf 100615985504407) (lf 14027399313) (lf 3539297) (lf 100615985504407)) (node (lf 56628540153895) (lf 140202833862815) (lf 16644374568) (lf 56628540153895)) (node (lf 855785096552530070) (lf 130857723101360) (lf 855785096552530070) (lf 855785096552530070))) (node (node (lf 1155085) (lf 12101532530700077023300) (lf 3211559) (lf 1155085)) (node (lf 828750302635278472) (lf 1540282755446259734) (lf 3441023) (lf 828750302635278472)) (node (lf 1532079) (lf 1013431976714698912) (lf 2064451) (lf 1532079)) (node (lf 499771) (lf 17114833147) (lf 499771) (lf 499771))) (node (node (lf 7674638256168252850312) (lf 1794255) (lf 3506487) (lf 7674638256168252850312)) (node (lf 990895282853224602) (lf 139103322218715) (lf 16644243480) (lf 990895282853224602)) (node (lf 4228243471) (lf 127008761233574) (lf 14362173526) (lf 4228243471)) (node (lf 8523341855) (lf 210015244632126) (lf 8523341855) (lf 8523341855))))) (node (node (node (node (lf 1597573) (lf 105015642808479) (lf 1153061709118554302) (lf 1597573)) (node (lf 15944596496403) (lf 14832771277) (lf 3440961) (lf 15944596496403)) (node (lf 10551960982613777367054) (lf 139103322218709) (lf 100066027552796) (lf 10551960982613777367054)) (node (lf 11745419407) (lf 909419) (lf 15033262176) (lf 11745419407))) (node (node (lf 4765048839) (lf 1613893) (lf 3227907) (lf 4765048839)) (node (lf 47830433718279) (lf 53331750395977) (lf 3424599) (lf 47830433718279)) (node (lf 1351843) (lf 69825498701903) (lf 139648580960286) (lf 1351843)) (node (lf 12550856883) (lf 16040911055) (lf 17047715966) (lf 12550856883))) (node (node (lf 84122371432583) (lf 127007486189767) (lf 3375385) (lf 84122371432583)) (node (lf 100615985488019) (lf 14698602707) (lf 3211631) (lf 100615985488019)) (node (lf 127005875314855) (lf 122609976598687) (lf 126456051843126) (lf 127005875314855)) (node (lf 136901614297257) (lf 2056403) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 17043571204103) (lf 114362699792580) (lf 3244331) (lf 17043571204103)) (node (lf 17044376608787) (lf 122060220711062) (lf 14228258832) (lf 17044376608787)) (node (lf 11879686309) (lf 15839543492) (lf 16644636744) (lf 11879686309)) (node (lf 139100905906333) (lf 16846119099) (lf 139100905906333) (lf 139100905906333)))) (node (node (node (lf 1089541) (lf 1144019321196298414) (lf 141304359002361) (lf 1089541)) (node (lf 1946361877) (lf 13758931085) (lf 3342661) (lf 1946361877)) (node (lf 8191210140077751713934) (lf 139103322218653) (lf 16644276252) (lf 8191210140077751713934)) (node (lf 8781505959783715618958) (lf 1941709) (lf 139653010145376) (lf 8781505959783715618958))) (node (node (lf 13355901063) (lf 14295834821) (lf 3326211) (lf 13355901063)) (node (lf 47832446984199) (lf 15101206735) (lf 3178845) (lf 47832446984199)) (node (lf 1351717) (lf 69825364418591) (lf 15033720928) (lf 1351717)) (node (lf 1499191) (lf 16040714415) (lf 1499191) (lf 1499191))) (node (node (lf 110512261111943) (lf 118211393151111) (lf 3490073) (lf 110512261111943)) (node (lf 118208171532423) (lf 14295908548) (lf 3252619) (lf 118208171532423)) (node (lf 1384489) (lf 9371950412022486253726) (lf 139650191573046) (lf 1384489)) (node (lf 136351858475176) (lf 1728691) (lf 136351858475176) (lf 136351858475176))) (node (node (lf 96217938927759) (lf 114362699776136) (lf 3211569) (lf 96217938927759)) (node (lf 102815008792731) (lf 14967070875) (lf 86871619387416) (lf 102815008792731)) (node (lf 15906218149) (lf 61029808136231) (lf 15034122336) (lf 15906218149)) (node (lf 4228341791) (lf 1153060609606910172) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 11074084997) (lf 21475344432) (lf 141304358969569) (lf 11074084997)) (node (lf 1237015) (lf 14966989007) (lf 3539273) (lf 1237015)) (node (lf 88521357598865) (lf 139103053652125) (lf 10603749406) (lf 88521357598865)) (node (lf 3288702993) (lf 16980484301) (lf 139653412798566) (lf 3288702993))) (node (node (lf 22541666164743) (lf 14295801989) (lf 3482023) (lf 22541666164743)) (node (lf 100615582834835) (lf 15101206733) (lf 3440993) (lf 100615582834835)) (node (lf 11342749829) (lf 123710025162959) (lf 2064419) (lf 11342749829)) (node (lf 101717107957927) (lf 17248936145) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 110512261111941) (lf 8486430125394151096454) (lf 3391773) (lf 110512261111941)) (node (lf 153933305790484) (lf 188022797295686) (lf 3416479) (lf 153933305790484)) (node (lf 828759099802173576) (lf 193520556818512) (lf 15435874371) (lf 828759099802173576)) (node (lf 16845856923) (lf 17181909176) (lf 16845856923) (lf 16845856923))) (node (node (lf 6493974569610265067656) (lf 1695949) (lf 3522869) (lf 6493974569610265067656)) (node (lf 10478164998020038606868) (lf 53332555702301) (lf 123155503644696) (lf 10478164998020038606868)) (node (lf 3288719399) (lf 131407143297191) (lf 2031828) (lf 3288719399)) (node (lf 8523341879) (lf 1153060608667254972) (lf 8523341879) (lf 8523341879)))) (node (node (node (lf 13221798021) (lf 1614019) (lf 17249018081) (lf 13221798021)) (node (lf 17044108140551) (lf 13893165199) (lf 3293515) (lf 17044108140551)) (node (lf 123705863938201) (lf 53332690034719) (lf 126454441230366) (lf 123705863938201)) (node (lf 11879702673) (lf 69826438291535) (lf 2064619) (lf 11879702673))) (node (node (lf 22541666230281) (lf 56630687899719) (lf 3211535) (lf 22541666230281)) (node (lf 118208171548823) (lf 15101206673) (lf 3359079) (lf 118208171548823)) (node (lf 56628540203047) (lf 140202699612375) (lf 16912810024) (lf 56628540203047)) (node (lf 828762948696850582) (lf 1153052362329948336) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 86321394720901) (lf 12101424440460528091144) (lf 3227943) (lf 86321394720901)) (node (lf 87971199107208) (lf 1540282755446259734) (lf 3539327) (lf 87971199107208)) (node (lf 1925295) (lf 1153045214564941984) (lf 2064579) (lf 1925295)) (node (lf 499757) (lf 16980599003) (lf 499757) (lf 499757))) (node (node (lf 7674638256168252833928) (lf 1053962173398220994) (lf 3522871) (lf 7674638256168252833928)) (node (lf 990895282853224588) (lf 139103053766869) (lf 16912678936) (lf 990895282853224588)) (node (lf 7449600047) (lf 130857387475110) (lf 16644751446) (lf 7449600047)) (node (lf 69823216672799) (lf 210015244501054) (lf 69823216672799) (lf 69823216672799))))))
set_option maxRecDepth 65536 in
private def p2346089 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5a2d4c1f50425 0x14400645ab847e 0x134425b45ad808e 0x16c61aa85af8896) (w 0x16ce02680550019 0x111c21e84a505b9 0xc942dbc0d90b6b 0x16ee19282dc8b73)) (q (w 0x12442dec4db0949 0x10dc26183728b7f 0x136c23c44378952 0x35c0d984470953) (w 0x170605480d68987 0xf7c2e1c38d07dd 0x171e2de84468b8b 0x13741ff45c985b2))) (q (q (w 0x6ca2e5c4a7086a 0xf741f745cd815a 0x174626d84d88b9f 0x2b419785cb05b1) (w 0x16ee05185ba8b97 0xfca22bc4d708ad 0x136c25a45d387ba 0xd5c26cc4d90bab)) (q (w 0x176620783d28baf 0xd9a23ac4d108e9 0x177611785db871a 0xdf22eac5d50949) (w 0x12ec25c45df828e 0xb922f0c4890973 0x8ac16545e38496 0x179e1ee83f08bcb)))) (q (q (q (w 0x120a2f4c1f707fd 0x44408445eb8952 0x17be11582d28bdb 0xfda2f8c2bb06c5) (w 0x12d41ab45f3871a 0x11a4259849e8beb 0x11aa2fbc15904ea 0xb32235c1590862)) (q (w 0x44406f45f98582 0x17f618a82cc8bf7 0x17fe180831304fd 0x1806135828504d9) (w 0x11ca301c16702c1 0x156c006460589ae 0xe4c1fb455b8a6a 0x80c0b04317862e))) (q (q (w 0x181e08f80de8407 0xd6a25fc4db097d 0x11a40ac430b8616 0xbac145827e88d3) (w 0x182e2f582128c13 0x17ba2ffc5ff0599 0x17fc161827f0626 0x9bc14382d28bdf)) (q (w 0xb1413f85b30456 0x8bc16745b38586 0x16ce11085b30c1b 0xb32307c237059d) (w 0x16b2304c2cf0c12 0x182417145ad81da 0xfac1e846098582 0x182405c82cd0356))))) (q (q (q (q (w 0x7dc0d843eb8582 0x7dc30581b08c13 0xbbe177834c8c17 0x11fc16f843b0959) (w 0x4a412385b285bf 0x16ce117836a869b 0xf4a308c1e10c15 0x185627f86138836)) (q (w 0x185e16082ed0599 0x88412a82c10bfd 0x12ac16b46198062 0xc8c0d8847d0872) (w 0x10541e9461b83ee 0x187e26884a68c3b 0x7f410b462189ba 0x10f425282d68c47))) (q (q (w 0x124e26884928c4b 0x189e1ab8263096e 0x11ea314c3dd0809 0xffc0d884dd09a2) (w 0x119c26784268c57 0x1894248462d8002 0x75c1f4425d84ba 0x10f423c81b483af)) (q (w 0x18be19182d687d3 0x17d6252843d0be9 0x18c6078830305e1 0xda2319c1f7042d) (w 0xa241b34635872e 0x79c0b04637850a 0x10c421741e583ca 0x10c625d84aa885f)))) (q (q (q (w 0x58231cc1eb07fd 0x7dc315463b834e 0x18fe2f082128c7b 0x17541aa464186aa) (w 0x10e423e81b48c87 0x58221cc2dd0956 0x2a421c43e587ca 0x28c2dc44398646)) (q (w 0x75e0eb83d08957 0x2228c43b08a1 0x36a213c429084e 0x3bc08544298b62) (w 0x16c601f80d88217 0xef22dcc01f0271 0x18ec0de43bd8546 0x11fa0dec1290296))) (q (q (w 0x10ec23b447f8876 0x11de31681588877 0x982233c46702b1 0x126c13a462d808a) (w 0x105420d85a68937 0xbc607882f08c77 0x1122322c63b07a5 0x125226bc47309ae)) (q (w 0x13362268495899a 0xd62323c05f01fd 0x192e06d86498b5e 0x2326c39906d1) (w 0xb6a210c4230842 0x4bc1b544238b8e 0x194604b82dc8c9f 0x112a1c5c38b07c9)))))) (q (q (q (q (q (w 0x112e24383e589a2 0x190e19186430c5d 0x18ba329c3dd080d 0x18ba21ec43d094a) (w 0xb0417144a58476 0x10d426e85e88cab 0xc8c16e8435894e 0x195e11b836a894f)) (q (w 0x36a32cc6130af1 0x17fc288465b8122 0x1534305859f03c2 0x934160813b0442) (w 0x15322ffc6590c26 0x3f221cc5810872 0x17bc12a465d81da 0x10e22f7c0310442))) (q (q (w 0x185409d823b0bfe 0x92c30c44398c26 0x10e431d45ef8bde 0x17d62fa82dc8873) (w 0x1ea266c4cd01b1 0x8dc16945ff8346 0x190c00682f30c33 0x75c11d8221058a)) (q (w 0xf640dc81b7021e 0xc8c29285b7012e 0x11420a863b0956 0xa7c123829b0ad2) (w 0xc4094823b04fa 0x167c30a865906ea 0x160421c81470a7e 0x10f4223410f8c26)))) (q (q (q (w 0x75e117826e8373 0xd401f84eb057a 0x23c31d81b901b6 0x43c2f782550a22) (w 0xc411d82210b02 0x14fc2cf86150cb2 0xfe3098439028e 0x11cc0d682330c9d)) (q (w 0x185c224827f0866 0x78404783d101b6 0xf640228511036e 0x93416085690bde) (w 0x167c29f803f0496 0x196430983750442 0xfe30a8439028e 0xf4a042c0ed0109))) (q (q (w 0x17841ac403f807e 0x43e0e483d881db 0x16e41b341b7807e 0xdaa0dcc3970c6a) (w 0x6ac00281390472 0x6e413f83df07a2 0x6ac163827e8357 0x5740af83eb0372)) (q (w 0xf4c0e5814d02b6 0x884094824d07b2 0x6dc01f83750062 0x6e620d83d48357) (w 0xf0214fc03f0396 0xa7c0a681810836 0xa540db83770252 0xc411081ab04aa))))) (q (q (q (q (w 0x6ae0ff85ca8303 0x15b214fc61b0a89 0x5340af834d0496 0xc409481b70396) (w 0x3f21bac03f07b2 0xa7c1ba437781e2 0x57c1a6857b0476 0x103c0188129029a)) (q (w 0x6041e983d90396 0x57e09d803f036e 0x2fc08485ad01bd 0xd5c14983a28303) (w 0x604292832b0802 0x56423284d5098e 0x6640ca81dd09d6 0x88409482170c16))) (q (q (w 0x16040fb859d0a6e 0x12d4241823b0c36 0x134426e847909b6 0x60609d860908f6) (w 0x47410b819909d5 0x61430885110302 0x53429f8175030e 0x136c1ec84830396)) (q (w 0x4ec0fb860908f2 0x18ec2a680310252 0x6dc0af803f06da 0x7f41ff403f87a6) (w 0x6060ea81e882bf 0x17a20c3c1990431 0xb0416741b78646 0x57e197815e83ab)))) (q (q (q (w 0x13720f4c06f00f9 0xd941be429f89a2 0xa7e14f84c0869b 0x39c033806908ed) (w 0x19e082810701d2 0x6ea034c06f031d 0x3bc0ec40e78296 0x41e31082d881d3)) (q (w 0xfc20ecc0ef01f9 0x60c3014375871a 0x10be217800087d7 0x80a219c06f0219) (w 0x123424542038412 0x10f626f82150873 0xd9a239c3070599 0xde223bc38f045a))) (q (q (w 0x10f40af447986ca 0x116e246845a887b 0xe2a23dc0bd01c1 0xe2e2058409075a) (w 0x9621c4c3890765 0x88412942598442 0x95e110825684a7 0x8e2110c22104a9)) (q (w 0x4a40a64239843e 0x4e60938138829b 0x50a12ac12707d5 0x86c1144125824a) (w 0x8a61c383a28287 0x21d1c1c707b1 0x109400043b3885a 0x6215800087d7))))))) (q (q (q (q (q (q (w 0x562212c46302b1 0x126413a415988ca 0x10b624e82748857 0x9d2231c49f04e9) (w 0x12ec22742758942 0x11062468440889f 0xfaa212c4d30849 0x13540ac43eb89aa)) (q (w 0x10ae26a842a82b3 0x222fc4cf08bd 0x132421640018992 0x114e2598452885b) (w 0x118a1d9c4b30765 0x120423044638966 0x9ee13d800c88c3 0x32111c2230019))) (q (q (w 0x894006421f843e 0x11962a9800c844b 0x32240c55f0019 0x1554006448b8a82) (w 0x36284800c891b 0x9fa005c00b04fd 0x1c13f44998a56 0x26004827e800f)) (q (w 0x89213fc5310931 0x14b42324225825a 0x120629c848088cb 0x1232245c5290915) (w 0x1414006448d8a5e 0x6f60de81c0801b 0x7d42e685eb0421 0x75e15d81d68423)))) (q (q (q (w 0x1c004800b0ab5 0x2dc2ad44998b36 0x7d42e640b78182 0x12760b983f28183) (w 0x87a24fc2af06b5 0x78410844a1858a 0x12ce18a83f68423 0x109a25dc3dd0811)) (q (w 0xc741ff44c18136 0x133e04680da8993 0xf7c1a082c70c61 0x2cc000844489a3) (w 0x134e26c83548167 0x126226ac31d06a9 0xbd426a44db867e 0x141618885e489ab))) (q (q (w 0x14261a383410931 0x188a295c0d105c6 0xcac1ab84bd0872 0xb04282852a8a5b) (w 0x21e04383b28a0b 0x362260c0a50981 0x17441ff452b808a 0x5e40bd83fc8a5f)) (q (w 0x1a6103806882f3 0x12ea1fec4110c51 0x32c24045318416 0xa9424d40cb81a6) (w 0x9cc13882aa81a7 0x9ce1c383fa84e3 0xb42155c20b0a49 0xa4c1fd45418582))))) (q (q (q (q (w 0x87a149c32706ae 0x89c2a04553803e 0x157e1d2837e8aab 0x179a2a9c1270aa5) (w 0xacc03d45ad872a 0x10442e945b980e2 0x174e2d780d88b97 0x17960c8819508d1)) (q (w 0x179e1d4814b06f5 0x84a297c52f0905 0x14bc10945ef8872 0x17a62e885e88a5f) (w 0x1002301c44b01b5 0xf841fa46118ba2 0x18c625481b28c2f 0x9b231ac39d07f5))) (q (q (w 0xad424c46438496 0x44c03c464f855a 0x9f403882b30632 0x134e26983fe8cbf) (w 0xffa330c1f70365 0xc7423146638656 0xc7424d4665864e 0x184425a4667864e)) (q (w 0x19a626f84008c23 0x12ea335c5e106a9 0x16bc1ab466d881e 0x94417245af81b6) (w 0x18c631884828cdf 0xdf41bc81890299 0x9b400c8266829b 0x19ce16482228ce3)))) (q (q (q (w 0x13661aa84d907f5 0x19d61c983110b9d 0x19de0cf806f00f5 0x1da073c20701cd) (w 0x8ec170407780da 0x7cc09f81b08cf3 0x13040a081b4827f 0x19ee23484670766)) (q (w 0xde233ec33f05c1 0xaa41ab467f874a 0x1f400a80648d03 0x175416c401580f6) (w 0x16f42d5406586aa 0x13602682228d07 0xb8c12bc29b04ad 0x38401480e48d0b))) (q (q (w 0xde401f837a8053 0x1a1e1928356807f 0xb62344c36506d1 0x14406e468b8b7a) (w 0x1a3e1b283668d1b 0xb4a348c2c105c9 0x8fc16e4693845e 0x1a5e1b2803e8d2b)) (q (w 0xf4234cc0a905b5 0xc8c21a469b86ca 0x8460cc8210886b 0xd6a34ec3ad0815) (w 0x10742e1435b8576 0x107415f83608d3f 0xde612383788d43 0x102a351c16f0271)))))) (q (q (q (q (q (w 0x183a205c3ab0696 0x171c06b46a58582 0xb8c14d82e48b8f 0x171e2e382da8d4f) (w 0x1aa6166828b059d 0x85a318c6310425 0x120c2d446ab8332 0x2b416f85cc8d5b)) (q (w 0x107c1e942df83ea 0x1abe18282d28b9b 0xb8a20bc41707a5 0xb9a017c2e1005e) (w 0x1572067c0cf049e 0xb1c004424f8c26 0x180417282e7052e 0x1806015802d04da))) (q (q (w 0xb92358c38d06d1 0xe6c09c46b3805a 0x1ad602080d88737 0x75230dc13d0c35) (w 0xb042fe46b7845e 0x1aee1e383f28d73 0x52612881490699 0x183235ec2c50599)) (q (w 0xd941b546bf858a 0xd34300814c8d83 0x19a623f86688c03 0x1802361c2c90bc5) (w 0x1002300c3650496 0x18c03f45d78bae 0xf2c306407f8572 0x1b161c6822f06ce)))) (q (q (q (w 0x1562363c32506a9 0x8bc2a0424f849e 0x1b2e16382e28d93 0xf2c1b586a306cd) (w 0x1a8e20e85f286d7 0xf741c6841107dd 0x1b3e18382ca8d9b 0x11920b6c16d0271)) (q (w 0x15d400480070016 0xb8c128867288cb 0x6741dd42e785ce 0x15d61fb81e50752) (w 0x5ac339c01f0271 0xf141b4816b86ce 0x106c1c685f307de 0x177e1b285de8be7))) (q (q (w 0x185e0b081e50c2d 0x6ca368c2030ca5 0x1b5625486d38152 0xfbc0b981d302c1) (w 0xb1c33e417387e6 0xfbe05d85fa83a7 0x57a2fdc32305b1 0x1b5e241867d8ba2)) (q (w 0x1b66022823f0955 0xb6236dc32b06a9 0xc8c1fd46dd8636 0x1b8618385f88dbf) (w 0xf4a371c38d0d11 0xe9432946e5883a 0x1ba6191863c8dcf 0x17ea375c2a906b1))))) (q (q (q (q (w 0x1bb60548435886a 0x84a377c29706c5 0xa0c17c46f183fa 0x3a60d380e88de7) (w 0x14de1e9841b0a6d 0xe22361c0b90d85 0xa661dd83c30532 0xfda37ac01f0471)) (q (w 0xadc1e146f7872a 0xe741de46f98726 0x14ce29b8532877b 0x171229bc4110dcd) (w 0x9dc32f45c585fe 0x14cc04680868cbf 0x23614683f6810f 0xa3611f809d05b5))) (q (q (w 0xdc2373c5c901ad 0x27416c46fb847e 0x1bfe11f82da8dfb 0x160e19583250b05) (w 0x160c28d83230a4d 0xebc12980328a37 0x175416e4033831a 0x94e377835e831b)) (q (w 0xd822c1c40f0c51 0x2c2186c2b7061a 0x8e0d981b10046 0x14c2058c32d07f5) (w 0x28c06c44138826 0xd5c14183548bab 0x19e29980668ddf 0x2210c5330841)))) (q (q (q (w 0x14cc1f540018a66 0x10be299842e87d7 0xeca213c533084d 0x14cc23443b38a66) (w 0x11ae299846a88d3 0x1092233c53308cd 0x14cc0ac44258a66 0x2ce29980b282b3)) (q (w 0x17922fbc5330bed 0x14cc26045e58a66 0x14ce299867a8983 0x198a33dc41b0af1) (w 0x10b4258466383fa 0x13aa258c6f3085b 0x137a380c5690552 0x17be0fe86630bde))) (q (q (w 0x1232331c3230801 0x162400580070012 0x236145808c891b 0x1952145c08f0a15) (w 0x28c373450b818a 0x6cc2f585a88b13 0x4f40d841b383ea 0x70c11d86508363)) (q (w 0x19cc1b345a98702 0x47406f45eb86d2 0x7740ef846a81bf 0xf4c20d859e8ca3) (w 0x7241eb459b8b36 0xc601886b287af 0x1b7a134c22f04d1 0x41e19180a9020e)))))))) (q (q (q (q (q (q (q (w 0x18aa2cfc5bd0dfd 0x41c19184a706de 0x862083c0a903ee 0x31c04244a78cd6) (w 0x11ba042c2c50352 0x66c01e803907d6 0x274053842e88df 0x5660ac845c8c57)) (q (w 0x49222ec1eb0425 0x7c4234415982b2 0x1996332866b83f6 0x601180010889) (w 0xb6a011c33d0825 0xb6e315842f0486 0x6b219ec3cd0385 0x119a098c13103be))) (q (q (w 0x5b20f7c1ef03f2 0xf141b3401b8036 0x5862cd816082db 0x7920dec59b0379) (w 0x166c12a41e58b36 0x80e2cd820283f3 0x22003c59b000d 0x166c00540098b36)) (q (w 0x5ce2cd81728017 0x15d212ac59b0da1 0x166c30044138b36 0x15d62cd8616888b) (w 0x52c0cf83a900d1 0x166e005848080d3 0x166a300c20d0d39 0x11a22cdc0070012)))) (q (q (q (w 0x1382234c1dd03be 0x138a270c111022e 0x13862708503023a 0x582104c20902e5) (w 0x3fc07e806101de 0x8040b044e383ca 0x240064617840e 0x1232006c0070016)) (q (w 0x582246c3430696 0xd820ecc1e503b2 0x582315c41d055e 0x5b2085c6170216) (w 0x464070416d871a 0x31c2ad4673817a 0x4d432640c7819a 0x2d405d855a8c9b))) (q (q (w 0x1a761d4837a8177 0x126221bc4370d31 0xcec31546b38676 0x1b461a184988c57) (w 0x111a36fc39902c1 0xce424c459f8b3e 0xd2c36843338666 0x9bc14a82588673)) (q (w 0xabc24c46d184d6 0x7be21381ee8dff 0x84a381c2b706c5 0x3c407d46038c06) (w 0xe06110838081e3 0x8361d8820d0ca5 0xf340d3869d02c1 0xfca329c6170386))))) (q (q (q (q (w 0xa8425d470583ca 0xdfa150c3dd080e 0xb41be4407874e 0x49c09686b0805b) (w 0x12ee051852286fb 0x101a26bc4d70359 0x8140b04247848e 0xe540b483ba840b)) (q (w 0x7a60cf81e8880f 0x9521bcc3a706f1 0xeb60f281e7075a 0xda2383c3390a61) (w 0xfd22f5c5eb02ce 0x186a384c3df0606 0x23437a461b847e 0xdd41e2836706d2))) (q (q (w 0x432046c38d0836 0xec412a46f58c2e 0x6f630b81bc8763 0x17da0e4c1c908f5) (w 0xf8436f447b82ea 0x123624685308bef 0x362298c4630cd5 0x1142d746df806e)) (q (w 0xfcc2fb83f68b5f 0x17de18783f783ca 0x172605185c90ba9 0x1be2385c0470ab5) (w 0x10441d646f9883a 0x1236011848c875b 0xb32019c3a90065 0x624019470d879e)))) (q (q (q (w 0x6261f484468067 0x70a1f4c04101b5 0xcd435941c38792 0x1ace30083f6866b) (w 0x42e30b84330215 0x3fc2d8811309d1 0x19425682f308a2 0x8fc21b406585b2)) (q (w 0xac41b042d9827a 0x45419a83608563 0xe84334813e86c3 0x101c1f8413f83ee) (w 0x14dc1d28203072a 0x1a221d0c3dd0822 0x104a0b5c36502d6 0x10741be838d061e))) (q (q (w 0x8ae115849886fb 0x35a1d2c09d0dcd 0xfb434944078b6a 0xfb611783d306ce) (w 0x100437782a50a61 0x174419180b10b5e 0x36c22884bd088e 0xd942ee40b1808a)) (q (w 0xef42d744018aee 0x17ac2d283230162 0x16641b2838d0742 0x181409885350ab2) (w 0x159c02280db0892 0x1a8a058c54b0802 0x39a098c38d02d6 0x8dc16881d9079e)))))) (q (q (q (q (q (w 0x5ae29a81bd018e 0x2c42c583070261 0x14f2058c6130aee 0x13f2058c0b10c26) (w 0x17f2058c0b10c26 0x12742e741d9858a 0xe541fa43a187ba 0x6fa1dec1bd03ca)) (q (w 0x4ae0de812b0252 0x1c4086829700f9 0x10062fd85a4837b 0x10ce17f83110931) (w 0x25c05186530a45 0x8ec2e38535028e 0xe8c1b285df0c9a 0x184c2a544378162))) (q (q (w 0x1bc42d24437886e 0xbfc188800c893b 0x4dc32b400d862a 0xe8c27e413786ca) (w 0x2c6058843709e2 0x86221bc6dd0cd9 0x5960ef81ad02ca 0x1a62298c5c10161)) (q (w 0x119c22f8125004e 0xdb42cc8165004f 0x16f42248605029e 0x7cc0f6844f0912) (w 0x111c25481b50da6 0x117e05880a90a62 0x19840da85a1004d 0x1b4c0f981ed0152)))) (q (q (q (w 0x7ac22f8165086e 0x12a42de84890da6 0x1124223844f0c0a 0x53c054836d0a62) (w 0x14dc2d240278162 0x12a4369866103d6 0xf6405480d7088e 0x9c05881af039a)) (q (w 0x6d61508432804f 0xd320f6c02709f9 0x4ec26e861f094a 0x6dc26f847f0c12) (w 0x9c0f686e509ee 0xc5438240b18162 0x2c42ec8500836f 0xb32013c02703da))) (q (q (w 0xc541fb85e70796 0xf2431a85a88163 0x16f42e88639078a 0x454161834e83db) (w 0xd6c2f882470bfa 0xdf428741f3860e 0x91e2c58027011e 0x5aa150c08f0a1d)) (q (w 0x148c2fb811502b6 0xc1c150854b0a6a 0x46c350416b865e 0xd3e09086a08543) (w 0x5ae0e8816b004d 0x9fc004800b043d 0x148a1adc2370466 0x52c1fb436d8b92))))) (q (q (q (q (w 0xf3406683808793 0x454073812b0c56 0xdb41d4814b02b6 0x52c0f98567008a) (w 0x152c29a853d07ee 0x143c18383f905aa 0x9c04781d102d6 0x3362bb82470b16)) (q (w 0x141c18a838d0825 0x2c4287414b8a52 0x9c047814b0a6a 0x25c0f3812a8163) (w 0x52e0f6868b07e6 0x12ea0b5c1290791 0xf020a5c68b0296 0xa8c38681bb0306))) (q (q (w 0xea40a584b506ae 0x143c18a816b07ee 0x2c40e8854b0a6a 0x3341918027011e) (w 0x87416b40b18aee 0xe412085b6819b 0x2c420e858a8297 0x7941da83f482d7)) (q (w 0xf1c1e5869d06f6 0x14d428783150bfa 0x15dc047854b028e 0x31c00e80648307) (w 0x39c1de81e5012e 0xf1c1e7836d0a6a 0x159c16982cd008a 0x16f42004065862a)))) (q (q (q (w 0x9c437940e787f2 0xdc21084a3095e 0x3642d8835506ae 0xc8c0738447096a) (w 0x8ac16840e78ab2 0x1c241e283c706f2 0x56c1ca81e7077a 0x12ec18a85350256)) (q (w 0x19412d80e7012e 0x244047850f0a7a 0x60c2a583230112 0x5ac0c181d10aee) (w 0x12f2032c0270162 0x1b7a03ac0750882 0x29c0a540b1814e 0xf7c16182f081cf))) (q (q (w 0x2a42fd412b862a 0x5ae37f83608297 0x52c2c5837d0261 0xc54330847d0862) (w 0x2a404785770a1e 0x18ba032c065004e 0x184c0324131843a 0x84c0f885e480cb)) (q (w 0x8340db414b8432 0xec40db418387ba 0x6de1ee83150742 0x1ab20ddc3ad062d) (w 0x152c29186d503b6 0x6dc0c181eb07e6 0xf742088537062a 0x19429a85a50a1e))))))) (q (q (q (q (q (q (w 0x184c2bb8027011e 0x1961a58582804f 0x93c21084430129 0x44c27140118022) (w 0xd5c26a80d2812b 0x9c27e40d38dde 0xb0c34d41838c26 0x1e60368078836f)) (q (w 0x9fc111821f0d9d 0xadc00480070016 0xc1c1b182530b8a 0x1b5c10941d1883a) (w 0x148c28781fd03c2 0x74408f81190b4a 0x7b6309858b0306 0x7b42b786e50aee))) (q (q (w 0x7ce047858883db 0x432106c08f0dcd 0x1bc0de810905de 0x6f625480c0821b) (w 0x87627480410acd 0xa5c1ca8169077d 0x2b405484ee82d3 0x1961d580648457)) (q (w 0x23c120c4d701b5 0x1334131424783c2 0x9540b4862884a7 0x1142ea41698756) (w 0x9c61a5860084b7 0x88a14bc08f07d1 0xe0c16c427f84fe 0x102c138820485af)))) (q (q (q (w 0xa9c17b8358840b 0x6460c8821684e3 0x6420dec1bd0d59 0x5c400a419183f6) (w 0x8941b3401580f6 0xd6c00480070016 0x67c0b0407b871a 0x7ee21682f882e3)) (q (w 0x196a16cc03b099d 0x174414942ef8076 0x78c0ca82188527 0xfec0bf822883c7) (w 0x67e0cf810c82ff 0x8a60488089085d 0x13e2178c4110d65 0x4b42d942f98306))) (q (q (w 0x8fc3164127824e 0xc5e04483a4825b 0xad615682b5000d 0x11b214fc29f0df5) (w 0x16da0cdc19b084a 0xde05380370486 0x252121c683088d 0x103c2ce406980d2)) (q (w 0xd2e2d0859907a6 0x16621b6c3a708f1 0x87a1bdc59d0dca 0x19542b9421f8ce2) (w 0xc6c195852101a2 0x17cc17984d886fb 0xdf42ce83870746 0xd2c1bd85870b32))))) (q (q (q (q (w 0x16321a5c5490afa 0xf7c34f437b883e 0x62c10742fd85fa 0xcdc12282e0841f) (w 0xb8602285d2848b 0x12d21bec1e10bdd 0xcb42d543818d06 0x23c2cf80d6872b)) (q (w 0x99c018821e8743 0x14e2018c24b0d86 0xb9210fc5350c26 0xb04062850b04ae) (w 0xea618d867884af 0xb4a194c32906a5 0x34408543b18612 0x2e430782248217))) (q (q (w 0xbe1e582e3005e 0xdb21dec08907d5 0x5bc14c424d849a 0x163a0b3c15b02ce) (w 0x19142d2416f8b9a 0x1834117836a8533 0xf061a086ca86db 0x3b615480ed030d)) (q (w 0xf1e19082a50be9 0xe40a0818901b1 0xbac14d835a8313 0xa6e16082e705ca) (w 0x1a016c02d0299 0x1c0a173c3130602 0x60407f42eb860a 0xa040a140fb81f6)))) (q (q (q (w 0x6061a0835a8287 0x1282140c3010599 0xa407282cd0032 0x6608f83090762) (w 0xa613b827d0631 0x1aba170c2e106ad 0x17a424143c98466 0xae615c8676879b)) (q (w 0xf3e154864907d1 0xbb414d808307a1 0xd9416082cd059e 0xa6e1c7868e8107) (w 0x1404142cd86b6 0xf401c8426800b 0xbb605f86ca8073 0x1321c7c3910d1d))) (q (q (w 0xd141fe404d80aa 0x5fc1ff40558756 0x1e6023807882ff 0xd4a085c1130215) (w 0x9a21a9c327054a 0x189a124c04f0492 0xb94171823b0636 0x7dc19584d284d3)) (q (w 0x3c618080f085cb 0x15021c8c66701a5 0x104433a43d1846e 0x5cc0c5862887d7) (w 0x17e20b9c3dd0812 0x10440b9418b85e6 0xfee0fb86aa87e7 0xff629f81cb09fd)))))) (q (q (q (q (q (w 0x7ba1dec0910779 0x109a0f7c099013e 0xd9a1ffc099013e 0xb0c167440186b6) (w 0x10041cd86c0859f 0x1a3a1cdc36506b6 0x7e2147c291051e 0x8bc1c741f9834e)) (q (w 0xb6405884268523 0xbec1828498871f 0xbb61a082ec85f7 0xd3a1a0c11d0c8d) (w 0x10442d6430f861e 0x5a62088168869f 0xc2096c3830259 0x8f41e340318252))) (q (q (w 0xa0e14184b08253 0xa6a0c4c0a50311 0x80c1c5422d845a 0x98c0a182608407) (w 0x9861bd83d28287 0x111c22884bd0525 0x886110814c84c7 0xa6e1f183430811)) (q (w 0x6da1a1c2c30c19 0x5842cd81a707ce 0xd9429c85e706f2 0x12020d3c22d0522) (w 0x1af205cc0c30172 0xc8c34141b78612 0xde621c86aa8523 0x10a21bdc51b06a9)))) (q (q (q (w 0x8d4169438b808a 0x5c60d18170846b 0x12f206fc05b01bd 0x5c2d9437986f2) (w 0xa4a00bc3cb06d6 0xa4e24184890972 0x1b1a1e3c3a70d2d 0x84a0c6c325031a)) (q (w 0x8f431343e383ee 0x1842ff43e7854a 0x70e0e1840c8813 0x70a1abc2a506ad) (w 0xdc41b9839d0276 0x70e05182dc8277 0xdda16ec41d0615 0xd1426d430b8602))) (q (q (w 0x8d61828234868b 0x9d2061c0c30cdd 0xb43374305863e 0x106c2a6402d84a2) (w 0x11a40a5425187a6 0x69c2bc414b8322 0xa061618280834f 0x91c28885790802)) (q (w 0x15a409783a7008a 0xf4c1da8369034e 0xe8c29f8365007e 0x13fa01fc10f09fe) (w 0x184c01f41a7821e 0x184c130403f84a2 0xe3a01fc03f048f 0xea412942518dfa))))) (q (q (q (q (w 0x114134809705c2 0xac1db826c84a7 0xfc0d7834d029a 0xed41b4402b86ca) (w 0x184c1fe414d87a6 0x9b61ec814f04d3 0x53203cc11700f1 0x536123869706ca)) (q (w 0x752170c3c7048d 0xc7e170865906b6 0x10e403c83fb09cd 0x6ac26f82850a32) (w 0x14ec1cb86630d1e 0xa640fb85790ada 0x1a5c1ce86150c3a 0x9b41b28221048e))) (q (q (w 0xa3c01f81af05c2 0x88400180090736 0x9b401f81af063e 0x1192147c36505c2) (w 0xa74116859b07da 0xd9434b83d30056 0xae147824704da 0x8b601583430cb1)) (q (w 0x14941fd807909d5 0x6c26f81ab0872 0x14fc0a68663076e 0x7dc1e986130b02) (w 0xe7430a861d0532 0x8b411082470d2e 0x9b4015827d06ca 0x8e200dc03f035e)))) (q (q (q (w 0x1a3c00f85530106 0xf4c01683b506d2 0x1a5c00d8445058e 0x6bc015827906ca) (w 0x87c123826d007e 0xae003827e8037 0xaa016c35b05a5 0x10e422e402b8012)) (q (w 0x536308835480f3 0x12041da80830801 0x4dc34b824d0292 0xf4c309853906ca) (w 0xf6401f81af039a 0x91c32c801b01aa 0xa62041c6130b02 0x184c130861d086a))) (q (q (w 0xfc00d80830152 0xb2406482e28037 0xf4c20d853e807f 0x32616082448107) (w 0xb7209bc2e707a1 0xc841ab4149856e 0x8b620a840a8443 0x59211cc20b0535)) (q (w 0x6c2b84245811e 0x5b41ba426d8aee 0x16f41f2825082db 0x19aa128c483090e) (w 0x126c128821303c6 0xbdc17a832308c6 0x109c04383a484a3 0x7c433584670162))))))))) (q (q (q (q (q (q (q (q (w 0x84c0f1819105b2 0xc8c128829304c6 0x173406482fa810f 0x45418640b18d92) (w 0x78e0f086308193 0x9461e9841b0b01 0x15fa131c2b504dd 0x134137427984a2)) (q (w 0x9f611786bf024e 0x9ac14482950055 0xb0c1e5822f06ce 0x9f435f8127009a) (w 0x1ec18c426b8c1a 0xa1c15d82ad0686 0x183203dc22f04ce 0x5e1178057002e))) (q (q (w 0xee202bc6c50b45 0x1734014838d0836 0x1b4412c8265053a 0x1ec35b80570036) (w 0x75c18c4029845e 0xdb41e5804f08ee 0xc167860d0d8a 0x8bc169822f0052)) (q (w 0x88c15682488007 0x49c162802b06d6 0xc4c180860d045e 0x98a014c0030d26) (w 0x1a4c1808029002e 0x6b2001c22f0006 0x115c30280f50026 0xf7420182088027)))) (q (q (q (w 0xa62998158802f 0xae0fa80ad03c5 0xac2027c0830a79 0x1a542bf40578676) (w 0xcc424c407b8ace 0x2b608c81d08107 0x6d207ac393077d 0x52a093c6cd0822)) (q (w 0x13ca0a5c2ef0766 0xf141f841b58006 0x75e1c6841b06d2 0x902012c0250165) (w 0xe4201dc0910076 0x35c138803d0982 0x78e22784b901b6 0x13a033c45b00cd))) (q (q (w 0x9ac2a1404b8096 0x5560aa804e83eb 0x82618882ff0011 0x8640f8819508d5) (w 0x6460c886510426 0x122a023c04707dd 0x151435e82d3046e 0x1ac42404047808e)) (q (w 0x176a0cac553044a 0x6562408195044a 0x9a09fc13f08d1 0xd1c067402781aa) (w 0x88e08e868c819f 0x5b2112c2770599 0x46c02b416d8836 0x8be19083e680af))))) (q (q (q (q (w 0x13a009c0930025 0x8de1ed81cb8396 0x13a0d0c1a1009d 0x69402741c7838e) (w 0x6760ce804e834b 0x13a02cc059009d 0x124027405380a6 0x7160e2804e8093)) (q (w 0x13a0a2c145009d 0x4d40274147828e 0x5460a8804e826b 0x13a0abc157009d) (w 0x53c09c404f82a6 0x54e0a781cc8273 0xf620a7c14f039d 0x5e40cd41cd8396))) (q (q (w 0x6840ce81608337 0x15fc11f81c28343 0xcdc04141c38ace 0x6ee20881ba8107) (w 0x168a0e7c4bb0b6d 0x4ea013c4fd004e 0x1a14348413b86de 0x92620d82368483)) (q (w 0x90212cc1c707b1 0x7e40ab42418582 0x1da0abc1c1037e 0x55c0aa40498092) (w 0x55619b849e80ef 0x4e20abc6f70405 0x1c0ca401f803e 0xda2003c00b0012)))) (q (q (q (w 0x652005c399026a 0x6a4025c04b00a6 0x4d6328827480a7 0x1a0d4c2a50651) (w 0xc0c0ab41f980e2 0x6ec1d68007067e 0x12a0abc41100aa 0x153205ac0e5016a)) (q (w 0x10423741bb8556 0x98e17f80068407 0x9961f5805507e6 0x1c0ca80630091) (w 0x1f2024c113026e 0x18e089807f03f2 0x1fc03182b3000d 0x11c2724063834a))) (q (q (w 0x3e415c8006808f 0x1bc0858109068e 0x3440f281e7040e 0x1be10f84d10226) (w 0x1c420483470de9 0x87c08980d10566 0xa9c0c8827480fb 0x10ec0b240d1863a)) (q (w 0x44c03140f98872 0x36c274803500c7 0xe7c2eb410987d2 0x2a085c327054a) (w 0xe341fa8575078a 0x1a005c21f03ca 0xeec1e283af0c6e 0xfac1a241138786)))))) (q (q (q (q (q (w 0x12209bc21f07e6 0x12604281a500fa 0x12220b2c2250931 0x14220f1c3e303c6) (w 0x2840d941f98466 0x17e42bb40a183c2 0xf8a0d9c61305e6 0x15e2112c1e1079a)) (q (w 0x5920c5c1b30316 0xd1c0c04165849a 0x10e4228814a8303 0x1ac400f83668297) (w 0x106c1c685c3078a 0x15da0d9c15b003f 0x55400342338dc2 0x52620e814905fa))) (q (q (w 0x52404183c90aed 0x170c1c681128107 0xc04003411387be 0xaa432541498626) (w 0x5562b384e9043a 0x15da126c5b90931 0x9942d142678006 0x148c2d2827d8692)) (q (w 0x15642cc80a103c6 0x13f4287808f03c2 0x10cc09b40a1843e 0x2842bb405580aa) (w 0xd5413886648143 0x122425e82450426 0x112422784510c0a 0x7c40cd41e383c2)))) (q (q (q (w 0x121412282130432 0x116422b85d108ea 0x2cc04080f708aa 0x35c06d8021007a) (w 0xf3c0f0837d03c6 0xc6c1324081811e 0x114425e85a306aa 0x148a059c21f0316)) (q (w 0xc1207bc21f04fa 0x66e1aa82710352 0x10e407c81ef0425 0x264217819b097a) (w 0x36c010803d01ee 0x2042d280b301ae 0x15642cc818b05aa 0x2842bb808f03c2))) (q (q (w 0x159c2c584fd0a1e 0x5dc15381348043 0x84c319835906a6 0x122425e86090992) (w 0x113c22884a90ba2 0xd62040c1f7088e 0x122433384b9054e 0x18c410986410982)) (q (w 0x11ec04a40a183ee 0xd4c274831d054e 0x1664375835506b2 0xa207bc21f0ab2) (w 0x19843048179014a 0x10e423f85d10c66 0x77407b84bd096a 0x24404480a103be))))) (q (q (q (q (w 0x168c18a84d10212 0x62c17285230102 0x4da014c5590b32 0xa42d285a3062a) (w 0xa62b385770b16 0x80a024c4d10091 0x35c06d817b0132 0x12f421c8451042e)) (q (w 0xcac36d81df029a 0x168a04cc5ef03fa 0x55404c85230092 0x2662b385590316) (w 0x124c35a802504bd 0xaa425e84b708a2 0x124274821d0dd6 0x159c2ac82d50202))) (q (q (w 0xffc06c40258a96 0x188c0bd820308ce 0x53425e843908a2 0xcac36d81df03ba) (w 0x92024c5ef03fa 0x148c2d183150aaa 0x26404880890092 0x162c2ac85990316)) (q (w 0x96014854b0ace 0x942d281570b45 0x15dc10f80290a96 0x168a010c4fd0042) (w 0x961be85230a0a 0x1692010c2670041 0x11406d80b303c6 0x15642cc818b0ace)))) (q (q (q (w 0x13f4047858b0042 0x168a010c50f0006 0x174c36d40298d72 0x12f404f814a8093) (w 0x82024c6db0092 0xf0400340218052 0x842bb407d80fa 0x26610f81608043)) (q (w 0x9ea04fc21f03c9 0x87c12a40a5843e 0x35e10f86168167 0xeb206cc21f07ed) (w 0x87c04a40f7843e 0x3e610f8168812b 0x12034c21f00d1 0x87c0264005843e))) (q (q (w 0x42610f83f2809b 0x5c209ac21f02e5 0x87c00c4137843e 0x5e10f80168033) (w 0x8120a6c21f05e1 0x87c0d04155843e 0x168c119802082af 0x2c605885768043)) (q (w 0x20a002c0050329 0x12e436d4083860e 0x5860ff81b108fa 0x30c0b286a50009) (w 0xbc35840058582 0x8940d6831b025e 0x7841f184850c0a 0x22c0498000805f))))))) (q (q (q (q (q (q (w 0x120c0a084a9005e 0xdf40fb83e30c16 0x156416a80550b4a 0x143c0f0802101aa) (w 0x168a000c5770b46 0x162c2bb802f8106 0x148a041c5930002 0x1694165837d03f2)) (q (w 0xb0428780550412 0x31416086a70b46 0x152c01082570a16 0x20e2bb858b0106) (w 0x20c01080050aed 0x94002c577005e 0x42a585770a1e 0x168a000c5930b4a))) (q (q (w 0x162c000857700aa 0x193c02686428003 0x1b0c05f83c10bc6 0x143c1be85a4804b) (w 0x401285230b16 0xc2012c021000a 0x157c0e983cb0c9e 0x412580250cfe)) (q (w 0x140588021000a 0x401485768003 0x1622580d08003 0x60401f80cf0149) (w 0x9608785448043 0x1512014c1e107c5 0x1bc046402f838e 0xecc18d813e8063)))) (q (q (q (w 0x26c01e86550142 0x20426180db012e 0x6242d3859d03ee 0x1494010835a807f) (w 0x169c28882e50502 0xfc04781d50d4a 0x6c2ca824f0a9a 0x184c0e3856904c2)) (q (w 0xf4301402187b2 0x15cc2bd81f70142 0x2842bd403f849e 0x93c01f80910ae6) (w 0x76c0468578807f 0xbc0dc403f807e 0x842bc8021007e 0x842b780210ac6))) (q (q (w 0x9a41ec40218b9a 0x1406d40218042 0x1615280450716 0x124065807d0a49) (w 0x22435286a90a22 0x169c3808005011e 0x6bc1a582c10aba 0xe0c129804505aa)) (q (w 0x184c160801b0b2a 0xf640a986130ad2 0xbe30982610042 0x1602280050c95) (w 0xa2c28c803109cd 0xc42a880048063 0x2340ed85ef01da 0x840dc81530af6))))) (q (q (q (q (w 0xb54017803f0696 0xbc2b1802f0af2 0xc62e6856e8043 0x430a802f0042) (w 0x86000861d0316 0x401080030cb1 0x1a9c35480088043 0x2fc00d82c10482)) (q (w 0x1432004c65905da 0x1492017c51f06fa 0x169c2ca854d02c2 0x73400d8613021e) (w 0x2630e82470012 0x9bc06f82310171 0x13ac288805b057a 0x12a424183fb0052))) (q (q (w 0x16542d3813d0c12 0x73400486130036 0x1874309810f0a9a 0x60c580010042) (w 0x2613b82af06c1 0x36c01c838101a5 0x27404783230486 0xfac38340218742)) (q (w 0x15dc01085a50822 0x2a42a585990ab2 0x15fc27e85670742 0x1ac2010c5a30002) (w 0x7040198151067a 0x81c0a28073031e 0x186400580c7032a 0x152c2bb831503b2)))) (q (q (q (w 0xf8410080e88017 0x2c0ce8157013e 0x2e2bf81070a96 0xfac014c3390299) (w 0x15dc18a800b0b4a 0x8428780010b46 0x2e2c984fd0b16 0x40c082817d00d5)) (q (w 0x63437781fb05d2 0xc942cc85590252 0xef422d84b5087e 0x101c25685bd0082) (w 0x7cc2dd84ab01ce 0x2c29180a3064a 0x15fc2ac8593047e 0x13f42c580010ace))) (q (q (w 0x2e000857f004e 0xa0c13a82290715 0x52c2564027854e 0x189c04e8027072a) (w 0x8fc19180e70b6e 0x9e0228383045e 0x1694019c0f70b95 0x842878315004e)) (q (w 0x1b6416b85230a96 0x168c0c185770b26 0x159c2bf85990ab2 0x2c2c584fd0002) (w 0xecc07580128017 0x19ac19681f108a6 0x122401182450b4a 0x1124227854b0c0a)))))) (q (q (q (q (q (w 0x180c05480a7013a 0x78404783a1052e 0x164c2b385990ab2 0x874080857f0306) (w 0xc1c18d82a109d2 0x13f400580010aee 0x4ac064816a8027 0x15dc18380130a1e)) (q (w 0x4e18d800b083a 0x148c19786cd0b49 0x2c2bb83070026 0x4e000857f0b46) (w 0xcd2010c625088d 0xa840f4838901ea 0x46c15f8057034a 0xa5c06d84e9006a))) (q (q (w 0x2a42a580230042 0x13f4287808f0742 0x2c20e8577060e 0x168c0c18593047e) (w 0x4c2b380010afe 0xcd409584988073 0x240ce86f9007f 0x15dc183803901b2)) (q (w 0xe62d1800b083a 0x5d419984690939 0x4840d2807f0766 0x22406c8439061e) (w 0x12b401a821d007a 0x39c2db84070a1e 0x148c05181f30386 0x13f42cc85590072)))) (q (q (q (w 0x2c20e8577060e 0x168c0c18593047e 0x4c2b380010afe 0x23c01080da806b) (w 0x13f4000857f0a1e 0x24175803e8043 0x73c20e8307022a 0x4c01a80450042)) (q (w 0x60c2bb8593047e 0x42b3857f0b46 0x26133800b09fa 0x1641a080b701b9) (w 0x4e02580dc8017 0x189a010c10d0129 0x89201ac23f0706 0x18fc34040398646))) (q (q (w 0x6b4008825e807b 0x8fc34184710922 0x13141c2825c8023 0x8ec31e812508c2) (w 0x4bc008859306fe 0xb0c1688227009e 0x18c10781850546 0x840ae817503d2)) (q (w 0x13a40d2809500b2 0x6bc19180d5007a 0x2bc055809703ee 0x168c2bb8315086a) (w 0x159c01c850f0222 0x15fc1a881ab0a46 0x4600485a50002 0x85c304819302b1))))) (q (q (q (q (w 0x12d421c847f0d06 0x18c2748681097a 0x77432e830b0096 0xc8c00881db03be) (w 0xc5421a80af03ee 0x143c08885a30aee 0x148c2cc85670072 0x1694000857f0356)) (q (w 0x4e437140118012 0x254111815b0043 0xde4340403d862a 0x53c2c9803d09d2) (w 0xe428780110c36 0x10d40d580970a46 0x15fc19180090ace 0x15dc2d281f7035e))) (q (q (w 0x15dc00180010b46 0x6fc02980768023 0x37201ec1c5028e 0x1a04274811700b2) (w 0x16941918683096a 0x2f401e85930ace 0x15fc2d2837d0a46 0x442a581c50002)) (q (w 0x214009403d8012 0x4e0e280bd0222 0x1a04274811d0015 0x168c0ed84b5062a) (w 0x4c29185ef0cfa 0x159c2d283230aee 0x152c0e280010afe 0xf428780090022)))) (q (q (q (w 0x10c15480348017 0x15fc14885668027 0x9d201ac5a50002 0x64413884d50442) (w 0x61a01ec483096a 0x5fa01fc6810bc2 0x1354110842b098e 0xf42e8832304e2)) (q (w 0x5fc11e862e8083 0x17440c884cb0646 0x10425e84390b7a 0x15642cc803d006a) (w 0x15fc2d285670016 0x14438540358002 0x12632f81488083 0x3ec0d1807f0499))) (q (q (w 0x81c0cf404d81e2 0x14618a8094809f 0x1261a880490099 0x26403680ef0bd9) (w 0x17c030855b01ae 0x10402780510092 0x138405e8577010a 0x17bc01f852309d2)) (q (w 0x152c2d283230012 0x42bf85670022 0xd4287800b06a2 0x1a040cc8074807f) (w 0x13a402e80430552 0x10e088806901fe 0x12615481990a59 0xd0407f80610041)))))))) (q (q (q (q (q (q (w 0x148c02484e9023a 0x152c2d283230086 0x76c00585670022 0x168c2bb83150afe) (w 0xd42878001007e 0x81c08640218012 0x3bc0288041026e 0x2f4088865d01fa)) (q (w 0x1322020c577062a 0x1a1c14183950c42 0x19f408584b506f6 0x13a4020852303fa) (w 0x168c01085930026 0xd4287803f03b6 0x16642ac85670016 0x169419183510012))) (q (q (w 0x442a580010afe 0x1e425e400b84ce 0xbcc21986eb0816 0xd3a008c4110212) (w 0x7ac2054015802a 0x42417984330c82 0x168c20883eb0672 0x1c40d180148043)) (q (w 0x10cc08b81550566 0xfac008810909d2 0xc6c2d185770822 0x784079800b0012) (w 0x2c2bb80210ace 0xeac219401183c2 0x10441ee8109080a 0xeac1a780b2802b)))) (q (q (q (w 0x1044366843301f2 0x5c17986408043 0x168c093801503d6 0xc94015854b0aee) (w 0x2c0f080110a46 0x148a008c0010afe 0x172c0ed8029037a 0x15fc2bb831507d6)) (q (w 0x2c008850f0b46 0xca00ac54b0002 0x143c00585a3062a 0xc2bb80150022) (w 0xa14199400b8aee 0x168a008c35f06c6 0x24005858b015a 0x540158522802b))) (q (q (w 0x562a580010afe 0xcd407886ff06b9 0xc2408f8235003a 0x6dc02540178762) (w 0x162c00b80bb0c0e 0x4200bc0090016 0x137c0af85a50832 0x5c29180c108fe)) (q (w 0x143c08f83090762 0x24000857f002a 0x15dc2a5800b0b16 0x560e286728023) (w 0x12b200bc1c501c5 0x2dc03d800f00ce 0x8540cb8017012e 0xcbc2c986830906))))) (q (q (q (q (w 0x842d281ed03fa 0x42bf85990ab2 0x48c27480150a46 0x39408f850f03c2) (w 0x2c2c58011038a 0x3e2d185670012 0x12c16284730b45 0x24005858b001e)) (q (w 0x13a2007c2670aee 0x46409185230422 0x162c00480010afe 0x168a008c00f0016) (w 0x143c008801583a2 0x62008c00b0b16 0x152c0078011029e 0x15dc004800b0b16))) (q (q (w 0x7f40cc843c8023 0x48c29184e903c2 0x24000857f0232 0x3e005858b001e) (w 0x162c00ac0150aed 0x143c2d2800f0016 0x168c0108576801f 0x52007c011001e)) (q (w 0x2c2c5800f023e 0x412840098012 0x4cc01d400b8012 0x9b413582f8801f) (w 0x46004801b0b2a 0x13fa00ac1f509e1 0x2d4070401784d6 0x5c2b440198222)))) (q (q (q (w 0x7601284f4802f 0x8e4105822d0059 0x71c1ea4021882a 0x15e42ec857a804b) (w 0xae001856a8053 0x98a016c1130b85 0xfac2c181350756 0xd61e980088067)) (q (w 0x106c2a686ed04c1 0x18ec004800b006a 0x96401ac009006a 0x21c002403b8012) (w 0x362002c08f03c2 0x143420d83150366 0xec2ab8591000a 0x1654004801b0016))) (q (q (w 0x161201fc0090036 0x2400d803f0b9a 0xfc0018564807f 0x7a01fc0090036) (w 0x106c18a84b303ce 0x9a020c38d0012 0x16fc0964005800a 0x9ca013c21b0262)) (q (w 0x14021c387053e 0x161c18323004e 0x22013c6130011 0xfc0028049848e) (w 0x15a201fc00b0076 0xe01f80270006 0xec005800504d9 0xbcc00f40058006)))))) (q (q (q (q (q (w 0x19ac2f28163094e 0xc00485730af2 0x7c4005803b0646 0x154400783b30a5e) (w 0x6c2b88037062e 0xec19180030012 0x59c09c401f8016 0x76c0b681d70462)) (q (w 0x19ec2b183f9003e 0xc00d80050af2 0x22002c0090076 0xe00280030062) (w 0xa340a182db091d 0x111c22685bd092a 0x114047800f01b6 0x1652002c23f0706))) (q (q (w 0x8b411c800707d6 0x165c20a80350416 0x1e004801b0006 0x83428680410b29) (w 0x1c28f80a3064a 0x2400d803b0016 0x1e004801b0ae2 0x169a002c1e10009)) (q (w 0xc00285130082 0x3e00580070076 0x2c01d8005000d 0x1b34032800c800b) (w 0x82006c5030a22 0x14940dd822d0292 0xd40d7800d0082 0x15ea006c0090076)))) (q (q (q (w 0x32007c003001e 0xec00386d9000a 0x24014800f0016 0xc6c09d40058006) (w 0x3341b88373012e 0x11442de84bf0a56 0x4b410584970922 0x1410d85610a2e)) (q (w 0x1c1c1823f0db2 0xc01a803b0016 0x165c20b8584800b 0x1400180090036) (w 0x28c20b851c800f 0xcc246831b0b6e 0x114130841507d6 0x2c003823f0076))) (q (q (w 0xd4001800502de 0x8c2bc400d8012 0x2401a800302de 0x16002800d0ade) (w 0x1464051842304b5 0x8fc01d800d000a 0x15ea002c00b000e 0x187400180050056)) (q (w 0x67401640038012 0x8dc276831501b2 0xe427f80030012 0x8dc280802509e2) (w 0x400182790012 0x6401c8510800b 0x13fc1fe81a70a9a 0x400182790c76))))) (q (q (q (q (w 0x1600280090836 0x13d40e581b90af1 0x240018005000f 0x8dc01284f0800b) (w 0x43c0d585468017 0x6c27c85970a3e 0x2c1158434801b 0x40018279046e)) (q (w 0x6ac2a6400b8012 0x3e27f810f0a4a 0xc13c800b0836 0x153a005c0090002) (w 0x1404293810f05be 0x24006823f0016 0xc13c80050a36 0x1a0c01e40058002))) (q (q (w 0x93c02084ed0017 0x6c27c832309f6 0x24001800104f2 0x1427a800d89fe) (w 0x10428640198006 0x106c1eb85470072 0x640008279000a 0x6c2ca80090036)) (q (w 0xc54023401f8012 0x2c28340218a9a 0x4c30d824f0042 0x9e419183830086) (w 0x45c0e4400b8002 0x2c1eb841b09d6 0x9e419180130012 0x64002801f0002)))) (q (q (q (w 0x15c430d801c8017 0xc5435d40138036 0x16540ed85fd0836 0x6c28f802f0bde) (w 0xc00640198012 0xc5435d85fc801b 0xdf42f7850703b6 0x2420d83d70a2a)) (q (w 0x9e40078008803f 0x3400f80010006 0x4c00580190c36 0xc13c80050012) (w 0x191400440058002 0x16004861d000a 0x5a005c3230055 0x2400181b50492))) (q (q (w 0xc0048007000a 0x40058278800f 0x2400186148017 0x6c0088564801b) (w 0x400182790012 0x1431e802a801f 0x2c0078007027a 0xf5c00a400b800a)) (q (w 0x14005800d0836 0x1532002c0030012 0x340058005021e 0x16004861d0012) (w 0x413c86e90af5 0x15c4001801d027a 0x1430e80090036 0x248009000e)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2346089 : (runProg 5 (evenMask 217) (s2346089,get4 s2346089 0) p2346089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h26 h28 h32 h44 h56 h58 h64 h74 h108 h114 h116 h120 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u90 := (R u26 Z1288 26)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u58 (R u57 (R u26 Z2950 26) 57) 58)
  have u62 := (R u58 (R u57 (R u26 Z2953 26) 57) 58)
  have u42 := (R u58 (R u57 (R u26 Z2956 26) 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2346089 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1591,(R (R Z3236 u59 59) u64 64),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z417 1),(R u37 Z1906 37),Z3613,(R u1 Z417 1)⟩,⟨Z724,Z2362,Z3939,Z724⟩,⟨(R u85 Z1156 85),(R Z2646 u123 123),(R Z4131 u62 62),(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u101 (R u65 Z1698 65) 101),Z3317,(R u1 Z90 1)⟩,⟨Z518,(R u101 Z1998 101),Z3670,Z518⟩,⟨Z818,Z2387,Z3975,Z818⟩,⟨(R u120 Z1221 120),Z2824,Z4160,(R u120 Z1221 120)⟩⟩,⟨⟨Z159,Z1774,Z3399,Z159⟩,⟨Z546,(R u121 Z2093 121),Z3787,Z546⟩,⟨Z956,Z2421,Z4052,Z956⟩,⟨(R Z1392 u123 123),(R u120 (R Z2910 u116 116) 120),(R Z1392 u123 123),(R Z1392 u123 123)⟩⟩,⟨⟨Z287,(R Z1842 u44 44),Z3506,Z287⟩,⟨(R (R Z614 u74 74) u108 108),(R (R Z2217 u108 108) u123 123),Z3896,(R (R Z614 u74 74) u108 108)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2485,Z4101,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R u121 Z3138 121),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1597,(R Z3260 u123 123),(R u65 Z27 65)⟩,⟨(R u26 Z462 26),(R u101 Z1934 101),Z3618,(R u26 Z462 26)⟩,⟨Z771,Z2368,Z3948,Z771⟩,⟨(R u85 Z1168 85),(R u101 (R u85 Z2742 85) 101),Z4136,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1737 u42 42) u50 50),Z3322,(R u65 Z116 65)⟩,⟨Z522,Z2029,Z3721,Z522⟩,⟨(R u85 (R u65 Z868 65) 85),Z2391,Z3986,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u121 Z1277 121),(R u120 Z2839 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z173,Z1798,Z3433,Z173⟩,⟨Z551,(R u121 Z2106 121),Z3823,Z551⟩,⟨Z972,Z2427,Z4059,Z972⟩,⟨Z1430,(R u121 Z2941 121),Z1430,Z1430⟩⟩,⟨⟨Z308,(R Z1866 u108 108),Z3524,Z308⟩,⟨Z621,(R u37 Z2285 37),(R Z3915 u60 60),Z621⟩,⟨(R u85 Z1104 85),(R (R (R u114 Z2589 114) u116 116) u122 122),(R Z4112 u62 62),(R u85 Z1104 85)⟩,⟨(R (R Z1548 u90 90) u96 96),Z3155,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u120 Z3292 120),(R u1 Z37 1)⟩,⟨(R u26 Z473 26),(R u101 Z1941 101),Z3652,(R u26 Z473 26)⟩,⟨Z804,Z2372,(R Z3959 u62 62),Z804⟩,⟨(R u32 Z1187 32),(R u120 (R u114 Z2792 114) 120),Z4148,(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z130 65),(R u114 Z1754 114),Z3328,(R u65 Z130 65)⟩,⟨Z534,Z2046,Z3746,Z534⟩,⟨(R u26 Z894 26),Z2409,Z4008,(R u26 Z894 26)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z2850,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z178,Z1811,Z3439,Z178⟩,⟨Z557,(R (R Z2168 u74 74) u122 122),Z3861,Z557⟩,⟨Z1029,Z2435,(R Z4081 u42 42),Z1029⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩⟩,⟨⟨Z335,(R u37 Z1875 37),Z3563,Z335⟩,⟨Z648,Z2325,Z3924,Z648⟩,⟨(R u85 Z1110 85),(R (R Z2615 u49 49) u59 59),(R Z4117 u42 42),(R u85 Z1110 85)⟩,⟨(R u32 Z1557 32),(R Z3206 u122 122),(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u120 Z3298 120),(R u65 Z65 65)⟩,⟨Z513,(R u101 Z1987 101),Z3663,Z513⟩,⟨Z810,Z2379,(R Z3970 u42 42),Z810⟩,⟨(R u32 Z1199 32),(R u114 Z2797 114),(R Z4156 u60 60),(R u32 Z1199 32)⟩⟩,⟨⟨Z150,Z1760,Z3337,Z150⟩,⟨Z542,(R u120 Z2053 120),Z3762,Z542⟩,⟨(R Z930 u90 90),Z2416,(R Z4014 u62 62),(R Z930 u90 90)⟩,⟨Z1372,(R u120 (R Z2906 u116 116) 120),Z1372,Z1372⟩⟩,⟨⟨Z184,Z1817,Z3454,Z184⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3880,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z4097 u60 60),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1496,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z1496,Z1496⟩⟩,⟨⟨Z401,(R u101 Z1891 101),Z3572,Z401⟩,⟨Z705,(R (R Z2354 u42 42) u62 62),Z3933,Z705⟩,⟨(R u21 Z1131 21),(R (R Z2641 u116 116) u123 123),(R (R Z4122 u42 42) u62 62),(R u21 Z1131 21)⟩,⟨(R u32 Z1561 32),Z3211,(R u32 Z1561 32),(R u32 Z1561 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1592,Z3247,(R u65 Z19 65)⟩,⟨(R u65 Z446 65),(R u37 Z1907 37),Z3614,(R u65 Z446 65)⟩,⟨(R Z746 u16 16),Z2365,Z3940,(R Z746 u16 16)⟩,⟨(R u85 Z1157 85),Z2657,Z4132,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u101 (R u65 Z1703 65) 101),Z3318,(R u1 Z102 1)⟩,⟨Z519,Z2011,Z3689,Z519⟩,⟨Z821,Z2388,(R Z3978 u60 60),Z821⟩,⟨(R u120 Z1224 120),(R Z2829 u56 56),(R (R Z4165 u60 60) u62 62),(R u120 Z1224 120)⟩⟩,⟨⟨Z160,Z1785,Z3412,Z160⟩,⟨Z547,(R u121 Z2096 121),Z3789,Z547⟩,⟨Z959,Z2424,Z4053,Z959⟩,⟨(R Z1393 u123 123),(R u120 (R Z2911 u116 116) 120),(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨Z288,(R Z1843 u44 44),Z3517,Z288⟩,⟨(R (R Z615 u74 74) u108 108),(R (R Z2219 u108 108) u123 123),Z3897,(R (R Z615 u74 74) u108 108)⟩,⟨Z1076,(R Z2487 u108 108),(R Z4103 u42 42),Z1076⟩,⟨(R u32 Z1514 32),(R u121 Z3143 121),(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1598,(R Z3262 u123 123),(R u65 Z32 65)⟩,⟨(R u26 Z465 26),(R u101 Z1936 101),Z3619,(R u26 Z465 26)⟩,⟨Z773,Z2369,(R Z3950 u42 42),Z773⟩,⟨(R u85 Z1170 85),(R u101 (R u85 Z2746 85) 101),(R Z4138 u60 60),(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1749,Z3323,(R u65 Z117 65)⟩,⟨Z528,(R Z2034 u56 56),Z3722,Z528⟩,⟨(R u85 (R u65 Z873 65) 85),Z2392,Z3992,(R u85 (R u65 Z873 65) 85)⟩,⟨(R Z1282 u90 90),(R u120 Z2840 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩⟩,⟨⟨Z175,Z1799,Z3434,Z175⟩,⟨Z554,(R (R Z2164 u108 108) u122 122),Z3825,Z554⟩,⟨Z980,Z2428,(R Z4062 u60 60),Z980⟩,⟨Z1440,(R u121 Z2942 121),Z1440,Z1440⟩⟩,⟨⟨(R Z323 u5 5),(R (R Z1868 u108 108) u116 116),Z3525,(R Z323 u5 5)⟩,⟨(R Z644 u5 5),(R u101 Z2304 101),(R Z3916 u62 62),(R Z644 u5 5)⟩,⟨(R u85 Z1107 85),(R (R (R u114 Z2591 114) u116 116) u122 122),Z4113,(R u85 Z1107 85)⟩,⟨Z1553,Z3187,Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z3293,(R u1 Z41 1)⟩,⟨(R u26 Z476 26),(R u37 Z1961 37),Z3654,(R u26 Z476 26)⟩,⟨Z805,Z2373,Z3960,Z805⟩,⟨(R u32 Z1190 32),(R u120 Z2793 120),(R Z4151 u60 60),(R u32 Z1190 32)⟩⟩,⟨⟨Z139,(R u114 Z1755 114),Z3331,Z139⟩,⟨Z538,(R u120 Z2047 120),Z3756,Z538⟩,⟨(R u26 Z897 26),Z2411,(R Z4011 u60 60),(R u26 Z897 26)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z2858,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z181,Z1812,Z3447,Z181⟩,⟨Z558,(R (R (R Z2169 u74 74) u108 108) u122 122),Z3866,Z558⟩,⟨(R Z1038 u116 116),(R (R Z2456 u44 44) u64 64),(R Z4082 u42 42),(R Z1038 u116 116)⟩,⟨(R u85 Z1475 85),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z343,(R u37 Z1879 37),Z3564,Z343⟩,⟨Z671,Z2329,Z3928,Z671⟩,⟨(R u85 Z1111 85),(R (R Z2618 u49 49) u59 59),(R Z4118 u42 42),(R u85 Z1111 85)⟩,⟨(R u32 Z1558 32),(R Z3207 u122 122),(R u32 Z1558 32),(R u32 Z1558 32)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u37 (R u1 Z1666 1) 37),(R u120 Z3301 120),(R u65 Z67 65)⟩,⟨Z515,(R u101 Z1995 101),Z3665,Z515⟩,⟨Z812,Z2382,Z3971,Z812⟩,⟨(R Z1205 u56 56),(R u114 Z2798 114),(R Z4157 u60 60),(R Z1205 u56 56)⟩⟩,⟨⟨Z155,Z1765,Z3339,Z155⟩,⟨Z543,(R u120 Z2054 120),Z3763,Z543⟩,⟨Z936,Z2417,(R Z4023 u42 42),Z936⟩,⟨(R Z1389 u123 123),(R u120 (R Z2907 u116 116) 120),(R Z1389 u123 123),(R Z1389 u123 123)⟩⟩,⟨⟨Z185,Z1818,Z3467,Z185⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3881,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1060 85),(R Z2482 u108 108),(R Z4098 u60 60),(R u85 Z1060 85)⟩,⟨Z1500,(R (R (R Z3104 u108 108) u116 116) u122 122),Z1500,Z1500⟩⟩,⟨⟨Z403,(R u101 Z1894 101),Z3575,Z403⟩,⟨(R Z719 u74 74),Z2356,Z3934,(R Z719 u74 74)⟩,⟨(R u21 Z1133 21),(R (R Z2642 u116 116) u123 123),(R Z4123 u42 42),(R u21 Z1133 21)⟩,⟨(R u32 Z1562 32),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1595,(R Z3258 u123 123),(R u65 Z21 65)⟩,⟨(R Z455 u74 74),(R u101 Z1932 101),Z3615,(R Z455 u74 74)⟩,⟨(R Z747 u16 16),Z2366,Z3942,(R Z747 u16 16)⟩,⟨(R u85 Z1166 85),(R (R (R Z2669 u50 50) u56 56) u60 60),Z4134,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u101 (R u65 Z1704 65) 101),Z3319,(R u1 Z103 1)⟩,⟨Z520,Z2016,Z3716,Z520⟩,⟨(R u21 (R u1 Z842 1) 21),Z2389,(R Z3979 u62 62),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u120 Z1227 120),(R u120 Z2837 120),(R Z4166 u60 60),(R u120 Z1227 120)⟩⟩,⟨⟨Z161,Z1796,Z3427,Z161⟩,⟨Z548,(R u121 Z2100 121),Z3800,Z548⟩,⟨Z967,Z2425,(R Z4054 u42 42),Z967⟩,⟨Z1428,(R u121 Z2939 121),Z1428,Z1428⟩⟩,⟨⟨(R Z298 u69 69),Z1851,Z3519,(R Z298 u69 69)⟩,⟨(R (R Z617 u74 74) u108 108),(R (R Z2220 u108 108) u123 123),Z3902,(R (R Z617 u74 74) u108 108)⟩,⟨(R u21 Z1077 21),(R u121 (R u114 Z2516 114) 121),Z4107,(R u21 Z1077 21)⟩,⟨Z1536,(R u121 Z3144 121),Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1599,(R Z3263 u123 123),(R (R u65 Z34 65) u69 69)⟩,⟨Z470,(R u101 Z1937 101),Z3620,Z470⟩,⟨Z775,Z2370,Z3954,Z775⟩,⟨(R u85 Z1171 85),(R u120 (R u114 Z2790 114) 120),(R Z4139 u62 62),(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u114 Z1750 114),Z3325,(R u65 Z128 65)⟩,⟨Z531,(R u120 Z2043 120),Z3724,Z531⟩,⟨(R u85 (R u65 Z875 65) 85),Z2394,(R Z3996 u42 42),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R u26 (R Z1309 u25 25) 26) u28 28),(R u120 Z2841 120),(R (R u26 (R Z1309 u25 25) 26) u28 28),(R (R u26 (R Z1309 u25 25) 26) u28 28)⟩⟩,⟨⟨Z176,Z1808,Z3436,Z176⟩,⟨Z555,(R (R (R Z2166 u74 74) u108 108) u122 122),Z3830,Z555⟩,⟨Z983,Z2429,(R Z4063 u62 62),Z983⟩,⟨(R (R Z1441 u90 90) u96 96),(R u121 Z2943 121),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩⟩,⟨⟨Z331,(R (R Z1869 u108 108) u116 116),Z3545,Z331⟩,⟨Z645,(R u101 Z2310 101),Z3918,Z645⟩,⟨(R u85 Z1108 85),Z2594,(R Z4114 u42 42),(R u85 Z1108 85)⟩,⟨(R u32 Z1554 32),Z3198,(R u32 Z1554 32),(R u32 Z1554 32)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u120 Z3295 120),(R u65 Z62 65)⟩,⟨(R Z481 u42 42),(R u101 Z1985 101),Z3656,(R Z481 u42 42)⟩,⟨Z807,Z2374,Z3965,Z807⟩,⟨(R u32 Z1193 32),(R u120 Z2794 120),(R Z4152 u62 62),(R u32 Z1193 32)⟩⟩,⟨⟨Z141,Z1756,Z3333,Z141⟩,⟨Z539,(R u120 Z2049 120),Z3758,Z539⟩,⟨(R u114 Z922 114),Z2412,(R Z4012 u60 60),(R u114 Z922 114)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R u120 Z2887 120),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z182,Z1813,Z3451,Z182⟩,⟨Z565,Z2170,Z3868,Z565⟩,⟨(R Z1039 u116 116),(R (R (R Z2458 u16 16) u44 44) u64 64),Z4086,(R Z1039 u116 116)⟩,⟨(R u85 Z1481 85),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R Z379 u16 16),(R u37 (R Z1888 u5 5) 37),Z3566,(R Z379 u16 16)⟩,⟨(R Z692 u16 16),Z2333,(R Z3929 u42 42),(R Z692 u16 16)⟩,⟨Z1129,Z2636,(R Z4119 u42 42),Z1129⟩,⟨(R u32 Z1559 32),(R Z3209 u122 122),(R u32 Z1559 32),(R u32 Z1559 32)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u37 (R u1 Z1672 1) 37),(R u120 Z3304 120),(R u65 Z68 65)⟩,⟨Z516,(R u101 Z1996 101),Z3666,Z516⟩,⟨Z814,Z2385,Z3972,Z814⟩,⟨(R u120 Z1215 120),Z2806,(R Z4158 u62 62),(R u120 Z1215 120)⟩⟩,⟨⟨Z156,Z1770,Z3341,Z156⟩,⟨Z544,(R u120 Z2056 120),Z3764,Z544⟩,⟨Z945,Z2418,(R Z4031 u60 60),Z945⟩,⟨(R Z1390 u123 123),(R u120 (R Z2908 u116 116) 120),(R Z1390 u123 123),(R Z1390 u123 123)⟩⟩,⟨⟨Z247,(R Z1839 u44 44),Z3500,Z247⟩,⟨(R Z612 u74 74),(R (R Z2195 u44 44) u59 59),Z3883,(R Z612 u74 74)⟩,⟨(R u85 Z1066 85),(R Z2483 u108 108),(R Z4099 u62 62),(R u85 Z1066 85)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R u121 Z3132 121),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩⟩,⟨⟨Z404,(R u101 Z1895 101),Z3578,Z404⟩,⟨(R Z720 u74 74),Z2358,(R Z3937 u60 60),(R Z720 u74 74)⟩,⟨(R u21 Z1143 21),(R (R Z2644 u116 116) u123 123),Z4127,(R u21 Z1143 21)⟩,⟨(R u32 Z1563 32),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u32 Z1563 32),(R u32 Z1563 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1596,(R Z3259 u123 123),(R u65 Z23 65)⟩,⟨Z460,(R u101 Z1933 101),Z3616,Z460⟩,⟨(R Z749 u16 16),Z2367,Z3945,(R Z749 u16 16)⟩,⟨(R u85 Z1167 85),(R u37 (R u21 Z2716 21) 37),Z4135,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1712,Z3321,(R u1 Z104 1)⟩,⟨Z521,Z2022,Z3719,Z521⟩,⟨(R u85 (R u65 Z862 65) 85),Z2390,Z3980,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u121 Z1274 121),(R u120 Z2838 120),(R Z4167 u62 62),(R u121 Z1274 121)⟩⟩,⟨⟨Z172,Z1797,Z3432,Z172⟩,⟨Z550,(R u121 Z2102 121),Z3820,Z550⟩,⟨Z971,Z2426,Z4058,Z971⟩,⟨Z1429,(R u121 Z2940 121),Z1429,Z1429⟩⟩,⟨⟨Z305,(R (R Z1865 u108 108) u116 116),Z3521,Z305⟩,⟨Z619,(R (R Z2221 u108 108) u123 123),(R Z3907 u42 42),Z619⟩,⟨(R u85 Z1103 85),(R (R (R u114 Z2588 114) u116 116) u122 122),(R Z4111 u60 60),(R u85 Z1103 85)⟩,⟨Z1546,(R u121 Z3150 121),Z1546,Z1546⟩⟩⟩,⟨⟨⟨Z35,(R Z1601 u96 96),Z3291,Z35⟩,⟨(R u26 Z471 26),(R u101 Z1938 101),Z3641,(R u26 Z471 26)⟩,⟨Z776,Z2371,(R Z3958 u60 60),Z776⟩,⟨Z1180,(R u120 (R u114 Z2791 114) 120),Z4140,Z1180⟩⟩,⟨⟨(R u65 Z129 65),(R u114 Z1752 114),Z3327,(R u65 Z129 65)⟩,⟨Z532,(R u120 Z2045 120),Z3742,Z532⟩,⟨Z883,Z2401,Z4000,Z883⟩,⟨Z1341,(R u120 Z2842 120),Z1341,Z1341⟩⟩,⟨⟨Z177,Z1809,Z3437,Z177⟩,⟨Z556,(R (R (R Z2167 u74 74) u108 108) u122 122),Z3854,Z556⟩,⟨Z989,Z2434,Z4064,Z989⟩,⟨(R (R Z1442 u90 90) u96 96),(R u121 Z2944 121),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩⟩,⟨⟨Z334,(R (R Z1870 u108 108) u116 116),Z3546,Z334⟩,⟨Z647,(R u101 Z2317 101),Z3919,Z647⟩,⟨(R u85 Z1109 85),Z2613,(R Z4115 u42 42),(R u85 Z1109 85)⟩,⟨(R u32 Z1556 32),(R Z3205 u122 122),(R u32 Z1556 32),(R u32 Z1556 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z3296,(R u65 Z64 65)⟩,⟨Z512,(R u101 Z1986 101),Z3660,Z512⟩,⟨Z808,Z2375,Z3967,Z808⟩,⟨(R u32 Z1196 32),(R u114 Z2796 114),Z4153,(R u32 Z1196 32)⟩⟩,⟨⟨Z149,(R u114 Z1758 114),Z3335,Z149⟩,⟨Z541,(R u120 Z2051 120),Z3760,Z541⟩,⟨(R u114 Z925 114),Z2413,(R Z4013 u62 62),(R u114 Z925 114)⟩,⟨Z1369,(R u120 Z2893 120),Z1369,Z1369⟩⟩,⟨⟨Z183,Z1814,Z3452,Z183⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3875,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R Z1040 u116 116),(R (R (R Z2460 u16 16) u44 44) u64 64),Z4089,(R Z1040 u116 116)⟩,⟨(R u85 Z1493 85),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨Z400,(R u101 Z1889 101),Z3570,Z400⟩,⟨(R Z694 u16 16),Z2344,Z3931,(R Z694 u16 16)⟩,⟨(R u21 Z1130 21),Z2639,(R (R Z4121 u42 42) u60 60),(R u21 Z1130 21)⟩,⟨(R u32 Z1560 32),(R Z3210 u122 122),(R u32 Z1560 32),(R u32 Z1560 32)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 (R u65 Z1692 65) 101),(R u120 Z3307 120),(R u65 Z71 65)⟩,⟨Z517,(R u101 Z1997 101),Z3668,Z517⟩,⟨Z816,Z2386,Z3974,Z816⟩,⟨(R u120 Z1218 120),Z2823,(R Z4159 u62 62),(R u120 Z1218 120)⟩⟩,⟨⟨Z158,Z1773,Z3384,Z158⟩,⟨Z545,(R u120 Z2057 120),Z3784,Z545⟩,⟨Z954,Z2420,(R Z4032 u62 62),Z954⟩,⟨(R Z1391 u123 123),(R u120 Z2909 120),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨Z284,(R Z1840 u44 44),Z3501,Z284⟩,⟨(R (R Z613 u74 74) u108 108),(R (R Z2196 u41 41) u59 59),Z3886,(R (R Z613 u74 74) u108 108)⟩,⟨(R u85 Z1068 85),(R Z2484 u108 108),(R Z4100 u62 62),(R u85 Z1068 85)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R u121 Z3137 121),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩⟩,⟨⟨Z405,(R u101 (R Z1904 u69 69) 101),Z3579,Z405⟩,⟨(R Z723 u74 74),Z2361,(R Z3938 u62 62),(R Z723 u74 74)⟩,⟨(R u21 Z1144 21),(R (R Z2645 u116 116) u123 123),(R Z4130 u60 60),(R u21 Z1144 21)⟩,⟨Z1572,(R (R (R Z3234 u59 59) u61 61) u64 64),Z1572,Z1572⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2346089 ok2346089)
