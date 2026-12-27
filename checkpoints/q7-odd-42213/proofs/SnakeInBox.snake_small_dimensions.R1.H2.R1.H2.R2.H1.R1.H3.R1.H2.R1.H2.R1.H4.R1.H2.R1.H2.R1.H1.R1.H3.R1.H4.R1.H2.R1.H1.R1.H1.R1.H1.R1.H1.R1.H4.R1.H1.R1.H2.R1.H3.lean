import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2604628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335326) (lf 57349) (lf 57349)) (lf 53330676293657) (lf 141300197744817) (lf 1108016365720846534)) (node (node (lf 11342520455) (lf 12080472116) (lf 11342520455) (lf 11342520455)) (lf 26940786647049) (lf 1794253) (lf 16980549845)) (node (lf 83418980732527781374738436) (lf 62126769446953) (lf 14295916691) (lf 3162391)) (node (lf 88520954929301) (lf 35738222026781) (lf 139103053766869) (lf 3342687))) (node (node (node (lf 1597575) (lf 11275624488) (lf 1597575) (lf 1597575)) (lf 1335331) (lf 1630403) (lf 1958123)) (node (node (lf 918828891648401540) (lf 116561118134336) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736881380318609442) (lf 15906513101) (lf 1135045110511911098)) (node (lf 117110136348821) (lf 12550840499) (lf 1761367) (lf 3162407)) (node (lf 102265051635858) (lf 106115557187765) (lf 53332690001999) (lf 9663963152))) (node (node (node (lf 13221568645) (lf 15033720928) (lf 13221568645) (lf 13221568645)) (lf 11611218085) (lf 56630687948871) (lf 7449927759)) (node (node (lf 7674638256168252850312) (lf 876611) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12684992677) (lf 14966989007) (lf 9445872513899808129212)) (node (lf 47830433718279) (lf 1098977826827436180) (lf 6376087635) (lf 3162431)) (node (lf 88521223348365) (lf 7084401006900703232156) (lf 122610177982670) (lf 10939990040))) (node (node (node (lf 13355786375) (lf 116559507521576) (lf 13355786375) (lf 13355786375)) (lf 96218610196615) (lf 14027382921) (lf 2056437)) (node (node (lf 15944596496403) (lf 14362173526) (lf 15944596496403) (lf 15944596496403)) (lf 12819243183) (lf 14027448465) (lf 3252619)) (node (lf 118209782161559) (lf 9076653868811560468630) (lf 68725987057749) (lf 3293515)) (node (lf 35736342749213) (lf 4228309023) (lf 1153045214430625952) (lf 10469269532)))) (node (node (node (node (lf 155655) (lf 12885426206) (lf 155655) (lf 155655)) (lf 106113677893785) (lf 869299194305052832) (lf 1108016365720617126)) (node (node (lf 10268778629) (lf 12214362166) (lf 10268778629) (lf 10268778629)) (lf 792726454291169416) (lf 1925339) (lf 16443416757)) (node (lf 117108257235091) (lf 106114751783057) (lf 51132995510293) (lf 3293463)) (node (lf 87971199107220) (lf 68723570860061) (lf 139103322218701) (lf 3178861))) (node (node (node (lf 1089541) (lf 12215148598) (lf 1089541) (lf 1089541)) (lf 811043) (lf 46734412128261) (lf 68727060930637)) (node (node (lf 9961593105864873598982) (lf 12885778496) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1532079) (lf 13758931085) (lf 68727664902236)) (node (lf 7822230220957885309074) (lf 12550824083) (lf 51682885550102) (lf 3326247)) (node (lf 119859250946194) (lf 139100906021045) (lf 53332689936415) (lf 100065222246416))) (node (node (node (lf 13221666949) (lf 1925155) (lf 13221666949) (lf 13221666949)) (lf 12148121765) (lf 15503843527) (lf 131407344877774)) (node (node (lf 5570224147) (lf 1597552) (lf 5570224147) (lf 5570224147)) (lf 15906218125) (lf 16040845519) (lf 8188182622)) (node (lf 47832446984211) (lf 34088551858214) (lf 14967070931) (lf 3350935)) (node (lf 8117288054694580748428) (lf 35738356244535) (lf 53332622934096) (lf 105563317338136))) (node (node (node (lf 7305658333200028598407) (lf 11275165736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127004935774343) (lf 114362498449544) (lf 2056439)) (node (node (lf 46732801122323) (lf 126458870415456) (lf 46732801122323) (lf 46732801122323)) (lf 12819226767) (lf 123709085556881) (lf 3326211)) (node (lf 963853893275631750) (lf 8254890043) (lf 68725987057693) (lf 3293521)) (node (lf 53328528793625) (lf 106115691372719) (lf 15906414757) (lf 100066027552796)))) (node (node (node (node (lf 548883) (lf 14362001438) (lf 548883) (lf 548883)) (lf 123708011454621) (lf 1153027620231053472) (lf 843817)) (node (node (lf 11342585993) (lf 123157516910646) (lf 11342585993) (lf 11342585993)) (lf 96768366002312) (lf 6241787981) (lf 2056315)) (node (lf 86321931657349) (lf 797232803100295312) (lf 50583239688212) (lf 3277083)) (node (lf 1269787) (lf 68723839311917) (lf 121510330736797) (lf 3285391))) (node (node (node (lf 4630585349) (lf 1597475) (lf 4630585349) (lf 4630585349)) (lf 1859747) (lf 1745093) (lf 16980484269)) (node (node (lf 26939175854089) (lf 14227767363) (lf 26939175854089) (lf 26939175854089)) (lf 4094042157) (lf 1695823) (lf 68726725247036)) (node (lf 1237015) (lf 32988906012692) (lf 1108007568553951382) (lf 3260715)) (node (lf 51131384602653) (lf 139101174472885) (lf 6376087583) (lf 117657408552976))) (node (node (node (lf 1543577607) (lf 1335408) (lf 1543577607) (lf 1543577607)) (lf 1368103) (lf 15503777927) (lf 62129856946225)) (node (node (lf 14161191059) (lf 123159530176596) (lf 14161191059) (lf 14161191059)) (lf 4228259887) (lf 62128917192783) (lf 141304224555201)) (node (lf 47832446984199) (lf 105015642841239) (lf 9224371956933029675162) (lf 3342661)) (node (lf 34636831121431) (lf 35738356211743) (lf 123710025212065) (lf 117657945423896))) (node (node (node (lf 13745036271621) (lf 100067638165556) (lf 13745036271621) (lf 13745036271621)) (lf 6715398561535624495238) (lf 630851) (lf 2056419)) (node (node (lf 29138736029701) (lf 15435915366) (lf 29138736029701) (lf 29138736029701)) (lf 1450033) (lf 5839167571) (lf 3244301)) (node (lf 1253401) (lf 16845873339) (lf 68725718491165) (lf 3178845)) (node (lf 18143888220177) (lf 35738356260897) (lf 134155586797732) (lf 116558702215196)))) (node (node (node (node (lf 1335429) (lf 1925150) (lf 1335429) (lf 1335429)) (lf 123708011454609) (lf 581699) (lf 909419)) (node (node (lf 86321394720901) (lf 12214730806) (lf 86321394720901) (lf 86321394720901)) (lf 483373) (lf 7315628109) (lf 1007707)) (node (lf 117108257235077) (lf 3557187603) (lf 1098999269653364884) (lf 3178789)) (node (lf 10404369013426366930962) (lf 68723570810909) (lf 1826911) (lf 3187075))) (node (node (node (lf 4630814725) (lf 14228414548) (lf 4630814725) (lf 4630814725)) (lf 29140078338053) (lf 117111747289221) (lf 1957999)) (node (node (lf 2951695233922430500872) (lf 15033172035) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 7315365933) (lf 6375989319) (lf 139104127525053)) (node (lf 17044108140551) (lf 134702322458773) (lf 1794139) (lf 3178813)) (node (lf 88521223397525) (lf 103915996946589) (lf 105784551419033653416149022) (lf 138548129792016))) (node (node (node (lf 4764917767) (lf 100066832859176) (lf 4764917767) (lf 4764917767)) (lf 56628540203047) (lf 127008023044231) (lf 1007667)) (node (node (lf 12013756563) (lf 14227996756) (lf 12013756563) (lf 12013756563)) (lf 7449468967) (lf 62128917192721) (lf 3162371)) (node (lf 100615582834835) (lf 1107989974220161190) (lf 53332555816989) (lf 3162443)) (node (lf 3468267126628559306774) (lf 4362592287) (lf 1013431976714698912) (lf 15771828248))) (node (node (node (lf 84122371432583) (lf 116560312827956) (lf 84122371432583) (lf 84122371432583)) (lf 26940786663461) (lf 745539) (lf 1859763)) (node (node (lf 46731190509573) (lf 917611) (lf 46731190509573) (lf 46731190509573)) (lf 35737416605737) (lf 5839151123) (lf 3227925)) (node (lf 17593863946260) (lf 16845856923) (lf 105181121517887267174711324) (lf 3342685)) (node (lf 53328528777233) (lf 35738289045536) (lf 7449927751) (lf 10469859356))))) (node (node (node (node (node (lf 155653) (lf 11274616862) (lf 155653) (lf 155653)) (lf 53330676293649) (lf 141300197744801) (lf 1108016365720846502)) (node (node (lf 84122371432581) (lf 12080513076) (lf 84122371432581) (lf 84122371432581)) (lf 2751766537) (lf 1695939) (lf 16980549813)) (node (lf 83418980840616371454885892) (lf 62126769446929) (lf 14698602707) (lf 3211543)) (node (lf 88520954929289) (lf 68723839311931) (lf 123709890928845) (lf 3162467))) (node (node (node (lf 1335443) (lf 12080021539) (lf 1335443) (lf 1335443)) (lf 303139) (lf 1728707) (lf 1925347)) (node (node (lf 918828892453732493) (lf 117660629778496) (lf 918828892453732493) (lf 918828892453732493)) (lf 1433773) (lf 14027432077) (lf 2072701)) (node (lf 117110136283269) (lf 12148170899) (lf 51682885648454) (lf 3211559)) (node (lf 119857237680274) (lf 106115557187741) (lf 6510338135) (lf 10939924496))) (node (node (node (lf 11074117765) (lf 15435874339) (lf 11074117765) (lf 11074117765)) (lf 99517145063557) (lf 56630687883271) (lf 7449927727)) (node (node (lf 7674638256168252833928) (lf 1925187) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11611185293) (lf 16040730831) (lf 9335178535360133824700)) (node (lf 47832447000599) (lf 9002857884217955877012) (lf 4501428942933745877018) (lf 3211583)) (node (lf 121506840682637) (lf 9298023808194401697964) (lf 1843297) (lf 92369177608216))) (node (node (node (lf 11208417415) (lf 117659019165736) (lf 11208417415) (lf 11208417415)) (lf 127005338443943) (lf 14027366537) (lf 2007267)) (node (node (lf 29138736029715) (lf 15772336214) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 123709085573265) (lf 3260675)) (node (lf 118209782145171) (lf 1531963) (lf 53332555767837) (lf 3342667)) (node (lf 53328528793629) (lf 4228243487) (lf 13060772241828601151522) (lf 10940022812)))) (node (node (node (node (lf 286727) (lf 548894) (lf 286727) (lf 286727)) (lf 123705863938201) (lf 1153027620231151792) (lf 9076870067985174806694)) (node (node (lf 11342520453) (lf 13087719478) (lf 11342520453) (lf 11342520453)) (lf 96768366002340) (lf 1053962173398220994) (lf 16577781975)) (node (lf 99516339626131) (lf 106114751766697) (lf 50583239802948) (lf 3326231)) (node (lf 84122707067016) (lf 35738221977645) (lf 123709890863261) (lf 3309933))) (node (node (node (lf 872488965) (lf 12885426211) (lf 872488965) (lf 872488965)) (lf 1351843) (lf 1459208065340948484) (lf 68727060930605)) (node (node (lf 113259362508934) (lf 15772155968) (lf 113259362508934) (lf 113259362508934)) (lf 1053944579064430754) (lf 15906611405) (lf 68727664902204)) (node (lf 7822230218758660702340) (lf 1482805) (lf 118211661586583) (lf 3162411)) (node (lf 1286173) (lf 139100906021021) (lf 6510338079) (lf 9664225296))) (node (node (node (lf 13221798021) (lf 1335403) (lf 13221798021) (lf 13221798021)) (lf 11611185285) (lf 13893165191) (lf 131407344681134)) (node (node (lf 3025491222364862709779) (lf 16912449603) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8707709976289488437388) (lf 14966972559) (lf 8188182590)) (node (lf 30238650327047) (lf 34088551858198) (lf 14967070875) (lf 3178821)) (node (lf 8117414157133615939732) (lf 35738356244511) (lf 53332622934048) (lf 10201096216))) (node (node (node (lf 1122313) (lf 15771959336) (lf 1122313) (lf 1122313)) (lf 127005875364007) (lf 13289160840) (lf 2023651)) (node (node (lf 15944596496389) (lf 15033262176) (lf 15944596496389) (lf 15944596496389)) (lf 16040583343) (lf 15101206673) (lf 3350935)) (node (lf 963870386017198226) (lf 4501284810151336230938) (lf 68725718556749) (lf 3162451)) (node (lf 35736342749201) (lf 105565935583406) (lf 134156258132164) (lf 105563585773596)))) (node (node (node (node (lf 9518817198302440767492) (lf 15033171998) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677861009) (lf 1153027620096835744) (lf 925737)) (node (node (lf 11342651529) (lf 126456051843126) (lf 11342651529) (lf 11342651529)) (lf 96768365985928) (lf 7315529805) (lf 1024123)) (node (lf 99516339658901) (lf 1466419) (lf 121510330671253) (lf 3293467)) (node (lf 10404224882845128286226) (lf 68723839311901) (lf 139103053717661) (lf 3309935))) (node (node (node (lf 2483134469) (lf 1335363) (lf 2483134469) (lf 2483134469)) (lf 1351717) (lf 14295801989) (lf 15906480301)) (node (node (lf 44533509398543) (lf 14228676692) (lf 44533509398543) (lf 44533509398543)) (lf 7315267629) (lf 5436465223) (lf 139105067180253)) (node (lf 17044108140563) (lf 29140413874196) (lf 1108003719927611542) (lf 3309867)) (node (lf 51131384569877) (lf 106115557073053) (lf 6376054863) (lf 123154966773776))) (node (node (node (lf 2617319431) (lf 16912449571) (lf 2617319431) (lf 2617319431)) (lf 30239724216359) (lf 127008023109831) (lf 62129856716849)) (node (node (lf 10403111059) (lf 126458065109076) (lf 10403111059) (lf 10403111059)) (lf 3288719375) (lf 53331750412305) (lf 17249042656)) (node (lf 84022336846697872777953286) (lf 105015642742935) (lf 1810525) (lf 3227975)) (node (lf 52231030448159) (lf 4362592311) (lf 123710025113761) (lf 123155503644696))) (node (node (node (lf 22541666164741) (lf 105565196386356) (lf 22541666164741) (lf 22541666164741)) (lf 8486285992611741450374) (lf 745549) (lf 2056403)) (node (node (lf 46730922074117) (lf 15772467302) (lf 46730922074117) (lf 46730922074117)) (lf 35737416622121) (lf 6107603027) (lf 3211535)) (node (lf 18143619768341) (lf 12819325083) (lf 105180088500219139439820828) (lf 3244381)) (node (lf 35736342732825) (lf 292768064666468384) (lf 1099008066618687652) (lf 117658213859356)))) (node (node (node (node (lf 1597573) (lf 917534) (lf 1597573) (lf 1597573)) (lf 864779649611399312) (lf 680003) (lf 876643)) (node (node (lf 112710479126669) (lf 138550679928886) (lf 112710479126669) (lf 112710479126669)) (lf 876589) (lf 3984911095072614285324) (lf 1007675)) (node (lf 117110136316053) (lf 3959873587) (lf 1098995421161226388) (lf 3195173)) (node (lf 120407060603027) (lf 95507501207548606221221916) (lf 53332690034775) (lf 3219847))) (node (node (node (lf 9463472261) (lf 14362001443) (lf 9463472261) (lf 9463472261)) (lf 10773096719422698307588) (lf 13758931077) (lf 7584211047)) (node (node (lf 114910844690577) (lf 15033983072) (lf 114910844690577) (lf 114910844690577)) (lf 11879686309) (lf 7449731143) (lf 9445872513900345131228)) (node (lf 30238650343447) (lf 846776247694688404) (lf 6376104027) (lf 3244349)) (node (lf 88521223397517) (lf 139100905971885) (lf 123710025195735) (lf 85772107743256))) (node (node (node (lf 4765048839) (lf 105564391079976) (lf 4765048839) (lf 4765048839)) (lf 56628540137479) (lf 8486466157489704943750) (lf 679987)) (node (node (lf 14161240211) (lf 138552693194836) (lf 14161240211) (lf 14161240211)) (lf 4228243471) (lf 12396644407632502292496) (lf 3187075)) (node (lf 118207768879251) (lf 1107989974220161174) (lf 68725718605909) (lf 3195211)) (node (lf 3468267126628559306766) (lf 4228341815) (lf 1153045214564941984) (lf 10201464856))) (node (node (node (lf 9731907719) (lf 117659824472116) (lf 9731907719) (lf 9731907719)) (lf 22542605918217) (lf 12175328519692063703106) (lf 1728691)) (node (node (lf 46732801187861) (lf 1925232) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605713) (lf 102157552558725185994768402) (lf 3277077)) (node (lf 13745371906056) (lf 9224227824150620029082) (lf 123709890978005) (lf 3162463)) (node (lf 53330676293661) (lf 35738154827808) (lf 6912794663) (lf 10469900316))))) (node (node (node (node (node (lf 286725) (lf 12080021534) (lf 286725) (lf 286725)) (lf 87046201075363972919820304) (lf 106115557105825) (lf 1071983720075411622)) (node (node (lf 9731907717) (lf 138550545711156) (lf 9731907717) (lf 9731907717)) (lf 216195324652584968) (lf 1794255) (lf 2007253)) (node (lf 86321931657363) (lf 91882494582086001678942224) (lf 14430134419) (lf 3227927)) (node (lf 720660063086346376) (lf 33539064504349) (lf 139103322218709) (lf 3342691))) (node (node (node (lf 1597587) (lf 12080930868) (lf 1597587) (lf 1597587)) (lf 319523) (lf 1859779) (lf 2056427)) (node (node (lf 1171471) (lf 123158187999296) (lf 1171471) (lf 1171471)) (lf 1417379) (lf 14832738501) (lf 68727731888189)) (node (lf 6641530511650192507012) (lf 12550856883) (lf 51682885648406) (lf 3227943)) (node (lf 119859250954395) (lf 139101174472891) (lf 53332690001951) (lf 92368640737296))) (node (node (node (lf 13221601413) (lf 15436374118) (lf 13221601413) (lf 13221601413)) (lf 12148088997) (lf 12027736546106338197510) (lf 110620845065368920025317422)) (node (node (lf 1204243) (lf 1597547) (lf 1204243) (lf 1204243)) (lf 15906218149) (lf 14966972615) (lf 9445872510601273245884)) (node (lf 30238650327059) (lf 1098981675319459988) (lf 14967087323) (lf 3309887)) (node (lf 121508719763613) (lf 9298023808194401632412) (lf 53332690051105) (lf 98966247473176))) (node (node (node (lf 13355901063) (lf 123156577386536) (lf 13355901063) (lf 13355901063)) (lf 100616656707719) (lf 13960265924) (lf 2007251)) (node (node (lf 46730922074131) (lf 14362214486) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 15101206733) (lf 3293443)) (node (lf 118209782145159) (lf 4228358203) (lf 68725987057741) (lf 3178833)) (node (lf 18144022437905) (lf 96111964126363120197550110) (lf 1892579) (lf 92369446043676)))) (node (node (node (node (lf 548871) (lf 1597470) (lf 548871) (lf 548871)) (lf 106113677893777) (lf 1153027620231151776) (lf 925799)) (node (node (lf 92919001391241) (lf 116560447045686) (lf 92919001391241) (lf 92919001391241)) (lf 792726454291169416) (lf 1679437) (lf 16577781943)) (node (lf 117108525670547) (lf 106114751766673) (lf 50583239802900) (lf 3162395)) (node (lf 87971199107208) (lf 35738221977629) (lf 139103322218653) (lf 3211631))) (node (node (node (lf 1409359877) (lf 12886237248) (lf 1409359877) (lf 1409359877)) (lf 1368227) (lf 14295867589) (lf 13429734148749316948012)) (node (node (lf 113261375783055) (lf 12885819456) (lf 113261375783055) (lf 113261375783055)) (lf 1417261) (lf 15906480269) (lf 68727664771132)) (node (lf 7822230220957683957892) (lf 33538661720085) (lf 1108007568553951430) (lf 3195179)) (node (lf 51131384569883) (lf 106115557138605) (lf 6376087639) (lf 13087408144))) (node (node (node (lf 7231862348606289805445) (lf 1925283) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12148056197) (lf 15503909063) (lf 7584211053)) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 16040714383) (lf 8188051518)) (node (lf 47830836371463) (lf 30239925518358) (lf 14698569883) (lf 3227973)) (node (lf 8117414157133615890572) (lf 4362592315) (lf 53332622835744) (lf 13087473688))) (node (node (node (lf 13745036271623) (lf 11275206696) (lf 13745036271623) (lf 13745036271623)) (lf 127005338427527) (lf 13960265864) (lf 2023635)) (node (node (lf 29139004497941) (lf 15033303136) (lf 29139004497941) (lf 29139004497941)) (lf 16040452239) (lf 1008921229322190992) (lf 3178761)) (node (lf 963870386017198214) (lf 12819341499) (lf 51132995575837) (lf 3227987)) (node (lf 53328528793617) (lf 1581121) (lf 134156258132132) (lf 10469531676)))) (node (node (node (node (lf 1106053) (lf 15435874334) (lf 1106053) (lf 1106053)) (lf 123705863905425) (lf 1597507) (lf 197919610028072)) (node (node (lf 6198790635083801870468) (lf 12214689846) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 385069) (lf 6241755205) (lf 8389615707)) (node (lf 117108525703317) (lf 3691421747) (lf 1098999269653364932) (lf 3244321)) (node (lf 10404368998033204142098) (lf 33538661785629) (lf 139103053652125) (lf 3342703))) (node (node (node (lf 2483200005) (lf 1597603) (lf 2483200005) (lf 2483200005)) (lf 29140078370853) (lf 1613957) (lf 139104127393965)) (node (node (lf 44531361882121) (lf 14362001475) (lf 44531361882121) (lf 44531361882121)) (lf 4094009381) (lf 6376005711) (lf 141304224653533)) (node (lf 30238247673875) (lf 32988905898004) (lf 1108007568553853078) (lf 3326251)) (node (lf 2213753419977885646860) (lf 139101174472877) (lf 6376054815) (lf 126453501706256))) (node (node (node (lf 4764803079) (lf 16912769148) (lf 4764803079) (lf 4764803079)) (lf 30239321546759) (lf 118211393151111) (lf 508967238280806448)) (node (node (lf 12013723795) (lf 14227955796) (lf 12013723795) (lf 12013723795)) (lf 7449485359) (lf 62128917192781) (lf 17249042624)) (node (lf 84023517438318590189256710) (lf 135801968320663) (lf 53332555817045) (lf 3293511)) (node (lf 52231030431767) (lf 35738356146207) (lf 141302345490593) (lf 126454038577176))) (node (node (node (lf 22541666230281) (lf 12080144436) (lf 22541666230281) (lf 22541666230281)) (lf 8486322024707295297670) (lf 647235) (lf 2056371)) (node (node (lf 46732801155093) (lf 15435956326) (lf 46732801155093) (lf 46732801155093)) (lf 35737416622097) (lf 5704933395) (lf 3293455)) (node (lf 13745439023113) (lf 16845889723) (lf 105181121531399715726983196) (lf 3277149)) (node (lf 53328528777241) (lf 35738289143856) (lf 134156257886372) (lf 123155772080156)))) (node (node (node (node (lf 1204359) (lf 16912449566) (lf 1204359) (lf 1204359)) (lf 1008894837687255184) (lf 811075) (lf 1007723)) (node (node (lf 95118293049477) (lf 12885450816) (lf 95118293049477) (lf 95118293049477)) (lf 385059) (lf 14027432133) (lf 16980599003)) (node (lf 99516339626117) (lf 3691405331) (lf 9003002017000365523092) (lf 3227941)) (node (lf 120409073885339) (lf 95509714830349899919622172) (lf 6510338139) (lf 85771570872336))) (node (node (node (lf 10000343173) (lf 14362632278) (lf 10000343173) (lf 10000343173)) (lf 99517413531813) (lf 14295801989) (lf 7584211023)) (node (node (lf 6493974569610265067656) (lf 15435874371) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685025453) (lf 7449862223) (lf 9445872513900345131196)) (node (lf 47830836387863) (lf 1098981675319574692) (lf 6241869907) (lf 3277117)) (node (lf 103914654638235) (lf 139100905971869) (lf 123710025162959) (lf 10200793112))) (node (node (node (lf 10134560903) (lf 11274838056) (lf 10134560903) (lf 10134560903)) (lf 88859811084653856798556166) (lf 14027382981) (lf 67076786634802)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449600047) (lf 12396716465226540220432) (lf 3195139)) (node (lf 100615582834823) (lf 1107986125593821334) (lf 68725718605853) (lf 3244363)) (node (lf 1318945) (lf 4228341791) (lf 9445746397716005126304) (lf 138548666662936))) (node (node (node (lf 92919001325703) (lf 123157382692916) (lf 92919001325703) (lf 92919001325703)) (lf 2751782949) (lf 1695949) (lf 9224480056518695862450)) (node (node (lf 46732801122309) (lf 16912449643) (lf 46732801122309) (lf 46732801122309)) (lf 62126769446957) (lf 14430150867) (lf 3293461)) (node (lf 17593863946248) (lf 1548349) (lf 139103322218715) (lf 3211615)) (node (lf 35736342700049) (lf 106115691421857) (lf 61029808365607) (lf 138548935098396))))) (node (node (node (node (node (lf 548869) (lf 12214255646) (lf 548869) (lf 548869)) (lf 88521223381137) (lf 141300197728433) (lf 1108012517094375590)) (node (node (lf 92919001325701) (lf 105565330604086) (lf 92919001325701) (lf 92919001325701)) (lf 97318121824421) (lf 1794243) (lf 2007221)) (node (lf 99516071190675) (lf 106114751783081) (lf 1744981) (lf 3277079)) (node (lf 720660063086346376) (lf 68723570860085) (lf 123709890928797) (lf 3228009))) (node (node (node (lf 873787397950718084) (lf 12214255651) (lf 873787397950718084) (lf 873787397950718084)) (lf 417827) (lf 1613893) (lf 1941613)) (node (node (lf 9961593105863934074886) (lf 126456722931776) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1433763) (lf 15906480325) (lf 68726792364093)) (node (lf 7822122132367603810436) (lf 12282388627) (lf 47834259308566) (lf 3309863)) (node (lf 981886983818403986) (lf 103916399665309) (lf 6510338127) (lf 98965710602256))) (node (node (node (lf 11074183301) (lf 876579) (lf 11074183301) (lf 11074183301)) (lf 11342749829) (lf 14430101703) (lf 131407143362735)) (node (node (lf 1543675923) (lf 917571) (lf 1543675923) (lf 1543675923)) (lf 15906349229) (lf 16040714439) (lf 8255168575)) (node (lf 47830836371475) (lf 1499191) (lf 14832853147) (lf 3326271)) (node (lf 6936696433977169445004) (lf 1564735) (lf 53332555735073) (lf 100065759117336))) (node (node (node (lf 13356032135) (lf 126455112319016) (lf 13356032135) (lf 13356032135)) (lf 127005875314855) (lf 114362498449544) (lf 2007219)) (node (node (lf 29139004465171) (lf 138552827412566) (lf 29139004465171) (lf 29139004465171)) (lf 16040452263) (lf 14027432081) (lf 3318163)) (node (lf 819738705199775878) (lf 4094124083) (lf 53332555702301) (lf 3211601)) (node (lf 35736342749209) (lf 106115691405495) (lf 15906660517) (lf 98966515908636)))) (node (node (node (node (lf 286739) (lf 14227767326) (lf 286739) (lf 286739)) (lf 123705863938193) (lf 9445602264933595480224) (lf 7584145449)) (node (node (lf 10268844169) (lf 117659958689846) (lf 10268844169) (lf 10268844169)) (lf 92919873962120) (lf 5436448837) (lf 16577650871)) (node (lf 117110136283283) (lf 106114751733905) (lf 46734747664404) (lf 3244315)) (node (lf 87971199090824) (lf 68723839311925) (lf 139103053717709) (lf 3244399))) (node (node (node (lf 2483101701) (lf 548899) (lf 2483101701) (lf 2483101701)) (lf 1466531) (lf 1679557) (lf 16980484301)) (node (node (lf 1187857) (lf 138551351017536) (lf 1187857) (lf 1187857)) (lf 3288703013) (lf 8707854109071898083468) (lf 563017030879117372)) (node (lf 7822230220957885309060) (lf 32988906012708) (lf 999917328870719638) (lf 3244331)) (node (lf 33537319477269) (lf 106115557138589) (lf 52232909938719) (lf 116557896908816))) (node (node (node (lf 1105927) (lf 917539) (lf 1105927) (lf 1105927)) (lf 6641602578041397330052) (lf 14430036103) (lf 62129856946257)) (node (node (lf 10403094675) (lf 117661971955796) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 1712209) (lf 7382745150)) (node (lf 47832447049751) (lf 34088551759894) (lf 16846119067) (lf 3293509)) (node (lf 34636831121435) (lf 35738356211759) (lf 53332488618016) (lf 116558433779736))) (node (node (node (lf 22541666164743) (lf 138549740404776) (lf 22541666164743) (lf 22541666164743)) (lf 127005875298439) (lf 13960249480) (lf 2023603)) (node (node (lf 46731190542357) (lf 138553498501216) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715618958) (lf 1728595) (lf 3293449)) (node (lf 963870385950048390) (lf 12685107355) (lf 68725718556701) (lf 3277139)) (node (lf 53330676293663) (lf 35738356260913) (lf 129757540286628) (lf 13087506460)))) (node (node (node (node (lf 1204357) (lf 876574) (lf 1204357) (lf 1204357)) (lf 123708011454617) (lf 565315) (lf 893035)) (node (node (lf 9887797121270329483268) (lf 15772074038) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 368675) (lf 7315497029) (lf 8389615675)) (node (lf 99516071190661) (lf 3959857203) (lf 990909030104334484) (lf 3293473)) (node (lf 10404369013426501156891) (lf 68723570810925) (lf 9298167940976811278492) (lf 3252619))) (node (node (node (lf 4630683653) (lf 14227767331) (lf 4630683653) (lf 4630683653)) (lf 29139809902597) (lf 14295867589) (lf 1135037413930401964)) (node (node (lf 44533509398537) (lf 14362894422) (lf 44533509398537) (lf 44533509398537)) (lf 7315234853) (lf 7449747535) (lf 141304224653501)) (node (lf 47830433718291) (lf 103915996881045) (lf 9076798001593970114710) (lf 3309873)) (node (lf 3394345040695296950284) (lf 139101174472861) (lf 6375989279) (lf 9664593936))) (node (node (node (lf 2617434119) (lf 98967321215016) (lf 2617434119) (lf 2617434119)) (lf 56628540153895) (lf 127007486173319) (lf 1007699)) (node (node (lf 14161207443) (lf 15772319828) (lf 14161207443) (lf 14161207443)) (lf 4228243495) (lf 53331750395921) (lf 17248813248)) (node (lf 84023517546408279781031942) (lf 855784546461073558) (lf 68725987057755) (lf 3342663)) (node (lf 2287540397372235497486) (lf 4362592303) (lf 1153045214564942032) (lf 10201423896))) (node (node (node (lf 9740061023700435124228) (lf 13087703092) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1384489) (lf 745551) (lf 1859795)) (node (node (lf 29139004465157) (lf 138553901154406) (lf 29139004465157) (lf 29139004465157)) (lf 62126769446959) (lf 6107619411) (lf 3178773)) (node (lf 144128933447761928) (lf 12550824091) (lf 105181121531399715726917660) (lf 3293533)) (node (lf 35736342732817) (lf 35738289143840) (lf 1892455) (lf 126454307012636)))) (node (node (node (node (lf 1335431) (lf 11274616867) (lf 1335431) (lf 1335431)) (lf 1008911880453062800) (lf 1614019) (lf 1941739)) (node (node (lf 112710479093893) (lf 13087801408) (lf 112710479093893) (lf 112710479093893)) (lf 483363) (lf 14832771277) (lf 16980598971)) (node (lf 117108525670533) (lf 12282405043) (lf 1098999269653250196) (lf 3309861)) (node (lf 120409073868947) (lf 95509714816837451367415836) (lf 53332690034719) (lf 9663922192))) (node (node (node (lf 11074084997) (lf 15033172003) (lf 11074084997) (lf 11074084997)) (lf 95119098552453) (lf 1630279) (lf 7584210991)) (node (node (lf 7674638247921714299016) (lf 15436636262) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906250925) (lf 14027448519) (lf 9445872513900345000124)) (node (lf 30238247673863) (lf 1098981675319574676) (lf 8255152219) (lf 3309885)) (node (lf 121506840682651) (lf 139100905906333) (lf 123160269373646) (lf 10200834072))) (node (node (node (lf 11208302727) (lf 13087604776) (lf 11208302727) (lf 11208302727)) (lf 100617059377319) (lf 13356277897) (lf 2023669)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 15101206735) (lf 3227907)) (node (lf 118207768879239) (lf 1107989974220062870) (lf 53332555767885) (lf 3260747)) (node (lf 18144022470681) (lf 4228309039) (lf 1153045214564843680) (lf 10469228572))) (node (node (node (lf 10268778631) (lf 126455917625396) (lf 10268778631) (lf 10268778631)) (lf 3288670247) (lf 1679555) (lf 2072821)) (node (node (lf 83417800140907063963435012) (lf 16912449648) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737416572945) (lf 14698586323) (lf 3326229)) (node (lf 17593863929864) (lf 35738222026805) (lf 123709890977949) (lf 3318163)) (node (lf 53328528744465) (lf 106115691323553) (lf 61029808136231) (lf 286750))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24060f083d107ed 0x240e22085a10a45 0x2416449860d1131 0xd5e1ab866f06bd) (w 0xcee19d86670689 0xcea1afc31f06b5 0x1b32483c11d0486 0x242e1f089098d26)) (q (w 0x142a486c4f10a49 0x1b32487c6a90cae 0x198436049118cae 0x169429446c18d8a) (w 0x244e07a83308d8b 0xebc19f4915862a 0x246607a8178922f 0x17d248dc5ab1215))) (q (q (w 0x180a2f7c5ef0cc6 0x5e22fac66f0cf2 0x33c0d0491d8286 0xdbc0d4491f8372) (w 0xd2a490c1c9039a 0x249636689238cb2 0x145a493c65b0a49 0x146228bc51f0cca)) (q (w 0xc541a5451f8ce6 0x1432495c14f1253 0x53c293492d89e2 0x24c62da8524925f) (w 0x14d2499c4f1029e 0x111c297c52f0cda 0x10cc28d45358b7a 0xcc249bc123126b)))) (q (q (q (w 0x4f4362493981da 0x24ee33486ba8d8b 0x1d6a49ec11b0a31 0x85c409493f8f36) (w 0x148a4a1c18d1283 0x250c452494589e2 0x250c10b88089287 0x99c3034943831a)) (q (w 0x221c4a3c44d0d16 0x2526451885b114e 0x14ca4a5c44d0c0d 0x1a4c364494d889a) (w 0x254632b86c8929f 0x10b428a49538a46 0x255e34986ca92ab 0x14ba49ec6891279))) (q (q (w 0xf4c3664959889e 0x1f7a4aec69312b7 0x1c0c0a9495f8412 0x1f9c08d87f092c3) (w 0x2596337833e92c7 0xcca4b3c30b0555 0x10b428b4969862a 0x25b61e983f892d7)) (q (w 0x21e2373c6e70e11 0x2362384c6830d02 0x1d824b7c8830236 0xa8423d87330efe) (w 0x25ce132835c92e3 0x43c4bac323067d 0x25e6227802692ef 0x25ee34183b10d7d))))) (q (q (q (q (w 0x6d42a9837d0d7d 0x1bac39a41b5836e 0x199429941b78542 0x25f627e85188e6b) (w 0x1afa4bfc26506ad 0x148a4c0c3bd0d06 0x1a7c1554983887e 0x261e2d185cc930b)) (q (w 0x21e2382c7970e09 0x258e4b18113022a 0x26262c986810a31 0x262e235849d08d9) (w 0xaaa385c6eb0e15 0x199435f498d8576 0x26462a585be931f 0xcfa4c9c327004d))) (q (q (w 0x97c1ab4995877a 0x21f410b8872932f 0x25e621089789333 0x266e46882171141) (w 0x267646e82171145 0x204a2eac5d50d7d 0x8b4147499f8416 0x13c428749a18456)) (q (w 0x26962dd89589347 0xd724d3c6990d99 0x1b324d4c66d0cf6 0x1a742a849ab8cb2) (w 0x26be32d850e935b 0xa42399c7330541 0x16344c049b184d2 0x26d630687da9367)))) (q (q (q (w 0x1a34228899306b9 0x18e4367499384ce 0x26e64888524936f 0x2036400880d004d) (w 0x26ee408815f02b6 0x20a44dec68f06b9 0x26524dfc22d045e 0x104a4e0c31f0d06)) (q (w 0xd3a4e1c209076e 0xf4c1fb49c587a6 0x272618a8330938f 0x25aa4e5c5690d59) (w 0x23c0c349cd8b22 0x274634986ac939f 0x274e267806b08dd 0x256a4eac6930d55))) (q (q (w 0xf4c1a449d78b32 0x276e088818e93b3 0x148a4eec4310be1 0x196c19849df8b46) (w 0x278e0f787bc93c3 0x191423d893f0f19 0x27961ec83f88f1b 0x1cbc4f3c7970dbd)) (q (w 0xb1431b49e98026 0xa4a4f5c5eb0be2 0x27b631b82bf058a 0x27be1d483bb0555) (w 0x11ec00989e70eb9 0x27c618a832e93cf 0x17aa4f9c7970eb9 0x18bc2f649f58c5e)))))) (q (q (q (q (q (w 0xca434f867c93ef 0x27e618a83488653 0xeae1d583bf0555 0x3721dfc6eb0dd1) (w 0x21423746e98646 0x25d608589748dd7 0x27ee1e386910d99 0x27024fec3250555)) (q (w 0x1a4c35449c1823a 0x28061e989f893ff 0x280e2b180fb0a19 0x1f9a502c4d90b99) (w 0x133c2e74a0781de 0x282e32b850c9413 0x1b7e37086df0025 0x1b8617282df0815))) (q (q (w 0x2836199865b0a19 0x283e17282df081d 0x2042508c07502f9 0x5e2509c5a30b56) (w 0x125c3544a158262 0x9ac4fe835a942f 0x37c28849fd845a 0x286e18f833c9433)) (q (w 0x27f419283750cf9 0x2876135822d0556 0x25a250fc2630555 0x27a41504a2181ea) (w 0x288e1248a1a93d3 0xa82512c6590661 0x195c354472f8e5e 0x1d7423d4a278a1a)))) (q (q (q (w 0x28a61d082aa8ebb 0xe9e1dc83a70555 0x142c515c6570d59 0xca62828328945b) (w 0xcca517c5630a21 0x4ec48c4a3181ea 0x281e07a8a069467 0xd0a4adc65912b5)) (q (w 0x18c42f64a358626 0x28e6213850e946f 0x1faa51dc13b069d 0x4a51ec20103ea) (w 0x28ea36cc6db0db2 0x158c49646db87c2 0x28fe2b1850c9477 0x172a520c4f113bd))) (q (q (w 0x4c42944a438ac6 0x88c1138a30948b 0x292609f817c948f 0x172a525c32506f5) (w 0x4f44034a4d8b46 0x294618a834c949f 0x294e293865b0699 0x206a52ac43d0be1)) (q (w 0x3c40bf4a5787c2 0x296e2cc853094b3 0xcc452ec6590d59 0x1c363cc870c94bf) (w 0x2986098831306b5 0x218a531c43d0a2d 0xc9c33e4a658b46 0x99c42d4a678a02))))) (q (q (q (q (w 0x1a4c3574a69910e 0x28ee07d8a3a8d5f 0xcc2535c5930a31 0xf444fc4a6d81f6) (w 0x1dfc3b484dc94df 0x29c60f185ca8ed3 0x1aaa539c4fd0a61 0x1df253ac62b072e)) (q (w 0xf0a3bec47b127e 0x24c0c743c386de 0x28a61d68a28927f 0x29de2f884a70bd9) (w 0xfea53cc4fd0a35 0x1b3253dc39303e6 0x1ab253ec5b507b2 0x5a253fc3990ade))) (q (q (w 0x1fa2540c023003e 0x15bc4964a8381de 0x201a543c0ef150b 0x19e42f94a898b6a) (w 0x19d415d833c9517 0x1ea2546c2bf0d7a 0x15bc2864a8f83ca 0x2a4e31d86c89523)) (q (w 0x2a5600b801502d1 0x14b254bc5bd0a59 0x14ca54cc5030b76 0x1a3c0b18a9b8a0a) (w 0x2a7e09e880e953b 0xe8e1d183b30555 0xd721d9c4270be5 0x192a550c06500ce)))) (q (q (q (w 0x190c4b84aa3898e 0x17943014aa58c82 0x2aa61728272954f 0x2aa2555c05f0319) (w 0x14cc1ae835b1542 0xfc1a04aa182c2 0x242a554c117031e 0xfa41d14aad8b6a)) (q (w 0x1782557c4110826 0x26fa558c58909ca 0x2a865508ab382c2 0x182a55ac08913b5) (w 0x2ae631c8ab7887e 0x2aee47385b51039 0x62255ec13106b9 0xcfa55fc18d007a))) (q (q (w 0x154c06f86bf0cea 0xd62560c50b0a1e 0x16340934ac384d6 0x7436886bf0b0a) (w 0xf9c1554ac5802a 0xf401f833a958f 0x2b2e31c86009593 0x237a04ac09508d9)) (q (w 0x26ca566c8d309e2 0xb844c64acf8da2 0x2b460308606931b 0xcfc1a283211319) (w 0x46c28d43458826 0x198c33c833c95a7 0x198c33c834095ab 0x2b66345860a95af))))))) (q (q (q (q (q (q (w 0x2b4a56dc2e30821 0x178256ec68909fa 0xefc0094adf8942 0x2b862dd852e877f) (w 0x1794571c68b0c0d 0x2b9e137835c95cb 0x2ba644c814f1035 0x2bae343824d0681)) (q (w 0xd72576c2e706b1 0xb9618f835f05ca 0xd7a561c68d1585 0x11442364aef8d1a) (w 0x5c00a816e95e3 0x2bd616f835695e7 0x29f257bc0430399 0x10c428d4af98d26))) (q (q (w 0x5b400e816a95f7 0x5b61a38ab282d7 0xaaa559c5850a31 0x2b2a57ec3b5074a) (w 0x3ec5484acb887e 0xfa457a841095ff 0x2c06020851a95eb 0x1d32581c43f08cd)) (q (w 0x27ce215847b13e6 0x2c1635d86710be5 0xd1433a861f0d79 0xd161d8840d067e) (w 0x2c1e3fd8a9111fd 0x2c2618f832302dd 0x1a82585c5b51211 0x188432446258c4a)))) (q (q (q (w 0x116e210845a8c93 0x9d2138c22d04e1 0x8b41394275845a 0x192e310864a84e7) (w 0x93a31bc61f0c6d 0x8ac4c6424f8456 0x26363108aa28d43 0x18b248bc113122d)) (q (w 0x89412e462d8c2e 0x13ee20d84fa84bb 0x1112215c4170855 0x186432244458832) (w 0x178e30d85e28c8b 0x26c211dc2230475 0x19fc4fb49b18102 0x277634289dc93ef))) (q (q (w 0x295251bc67f146d 0x1a245694a558d0a 0x2b4e33f8b049547 0x27f2546c3bb1519) (w 0x187c4f649fd8d1a 0x264e21089928c3f 0x2a924f6c56914e1 0x1a3450e4aa58c32)) (q (w 0x2a861a38aa0943b 0x4a560c6831581 0x1b7400946e58dca 0x4e37180128dbb) (w 0xa82371c72b0541 0x1cc4150472b8e5a 0x1cb63ac847a8543 0x11ea398c75b08f5))))) (q (q (q (q (w 0x1d8423d47598ebe 0x11ee3b1847a8eb7 0x13ea3afc76d09f5 0x1dac27d47618ede) (w 0x1d8e3c285e289f7 0x1d022f1c7830bc5 0x1e6438047418f32 0x1c863cc87208e03)) (q (w 0x1b8a3b5c7990ef5 0x1e6439646e38f32 0x13ee3cc84fa8e5b 0x1c6a2f1c7990bc5) (w 0x1e6c36e471b8f36 0x1cae3cd872a8dbb 0x1be2398c79b0e61 0x1e5c38e46f98f2e))) (q (q (w 0x1c963cb87248e3b 0x1d4a3a6c7970e99 0x1e5c3c347538f2e 0x1d7e3cb875e8edb) (w 0xa82009c7910025 0x1e443ac42a18f22 0x1bbe3bf86ee8eb3 0x1bf237ac77f0de9)) (q (w 0x1dfc38946fd8efe 0x1c5e3bf87168e27 0x1d523a7c77f0e9d 0x1dfc3bb47558efe) (w 0x1b963bf86e48edf 0x1d1a3adc77f0eb5 0x1d2439447478e92 0x1bfe3a486fe8e53)))) (q (q (q (w 0x9a241c483004d 0x107c01344238846 0x1d264188026883f 0x9a3bbc8c5004d) (w 0x10840134415882a 0x109621280268843 0x9a23fc47f004d 0x217c0134487890e)) (q (w 0x1dfe45980268ef7 0x9a3c1c89f004d 0x23240134785919a 0x1e4645b80268f0f) (w 0x9a3cbc88b004d 0x1f340134799917e 0x1f3645d80268f37 0x9a418c877004d))) (q (q (w 0x1fbc01347ad8f5a 0x96012848a804f 0x122a3f7c8350915 0x84245401b8036) (w 0x122e42687ee8043 0x1dda3a4c2210e91 0x20cc20a47779096 0x10961188424882b)) (q (w 0x178a3b1c2290ec5 0x20843bd45e38452 0x1dfe41c877e8ef7 0x1e123c1c82d0f05) (w 0x21443c3478590aa 0x1e4641e87908f0f 0x1e623cbc8290f2d 0x1f043cd4799908a)))))) (q (q (q (q (q (w 0x1f3642087cc8f37 0x1eb23f7c8251061 0x1f8c01347a38f46 0x1eb63418a8c804f) (w 0x2a82418c9fd06ad 0x5643c148358d1e 0x189c2f9484d82ba 0x146c2a986770d62)) (q (w 0x24aa42fc6850a2e 0x10cc211487787a2 0x161428c85170a02 0xe3c3fe488b8d02) (w 0xc5c4f4489f871a 0xcc411b88b38632 0x10c423748b7866a 0x5740ac841e9177))) (q (q (w 0xf440a7834a917f 0x23263468606918b 0xf8449548cd84ce 0x91419183409257) (w 0x27f61ec83f693d3 0x10842354a8d871a 0x2a860ac815d117e 0xc7c582c2430681)) (q (w 0x108a587c683161b 0x107a588c9a904ca 0x5643f74b138a02 0x99c3014b1582ba) (w 0xc241868ac6962f 0x1042186c413081a 0x2bf4184841187d2 0x11c19e4ac7861a)))) (q (q (q (w 0x13d427989e69633 0x158c077851093cf 0x26be4d783309637 0x1b0435f82bf1309) (w 0x2c7609a86de930b 0x11ea4d3c59d134d 0x14ca58fc4d109aa 0x167c2e54b218ce6)) (q (w 0xf8409d89248b3f 0x55c00987069647 0x2c9e18e834a964b 0x37c2874b29826a) (w 0x28560ee8a149657 0x172a596c5550a15 0x2cc62aa8b2f8b3a 0x5e2599c5550b3d))) (q (q (w 0xd2a59ac0e50266 0x4ec0bc4b378cb6 0x2cee34f86be9673 0xe7e1cf82a10e79) (w 0x2cba37dc0130df5 0x48428c4b2f8ab2 0xf842d586ce967b 0x43c0918414967f)) (q (w 0x2d0e22584669683 0x14625a2c58f12a9 0x943c14b478246 0xd225a4c01b0042) (w 0x9541a64b4b8cb2 0x2d3626a85ce84ab 0x5f25a7c3dd0d99 0x2c725a8c06f0272))))) (q (q (q (q (w 0x8343cf4b1d827e 0x2d5609d834a96a7 0x185c30e86ab11f9 0xe6e39c839a96af) (w 0x1aa25acc0df0a31 0xc6c32e4b5b8c3a 0x2d7e34b86ac96bb 0x1b2a49bc689126d)) (q (w 0x142a5b0c2d105aa 0x1b3a5b1c41b082e 0x2d825b2c2d105aa 0x2d2e16882cf1696) (w 0x137626e872d0ec9 0x1d96345844d0a59 0x1e125b3c31f067d 0xd3a5b4c16502c6))) (q (q (w 0x2d6a5b5c2d1059e 0xac43584b5b8c2e 0x2dbe1c18b5e96db 0x5fa081c6fb0205) (w 0x2d9a37dc07301e6 0x2b8a5b8c6830762 0xec450d4ae3889a 0x19d435f4b738d06)) (q (w 0x2dd634183b10686 0x2dde30e86190d91 0xf345bcc69b0d99 0x2df634488da96f7) (w 0xfda5bfc44d0c01 0x2e0635f83c706fa 0x169c2e684b70d91 0x2e161e683f69707)))) (q (q (q (w 0x2e1e34484fd1679 0xfda5c4c04b083d 0x29221e5c3830796 0x16ac2e54a4980de) (w 0x2db61598b6c9717 0xd325c6c4fd1299 0x1a0c5be4b8f84f6 0x2e4606f81ca96fb)) (q (w 0x2e225c9c3c70d99 0x22ac5a44b898456 0x2d2633d85309157 0x1b2a1eac3d507f1) (w 0x12942cb4b958d36 0x942104b978a36 0x123c249890e9733 0x1d6c3c5862c9737))) (q (q (w 0x2e7e3ca8644973b 0x1cca5c2c3831709 0x1e425d0c2f305f2 0x238c012801b0042) (w 0x2e961be89d09747 0x2e9e344810f15f5 0x1a3c22781650a65 0x2eae279850a9753)) (q (w 0xd2a5d6c6f3014d 0x4845b3495b92b6 0x1d925d7c689075e 0x18e4364476589fa) (w 0x2ece226846c9763 0x2d4459a86fb0dbd 0x15a41c986ac96a3 0x169c2ce875a976b)))))))) (q (q (q (q (q (q (q (w 0x169c2ce875c976f 0x2cb62798b2c9773 0x172a59cc0ef1671 0x15a42e54bbb8ac2) (w 0x8bc115833c977b 0x14dc33b8606977f 0x111c2278b989783 0x9401087869733)) (q (w 0x43c2104bc391f6 0x2f1e27e8936978b 0x11b25e4c44d0a5d 0x1384236407b80f6) (w 0x180417382709797 0x130423642718c0e 0x11b40208464979b 0x2f46087851a979f))) (q (q (w 0xcfa5e9c37d0d61 0x1742334b199632 0x113c0b2852e97ab 0x2f66282842297af) (w 0x2f6e09083a7067d 0x192a5eec13b1021 0xbd41ea4bdf8986 0xf560778a9085eb)) (q (w 0xd2a5f0cb631161 0x1e2a5f1c13b07a2 0x2f96316842b0e9e 0x2f9e28682b9006e) (w 0xd225f4c06b0519 0x2fae1e7825984b2 0x1b9458e825b0699 0x17325f6c7330e5e)))) (q (q (q (w 0x97c1ac4bef8b52 0x2fce1c786aa97e3 0x177a5fac7890c59 0x2bcc0964bf789be) (w 0x22408b818e97f3 0xd16341834497f7 0x145a2eac5d10ba9 0x2be44014bfd8b0a)) (q (w 0x2b9e3468ae697ff 0x2b42600c6270bdd 0x17c0c54ad180be 0x16ac4f64c0386ba) (w 0x3016041818e93db 0x301e0b089a90a65 0x63a604c07f0845 0x17c2605c18900ba))) (q (q (w 0x1d2c2154c0d95ae 0x18c4361474b8db2 0x7bc2d285cc981f 0x304e2f285ec9823) (w 0x145a576c2eb15d9 0x18c3bd4c158862 0x305e1ad8359019a 0x145260cc63d0d91)) (q (w 0x10c428a4c1b89fa 0x286c1f386a0983b 0x30862c286c0983f 0x2b1a53fc69314fd) (w 0x4745754ac78432 0x155c2cd85ca9847 0xe445b683fa984b 0x137c5ea853496db))))) (q (q (q (q (w 0x15ec28985830042 0x15042864513889e 0x89c1a44bd58a76 0x50c2934c27844a) (w 0x1ccc38981989853 0xfe405882fb03ae 0x8440be87ab113a 0x1fb441781dd041e)) (q (w 0x106c20c8c2885f7 0x106c07a850e9857 0x4ec4054c2d882e 0x30c634988ca985f) (w 0x30d62ed8c338da2 0xd2a61bc5ab03b1 0x1a4c32e4c3987a6 0x145402485189877))) (q (q (w 0x30fe1c989d0987b 0x15845b14c418ade 0x311607681789887 0xc5461d4c4783ea) (w 0x312e10081789893 0xfe2626c1e91015 0x33c20a4c4f87a2 0x314e57c880a98a3)) (q (w 0x22d262ac56f16c5 0x2d641984c5793be 0x4646284b59862a 0x280c5ac88b098a3) (w 0x106c1be83b70fda 0x3166628851896b3 0x1eac62dc1ed1409 0x202c20a80990b56)))) (q (q (q (w 0x37c104819b039a 0x22c4501850f0fda 0x106c5ac88c718b2 0x232c2a3854d082e) (w 0xc8c126841496b3 0x105262ec33f0676 0xec462e8107022e 0x19fc4658b5910ea)) (q (w 0x106c61d4b599196 0x317618a8c3b883a 0x1a2462fcc431161 0x22c2630cc5d10ea) (w 0x2d646308c4318b2 0x29c25acc54d0a8e 0x30d432e4c638b4a 0xc5461ac41d0836))) (q (q (w 0x151c5ac88b9042e 0x176a632c8890a96 0x319e10b85470a96 0xc4c48b8c550fd9) (w 0x1a4c20e841b0cba 0x232c343893d1162 0x319443a8c670da2 0x151c2a68b591172)) (q (w 0x2a2c1a14b599112 0x10c02286870c6e 0x2b3c20a81cd013a 0x1fb40cd83af0422) (w 0x106c28780df01de 0x151c2a78481082e 0x2a2e61588b4813b 0x22c45a086890a31)))))) (q (q (q (q (q (w 0x2762a3854d013a 0x145406780490249 0x2b3e2a3854d0a32 0x202c3f6813b1889) (w 0xc5461a81dd0422 0x298e08f8a6298cb 0x152c04e8c6510e9 0x2d643e588890a8e)) (q (w 0x30ee61d88ca813b 0x30da632c61310b9 0x644405813b07c2 0x27445c8c4d1112) (w 0x232a04ecb590f96 0xc6c1cf4b598cfe 0x81c3e58c2d17c6 0xdf43d58099039a))) (q (q (w 0xfdc15882f70606 0x10541e881ef07f2 0x37c3f6819b1016 0x22c45f0850f0ac6) (w 0x105c460882f0836 0x47c5674c678a8e 0x33c5a08c51082a 0x151c2a68c670a32)) (q (w 0xe343f64acf96b2 0x21d408f83150662 0x37c0678b41082a 0x319e1be89c696b3) (w 0x231a5accb590a31 0x319c35f4acf959e 0x4ec08b87ca98d3 0x29c43a81d70686)))) (q (q (q (w 0x1054379838d048e 0x67c39587ed1016 0x11d41b18377033a 0x64400688c1105e) (w 0x3641228342833b 0xe340d08875019e 0x176410787ed0356 0x21740ce87ab09d6)) (q (w 0xac418082f70606 0x319c1e983f907ee 0x22e446385470a96 0x13ac2ec419d959e) (w 0x7740f587ab033f 0x31ae2a3854b1016 0x31662a3854d18b1 0x2b3c45c8c6b0339))) (q (q (w 0x2b3e1e8880a833b 0x4c42984c6b87ee 0xf44462834b116a 0xc5444e854d1016) (w 0x1a0c43a88890a96 0x2224465819d0cbe 0x22220cec09d113a 0x31be0ce8c6d98ba)) (q (w 0x31be637868710e9 0xe4439580b11759 0xf2c5b5817d03ae 0x20bc23a83f907ee) (w 0x79c1e8800d1182 0x106449740b18276 0x1b542ed41d78836 0x152c62a87ed0416))))) (q (q (q (q (w 0x1fb21e5c6a30a8e 0x22c2497c20b1882 0x202a1e5cc590796 0x1f2c058c1910162) (w 0x222463783cb175b 0xf2e04e889d033a 0x4c440583d11251 0x24f432f88750a62)) (q (w 0x151c2a5854d18b2 0x75e0eb880a98ab 0x1f2c62a8c59916a 0x22e462188b10162) (w 0x27444e819d0796 0x1a045ac409d9112 0xf2e122833a833b 0x2d6620d841913bd))) (q (q (w 0x1cac0dd83810fd9 0x23437980bf0182 0x133c05987ab014e 0x230441784750b9a) (w 0xfdc15882f1001a 0x6440ed82d3014a 0x2360f783d107f2 0x1cac18d827f0691)) (q (w 0x217417f80a70de6 0x76c15882d3011a 0x20bc23a83f707f2 0xf440c8800d1182) (w 0x202c046c5ab03de 0x1cba052c89d1172 0x24a41bf81550e0a 0x4400688c1105e)))) (q (q (q (w 0x106c1b48b5c801b 0x29444440a7883a 0x6ee62e88ca814b 0x146413fc8750d02) (w 0xb4e27e8c51127a 0x6c1c0c09f1241 0x1bce46184150346 0x1762490c20b0345)) (q (w 0x1bca5aec5bd09be 0x2d7420a81a30222 0x2dfe3458b7e8de7 0x18e445e8c558bca) (w 0x21742cc86cf0c22 0x139404985d907a6 0x33c0698025030e 0x1bce4618b5d0de6))) (q (q (w 0x22f2637c67f0ba9 0x31ce4638c718c1a 0x31bc2988c758d16 0xdbc1bc892f1196) (w 0x24840d280db01a6 0xb4c45886f30416 0x2224052889d18b2 0x6c20a40db813a)) (q (w 0x30fc3f642d3804a 0x154c2c285871196 0x29644e80a501b6 0x1bce458855316c5) (w 0x27a2052c0db014a 0xebc0d340db8d0e 0x2e2c45c492f86de 0x154c0c481dd042e))))))) (q (q (q (q (q (q (w 0x63a4f4c0d31016 0x8240d14c3f8112 0x30fe20a8c3f18df 0x2943798c5113d2) (w 0x1a2c29949e9813a 0x11342f2827098ef 0x217430888bd0d16 0x217e218885e98f3)) (q (w 0x31ba63dc3b70d81 0x31f60c5818f01a6 0x217463fc0930315 0x31466288c149903) (w 0x2f8263ec09318f9 0x22e43f68c838ac6 0x321645882170412 0x30fe0c480d3187d))) (q (q (w 0x2532643c5271169 0xedc35f494d8d16 0x322e63c88b49913 0x27a46288c85187d) (w 0x22c459580a5013a 0x27a420b841b18a2 0x127426082d2814b 0x85c2f085db0a2e)) (q (w 0x30ac64549e99186 0x222405287cb048a 0x24bc1e58c78987f 0x3641a0492f813a) (w 0x2a2c61f8687125e 0x24be44480a50f96 0x37c5a0850f1161 0x24be20b841b125e)))) (q (q (q (w 0x30fe34085930d85 0xdbc0d380cf0a31 0x22c427e86850d7e 0x314661588b5185a) (w 0x107420d86910cb9 0x322e38e823a98f3 0x25c4fc86f104f6 0x173c1ca80b50d8e)) (q (w 0x5fc19881b50b96 0x22e40fa89690cba 0x106c62885530b0a 0x644238841d000e) (w 0x1a1463c87ed01da 0x1e18a8c2d1162 0x4c404bc94d18e1 0x231c45c81f502f2))) (q (q (w 0x1fb407680070da2 0x22d461688b109fa 0x47c20a40079856 0x1c2c98519019e) (w 0x30b445884fd0d0a 0xcc2003cc2b116a 0x1c61d40b58732 0x2744978875062a)) (q (w 0x1e44480a50f96 0x2eb20dacc010d61 0x1c44e88cb014a 0x33c4ca46c79112) (w 0x143a378c68301b2 0x1a2c638492f81de 0xfdc1be833e932b 0x1a0c44483d3113a))))) (q (q (q (q (w 0x30063e5889d03e6 0x17ba61dc5e513b9 0x30043f64c518862 0x1b1c00380a50de2) (w 0x202a06cc0d9019e 0x2f8e18a86f197c6 0x21d2600c6811565 0x2943e580d917c6)) (q (w 0x366003889d1112 0x161461e84fd1515 0x6a25f1c4150d02 0x1fb41de833f0642) (w 0x1a0c28780df01de 0x105c20d8c2d10ea 0x2745f187cb1162 0x1b1c44480a50f96))) (q (q (w 0xac41cf4be381b2 0xfe41fb8b4b014e 0x30b458d83d318e3 0x1a8c20b88c1105e) (w 0x31e63e5889d0402 0x13f43f685930339 0xcfa0cecb59116a 0xe3449c4c8d9682)) (q (w 0xdbc6468875062a 0x2740d581a706ee 0x22c434087cb113a 0x3645f188b918f2) (w 0x1b1c44480a5000e 0x22e463c88b1033a 0x1c44e86c717c6 0x177a003c889014a)))) (q (q (q (w 0x1314299409d89c6 0xc545aa40a58a62 0x1464252851a81b3 0xdde5cb8518833b) (w 0x2572363c2f10525 0xc5432e4b558b32 0x2f8e1f080d8972f 0x1942984c799016)) (q (w 0x16340d14c8d8a5a 0x7bc1fc4c8f803a 0x13243254c9187a2 0x324e303860104da) (w 0x257264ac4c10041 0x37c1984c978b46 0x2bee3428afa9933 0x172c64dc5ab1015))) (q (q (w 0x327627e85190aa6 0x1a046468b551195 0x80427e8c9d0cbe 0x2d163408b44993f) (w 0xf844054ca189fa 0x329621684649947 0x328c40581e9186d 0x30de3e588890322)) (q (w 0x69e34f854f034d 0x22243e58c2f186d 0xe7c046800c985f 0x2d2c05382b10ac6) (w 0x20bc1fc83f716c6 0x361e981711182 0x236340811514d5 0xe3443a811b1939)))))) (q (q (q (q (q (w 0x1fb445883d307ee 0x22c427e8681011a 0x3635188b5001a 0x1b5a535c4fd0119) (w 0x61a61bc5c307da 0x327620b841b1656 0x1fc297854b18de 0x328e0af801d089e)) (q (w 0x14bc653c54b0345 0x29ac654c01d089e 0x22740af8ca31162 0x107420d8b969947) (w 0x6242a38c6e9957 0x31be27e811b127a 0x1a4c655887518be 0x30dc44e8ca31196))) (q (q (w 0x30de45a815f003a 0x13f40af808d1951 0x2d6461b8c2e98bf 0x262a617c889000e) (w 0x317c4654c37889e 0x31bc43a8cab0d26 0x61a62fc15f003a 0x321406f8c6f80fe)) (q (w 0x106c62f88b10a1e 0x8262fc15f082e 0x24f422a819d0a8e 0x21d4297811b0d12) (w 0x1a4c4ae8cab0b32 0x67627e815f1186 0x3453581fb0fd9 0x2274290819d1196)))) (q (q (q (w 0x6f40c4400d98be 0x106c20b850f01be 0x1a444eb8c8c833b 0x115633f86bf0cd2) (w 0x67422a8673131d 0x2d8c2a9800702be 0x158c3f68889113a 0x22c462188cb16c6)) (q (w 0x22240038c5f001a 0x310c465400d985e 0x11565ac88b4833b 0x306c45a400d801a) (w 0x31342e585531856 0x172a4aec7cb0862 0x1a2413f498f83d2 0x9fc64d895c84ff))) (q (q (w 0x30b4560887484ff 0x232c20b841b076e 0x2c6c3f6495d9886 0x2576458841712ba) (w 0x25724ebcc2d10e9 0x22c213fc7cb04fe 0x2576340868313ae 0x232a4ebcc5d10e9)) (q (w 0x327a5b1c95d18c2 0x1a4c5da87ed0242 0x30ac45a8c431162 0x9fc44e8c5d10ea) (w 0x30bc00687cb000e 0x6a25dac8cb1112 0x153e00e869f0a9e 0x7435f85470345))))) (q (q (q (q (w 0x2ed42a7820118ce 0x1f2c13f889d16c6 0x1c4448c2f001a 0x21d4379898098bb) (w 0x31a262fc8b1185a 0x153c62e8c5f0b26 0x9fc44e8b630402 0x30bc00687cb000e)) (q (w 0x11aa006cbb51112 0x75c444427f88a2 0x85c36885da96c7 0x176c2538c94976b) (w 0x1afa617c6bb0bc2 0x30b44584c5d8ce6 0x26cc35f88750d02 0x1f2c2c683b70a9e))) (q (q (w 0x257435f454f8da2 0x69c36881a106de 0x151c64741a7803a 0x69e3e5854f034e) (w 0x32322a7c01d0345 0x153400e8ca718ea 0x20bc638454f8a9e 0x256a4d9c3d31182)) (q (w 0x26cc0f381730b72 0x143c2bb87710ed6 0x11d42838c2d17c2 0x11e423884170836) (w 0x2654646447187a6 0x231c23888b109fa 0x1f2c0d588b50d46 0x22d42a781a7113a)))) (q (q (q (w 0x1c00688b916c6 0xf440ec44719112 0x1664405813b03ce 0x1f2c0d3889d08e2) (w 0x22e444480070322 0x2b7c3604191801a 0x14cc0308c9c834f 0x18bc361865f0cca)) (q (w 0xdbc1bc88b102be 0x6a4010858d14d6 0x152c2de8ca71242 0x57c4ac801d1186) (w 0x1c5b188b50322 0x26920c8c00d1172 0x314c46541a982be 0xde606f8afa83b3))) (q (q (w 0x2eb40d481d91169 0x2d5429741a99196 0x68a0ecc15f089e 0x37c4d188b1022a) (w 0x740ec88b5082e 0x1fc0c780b10f96 0x232c05887cb1242 0x22e40c881a9003a)) (q (w 0x2c64448007001a 0x316205ac3150169 0x85c03f818d02be 0x5e40ef880a8353) (w 0x30720ecc13101de 0x329c2a38c8d0cbe 0x22c40b581a309fa 0x6a43e5801d03b2))))))))) (q (q (q (q (q (q (q (q (w 0x3445c80b1113a 0x7663f68889000e 0x7640d189a51515 0x22740d487cb003a) (w 0x1c00688b90162 0x166448541d99112 0x30ac45a844f0a5e 0x11c60d487cb1016)) (q (w 0x21d223ac4e50bb1 0x153e2c38b8718f2 0x1dae272842f08cd 0x142c2a98b5d0042) (w 0x22c420b841b1186 0x255a2a7c2110a9e 0x22f41f089218c76 0x152c646868b118e))) (q (q (w 0x202c0b5854f0a9a 0x17403281a90f96 0x2c444e81d908e2 0x3445c81911196) (w 0x2f82003c0071112 0xf2a006c5530b0e 0xebc0e540b1875e 0x79c1fb416b8422)) (q (w 0x1fb20d4c3d10323 0x37c077887502d6 0x2f842878c2d0aa6 0x5ae45884170836) (w 0x30520ecc0df1345 0x153e45884718236 0xbd41e880a705f5 0x202c3d5813b0352)))) (q (q (q (w 0x227407787ed041e 0x230420d816b0a1e 0x1c23c84170022 0x4628381dd1112) (w 0x41c191850501b9 0x269401040a782b6 0xbc44f242fb8a6a 0x230c01082d288f3)) (q (w 0x113c3b582fa85a7 0x316417dc07f02be 0xb2431b476b9186 0x11ba4cac5ef12b7) (w 0x15f42a849a589be 0x1342f889950ce2 0x16ec20a8117049a 0x1a1c00380a70a06))) (q (q (w 0x22243b589a505a6 0x2a2e1228c64932b 0x265422d85e50be2 0x1dac4d2868708d6) (w 0x11ba4cac889118e 0x26564ca89a589ca 0x41c1918a8b0681 0x1a1c4ca8435082a)) (q (w 0x1dae44488c70ed6 0x31924cac50115f5 0x1dae463876b0126 0x1fb40d4837d0395) (w 0x143c0b580ef113a 0x1c20b841b0022 0x202c37985071112 0x17942f840118a0e))))) (q (q (q (q (w 0x1dac00887ca82d7 0x4620b841b1656 0x144e27e85130a29 0x2d042898c291169) (w 0x144e20d88c30832 0x2ff42c1867713d5 0x10c4289851715f6 0x1dac3e580111162)) (q (w 0x4644488c30d0e 0x2caa289c5bb1359 0x1bce45884170836 0x1eac1818acf07e9) (w 0x16ec2de82d28ed7 0x166429188b5135b 0x10643b584eb0bb2 0xf4c1fa4a8b8836))) (q (q (w 0x2a2c04d876a959f 0x82c0e481cb06fa 0x143c2a980fb0fda 0x106c61687cb17c2) (w 0x22c443a8007082e 0x231c44480110de6 0x72c1db81ba95bf 0x443798875000e)) (q (w 0x3456f889d1112 0x106c07d850e801b 0x84400641bb882e 0x2b7c44e81bb0fda) (w 0x3600888751162 0x3644658a6b0f95 0x22d440583e10d26 0x30d42cc8cab0a46)))) (q (q (q (w 0x161c18a841b0832 0xdf42548a8a81b3 0x45428b81cb0392 0x36444e8587000e) (w 0x4443a8889001a 0x1bcc37887ca8de7 0x3406c889d062a 0x36600888751112)) (q (w 0x22744058303189d 0x77410782110f56 0x366463888901b2 0x13fc10b8c2f13d1) (w 0x3b428b8ab30f96 0x1afc1be833101be 0x230c34988cb0d02 0x202a378c691062a))) (q (q (w 0x1bce44e838d1202 0x1bca378ccab0de2 0x1fb400686f11866 0x4443a8cab01b2) (w 0x161461840d99112 0x22240068cab01b2 0x1082006c01110ea 0x24c2364011991a)) (q (w 0x1bc633986ba81b3 0x1a0424e84a10a2a 0x1bce18a8c38893b 0xaec51b49018286) (w 0x27a61c7832e8577 0x30a535c5051299 0xc5449c40c38136 0x1cee37c873a9517)))))) (q (q (q (q (q (w 0x2bea0e3c099038d 0x17942f54adf89fa 0x5fc4e985ce9683 0x37c2a98c4d13a7) (w 0x10c427e8afb0a2a 0x30ac45888b50d0a 0x3445c88891886 0x13f42c9851496ab)) (q (w 0x2d54465895d0862 0x2eb64448c2b116a 0x2f8428785531721 0x1fb41db8bad1162) (w 0x77410081f5113a 0x232c00384170836 0x2e4600688b916aa 0x21743d5813b1421))) (q (q (w 0x2eb61e5820d1016 0x72c5d689b31139 0x21d406f87ed077a 0x30b42878b1b0aa6) (w 0x105c20d88b117c2 0x22e45aa88cb000e 0x26ce5c88889001a 0x145406f855313a5)) (q (w 0x26cc21884fd0a36 0x257461588b51722 0x3445c8b551196 0x1fc235495d9112) (w 0x2bec08c81090906 0x1f2c41984470862 0x17ba4d9c4fd12ba 0x26cc16949d38466)))) (q (q (q (w 0x22e24d9c58f0b02 0x2d8c45a4b5596b2 0xf844dd49b39366 0x1fc26084669723) (w 0x10525d6c15f0a5e 0x10525f0c15f02b6 0x2f8429980dd089e 0x30ae4ae87cb000e)) (q (w 0x26ce4d98c6d1195 0x30be4ae818f0f95 0x104618c07f0829 0x7740538add185e) (w 0x106429185cb116a 0x3445c80070836 0x30be4ae87cb0236 0x24dc5f089590829))) (q (q (w 0x1f2c00384fd014e 0x315c617859912ba 0x3445c841b0832 0x25662a989b310ea) (w 0x26ce03e80870829 0x22c2617c5a50b95 0x106c2a989590a16 0x9a41474959882e)) (q (w 0x22e4621854e9867 0x25644ae87cb001a 0x232c44489d71196 0x22240ee8c6a8a9f) (w 0x22e42838c8293af 0x10c460d4c35801a 0x1dac04c8c2a9837 0x7242f8866b0cf2))))) (q (q (q (q (w 0xdf419789d70466 0x6ec3f68315000e 0x22c420b850f01be 0x19fc44488c71836) (w 0x25645b188b50a9e 0x1b5c35f476b8836 0x32ac34883ed0ed6 0x153c33f800d1112)) (q (w 0xedc0e5400d92b2 0x37c006889d190a 0x106c0dd87ed0a1e 0x306c4588007082e) (w 0x153c33f895d0f96 0x1e4ac8b63116a 0xef408983cb18c9 0x1c43a8c350fda))) (q (q (w 0x25743e58c1b1162 0x22d42a7867f118e 0x25a003c95916c6 0x1f2c003843517c2) (w 0x2d8c45a88c712ba 0x1fc5e6852e800f 0x2f8420a8b9905a6 0x230c4198435085e)) (q (w 0x140c282895d0f96 0x365b188b5000e 0x111c23580891861 0x342f5862f05a6) (w 0x1c33b85050a06 0x153c5b188b50cfe 0xd82003c95d0f96 0x1134639400d878e)))) (q (q (q (w 0x184445e409788d6 0x217420a8505129a 0x58404b809300fe 0x140c2984097800e) (w 0x139416989ad0377 0x22c2169c0070d1e 0x44408c87ed145e 0xb4c45c818b01be)) (q (w 0x224237846b097e 0x1c0b08417012e 0x202c2da8522812f 0x25c45a841b0832) (w 0xb4e133828e812f 0x6322a7c1091329 0x22260ae876b80fe 0x17c24acc15d1805))) (q (q (w 0xd824aec5e5048e 0x24c23749958d1e 0x275e33d835a935b 0x28be2c286810a29) (w 0xd025b1c26706b9 0x2a725e6c11b0d12 0x25640c58b8908be 0x62a4acc1610d1e)) (q (w 0xcc25c4c0410092 0x7845464be18626 0x300e2188096951b 0xd5c19282eb0555) (w 0x20cc133824106ba 0x1b0a615c0071186 0x19ec4ac4c318aa6 0x277c06f88b5129a))))))) (q (q (q (q (q (q (w 0x105c20d84190a1e 0x300c4588097000e 0x22d40ec818a92b3 0x25c20b844d08be) (w 0x256222fcc031162 0x25c4198007117e 0x1eac17f889c92b3 0x1ac0478217050a)) (q (w 0x268c06f818b0312 0x9bc20a8a9d116a 0x105c22f860704a2 0x22fc3468c031162) (w 0x22e404b8833000e 0x1eae2f2823312b2 0x1fb444e81b307ed 0x77410582170a16))) (q (q (w 0xf1c4d180df0312 0xc9c54e835b116a 0x117c303826f082a 0x300c45884170836) (w 0x1c45f85e50d1a 0x11524acc0971066 0x28dc33f8a1d0a0a 0x67400385e51186)) (q (w 0x117c303826f082a 0x22fc2f28c031162 0x22e43d580971066 0x676003868d12b2) (w 0x30ac19389b3051d 0x2174133860306ba 0x25c41988bf033a 0x10d42f280070d1a)))) (q (q (q (w 0x1a1c1a04097812e 0x320220ac31f033b 0x58464344558c22 0x143c06f84550262) (w 0x1c20b841b0832 0x115645e8c031162 0x1a1c12281070681 0x25e04b845488bf)) (q (w 0x93a22ac0930319 0x91420a42c38586 0x20ce045828e8f57 0xd32461c08508cd) (w 0x943bf4959924e 0x235e46b80210036 0x26ce08381170efd 0x14bc298845917b1))) (q (q (w 0xb8c3254a1d8d16 0x914190833c97b3 0x259e18389669807 0x149a615c68d06b1) (w 0x1a2c5c64c3589e2 0xf6c1ef8970971b 0x12e025824e9887 0x2332626c3bd0fd5)) (q (w 0x7bc3cf4c4f8bca 0x8044f142038406 0x3a407e83be93c7 0x84012879a98a7) (w 0x1ba23ecc7d90036 0x144a62bc501021e 0x82289c57d0a06 0xd2a62cc4df09ca))))) (q (q (q (q (w 0x236262fc143124e 0x3b407a87fb0b26 0x23ec00d8bc298c3 0x31160ef8c449787) (w 0xee021803b0511 0x306a459c8b30661 0xe644e54c1b8d0a 0x31961cb86ac9397)) (q (w 0x8ea4aac58312a9 0x1b9438e815104aa 0x1ac2633c7330e5e 0x31a61cb832f056e) (w 0x5441a6805b0a4d 0x31b6259844498d7 0x31c61e985a31371 0xf640cc80b303b5))) (q (q (w 0x81c38887a113ca 0x12cc24887e10eb2 0x30442e58a431666 0xa7c00784f10a46) (w 0x2ce2d28847105e 0x6662da83d91371 0x76e30887ab103d 0x1d24103c11715d5)) (q (w 0x1e8618f815d02b2 0x2fa639c3e917e1 0x14ca05fc0c10382 0x48c58240c182c2) (w 0x5944b941c18d12 0x45c132874892e7 0x1e843d5845f06ba 0x5643a447a1863e)))) (q (q (q (w 0x9141474b0582ba 0x1d24132807d18eb 0x210c0ed8107022e 0x214a0edc7a10d1a) (w 0x20ac19e86831882 0x1e8618f83e706da 0xa4c0f9806b02fd 0xcf451482bd1056)) (q (w 0x9143d082ab0d0e 0x43c08588370fc2 0x76c3df88490442 0xc7c1af82e501be) (w 0xaf43438b189883 0x1f8414987a10556 0x90c08e803d106e 0x99462087490382))) (q (q (w 0x8841ae82e506be 0xa3a3d0c31f1092 0x20aa620c243007a 0xce419b8c1f0332) (w 0x20ec14782910ffe 0x31043a4816500ba 0x334098884906a6 0x307e0f981788673)) (q (w 0x99c421860d109d 0xc7c3d0833906b2 0x1d2402e8c748673 0xce406683551882) (w 0x1e861f4899686ab 0x884122833d1452 0xce432f831f1092 0x1ac1494c4186aa)))))) (q (q (q (q (q (w 0x7cc1fd817f05e2 0x212411083a70fc2 0x20ac0ed87bf01be 0x197c19e837d1882) (w 0xa2a0edc31f0672 0x97c1ab822185c2 0x6620edc35503b6 0x9140ed4339827a)) (q (w 0xd5619c87fe83b7 0x2a9a0edc1db0f55 0x11345724aa784d6 0x31062d287fe95cb) (w 0x76c40f8613109d 0x31d62b18a7083b7 0x5fa4a8c9510a49 0x19ec1a04c7980ea))) (q (q (w 0x320e0a1834c9903 0x1ffa642c249146d 0x19dc4ee4c8787c2 0x32562a985c8991f) (w 0x8a411384f10cb9 0x1a4c2d18a929937 0x89c1128c82993b 0x1a4c2d186c89907)) (q (w 0x24b62b0892c993f 0x209a651c4c90041 0x209c64381db184e 0x46c49f41db83b6) (w 0x1a4c64d4c87842e 0xd340a787fe9937 0x2e9a653c227044a 0xe846014ba78a02)))) (q (q (q (w 0x24fc40f4ca98d0e 0x32b60b985289957 0x1794657c60d1085 0x189c34284310bd6) (w 0x1472658c5530d52 0x32c4659c6850862 0x8a432e84ef109e 0x89c41b833301be)) (q (w 0x32c60ed88230446 0x181a617c1e9185d 0x32de1348cb588a2 0x32c265cc23f0525) (w 0x12842f54cb18d26 0x326e64d8cb09977 0x208a658c32506b1 0xcba523c1db148e))) (q (q (w 0x20ac65ec7e1071a 0x88c11382170416 0xcca65fc1db1046 0x208c113822301f6) (w 0xedc2064cc183b6 0x54c1ec882b0da2 0x16cc3678951078e 0x1dc4380872d0c7a)) (q (w 0x25a429f84950aee 0x3c005850d0a1e 0x170c423882f0446 0x291c3df884f197e) (w 0x208c11482270cba 0x326c42984f103b6 0x32aa29fccc10fc2 0x213c29f80df0c26))))) (q (q (q (q (w 0x14fe52387bf197e 0x6140988c411219 0x612655c0931883 0x33060988cbf8126) (w 0x20aa655ccab107d 0xa1417883ef0812 0xf1c098818500d6 0x89c1128c27069a)) (q (w 0x622112c37d0446 0x209c6208089160a 0x32ac40f832f044a 0x76c4118223044e) (w 0x157c5a64225907e 0x291c11287be850b 0x2cc3ff42258a7e 0x2ce0ee82091056))) (q (q (w 0x208c11182270665 0x89406f83ef83b6 0x20fc50187e10166 0x13c452387bf0a7e) (w 0x1f82059c1db1046 0xdf41c686bf0b26 0x89634081db1046 0x1a042c28c5d1565)) (q (w 0x1f84339808c8a7f 0x326c429838d044a 0x76c41180b3106e 0xe7439d8100811b) (w 0xa7c14b800f000a 0x6cc0d78a4c844b 0x1efc04681b3844a 0xcbc1998c9b0166)))) (q (q (q (w 0x76c4118223044e 0x89626085e0811b 0x20ac0108217176a 0x1f84517838d094e) (w 0x424339869d0e92 0x308435f8119022a 0x208c424837d0a7e 0xcbc2c2868103b6)) (q (w 0x88c113808d107e 0x2cc41b8c9b10a6 0x2363df81db1046 0x63c0c480871609) (w 0x32f229fc3ef01be 0x184c40f853f0416 0x89c368882b109e 0x208c64d88530446))) (q (q (w 0x329c41387bf03b6 0x326c0d9408d811a 0x1a6432e41b38166 0x8a6114822709ee) (w 0x54e1f881531371 0x3c00585cd1822 0x12442bc453f8b46 0x172c0f781528e77)) (q (w 0x168c114853f0e76 0x1bdc37f87010ef2 0xcbc0d9838d0202 0x329c046883f07de) (w 0x3c0058005044e 0x208c0598c9b0446 0x8042e5400583b6 0xd54002400b8b46)))))))) (q (q (q (q (q (q (q (w 0x2362da87fe801f 0x19a433886011085 0x1afc21f86390c76 0x1f841db852912a2) (w 0x1a0442783ef01da 0x161436881db1046 0x326c42980b3106e 0x143ff813d011a)) (q (w 0x1d041f28910811b 0x7a40b987390a4a 0x320c19785cb073a 0x20fc2d183ef01da) (w 0x89c007882b011a 0xa7c14e82970446 0x140ed88231936 0x5cc1f289b882a7))) (q (q (w 0x1dbc39d85cd03d2 0xe7439c873f0e82 0x326c14f829d052e 0x208c07685a30166) (w 0x195c4ef41b383b6 0x1cb414bcb830966 0x173439d84910ee2 0x320c19781b30402)) (q (w 0x168c1f780ed0452 0x211c4178223044e 0x76c41180b31936 0x2a9a002c153000a) (w 0x3c41540b38d1a 0x16002883f011a 0x2542007c4cf0b99 0x4c433c85291572)))) (q (q (q (w 0x168c346835706b2 0x54e21f846a811b 0x11aa0d9c5e5128d 0x29aa0edc4350112) (w 0x140c651422382b6 0x2b444a6852f1316 0x76c111874902be 0x1a2c2f2844d0c02)) (q (w 0x32bc002883b1092 0x13f449a41db909e 0x69e2c481a6844f 0xde2114c4fd1801) (w 0x291c41b83ef09fa 0x1441d81db0f7e 0x25e04b87ca800b 0x178a0edc41d0ec5))) (q (q (w 0x12b44ad429d883a 0xd566168096853f 0x30721bcc11b1365 0x127c24e43ef8d0a) (w 0x12763448b46883b 0x300a29fc68f12e5 0x1a3c60345e38d0e 0xbd60f582f48dff)) (q (w 0x2b1a380c68917b5 0x5c09747398da2 0x19ac30441298252 0xc8c22f412f8c0a) (w 0x18162b58b9a88bf 0x2c42304c0cd1535 0x2a743478533137e 0x1d0611e8b728e7f))))) (q (q (q (q (w 0x1d262aa855f08f5 0x164c090851f1301 0x143a5451f8d02 0x129e25386c08e97) (w 0xd223b1c4eb0bc1 0x5ea3dfc36506ce 0x4dc29247cb8286 0x1f4132828e8fc3)) (q (w 0x14c426289908fff 0x54096481f8a66 0x48c5e24823803a 0x11ec2ad850a904f) (w 0x20ae00283bf0e96 0x20be2b58a170a15 0x62241bc1171809 0x63a41dc15b020e))) (q (q (w 0x19ec49b483f842e 0x165c28e41c18382 0x210e23f8487083e 0x53c2da83e11371) (w 0xaac1308288908f 0x210c244807d12ce 0x8bc33d832306ee 0xeb41d883a1075e)) (q (w 0x46c344833b0682 0x1f7a0e0c2450382 0x1e721bbc79f03f2 0xdde1bb81e303da) (w 0x1722112c2250bb5 0x30621d0c53d0a82 0x15043b044898cae 0xd2402b81548a83)))) (q (q (q (w 0x19c29747618696 0x184297484380c6 0x113454c484980ba 0x10cc461484f8d16) (w 0x1a642d686c890a7 0x4f42da89509187 0x4f42d78524928f 0x248e49186ca8b5f)) (q (w 0x25c24adc7570889 0x25ce00285ad0b66 0x1aea489c3171225 0x19dc28e49818c62) (w 0x79c0be49918cc6 0x12442e549b3827a 0x145524a478b9a 0x22de00288b694d7))) (q (q (w 0x4a36cc0050db1 0x1436e4013800a 0x279e00289e68dbb 0x1b7a1dfc005077d) (w 0x1437246df800a 0x1cce00287328dcb 0x1cba0dbc005036d 0x14371472f800a)) (q (w 0x1cae002872a8dc7 0x2c92150c0050541 0x144b84a99800a 0x2a6e0028ba092e3) (w 0x2d421cfc005073d 0x140814aa5800a 0x2a9e0028b1c8207 0x310a559c00517d9)))))) (q (q (q (q (q (w 0x144594ab9800a 0x2b1e0028c529167 0x642002c00518cd 0xe3c4e8419187b2) (w 0x1f41328290960b 0x1b94393825c963b 0x2c963ac87748e4f 0x30ec46f4b478e76)) (q (w 0xf640f783f696a3 0x2e8637287329737 0x2c5a5e2c14d0a49 0x97c1554b178bca) (w 0x19a433a869f06ba 0x1dc36c86ec97b7 0x8ec372871e8ddb 0x300e2d986ce97db))) (q (q (w 0x30162cd85550b95 0x2ef2603c3bf08f5 0x58c2984bbd83f6 0x129a60cc5050d1e) (w 0x22c3cd44a5894a 0xa2a253c9b10522 0x1fc260ec291007e 0x732613c0f501da)) (q (w 0x287a616c2c9058e 0x1dc42b94a1f845a 0xd45f6472d8e5a 0x17ba3b8c32f0662) (w 0xb644fc424b8496 0x156c55c897112ae 0x2fb61cb83870ad6 0xf024b0c6dd12c1)))) (q (q (q (w 0x181a151c2a30552 0x3106345826908b2 0x310e2d0859b0eb9 0x28a629c2d50c89) (w 0xe345364c5d8592 0x2d8e3468b6298cf 0x320e21981190a2d 0x10cc28b803d08cd)) (q (w 0xc540a1834a9937 0x16d409e85249947 0x32ae3468b16994f 0x4ba657c5610a19) (w 0x1d4c2224cbd887e 0x19bc58c4cc38eba 0x183447d4cc58cbe 0x634066818e998f))) (q (q (w 0x332e12b89f89993 0x5ea666c1e502f9 0x18ac4b84ccf81ea 0x20fe08c883e99a3) (w 0x321c0e04cd38112 0x225c4238818990f 0x23cc3118b7f11c6 0x21aa40cc621198e)) (q (w 0x1a3430182670c26 0x188431188fb1032 0x2562310ccc711e6 0x50c29446238286) (w 0x21ae1df895a9033 0x225e1b0843f1489 0x30a2471c68d0c16 0x17aa479c34d0cb6))))) (q (q (q (q (w 0x612025c5ed0096 0x52429248fb8222 0x2916084818892b7 0x62a555c0631555) (w 0x25b25bfc15b0212 0x12d46034cc78402 0x335e4d5834899ab 0x33660a18b371851)) (q (w 0x30f266dc4fd145d 0x33762c2868109fa 0x337e1ec81e707f1 0x1782670c9a90a61) (w 0x90c14746d58daa 0x199c1ac4ce3810e 0x339e1df875699cb 0xf1c674c13106c1))) (q (q (w 0x33b638e872e99d7 0x33be34a855b0d51 0xfe2678c13d1219 0x19bc19e4cf385e2) (w 0x15845824cf58cbe 0x33de2ab8a6a960b 0x62267cc2330669 0x2a9c3974cfb822a)) (q (w 0x20662d1881899fb 0xd2267fc317065d 0x19043644d018636 0x1b8c3c446418b4e) (w 0x25f6340897c8f13 0x340e25984890a45 0x2c7a682c30107e9 0x341e2e585cd0aae)))) (q (q (q (w 0x342609b8141077d 0x342e34b83870d55 0x23ca686c4271345 0x23ce0a1805500a6) (w 0xfda687c72b0e45 0x343c12e4d11878e 0xf5c1e687329a1f 0x3456278882e9a27)) (q (w 0x31ee368858d18f5 0x73268bc251069d 0x12dc4b84045808a 0x346e04388fa9a33) (w 0x34760a789271189 0xf243974d1f8b4a 0x348e08c818a9a43 0xfd44fc8279065d))) (q (q (w 0x1d8400987069a4b 0x1c1e1048cfa8027 0x5ea67dc0fd0dbd 0xfd2693c06f0282) (w 0x31b20d7c3f9035e 0xad43994ce799ce 0x34ae6898c029a53 0x148c696c4bb129d)) (q (w 0x1dd42bb4d2f8b66 0x12e469647598eb2 0x34b663685228eeb 0x34c62ad86950d59) (w 0x31324e2c05b1389 0x11c0934c4d8762 0x1972699cb7116e6 0x84440945fd8bfa))))))) (q (q (q (q (q (q (w 0x34de1e986ca9a6b 0x27ca69cc0310e95 0x149c0bd84b90062 0x34f6018817e9a77) (w 0x12544868bd51a75 0x34fe278850d0a1e 0x22a26a0c6a70669 0x350e30b861d17e6)) (q (w 0xe761ce82a10e79 0x28239ec2dd07c9 0x1a7426f84eb0036 0x17740e682c90c5e) (w 0x31ec1db867f0d7e 0x188410886d10b1a 0xb262728bc28143 0x4ba6a2c07f0f09))) (q (q (w 0x1b4420949b7936e 0x12ec6614d478762 0x352e13786069a93 0x27ee35f89fb0819) (w 0xf9c1f4822d0555 0x3536310835b06ba 0x353e30e861b0cb9 0x354630b89ff11f9)) (q (w 0x354e11a838b0669 0x11ea5a7c69b169d 0x1b3425d8d558d32 0xf6c5bc4d578d9e) (w 0x1a6c1b286cc96f3 0x1fa41db88869ab3 0x15ac2ad875c9ab7 0x33fe1c38cfe9abb)))) (q (q (q (w 0x143428784950e95 0x2a616d80a89abf 0x17cc161c0430585 0x8bc11683589ac3) (w 0x8d41ca83349ac7 0x359e0a480ca9acb 0x10ac6b4c74f0e3d 0x35b60ae87849ad7)) (q (w 0x2c9a6b7c6710bd5 0x18c41274b278292 0xaae31082aa9ae3 0xeaa418c6211061) (w 0x18841d343ab8c42 0x27ae31089ea874f 0xe8a514c6211451 0x188455743a38c42))) (q (q (w 0x1a8631086a0955f 0x27ba57ec62115f9 0x188400d49ef8c42 0xc36310830c8037) (w 0x824c2c6211309 0x188401240218c42 0x1c063108700804b 0xbea5ccc6211731)) (q (w 0x188439c42fb8c42 0x259e31089668e73 0x287a62cc62118b1 0x18845ed4a1f8c42) (w 0x25c06389608c43 0x25064a087bc92c3 0x2f6e10482170fe9 0x245a6b9c01b0fdd))))) (q (q (q (q (w 0xf3c3994d758d0e 0xe6e371839a9aef 0x1e626bcc0250f09 0x35ee00d80250042) (w 0x2b1c6bec31518d5 0x34d669a87de9aff 0x1f4c07780b10fe9 0x97c51440b181be)) (q (w 0x940108d729b03 0x8bc115819c9ae7 0x189c5e98342833b 0x2f4e2f885ef0cf2) (w 0x360e00d80250ef5 0x351e6a38ca912cd 0x104c20683e712cd 0x2bf44b384109b0b))) (q (q (w 0x2592208cd85074a 0x3d43e349658cbe 0x20126c4c8711b0f 0x35fa6c5c7bd01ea) (w 0xe3c3584d7f89e2 0x363e32c832e9b1b 0x35e600d80211af1 0xcbc3b882af07e9)) (q (w 0xdfc1c587329b23 0x3656105893e9b27 0x365e3e980f510f9 0xd026cccd8f0d59) (w 0xa3a6cdc22f0456 0x3d44414d9d84c2 0x3ec3e24d9f8fb6 0x1f7a6d0ca070f76)))) (q (q (q (w 0x24fc436499f933e 0x36961c589709b47 0x1a1c6d3c24502d5 0x8b4540835c9b53) (w 0x1b6036817c9503 0x34fa4bfc15d12fd 0x4f46224dab8286 0x36be62788a69b5b)) (q (w 0x36c634382451435 0x36ce10883b71b09 0x25826dac1311219 0x2a0c3e34db781fa) (w 0x30361228c0c9507 0x1e6a6dcc13d0fbd 0x36ee3dd810b023a 0x226a6dec6950a85))) (q (q (w 0x24c2354d6d9ada 0x370601c8d5e9b7f 0x2d8a6e1cc4f11d1 0x8543ce4dc5864e) (w 0x846c14dc78416 0x37261f382aa9b07 0x372e1e782f707f1 0x37365b186791199)) (q (w 0x11ea6e7c2d704b9 0x2cc45238d090966 0x168c0b980f30b9a 0x23343cc4dd18832) (w 0x37561338c2a9ba7 0x375e1158b7310a9 0x21f406f80a11b41 0x36ce3688db29bb3)))))) (q (q (q (q (q (w 0x91465489670525 0x37261f48dc89bb7 0x37763418bbf1a8d 0xefa6efc2d904b9) (w 0x374a6f0c0e501e6 0x18fc3654dd3884a 0x3fe00080fe9bc7 0x37964f782e10511)) (q (w 0x1a34627898d162d 0x379e15b832e962f 0x344c365865107e9 0x1a4c1c786ab14ea) (w 0x37ae5b083f49bd3 0x1f743e08db30f75 0x264e4c98dcc9b67 0x8ea6f6c20b197d))) (q (q (w 0x37c61988def856a 0x377e4fc8ddf0d9d 0x1b7c39783df1aad 0x356401c82b5077e) (w 0x143c1998331092a 0x355e1a38007062a 0xe8a6f9c1131b29 0x37d66c28aaf060e)) (q (w 0x26343014df78412 0x37ee14f804c9bf3 0x17d41ab82eb1319 0x37361338dcd16c6) (w 0x13c44868dd10a45 0x37f615c839a9ba3 0x37923acc4950eb1 0x5740934337866e)))) (q (q (q (w 0x1b926f2c0cd002a 0x90451b4dff8052 0x53c2d2890c9c03 0x50c2d1890c9c07) (w 0x381e31882aa9c0b 0x351a704ca370555 0x2b547044d47842e 0xa4c16f89ef0bc6)) (q (w 0x91404985e3851e 0x382e0ee85ca9c13 0xcea706c20d0811 0x1802707c113074e) (w 0x26842f14e1197b2 0x16c43545e3848a 0x36760408d9c9c27 0xaaa70ac0811865))) (q (q (w 0xcfc19d8321047a 0x33463148cd09c2f 0x366c60680db083d 0x1f9c1db8872981b) (w 0x386616c86ca9b37 0x143a70dc0530dd9 0x2f4a70ec17b0062 0x24325e9c50b084e)) (q (w 0x8446fa4e1f8286 0x388e6eb882c9c43 0x33d2712c56f0fe9 0xf5c6f54cf5848a) (w 0x11bc25f845a9bd7 0x18e40974e2788d6 0x368c10587fa9c53 0x2f626d1c0df1b3e))))) (q (q (q (q (w 0x17ba715c2910892 0x37ec716c247086a 0x26ba6fdc247086a 0x19ac2f84e2f8072) (w 0x91c21a8e318cbe 0xd3425c8e129c67 0x384e2788527121a 0xa3c13ac2df04e9)) (q (w 0x156c4b842df8526 0x37c65f4e358ad6 0x1e263c4862c9c6f 0x32c64b384011961) (w 0x5e2696cd2d0b91 0x8b41454e3983ce 0x34d42064e3b8456 0x110c2208c069c7b))) (q (q (w 0x301e12d8ba08883 0x38a271fc98d1199 0xe42874e29887e 0x2c72720c3331abe) (w 0x27ca200c97f0802 0x14340018e438abe 0x1c62722ce410a1e 0x8ec2aa81970e1a)) (q (w 0x524065838b06fe 0xcc4199850d0006 0x13c450183151c82 0xccc1c5823a8197) (w 0x472141978662 0x1b3c2ff8dde8e1b 0x8ea6efca011482 0x1d642864ced99da)))) (q (q (q (w 0x1dbc6954e438a1e 0x1d663ac85770c7a 0x7321e4c3c91aed 0xc1c4c24d2b86fa) (w 0xcd26bbc9c3076e 0x1aea6e0c9af1b82 0x19fc317842f1ade 0x391e01783349adf)) (q (w 0xd94724c2b50739 0x8cc213816a9c97 0x38e609e8e389c9b 0x2842727c2e11309) (w 0x7a40bc4a1183fe 0x7fc63c4e51827a 0x39561be83349ca7 0x4f472bc1df02f1))) (q (q (w 0x396e6b288b69cb3 0x17ac02186b50399 0xaec6e44e5d8be2 0x82408983448577) (w 0x103415d8412868b 0x372456d80b28577 0x179415d83b515fa 0x23ee04488fa8577)) (q (w 0x19fc21a81111cb9 0x1144136860695b7 0x35c42f84e5d8556 0x35da6b8c67f0bd6) (w 0x9342f84d778b1a 0x18c3034e5f886a 0x1f6a731c4511cc3 0x399e3e18e658c26)))))))))) (q (q (q (q (q (w 0x1f1c734c9330f79 0x39b6183840a9cd7 0x24cc3e38b171b92 0x30aa737c7c10f7a) (w 0x24cc3e38dc9064e 0x259c50f87bd094e 0x17947008e6f074a 0x39be3ea8e670f82)) (q (w 0x14346968ac70ead 0x24cc42c4ac789e2 0x198c7084d2d9006 0x77435f840f0cbe) (w 0x1b242e683c70d22 0x12c425d84b31806 0x154c2af85551986 0x243421f8059158e))) (q (q (w 0x384627885a313be 0x2264738c9331035 0x39ce47682170576 0xaec6964e7590a2) (w 0x2084696c865042e 0x25c7088e750c26 0x184c3fd4e759cde 0x33e42f84e778fca)) (q (w 0x39ee4d18e79884e 0xdf41db8e7701f6 0x39d633f85e51cea 0x261a73eca030fd1) (w 0xc3c3d484d903da 0x36142098899100e 0xffc1928c2a930f 0x39f4133829112ce)))) (q (q (q (w 0x13c44d089870412 0x4b433f8d76930f 0x24fc579ccc915e6 0x24c4d088131286) (w 0x24fc57984549287 0x36144a189331122 0x268419585210a0e 0x91c55049438126)) (q (w 0x24cc4488dcd05a6 0x26844a182171282 0x25c70882d38126 0xa424a0ce6f1cea) (w 0x24c4a1c9a112ce 0xe9473eca1f15e7 0x39bc73a8941076a 0x39d650188e89283))) (q (q (w 0x219c73fc61311e9 0x85c73a87f69d03 0x24cc44984111bee 0x25044228e81102a) (w 0x2fe24a0ce6f09e2 0x11546bb8cc91b0a 0x24c4d04bf9927e 0x220c30988569343)) (q (w 0xaec574890c9aef 0x21aa15dc5a31c16 0xdc06380591a06 0x14344ef890d0b92) (w 0x168c2b182bb1582 0xaee1a28e7709e2 0xaec73986131a59 0x19fc7338d77177e))))) (q (q (q (q (w 0x35da15dc941012e 0xaee4a082bb0762 0x172a560c56318c5 0x1e9c4c281ed0aa6) (w 0x1e9e33f830f060e 0x1e9c4e18ac10fcd 0x26645fc47a7900a 0x20142da87a710fa)) (q (w 0x141c3e280930cfe 0x287c14547a78a42 0x32a41228e0112ce 0x1e9e3d389858bca) (w 0x1e9a4e1c9a10f81 0x1e9e15d89c31282 0xec450f8af30f89 0xaec3d383b5074a))) (q (q (w 0x2b0440a42bb9282 0x39fc4338d4711d2 0x211443f83450fee 0xaee4a082bb0faa) (w 0xd166e481591061 0x35c42138b2b0311 0x1e9e098820915b6 0x168c501890d0ff6)) (q (w 0xcac36884f111da 0x24343d387e49283 0x184c43285a31406 0x1b44278832b1282) (w 0xc8472e87868f4f 0x250648b89750cde 0x31c07c805919cd 0x14344ef890d0b92)))) (q (q (q (w 0x31e2b185a309e2 0x1b4447689411cee 0x19fc2f28e5f190a 0x4c4637877a81f3) (w 0x2434104811312ea 0x21942d180c70fca 0x2efc30980f8818f 0x1e9c6bb8e5f018e)) (q (w 0x31e33f86d10bca 0xed41d886b70095 0x19fc74085e5018e 0x12e15d80971cce) (w 0xd6465880d5094d 0x1a341338dcd1b92 0x3e621a895c818f 0x38044e180c71cd5))) (w 0x31e02582bb0bca 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,144294180267714720978730915843553859092484),(3,1491011),(5,436899747228819481),(6,9076622340864584368191),(7,114905475432480),(8,609133602644441524198700105860),(9,14290539747242876090180290210366013444),(13,119860593524869),(16,119860593524871),(18,119860593524883),(19,702641815212294172),(29,792726454290980997),(34,66498188942734347585355909),(37,5131927525357832367017813852291096),(54,144128933447737351),(61,114362498031751),(70,8523251546599468048471),(74,62871448287302216013889668),(75,548888),(78,9445746397715132317841),(80,9335065933271935459476),(82,1108003719927685270),(83,968373436022988947),(84,9961593115210722435078),(88,554655474949129315601697382421),(89,130857387352239),(90,562980193548083220),(95,62870636581021727692275848),(96,9076766473646994022553),(97,62871706577752443885592712),(99,42041521081207206272922130738991071256),(101,132044015443946528826558782115714294775814),(108,114362498228377),(109,99517144924307),(124,134155922120837),(127,83417800140907063963435015),(129,207993875794555023565875363844),(148,954862087519273109),(151,130857387475110),(169,13154451527),(181,134155922342052),(182,118209782243481),(200,35738154688537),(203,88253983147315782721110020),(204,47833118138390),(206,12148039828),(207,1013431976714305681),(211,9445872500153832145056),(212,292766964819157017),(215,292768063861006357),(217,127008022913193),(218,882795695307456572),(219,1842030525603495980),(221,1108007568822427798),(224,8265100717857529208985),(227,56825417187140972093513861),(235,5839020087),(236,81919455436868),(237,27381252195),(257,79171347292193),(259,99517748945029),(272,860283747437953188),(273,127008022667411),(274,1153045214430617760),(275,1098996520873787525),(276,1139534415213011092),(285,1315075283132653572),(293,129755526832261),(295,810742502202318980),(298,247725470047715335),(300,463904850171019311),(302,10847144907794660253702),(312,74357461319984127709347974),(313,1035923583082487942),(314,1035927981732978822),(319,127006747459719),(322,508960089911697440),(331,436896998047211552),(334,26106183779),(335,16913375373),(336,1806001728584532012),(337,864795044384989340),(341,102266259734690),(349,5192923314529287996514075842969624),(353,98967322140813),(356,1013429776953229424),(361,23386847556015039288943288392161225161126950903832),(367,8486322021958314688646),(370,1107986125795221654),(378,35737282273297),(381,123709487784071),(390,77378373745326065200660625),(404,76473634987712128721838227),(411,5131922579947303091869184766943368),(412,47833118138393),(413,103366241058964),(418,69822587350210587407884435),(426,5704802357),(427,104465886920854),(431,1107989974220185750),(443,85771571437601),(444,815235655193903188),(448,544759511306622050728527675525),(461,262462633392378466706752110620),(462,307041168638452088749129302044),(463,307041168527758110209454997532),(464,53332421533776),(465,869298643609600157),(467,851279847053607069),(469,1139514621251829917),(473,1099008066618425413),(479,1842008532686258180),(481,9298023808193998979227),(484,14905446628856175190060),(485,103366241099924),(490,562996688168656921),(503,14765695186),(512,9482495749231448629383),(520,77380587377132908953485472),(522,100617461989524),(526,1153060607123661005),(527,887298196832829572),(528,896305396087570564),(529,950348591616016516),(530,124804368744580),(533,178125984538628),(544,2150190460839210870385628521054212),(546,1468229558850871302),(554,92919471218838),(557,1035945575865442438),(559,99517144965267),(568,120960574726297),(570,1013431976714674336),(572,97311141396511),(573,15053020595190753755202),(575,923326993851793540),(577,932334193106534532),(579,986377388634980484),(580,62128715882575),(581,119860593524899),(590,990909030104211589),(594,1153060606586691772),(622,277330608654923736974124138512),(637,14351972260597132320786),(649,1139534415481462938),(651,120960574849172),(655,1153060607123431581),(663,122060220711062),(666,123709488226454),(671,968374537145360519),(672,14757823148216879308818),(679,14295441555),(719,436899747496984607),(727,409875400349704217),(746,76473782561664169179316385),(753,139100369002632),(759,15839297700),(762,130857387319462),(766,4501505510174120886311),(770,68725181653069),(772,1108003719121903763),(783,1135037411916849288),(784,76473819180403598646591638),(785,423386197419933721),(786,138555311210682),(790,1639371844329504812),(795,138554371571884),(800,67077122302031),(802,13503521126143398363182),(804,16040902862),(805,16040706222),(848,105015844151461),(855,68726725247036),(864,1153060608667254972),(866,436896997308620825),(867,92919739514929),(874,9298172444026011648160),(876,1751936540138848260),(877,30239120154649),(878,1769950938648330244),(879,1787965337157812228),(880,1153027620096827559),(881,1751958533056086060),(882,1823994134176776196),(883,3318039),(884,7748447747163028619411),(885,114362363814021),(886,19948751844240868136501252),(887,3318025),(888,9445872510601273245907),(889,35737819324438),(890,3318031),(892,3252501),(893,382828510462550021),(894,3318037),(895,968382783818088601),(896,7859128224801036189853),(898,3252503),(899,959372834039341206),(900,139104663273524),(901,3350807),(902,2150175606465544531533989008654343),(905,3318043),(907,3318049),(909,3219749),(910,3252517),(912,3186983),(914,3252519),(915,252559716987521837668862312452),(916,3350823),(917,1769972931565568044),(918,2150173130585465956269840052797468),(919,1783483730447679532),(920,14499618272979467206722),(921,1819512527466643500),(922,1108020212937572502),(924,9335065917328345809041),(925,105181121517887267174752284),(926,96113698124812397570342942),(927,64987068539191157731655734),(928,9334921796642577686697),(931,3350847),(932,123314344747336099095494722),(933,2804215883863232135172),(934,3252549),(935,3318085),(937,3252551),(938,3318087),(940,11327897825713890793200330364196787649178799276060),(941,14942340130748496445506),(942,14610298737421724516418),(943,14647120165776485146642),(944,688320656035437137980463185938),(945,1153045214430232721),(946,127008492937429),(948,14942367147398458343440),(949,87971199107207),(950,3252585),(951,3318109),(952,163426221028544491710826299398),(954,8389255239),(955,80273342496875),(957,756685010740740136),(958,12950091770787864870978),(959,954843394345042004),(961,864771401797632064),(962,1134987379439861884),(963,80273342496880),(964,33853944816841031409844268),(966,2271904730338006202848682145497134),(968,963850593599782998),(971,819735405523927094),(972,1035908187637710950),(973,684627416702812184),(976,869295345141883030),(977,657604719426961424),(981,100617462030484),(982,1153060604975915181),(991,33539064520742),(997,391843405828882440),(998,1008886589873487968),(1004,981897982155882520),(1008,423386199231766547),(1015,810728206269186100),(1023,824251651548455047),(1030,80273342496798),(1036,436896997308817433),(1039,9076807008793224503446),(1041,954862087519248519),(1043,7859209291242790887558),(1045,20771337580031890127038055711911231492),(1047,563017029335531597),(1048,1040435979809554582),(1049,92919873962117),(1050,69521167673649411661299865),(1051,815239503753126021),(1053,968373436425642131),(1055,8301994206003068993669),(1057,122060220457095),(1059,5838921759),(1060,122060220211335),(1062,7084373967159050666048),(1063,127008694296791),(1065,959381083127947397),(1071,959356890516529212),(1077,30830486412040401280090116),(1083,391848905400557599),(1092,100616052613255),(1093,9335065928322052685958),(1099,609126650398519927660924878935),(1103,1134992872366907445),(1109,981897982156210240),(1113,2150098844208105591415719610859524),(1115,2150098844208105591415721020260358),(1117,14295892104),(1119,7268841412844082880644),(1121,7382720599),(1122,391848905400533023),(1124,1040455772025577638),(1126,1040455772025577641),(1131,981901280825409620),(1137,4827785482278566801817606686490711),(1145,391843405828792327),(1149,720662262310944901),(1152,391848905400557593),(1153,463924093772251215),(1154,15436529718),(1155,846776247090651269),(1156,8389378110),(1157,68725785419807),(1158,51682885672982),(1159,563009333223923780),(1160,6308913214),(1161,382838957635182617),(1162,382838957366747161),(1163,9002880402216092672153),(1164,382835107532316694),(1165,68725986746399),(1166,391843406298685460),(1167,102265387180181),(1168,68727060881470),(1169,60477300727830),(1170,51681207705622),(1171,51682885394454),(1172,34088551882774),(1173,47832447229983),(1174,563003285574426644),(1175,382851052866871321),(1176,47834258989078),(1177,47834460512287),(1178,1098995421160833157),(1179,117112082702469),(1180,270245118056046617),(1181,9445872512251077689564),(1182,990909030104211609),(1183,92919471218836),(1185,869296994006646920),(1186,51682885673030),(1187,60478978252825),(1188,68311392817365298125914152),(1189,1108012517094514854),(1190,127008023134358),(1191,8389509214),(1192,60479448473622),(1193,60479448473670),(1194,1099002018432434381),(1195,8389509182),(1196,423386197419933718),(1197,423386199232012307),(1199,869283249036443676),(1200,16321605477540953281576964),(1201,689132662241525788),(1202,135802303979668),(1203,869296994543542434),(1204,30240126828564),(1205,120960574922900),(1206,35737819283488),(1207,689132664120836148),(1208,262470492037476332793191841836),(1209,262472003526792244406432153644),(1210,1098981675319402643),(1211,1098995419684708499),(1212,968383332164452484),(1213,9445872513898734166197),(1214,1139531666433941652),(1215,855784545856987271),(1216,9445872513900345000109),(1217,109407715909714),(1218,9335092938925975871650),(1219,2854809838390393619043373753890382168247943221),(1220,1139527817807241364),(1221,13758939272),(1222,16040648878),(1223,436900847075713049),(1224,1022438075987951764),(1225,8523220013705227059332),(1226,7932955736241568268438),(1227,855784546259771542),(1228,6641553030194527731764),(1229,7822144650911939199040),(1230,7895931627206777421888),(1231,725163659088871452),(1232,11342733465),(1233,47834460618772),(1234,123708817047688),(1235,6510305342),(1236,116010759012502),(1237,6308741171),(1238,114362364010649),(1239,382843355748802580),(1240,127005405552775),(1241,391848903789715464),(1242,10201391128),(1243,1040440376714575934),(1244,51682885484566),(1245,689133764974657566),(1246,968374537145335958),(1247,118208439959606),(1248,1139511323186667653),(1249,11342733336),(1250,319791311362375687),(1251,35738154885152),(1252,32989040254996),(1253,563017030140600349),(1254,117111746961556),(1255,720660063086346385),(1256,8389361724),(1257,15839297573),(1258,8389492796),(1259,1108001519562055830),(1260,35737819299878),(1261,720662262310830213),(1262,15168348324),(1263,53332153090118),(1264,45633759518740),(1265,83569393803297),(1266,35737349390367),(1267,262468981064678267941168398340),(1268,562985691106394148),(1269,1135041261684228292),(1270,68725986549789),(1271,1139514621721690274),(1272,32989040255012),(1273,32039854985043497856811012),(1274,1139544861311606980),(1275,139103389196452),(1276,34088551882790),(1277,633901773675207332047424323678),(1278,35738154696735),(1279,8389492828),(1280,35737819324454),(1281,436895898602479645),(1282,508960090515308561),(1283,810733700538114069),(1284,114905475416096),(1285,67626139820052),(1286,414377898519330836),(1287,9445602263833211363488),(1288,436871705521209361),(1289,14362091615),(1290,88520819679252),(1291,563017029805252677),(1292,81919790981188),(1293,1098981675453816996),(1294,8523395679379461947524),(1295,1040433780048076967),(1296,382836208453320729),(1297,1098981675453817005),(1298,67623992074260),(1299,563009333223923732),(1300,869298644079460514),(1301,68725651431484),(1302,563000536661000252),(1303,1139534415078768836),(1304,382835108740366361),(1305,3136194219649335025689),(1306,9002857884217016221747),(1307,139103388934308),(1308,108307600261140),(1309,436896998315434013),(1310,864776896871931929),(1311,436895898602283028),(1312,53332153114694),(1313,436900846605959197),(1314,959354691829022867),(1315,53332622811168),(1316,247720521641435143),(1317,9224227824150620070042),(1318,53332488675360),(1319,819702964561322007),(1320,30240126844950),(1321,391851654179504150),(1322,124259109470341),(1323,7516708919),(1324,238708374114467845),(1325,1108003719927218271),(1326,68725651243059),(1327,563000534983155732),(1328,1107989974219120663),(1329,120960574529669),(1330,963862685744357416),(1331,75566940623001156706558099),(1332,8523260544995784310824),(1333,33551491928950896100589612),(1334,382838957232504861),(1335,292764215905927199),(1336,436900847075713053),(1337,1108007568553975958),(1338,563017031214342189),(1339,134155586871460),(1340,1098996520874180756),(1341,562985690770677785),(1342,67076048298015),(1343,68725181423645),(1344,9076761955202617335960),(1345,6715317487940734992405),(1346,562997787881611284),(1347,562997787881611289),(1348,100061934182454),(1349,270246217769000985),(1350,35737684926493),(1351,6715263390865646936089),(1352,562996688168656916),(1353,67077793439838),(1354,117657945956485),(1355,9076811512392852299974),(1356,212945636025492529259076435972),(1357,14905446628855839596585),(1358,118210789040275),(1359,954810955395702807),(1360,6752237998240103989380),(1361,959382182505652377),(1362,119989023840504593755922457),(1363,14647012062339038109700),(1364,9002826357370088792197),(1365,91819959591047),(1366,68725315657759),(1367,77378373722804218773110941),(1368,1153060607928934560),(1369,144296838723706290810476723457673614475268),(1370,87971467567237),(1371,9076870067985174544455),(1372,262470492037476332793527459884),(1373,138552827412575),(1374,1107986125593821207),(1375,87971199107205),(1377,1040435979809603759),(1378,5132068673496292208019745470062727),(1379,2069045968353243100729199479398406),(1380,103366240837765),(1381,1108012517093662791),(1382,1035945576267300947),(1383,35738154885168),(1384,1108012517093875847),(1385,9445872506202152796324),(1386,124807187701924),(1387,124806717800596),(1388,8781690634858913120422),(1390,968391031027835033),(1391,14430150804),(1392,1013430327111630998),(1393,127008761372838),(1394,15503909030),(1395,1040432131183132807),(1396,100063075033111),(1397,99517748904069),(1398,1108016912255041711),(1399,1040435979809628310),(1400,127007552766087),(1402,9445602261084432236694),(1403,66497856797758229383905413),(1404,68725315739679),(1405,14295908500),(1406,1139516821281816738),(1407,562996688168853533),(1408,9002970490149545255045),(1409,114362363740231),(1410,563003285440045109),(1411,9297861636269839892500),(1412,963869838073323654),(1413,68725315715103),(1414,9002835366219214913669),(1415,9334876759545986842757),(1416,63777589254200074196631684),(1417,7859263343234412232836),(1418,6752319063033396625460),(1419,127005875355817),(1420,1098981675319574661),(1421,436895897662758937),(1422,824255500174696583),(1423,123314603042287727034376258),(1424,1130538760830238870),(1425,51680737746969),(1426,12876304794493026664514),(1427,47832917008403),(1428,34088551653395),(1430,53332421550148),(1431,53332421115933),(1432,53332421550112),(1433,436899197338517535),(1434,382823562593116179),(1435,45633893752854),(1436,3136194208104395808793),(1437,9445872510600199241915),(1438,9003002017000365400221),(1439,60479649538079),(1440,134156258173124),(1441,936862535100989575),(1442,139102516822221),(1443,20605184100368234344513846969725632540),(1444,1108007568553697430),(1445,3691388975),(1446,508960090381459488),(1447,6308716575),(1448,963887429252333654),(1449,869283249304879120),(1450,15033098307),(1451,16912310332),(1452,6510272579),(1453,8389484636),(1454,1013430876867518624),(1455,68725651243067),(1456,8187682863),(1457,1040432131183288470),(1458,6308634671),(1459,1098981675453816980),(1460,9298127387684947132540),(1461,30239858483222),(1462,563000535318634528),(1463,68725651284027),(1464,1139516820879220884),(1465,1139516820879220900),(1466,77380587498735597255950484),(1467,876638),(1468,6308716599),(1469,6308765755),(1470,134702322122836),(1471,968391028141875336),(1472,633901773896676362166603358240),(1473,67076719501344),(1474,68723839295520),(1475,990910129817165981),(1476,108312164221061),(1477,53332488224799),(1478,127008023158934),(1479,2029367050631890780169),(1480,5645383802672395051063),(1481,12818792542),(1482,7382483003),(1483,549493036112338997),(1484,8043748802220791185540),(1485,53330676514847),(1486,277331515939624790701357154348),(1487,15053047628335000698926),(1488,262463237744553761983627837444),(1489,981902380337037398),(1490,12684599388),(1491,14295670931),(1492,118211594346631),(1493,50583642480708),(1494,7933032305682778628231),(1495,959372835784401053),(1496,16040018014),(1497,127008023117960),(1498,9335065933273747693721),(1499,14942340134597927993410),(1500,14610298741271156064322),(1501,563003286044188704),(1502,563003286044024861),(1503,134153036538019),(1504,74357461301979076122427542),(1505,119860593524848),(1506,423386199231815687),(1507,118211795656837),(1508,127008492937366),(1509,113812742217864),(1510,959366238378950809),(1511,13960265861),(1512,9002970490152766840979),(1513,604169449115801793768163287122),(1514,52232909922324),(1515,122060220588167),(1516,16040706225),(1517,869283249036984348),(1518,963817602948472855),(1519,16040730798),(1520,98410317651988),(1521,30240126787609),(1522,4132561606656395673604),(1523,277331515423093440838376136765),(1524,792726454291169289),(1525,463906499438460975),(1526,2535563671855448907461402873487413),(1527,436893149621911583),(1528,9076653868811560542377),(1529,563017030878896181),(1530,1747458235386396716),(1531,1153045214564835488),(1533,99516540985477),(1534,1139534415078654100),(1535,756673462713983016),(1536,1139534415078768788),(1537,60478978646078),(1538,436899197473169440),(1539,17614360195764928077432756408097587204),(1540,7785255666367503343748),(1541,87971199090823),(1542,9002826352421481005188),(1543,9335178535359059820717),(1544,436896997979987999),(1545,134156258173092),(1546,14765695124),(1547,609123930057148854216512536616),(1548,122060220588179),(1549,14765711573),(1550,96768366002309),(1551,292749920375586836),(1552,9445872506202488479932),(1553,99517748977797),(1554,563003285842878496),(1555,954848886466486293),(1556,391858252256043033),(1557,1040435979809603750),(1558,8744747577974843482260),(1559,436899747228540953),(1560,9335178535360133562461),(1561,1040424433662099591),(1562,47834460635158),(1563,118211258417287),(1564,35737819299862),(1565,15503892644),(1566,1098999269653364869),(1567,9335178530960543547549),(1568,1040455773166313607),(1569,119687567288493311217205314),(1570,238707824627228694),(1571,436878302859436054),(1572,563003834994450485),(1573,436884899660742676),(1574,1139514621720789020),(1575,127006882062505),(1576,15839436964),(1577,13503521126143398363185),(1578,15973802199),(1579,959366236768223379),(1580,123709689569415),(1581,508960090515300369),(1582,1067465272343003277),(1583,423386197889835033),(1584,9335047858390890127381),(1585,436899747228540957),(1586,563017029805056045),(1587,382841706011574301),(1588,563000534513369133),(1589,391858251249369095),(1590,1468229559052197894),(1592,436896996973273110),(1593,9076667379610442653865),(1594,436900846605951005),(1595,1040449725517054102),(1596,184665178586120209),(1597,1139540463197888669),(1598,8043649703784582684820),(1599,92919001432212),(1600,1098994319703179412),(1601,120960574496901),(1602,139103388999853),(1603,959372835650085017),(1604,77380587633871626241056925),(1605,1787953244006555652),(1606,1108007568553951367),(1607,14295916708),(1608,436884901674221599),(1609,9076838540038802817159),(1610,121502545199184),(1611,563003285574262839),(1612,81917643235378),(1613,990909029970133125),(1614,563012082741289047),(1615,68726859505751),(1616,139102651064525),(1617,391847256133115929),(1618,117111948681414),(1619,47834258989081),(1620,106115422920873),(1621,130857387352233),(1622,3468379737510098706453),(1623,563003285440184340),(1624,636375536251859229494211821730),(1625,120960574963860),(1626,1108012517094113415),(1627,1108012517094137991),(1628,792728653515522181),(1629,1099002567919771844),(1630,130857387212871),(1631,761196308224721044),(1632,761196308224704535),(1633,262474119257666047147430658054),(1634,135802303979653),(1635,436884901674221593),(1636,87971199082632),(1637,463904850171043881),(1638,139625333820366856),(1639,382835107062530056),(1640,2535581007852476998544656895000622),(1641,1013427027099984005),(1642,2150170653798360943369593620054020),(1643,51681207705638),(1644,391851654649405465),(1645,1139534415213011140),(1646,1139534415213011077),(1647,35737349382169),(1648,9076798001592157913238),(1649,815244452427931781),(1650,1108020211259728038),(1652,9076653868811560468503),(1653,9076622340864583655447),(1654,32038674249289998237212676),(1655,68726725238869),(1656,423386199433142297),(1657,97311141642272),(1658,135802303979689),(1659,2535576054278599099717986134999084),(1660,90713736257556),(1661,119989023840511190087385094),(1662,2150098843603716468584700197396484),(1663,68723436593188),(1664,34088820334630),(1666,508942496182009897),(1667,1010196855158174857030877593632),(1668,15089828501747556081668),(1669,68726724976693),(1670,108307734503444),(1671,262474118076930293647676858374),(1672,105007723020320),(1673,1819512527936544812),(1674,563017029469773901),(1675,91813382119446),(1676,2251609936497483573855380341899308),(1677,6235720159176139391109),(1678,423386198091161631),(1679,436896996973273119),(1680,119687567144360528807575596),(1681,959350843336884357),(1682,19647332235249081842548777),(1683,391835709247488007),(1684,14905446626656816316453),(1685,8117288054694178029629),(1687,68725315878991),(1688,68725584339004),(1689,626461740068109465145184551058),(1690,869283245211238428),(1691,67077591801911),(1692,2804215883863232159750),(1693,144295509982560145065731078566757397610516),(1694,310765968152494085),(1695,32039744336098752479805460),(1696,4612176961917619044372),(1697,105561505751093),(1698,9297848144166145523836),(1700,274854729019115365490154291206),(1701,9076838540037124972679),(1702,9076667379610442629270),(1703,7181320242),(1704,16912310364),(1705,292763115857453076),(1706,15053097165180512075842),(1707,144295343889902949001860304843337980067846),(1708,6308732987),(1709,9334903781686459678748),(1710,119688268305299409180672066),(1711,25692699230087530059710468),(1712,73753182877616450571665549),(1713,135252682399907),(1714,238715522013962260),(1715,26297162090371741957390355),(1716,2662693),(1717,161083554308100),(1718,76167972019532010070442038),(1719,140754468700365),(1720,9335070422577039343748),(1721,981897982156111924),(1722,869294245831483545),(1723,12080971828),(1724,1135026966690889852),(1725,1035947774888738918),(1726,391858251249393671),(1727,123615875171906914477318165),(1728,58337644489923968843964578),(1729,981897982156013608),(1731,6715299436706505596949),(1732,6715425574331791884309),(1733,810731501514899477),(1734,563009333223759925),(1735,67623992074276),(1736,1338799984786681399450123550998534),(1737,14905446628856040955950),(1738,1013402835428253844),(1739,8264952076524132671509),(1740,563000534983155748),(1741,9334903780586948034588),(1742,96218610172039),(1743,810731503327289365),(1744,810733705034899477),(1745,68008718685639316710064149),(1746,17614096554156082120668584884350394414),(1747,1099005315826229417),(1748,127006747828393),(1749,32039744336098754493095956),(1750,391842306719981593),(1751,7305775444934093750336),(1752,103366375415977),(1753,557131355101487052448212418584),(1754,83019436843093),(1755,210466129132569437224426446854),(1756,702609372504858647),(1757,6678405983748827086872),(1758,4612109407376003186714),(1759,108864805871769),(1760,210474592093057209476636098566),(1761,8265033158364754657376),(1762,1040432130579153043),(1763,1013398437112283152),(1764,869299743725289634),(1765,508942495712141344),(1766,127005875314838),(1767,10847144917140509089798),(1768,32040113311524172215820309),(1769,59848580340443732211957862),(1770,1040435979809603753),(1771,869295345544487036),(1772,5131999333438627634973028527800341),(1773,869294245227544712),(1774,76472859994756558921998496),(1775,400188182295234455140052195813108612399110),(1776,15089819494548301324294),(1777,67077793103919),(1778,7822243731756700311687),(1779,490925348289396781),(1780,14905532223640260059189),(1781,67074571862063),(1782,8301796027828255506580),(1783,1315084628981489668),(1784,88253540411941717050294276),(1785,1013409433303359641),(1786,77378373722800370482413725),(1787,77378373722800370482389145),(1788,9076838540037192007846),(1789,1135000024763138181),(1790,269902967459890680502558244892),(1791,1824030971037630470),(1792,139103388934313),(1793,436896998315450399),(1794,436896998315450393),(1795,1139541010336301218),(1796,1139510222869774489),(1798,7121298999746992775313),(1799,6678505071188846551193),(1800,2854839789552617100682042545586420977553129525),(1801,2069021206831414924164520474722308),(1802,127004935749767),(1803,73751411787511295856885908),(1804,67074370428967),(1805,19948751938817560292696068),(1806,3136315801445440061445),(1807,423386199433338905),(1808,77379554359464781218594973),(1809,824258248550875200),(1810,8264843975289668870229),(1811,1035945575193837702),(1812,127004733988935),(1813,8818584108159837978760),(1814,15839076485),(1815,3136216737647807332357),(1816,16577495204),(1817,16577273989),(1818,2535563671855448907461402672087084),(1819,761196308224720917),(1820,391848903789715476),(1821,11812544675),(1822,77378373754336008804220956),(1823,8818584123004184543401),(1824,210474592093025682629977063430),(1825,20605184107795874617124120365495451668),(1826,144295842289554139534615936455773679419398),(1827,270245116042616837),(1828,307041168638452088749129244700),(1829,307041168638461097597651427356),(1830,134155921301541),(1831,633901773675207330947912835234),(1832,436896994691325972),(1833,436871705521192977),(1834,103907405889556),(1835,139627533044989972),(1836,391830211957825556),(1837,2150098844208105591414070947512326),(1839,134155586674821),(1840,9076838540037124710535),(1841,1108012517093990535),(1842,10200883224),(1843,11275534360),(1844,684594977820827672),(1845,819738700904308760),(1846,9445602264933595472041),(1848,61578490322999),(1851,11275567132),(1852,9003028959423225045012),(1853,73752813316673597226786836),(1854,8523265059048020844697),(1856,15436415078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2604628,get4 s2604628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2604628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1c253cdb51a35 0x52471b8d568f4f 0x277c4868ac70262 0x168c278831518d6) (w 0x1b4410488131283 0x6b46b3495d9266 0x3ec2868e410662 0x25020d6c31509e2)) (q (w 0x25740d687f512be 0x13c418a893318d6 0x30c42e541ad8da2 0x1ea423481ed0bd2) (w 0xc1c4038bdf0cd2 0x26c40978607061e 0x19fc619845104d2 0x32fa2f4c0930bca))) (q (q (w 0x1e5a4aec1051b6a 0x17a633f80f90bd2 0x10044d8c421189d 0x3e42d1895d0bd2) (w 0x1f322f4c2090cfe 0x2b064488401068a 0x1fa42008345004d 0x6b45608a3b0bd2)) (q (w 0x380433f86d101f2 0x18e459f41ad8bca 0x9a40978805068b 0x17a44ae87ef08a2) (w 0x1b4443e85a30412 0x20122f4c67f01f2 0x17a43f3856318c6 0x261436881ad10fa)))) (q (q (q (w 0x270c15d8097018e 0x56465f40c78096 0x129c3cc41ad820a 0x25044498401035a) (w 0x21fc51d87f70412 0x23a404985a31bb6 0x129e4e180970faa 0x1f4c3dd8a3b0f89)) (q (w 0xec450f82910126 0xed420383a5076e 0x1b4402584a7018e 0x184c47c404b8576) (w 0xb4c4998986818f 0x24c40b89851102 0x1f5c42580c710d2 0x2dda15dc04b11e2))) (q (q (w 0xaec36888eb0b46 0x31c43442bb8096 0xed41d28e7d018f 0x12c47887d70576) (w 0x1fec50188ec8097 0x22642088df7042e 0x206c70488831266 0x1f6c43689c309e2)) (q (w 0x8240d687a68577 0x22642008a030ff6 0x38242d188831ce2 0x21b43ed885111da) (w 0x184430682bb0da2 0x2082025c04b09e2 0x1a7c52541ad9342 0xb4e17180b28577))))) (q (q (q (q (w 0x30aa171cdf90c0d 0xc7c13387411b92 0x104450a89968803 0xd5418c8d5e880f) (w 0x15546a486c8894f 0x143432c89df0852 0xd544d18e411abe 0x184c40d442989e2)) (q (w 0x1e9e20c89448bd3 0x17a24a0c61310a1 0x206a4aec90d027a 0x257430989878b6a) (w 0x28ee33f816a92bb 0x2434560c143149d 0x2bce678881a95b7 0x50409b80290e95))) (q (q (w 0x14344868d71092a 0x3d42f289a3084e 0x13c442e88571d02 0x2c5c1f48e6c9657) (w 0x5c407a8d8910fe 0x241444a8e10967f 0x7740bc4bf990e2 0x268c69e874a9863)) (q (w 0x31be0a0813718c7 0x7742e5855f1862 0x2cfc3d38bf90822 0x14325fcc60d1c3e) (w 0x15b62788c630ada 0x50409b813d1a6a 0x2b6c20881dd02f2 0x2cac59f87a717f2)))) (q (q (q (w 0x305a3d3ce1f0c1a 0xc7c72f8c851b92 0x21642f2868d16e2 0x241256dc6831d02) (w 0x2b6c59fcdb1130a 0x387c30687a717f3 0x211458b88288f4f 0x387c3d382a71042)) (q (w 0x1e9e4ae8af30c1a 0x28865108def1229 0x2bce0b880f51bb1 0x1e9a60bc5b51005) (w 0x2e5c4404987930e 0x36ac30e861b1863 0x15b2673c4f103ae 0x105c0bc8141026e))) (q (q (w 0x10440ee8d351346 0x2bcc6738803100e 0x168c2da859912ba 0x2843f2456d8f4e) (w 0x219469f80df01de 0x37c1e54af390d2 0x36ac4c288f099e3 0x50c0eb8af319e2)) (q (w 0x261c306856d17f2 0x1e9c2d1859912ba 0x26162da88008adb 0x15b602587a70ada) (w 0x1e9e4d185e51cf1 0x19fc436860d10ce 0x1e9c482498790ae 0x101e6e484068f4f)))))) (q (q (q (q (q (w 0x19fc20387a710e1 0x33e414544079c3e 0x201433f87a704be 0x259c20385b519ce) (w 0xed41be8afd130e 0xec41db8a07074a 0x1f8c72c8800874b 0xedc503895d074a)) (q (w 0xe96025856d0762 0x243469381370851 0x23e44768d9f0b46 0x9dc30986111aee) (w 0x168c595440782e2 0x101c43688650c1a 0x15b6728881a880f 0x339c70f85a31b2d))) (q (q (w 0xc9c1ac47a782e2 0x99c1f484510842 0x3e458b8c4f0d1a 0x1f8e306867f10fe) (w 0x5c407a8d9f1b12 0x10a46e1889092bb 0x390432c86c90bf2 0x2ddc0a08137087e)) (q (w 0xd54278890d0a46 0x4c46e688e88853 0x23b44758d3b0c1a 0x10a42d185ad1122) (w 0xd544d1850d092a 0x1f8c441498789e2 0x101c4ae898710e2 0x3d421447e38f4e)))) (q (q (q (w 0x1e9c3f18985104a 0xe94368804b080e 0x168c6e8856c880f 0x10a630988f911da) (w 0x219447580b11b55 0x5c470f81d70b46 0x21b43068ada8163 0x2efc59f456d9042)) (q (w 0x1a0c21480b10ada 0xe94368804b080e 0x22b2025c4070762 0x39344b440b18c26) (w 0x24cc40443a59346 0x12c45644078096 0x313c7158caa8853 0x10a430688a704ce))) (q (q (w 0x1f240498407110e 0x101e02580b110b6 0x33a2214c5b51011 0x10841758d3f064e) (w 0x2c5c07c868d08a2 0x221c5348c4f1956 0x183467388a70cfe 0x227420380f5115a)) (q (w 0x216c439882d1152 0x2022203c04b0162 0x10bc4fa47a7827a 0x287c32386028fc7) (w 0x1a7434f88ab0556 0x1f22455c82d0cd2 0x20b642d882d1c12 0x109c35f85530a15))))) (q (q (q (q (w 0x28dc45586831b4e 0x22ae2f2824513ee 0x20b4455892f1899 0x216c4538da7084e) (w 0x1a0c45686130c1a 0x22ae02584f1080e 0x1882497c4f10a15 0x30d2310c6711c02)) (q (w 0x12c058495d8262 0xd0c1898e12930b 0x268c06f80e501e6 0x1adc6d888870286) (w 0x17946d385ed084e 0x18344538245105a 0x1a0c4c2885b115a 0x12c44e88ab080e))) (q (q (w 0x101e1288e288097 0x381a416c5b51305 0x1c3428748ab8d3e 0x1aea386ce450a1a) (w 0x1b024c2c62f0b2a 0xeae1d586bf1156 0x364a455c31518cd 0x26c257498785ee)) (q (w 0x18bc217859509ce 0x27d611a832e8137 0x81a4fbc4ad18b9 0x1a1c72f4207863e) (w 0x261633f8984946f 0x16ba4f3c41b13cd 0x105c3a545af89ee 0x29a63458bc08e97)))) (q (q (q (w 0x21aa56dc68f19c1 0x106469c486b8832 0x2a061178a8095e7 0x37ea595c0f51b6d) (w 0x2efc70b4b3f8116 0xeae33f83aa977f 0x27ca39fc3470e7d 0x106466149f3882e)) (q (w 0x2fe63438c0c9783 0x1102606c61719a1 0x279c41544418832 0x31760eb8e129057) (w 0x25d634183bd12e9 0x164c19f867b0a31 0x330e1de81210d06 0x3772579c05515e5))) (q (q (w 0x183c3ed4cd18762 0x339e2d68e4299c3 0xd82419c2471065 0x1b0a674c6690cea) (w 0x137c00d4cf18ce2 0x1b946944d0389ca 0x2b2e56586ce9a37 0x11a2694c0f91325)) (q (w 0x3ec3fb4d2d80be 0x16c4354d3990fe 0x3cc0a18c29069e 0x201269dcb2709e2) (w 0x3bc3fb4d479266 0x18d400d4d498faa 0x355e3938a008c6b 0x357e306861110d9))))))) (q (q (q (q (q (q (w 0x359e432861311d9 0x206c6c2c6131005 0x25064a088209b4f 0x2cac512c3f11449) (w 0x30442e686c90d9e 0x277c02c84b30976 0x304627885a30a4a 0x2b1c2af85551781)) (q (w 0x3044278852500b2 0x2b1e27885a313be 0x277c66b84070d9d 0x2cac3864cd78b46) (w 0x1b3c36483d90cb2 0x243402c85f91186 0x13c42d189df1822 0x168c5bb8ac68e1b))) (q (q (w 0x3ec1c68e7a958f 0x36d630988989823 0xf4c66b4db790b2 0x19ac33c835a9b87) (w 0x13c46e18ac69bb3 0x25744184ddd86aa 0x2cc30382eb087e 0x2ce2f2868d04d6)) (q (w 0xf642da8acb0a45 0x1794278868d1b4e 0x25760258d5f1d02 0x2b2e6db89331b4d) (w 0x34ea6f7c4510841 0x25745654d3b8b66 0x37de21f8c3492bb 0xd846fdc3c70d9d)))) (q (q (q (w 0x181c09786790c72 0x277c292843f0262 0x21f2703c5a30d1a 0x21c26e1c8711b86) (w 0x17e42914d479a8e 0xc546be8d909c17 0x13c47034d9187a6 0x387a708c95d04ce)) (q (w 0x2bcc4ef4d3b9a76 0x172c09b855f02fe 0x13c410089a302f2 0x2cec1554e138b46) (w 0x34ea59dc68313de 0x198c35f4d3b87a6 0x16b44d546638ce2 0xe2c1c683f10eb2))) (q (q (w 0x4dc6e08c631c82 0x21aa70bcd3f0282 0x35f40654e298b66 0x32e18a84f1118a) (w 0x268c61a842702a5 0x54e0a98c349c57 0x231462e899f1981 0xbac58b499f8b86)) (q (w 0x183447c870c9983 0x804637470d958e 0x105c47887d51a7e 0x268c278850d092a) (w 0x27cc1008d3c958f 0x183448188f90fb6 0x12547088555158e 0x12c4d184f10a1a))))) (q (q (q (q (w 0x240e09e88128aab 0x155447587d31a7e 0x1f522aac9a3082e 0x3844563c87f01ea) (w 0x15546cf8d970c1a 0x25c1a3870c8aab 0x21fa386c04b02e2 0x1c3443fc8830c1a)) (q (w 0x2c5a2aac5551c22 0x25742f28e010166 0x1c361e38cf28167 0x23a4441c60d11d9) (w 0x1556059855518df 0x33ce2fb8ddd0095 0x12c2aa84f11b85 0x142c24786549a7b))) (q (q (w 0x300c2a9862708f6 0x18fc17b86bf0d7a 0x36446ab869906fa 0x9dc1f686d707a6) (w 0x23ac476867f12ba 0x76c5cb86911afa 0x3a407e84f10096 0x33cc44883a51afe)) (q (w 0x1c33f85f71a7a 0x168c6ef4b978aaa 0x3f436e872307a6 0x13c46be80cb01d2) (w 0x2e5c43f890518de 0x9dc0258555000e 0x16cc67340cb92ba 0x37040f983f11356)))) (q (q (q (w 0x50409b8e4118c6 0xd542e186a31a7e 0x268c278850d092a 0x206a2aac8f90096) (w 0x1f6c049846b105a 0x32c4ae84f10aaa 0x2cc43f89a3084e 0x170c3518e168aab)) (q (w 0x13c4286849506aa 0x1834478804b1346 0x11541058822905b 0x137c098845b18fe) (w 0x24c237846b1c56 0x1554306882d0faa 0x141c29089a3084e 0x2cc43f80cb12ba))) (q (q (w 0x34e46ca87d48aab 0x3d407d8da30c1a 0x2cc43f855501be 0x2ce065895d04ee) (w 0x16468987550889 0x16b448685231356 0xccc1c5875908ee 0x12540b58233066a)) (q (w 0x14342138899112a 0x13c435189a3074a 0x17dc00380cb0b86 0x179433f80b31822) (w 0x2cc73543a58096 0x14922aac3a501ea 0x1fa46f681311512 0x1d6418a899e8eb3)))))) (q (q (q (q (q (w 0x17dc06584f10aaa 0x19fc0598c1112ba 0x3a406f804b0bca 0x2cc6a383a501fa) (w 0x10ac3a783c8874b 0xe41c58495164e 0x25a44e4850d1c82 0xc546a78d7d1346)) (q (w 0x4c4379455589e2 0x37c3fd8d9f1bda 0x20b64cf87d48eb3 0x3f4416860d0eb1) (w 0x155406f80f501d2 0x21fc482831518ce 0x1c065895d074a 0x36a2059c04b0166))) (q (q (w 0x32e4ae80b31a1a 0x2cec12f822106b1 0x38c411886b70d72 0x91433f85f10bde) (w 0x8866d883bb063e 0x8821d2c0930fb5 0x2cc4ae84f11472 0x36ac70487da8777)) (q (w 0x1556059895d11f2 0xc8c20f8a1f1969 0xd0c07c866f0642 0x19fc4148a83077a) (w 0x17947008da9048a 0x34ea337c0df0f56 0x2cc025866f0bee 0x19ba025c0cb12ba)))) (q (q (q (w 0x12c05980cb1cd2 0x1f420f404b92ba 0x117c2f1819d010e 0x36a406580df0096) (w 0x1f52025c0b312ba 0x18344788dab1c12 0x109c2f882310aaa 0xeec00389051346)) (q (w 0x257405982450cfe 0x28d41a640cb8096 0x30a43fd85fb077a 0x23d43ed814301de) (w 0x2414122867f09e2 0x2cc06580df0f56 0x31720cec04b12ba 0x50c07983bd146a))) (q (q (w 0x18343ea8d4901ca 0x2414122867f033a 0x2cc06580df0f56 0x3822025c04b12ba) (w 0x2cc4ae804b1342 0x2ce09b81788097 0x1d6c636853d0a45 0x50429240cb8eaa)) (q (w 0x1d6c065853d033b 0x2ff21dec4d10777 0x10c44ee8d71008e 0x14044c445558bca) (w 0x3724418466f821a 0x35c40238af68d6f 0x17942c9843113ba 0x1d6668983f88d73))))) (q (q (q (q (w 0xa061fd82810669 0x106c27b83bf163d 0x1734268886b13be 0x5e2414c5a316ee) (w 0x13dc4ef482d827a 0x8bc116835c9063 0x364c179875892bb 0x205c6a986e50502)) (q (w 0x4dc404880b100a 0x349c0bf817900e6 0xa064168803105a 0x17dc35c882911b1) (w 0x1d661db8b530096 0x11ec4cfc2970b99 0x15642b383bf0b46 0x20a43fd88c711f2))) (q (q (w 0x1cc09b8a4d0eb2 0x394c693817f02f2 0x1b223acc82d0bee 0x356432c89ab0e7a) (w 0xbc3a283350666 0x14426888290196 0x5e42e58a470b9a 0x299443680b302fe)) (q (w 0x1d6442e886910ae 0x17dc290828107da 0x80440440cb905a 0x184c46c428183d2) (w 0x1ae23acc04b0e7b 0xc4c1b04a3583ba 0xedc51a87589507 0x21aa140c0cb0502)))) (q (q (q (w 0x7d473b47598976 0x2182140c0cb0502 0xedc3f2804b146a 0x80442d81f50fca) (w 0xd940178d1a946b 0x32c1408a349513 0x37241358a828197 0xdf41da8afd0662)) (q (w 0x32c73342818d1a 0xfdc4c383f88197 0xf5c6f149879a26 0x249c7148526946b) (w 0x2012541c65b0632 0x162446b4af79c72 0x12c54f4b538afa 0x2a0c1418332972f))) (q (q (w 0x349c5cb817b00e6 0x12c2fb887910c2 0x240e06589028507 0xccc5cbc2331875) (w 0x17dc0bd80731506 0x219443e89031a4e 0x21aa481c0cb0506 0x15544814a8380aa)) (q (w 0x393c20942838506 0x15543e74903881a 0xa0c06587d30096 0xa0e5ec828c8197) (w 0x182a601c2e10555 0xa2a608cbdf097e 0x372435e8c63858a 0x2d8c1ab867507fe)))))))) (q (q (q (q (q (q (q (w 0x3692633c41104ce 0x24441988b8307ae 0x291c32d865709ee 0x2dee2d18e0716f6) (w 0x21e446888a10402 0x32d602588b111aa 0x154c2c9800b0fe9 0x307c67583f699cf)) (q (w 0xbc45f44c1f83e6 0x204a5f4c3fb02fe 0xcd41198be90402 0x22944f08e0699d7) (w 0x8044164cf390e6 0x1b2a68dc87d100a 0x33a4098817907e2 0x233431c898d05d6))) (q (q (w 0x1afc33186910c06 0xe34133868d19ce 0x99c6758267196a 0xdf467542eb9c72) (w 0xbae1338e3905d6 0x344a416c82d1009 0xfdc1dd8cb585fa 0x173452384d107f6)) (q (w 0x8042fb85a30016 0xbae1758d1a8777 0x180c58f8c950cc5 0xad431c863f036e) (w 0x195c27b83330d92 0x168c7038d590cb6 0x22a444e868d19e6 0x33ca44ec873114a)))) (q (q (q (w 0xbac456889d06fa 0x106c5bd42eb84ce 0x8042d18b771c0e 0x2dee67c8be8913b) (w 0x2f861c68be1183d 0x2fa62f2824714a9 0xbae06586d705d5 0x18e409785f5112d)) (q (w 0x195c48886c9078e 0x225e34685a31c0e 0x1c24468889d1141 0x99c02582eb0d02) (w 0x16343f842eb8196 0x131c14147098b0a 0x17d419988cd0466 0xa0e13383130cf2))) (q (q (w 0x194c32885750935 0x25cc2d680310056 0x26ac3b786e50d96 0xccc4c382f70cb2) (w 0x8cc40d880b102e 0xf1c1fc82f1051a 0xe2c1bf828306c2 0x4dc0a0806b16f6)) (q (w 0x1a8c0bc817f0262 0x2f8471c85c30096 0x180a015c68d04ce 0x22c21041379c7e) (w 0xc9c14188cd15a2 0xa0e346822f0cf2 0x1a3411882a7026d 0x3304655413784ce))))) (q (q (q (q (w 0x13ac05f888a85ef 0x2c5c03282ed05a6 0x1ac09b8c4f1956 0xbdc1b0813102f6) (w 0xa0c40787df0f3e 0x2f8471c802b03fa 0x2bdc025868d04ce 0x18e465e85288057)) (q (w 0x202409e89470b6a 0xbac06582670056 0xfdc65a83fa8057 0x13dc34c8542817f) (w 0x199c63341378b5a 0x5e40988b630502 0x20b4140c41103ba 0xb4e368841103ba))) (q (q (w 0x1ac1418abd02f5 0x1a341408cb10522 0x225c43e428184ce 0x2a0416982670502) (w 0x32c290868d0056 0xa0671c88068057 0x261c05f82951b25 0xac1408886817f)) (q (w 0x1d8c54788068503 0x5e40ee85850da2 0xa0e527804b111a 0xcc419982dd1511) (w 0x254427c891100aa 0x168c2928529124e 0x293c44a800702f6 0x21c414082831122)))) (q (q (q (w 0x14044d8402b8056 0x313c2288be907de 0x1f3c2c287c70f82 0xa06065802b0096) (w 0xcc2141c267112d 0xa0c3e342d3862e 0xac06582810fa6 0x182c33c8c2a8057)) (q (w 0x244421f8639078e 0x1a34292852912a2 0x18e455b85228197 0x3362140c6cf1222) (w 0x50c4918639197a 0xbae1e981431a2e 0x13e4393449b90e6 0x13e46a7872a8a87))) (q (q (w 0xd9412e87270e46 0xb5c01788f3056a 0x328c1a687cb1392 0xd1c003831512d2) (w 0x101c4a845758286 0x17d640c8959080f 0x492329c8471009 0x145c33985011912)) (q (w 0x10c4368858507de 0x25a45c785748ec7 0x1f2c3298143062a 0x150a416c02b0bee) (w 0x317c4ac852507be 0x150e0a18347000e 0xe2c19a82af07f5 0x168c0a185f49117)))))) (q (q (q (q (q (w 0x227646287bc8beb 0x335a462cab10fb1 0x14a2466c5a31222 0x5441a6892380b6) (w 0x1f3c5cb896892e7 0xac41687c50096 0x37c2c28c148057 0x16d4409882d8056)) (q (w 0x1a445d888e2930f 0xfea471c6710cea 0x2e4c4714a4f8606 0x18e44a946918d22) (w 0x238e6278cab087e 0x254e2c2867307dd 0x2242544c0df1829 0x238e4c3882d11c6))) (q (q (w 0x107a4c3c1310195 0x10dc2458021004a 0xce44094437887a 0x238e4718555114a) (w 0x2284547c339101d 0x238e02588e3156f 0x291c1dec3bd017d 0x1fec3f6800b0b9a)) (q (w 0x168c5bb87eb147a 0x291c5bb83bc8fdb 0xeaa1dec5a30402 0x30ec44b822b04d6) (w 0x17dc07687ed0b26 0x2c1de85cc8fdb 0x1c44388990402 0xac2d185f70fda)))) (q (q (q (w 0x2e0258ab711c6 0x2c36b87091511 0x2e025802b01da 0x21821dec04b151d) (w 0xef445047ed8c26 0x2a0a005c04b0016 0x5d429489510976 0x5d62d180e301e2)) (q (w 0x1de463688310e75 0x16d406543bd8eae 0x104469a873b827a 0x148434682671502) (w 0x164c4a986be9063 0x20c43f488911ab6 0x359a418c68107da 0xac07688310aaa))) (q (q (w 0x36e406548318016 0x1afc339898891c7 0x1fa46ad8a3d8b26 0x2a0e1f682830d02) (w 0x3c40a081731051 0x3b473b482981c6 0x2a241db8a3c9513 0x20c4541868101be)) (q (w 0xac06f80ed0016 0x131426486009063 0x7342a584ad11ae 0x31ec05086630396) (w 0x1fc41db87090422 0x99c54f80ca8143 0x5f40f4880e8a97 0x236402581751052))))) (q (q (q (q (w 0x223434680a111a2 0x37c2fb804b1062 0x286005802b01da 0x359c133873b1025) (w 0x2c05086d11122 0x168c13388e282eb 0x1cee07687e91cee 0x30fc6e484031859)) (q (w 0x99c3488a81011a 0x164c1db85a30a42 0x13bc4c4408d8d1a 0x20a4348c5250807) (w 0x168c06f886d1053 0x1a462d186909063 0x342452683bd0b99 0x231c348814102e6))) (q (q (w 0x1a8c04688310c26 0x3b406f85f70096 0x2262046c5a301e2 0x17dc39d808d1052) (w 0x152a046c5a301be 0x223446c87ed0b46 0xac0258175011a 0x2012005c00b0142)) (q (w 0x4f4065408d8b6a 0x35dc0468267100a 0x2e0058871011b 0x1fac393840318d5) (w 0x1bcc1a683df1142 0x1c0a1804b1946 0x2c2050c315068e 0x50c06f80a10de6)))) (q (q (q (w 0x17dc07180f101da 0x5d60a18c708143 0x2c01580a10935 0x1b4438485da8143) (w 0x14a40ee85991026 0x14c02d817d1032 0x1c02582770e4e 0x50c1a6892b068e)) (q (w 0xef665183df062a 0x1f94002c2350009 0xdf41db832f0ff2 0x100e18a8347000e) (w 0x359c2e186d11c79 0x25444b987588937 0x100c24d85a31032 0xf1c1ef83db077a))) (q (q (w 0xc540a18ca31256 0xef607180f101da 0xac00580a10bee 0x256449185428057) (w 0xac32940a18286 0xf3454d400b8016 0x12015c3fb07ee 0x161a38007062a)) (q (w 0x1c42c88f30dd9 0x100e27b8524879b 0x20b43e9449b8b5a 0x150e025800b0f9e) (w 0xcbc5a5827904b9 0x1c8c080838d035e 0x25c36c86dd0dee 0x6be50083d3062a))))))) (q (q (q (q (q (q (w 0x25c36c86f70201 0x150c1418e6684f3 0x13e44ad45438016 0x150c49587c68a97) (w 0x150e00587c50f7a 0x9e44b084f90a49 0xf7c12989f88ca7 0x1a460cc880c84a7)) (q (w 0xc4c5b1813102ba 0x196451a46f78662 0x1bdc43283311cb6 0x23b43e6838d009e) (w 0x5c404b87f511d6 0x5746e68e768e13 0x1552393c543004e 0x1c24393838d0dee))) (q (q (w 0x37c0848119022a 0x13242ec46f78a86 0xc0418187a48e13 0x1cee0ac8dc48e4f) (w 0x1d6609881991025 0x4c40ae8c830d21 0x15566e685548d23 0x14042c285430d22)) (q (w 0x133403446919802 0x1a4637b8690899b 0x1a443ac8dcd1acd 0x257457e89fa8d23) (w 0x2ed4368859915ea 0x182a37bc783042e 0x121a266c457099a 0x89406585c1045a)))) (q (q (q (w 0x20345da86d10b6a 0x4c40c0815d109a 0x2c442d45c18a42 0x4642e085548eb3) (w 0x150c2c286910212 0x10b426680208aab 0x1336346826f00fe 0x1a042668c830ded)) (q (w 0x19dc5fe85850d1a 0x133660084ff0a02 0x10a62cc8bb50851 0x133409885c18a4a) (w 0x16142aa8c0109de 0xa02266c6910a86 0x19e41e388130b6a 0x1556346835d06ae))) (q (q (w 0x1554348c2671acd 0x16d434880ca8aab 0x13342aa81311026 0x13346e68d76899b) (w 0x201427789308aab 0x15540988b15187a 0x150c266887d0b0a 0xe344e444cd8d02)) (q (w 0x1a463ef88070aab 0x1bde4238a8d0fd1 0x37c08a86918d22 0x3dc07381ae9053) (w 0x20343ef8807009e 0x17dc02586910dee 0x14045c4820b02e2 0x20a46008bfd0312))))) (q (q (q (q (w 0x27ea0d7c543099a 0x1b445da837d0b32 0x1e5c3c189c9042e 0x1bde36889028d23) (w 0x85c443892b1011 0x133434086910ed6 0x42406f81af0b0a 0x10da348c5430232)) (q (w 0x1043c186d1044a 0x14045fe8585030e 0x2022416cc0109fe 0x85c418c887108e) (w 0x61c568882c909b 0x213460086770cda 0x13342a181af0d22 0x1a462da8d1c835f))) (q (q (w 0xfba416c871100a 0x89420e8d7309fe 0x21cc4cc86d10bc2 0x150c2c2841d905a) (w 0x5ba0d7c4cd035e 0x20a460085010a42 0x19b433b8e630a86 0x150c26688291802)) (q (w 0x1bdc4184829835e 0x10a4493833106fa 0x4240c0816f003e 0x1614340852101be) (w 0x13bc2e0416f8262 0x1334414816f1802 0x6bc09885430b0a 0x13342a18585083a)))) (q (q (q (w 0x6060a8825482df 0x21f4448892b1025 0x2e7a0b7c4cd02de 0x66440741af836e) (w 0x1fb40258dcd0262 0x6660b7804b11b2 0x22340258691101d 0x666025816f0332)) (q (w 0x1044407892b1119 0x956368804b1072 0x21821d9c6270765 0x234412a841d8e7a) (w 0x664450804b10f2 0x1fc20ccc04b02de 0x266c105880f151a 0x234443c85430332))) (q (q (w 0x14520b7c04b02de 0x666340858109fe 0x2562084c1090f0d 0xcc11d425584ae) (w 0x19b433d83588853 0x9560a78254899b 0x14722e0c23d0679 0x6c0108423024a)) (q (w 0x18bc21b848b004a 0x164c64446918d02 0x19cc28a46f78d02 0x20a61d88cf48e7b) (w 0x191c13684570c15 0x91433a833c84db 0x175a323c3b112f6 0x334092482d89be)))))) (q (q (q (q (q (w 0x21362c987f49063 0x10dc34886f1145d 0x108a378c5850d02 0x261401088e38916) (w 0x28bc3378a630ce6 0x1bc62c284370de2 0x1f52491c3db0e65 0x173a495c7f703ea)) (q (w 0xbcc1fc45678ace 0xf840a789b885e7 0xbce1eb82f29263 0x256e0f781fb0fbd) (w 0x206a4b0c1f51239 0x260c2334985908e 0x260e5a2808f09de 0x366a4ccc0df1965))) (q (q (w 0x152c13c49b9989a 0x1f0c047846e84f3 0x1e9421888031b5a 0x168c2e68a05099e) (w 0xec442b83b70fca 0x78c40149fb90b6 0x216c1db87e513f6 0x2f1436f49fb90da)) (q (w 0xcbc07b80e70cb6 0x1d744b882351aca 0x1fec57e8b2f059a 0x2d641db837d10a2) (w 0x2d3c30985a3148e 0x168c2e6829716ee 0xec44fd8d770bd2 0x1fec0f1881a81ef)))) (q (q (q (w 0x3dc4fd8613076e 0x1afa07bc9fb0162 0x172c2a981e38e7a 0x17a62d184310d02) (w 0x152c502802d0799 0xd1c2d1817d12c2 0xf362b6886d0286 0x1e1a2b6c61111e9)) (q (w 0x3724087835904de 0x3dc2f4473d8d1a 0xc342c9837693f7 0xdde0ee86811206) (w 0xddc44c89311035 0x78a481c8510b46 0x24c440141e38d02 0x168c410837710b2))) (q (q (w 0x7a440143778c26 0x3dc1bb8902946b 0x1da207bc75913f6 0x17345238d13052e) (w 0xfec17c82ff07ee 0x21b447c837d0b46 0xa5c0f7881a852f 0x112c6c1429781ee)) (q (w 0x260c0cc877b08ce 0x10c42a78c83011e 0x172c2e68553099e 0x184c1fd872706ef) (w 0x3a02225c37d0b46 0x112c3e18d5f0776 0x3dc309885d10d2 0x36121ddc29706fa))))) (q (q (q (q (w 0x3dc14b83bb03de 0x39dc28f86b8852f 0x3a042f481dd03f6 0x359c07b82971abe) (w 0xfdc17e83c881ef 0x13542b3429787f6 0xeee592857885fb 0x267a039c07314b1)) (q (w 0x320c6b8444b8b46 0x150a238c43108e2 0x1ad423887c3079a 0x357c74085e50bd6) (w 0x3dc42d84310d02 0x2ebc2a143cd8b86 0x2a4c0a1886710b2 0x13dc34c87c30a4a))) (q (q (w 0x17343d28b4706ee 0x1a8c4cf8a050b96 0x2994434885d0096 0xf343f2886d0a42) (w 0x14845328a4710b6 0x1b2416e864486ef 0x149402c8bc0879b 0x1ad423844d58a46)) (q (w 0x3a0421885e50bd6 0xc7c39e44718d02 0x17d444c451f96ce 0xec451b8c850a3e) (w 0x11c42f285431cce 0x250430888ad1d02 0x3dc34083770c26 0x7a46d343778b86)))) (q (q (q (w 0x3dc6af84711cce 0x21aa1bbc3770b86 0x1b5c07b44718882 0x3de1bb83ed0b86) (w 0x17342e58559163d 0x147e1f186ce86ef 0x221a084c1190211 0x10c44d645599b5e)) (q (w 0x5c41d288ba8acf 0x15e645f8516874b 0xefa2f4c6770fc5 0x15d22fac0f101c6) (w 0x12ec2ff886b01e2 0x3dc13b895100b6 0x19160a185290a96 0x1a66040808b0f0d))) (q (q (w 0xe9235cc24516e5 0x3dc30687db001e 0x150c3ea43a58b46 0x224c49888148e4f) (w 0x10c46f7846a8e7b 0x1da65f480930a9e 0x1c9c07b89c30e7a 0x25621d2c5a3074a)) (q (w 0x24142d181430c8a 0xe940b8800b10fe 0x30ec1158768874b 0x1c9e1e988cc8c8b) (w 0x13dc46185f913bd 0xec456a89dc8bf3 0x1834456873d848a 0x219c39e88a690cf))))))))) (q (q (q (q (q (q (q (q (w 0x219e1228c3a8e7b 0xe9407b88c38e7a 0x1ca458f85cc9207 0xf3c02d825d09ee) (w 0x317c4ac85290a4a 0x26d43ea47298286 0x25642fd85289263 0x24c42d181430bf7)) (q (w 0x9144ee82311c12 0x168c394498381ee 0x24c44c188f111ea 0x9dc4ee82311c12) (w 0x91461d80f7048a 0x219c482472981ee 0x3dc1d289030e52 0x17a45a243a5800e))) (q (q (w 0x11ac25f845b0042 0x1a0404985670332 0x18343fd445b8862 0x168c2fd45e98fee) (w 0x229c1de85748bf7 0x116c49881430bf6 0x1484482873d10fe 0x150a1dec0f704ee)) (q (w 0x3dc1de88c30c8a 0x17ee22d8930877b 0xe941de82010c8a 0x150a394c52101ee) (w 0x8042fd872910ce 0x3dc29083a5077a 0x14040878518874b 0x1ca600d8422877b)))) (q (q (q (w 0x264436180df1ca9 0x229a338c6710d02 0x17a2361c8ad0c1a 0x2a546a6473d988e) (w 0x38b44ee86310cf2 0x219e22d8e33048e 0x19b465980cf0249 0x102c6a6837b0d6a)) (q (w 0x2bf41558287064a 0x265c1ab862113ba 0x3b40bc81311bb2 0x10c411081ab03ea) (w 0x32ca35ac6311b92 0x35341bd866d0372 0xaac14383250812 0x265c1ab862113ba))) (q (q (w 0xedc2c98dc91bb2 0x13bc50985248373 0x4c429082879966 0x230e30687b48c43) (w 0x7fc204881b061e 0x37c0bc81dd03d2 0xedc0dc81310c42 0x372435a85e90b26)) (q (w 0x17ec433845b0c62 0xe94218822110fe 0x1cf20dcc52101ee 0x353433881310b26) (w 0x19ac33c82330482 0x21fc34085eb0bde 0x2772310c4310442 0x188235ac22b0462))))) (q (q (q (q (w 0xe9429085fb0372 0x1b8a0dcc0f70d6a 0x8ec38c86d91182 0xb4418b83190282) (w 0xcc40bc888b066a 0xe3407683fb07ee 0x164c08f89908c43 0x91c4ee86210bd2)) (q (w 0x88443f82770052 0x1b0c10083a50862 0x148407b85fb0372 0x219e723817e8e7b) (w 0x18861c680ed0c42 0xc4c33d89990665 0x19cc5c083609183 0x284c36649038cda))) (q (q (w 0x196435f8ce9078e 0x37c5bd833306fa 0x1a0429089031966 0xa1a460c8c10402) (w 0xa1e098817901be 0x9941b0870d0519 0x5fc212813100d6 0x264406f810d02f2)) (q (w 0xa3633586790bce 0x1b5c1d5825f1181 0x277411986b50b86 0x18842f48593051a) (w 0x1b0c100873d04ee 0x10c4110887f0372 0x3dc1d285210bf6 0x18842f48593050e)))) (q (q (q (w 0x21fc0dc86c30402 0x17ec1d284310442 0xa1e07b82770a42 0x17ac2f782330ce1) (w 0x18842f48593050e 0x21fc0dc86c30402 0x14842fd84310442 0xe9407b82770d02)) (q (w 0xe9414180f68373 0x9142a140f78372 0x93a0dccc3b0c8a 0x18423240438086) (w 0x357c740422188de 0x2bf41fe8bf08507 0x14a2143c67b0cda 0x1f82146c1410886))) (q (q (w 0x83c0cf436189f2 0xeae0f98620874b 0xfba310c6d10c8d 0x14842fd4647991e) (w 0x3dc44145fb8506 0x1d8c12386468ce3 0x1e1c62c846e8e1b 0x66428082470d32)) (q (w 0x183421883ef0c8e 0x191e14186710b0a 0xa0c34086210e19 0x3dc32388e90b0a) (w 0x2052310c5fb02e2 0x188445385fb0672 0x77c0be45fb8c8e 0xf9c5254621827a)))))) (q (q (q (q (q (w 0x3dc0b785fa8c8f 0x19dc3368cb68ce3 0x6e407b8d668e1b 0x114423240f78bf6) (w 0x664087842318b2 0x3dc2c28c1507de 0x10c41158671049a 0x348a07bc5fb1876)) (q (w 0x48c57541b98112 0x6c01287768bf7 0x13f429646718042 0x1d8e4eb85308e7b) (w 0x1a3c1ad867b14b5 0x1b2a3f0cb7702c2 0x186430e87e1078e 0x13f44c447e1912a))) (q (q (w 0x3b446a87f91183 0x1dda481c0df01ea 0x111c26f8c19179e 0x260e44a88e117ae) (w 0x7324ccc6650a59 0x22a40bc821101be 0x1ddc1ec81d3013e 0x27e0988165102e)) (q (w 0x47c10880450a2d 0x127444083990ff2 0xc7c611404586fa 0x5e43fc80f51102) (w 0x22a402288d50ade 0x205c3bb81d307b2 0x154c09881650a56 0x253c36583c70ec6)))) (q (q (q (w 0x187430b86ab1aa2 0x306447e868f0c32 0x15bc04f87f8808b 0x35444a7837d0aa6) (w 0x140c33889570d56 0x1cf4296852f11aa 0x186430e8617008a 0x11660c88fd0d1e)) (q (w 0x27e0e981d502f1 0x23843f080450fad 0xd62022c983112a 0x27bc01e825f066e) (w 0x30643bb8b19161e 0xc7c347884b0a7e 0x2dda0eac0c70d06 0x205c0bc86cb03a6))) (q (q (w 0xcde30c861d0262 0x220434789031692 0x1f843eb804503aa 0xf1c1ad889511c2) (w 0x220448183370d96 0x1a3c30c861d03aa 0x225447087e10fae 0x16645bb4045808a)) (q (w 0x16ac40b4045808a 0x11602288eb16ee 0x2fca0eac9e10a19 0x6f40d043378c4e) (w 0x1afa069c0d306de 0x14ae069849d8cfe 0x19c627f857d07dd 0x23923b1c60d11a5))))) (q (q (q (q (w 0xdf40de8513149e 0x77434e867f0d7e 0x175c275821b0096 0x1dde2be85db07da) (w 0x1afc1b7891f0315 0x14c4297865f08c2 0x1a7428185130a56 0x11862be85db0bae)) (q (w 0x117c3f0c61310c5 0x26041b781a10782 0x23941f6865f0d7e 0xf042f38ad68ff3) (w 0x1afc35d89810cfa 0x247c0d083230d3a 0x1afc4c0836f0782 0x1fe433f854d0d3a))) (q (q (w 0x82c1f6857d0d3a 0x2c5c43141a18096 0x223c306861311be 0xea443d80fb1392) (w 0xdf402588e50552 0xf0470487e08753 0x199435f89810752 0x1fcc47281a10aa2)) (q (w 0x1ddc1058461107a 0x12c2ed869d07da 0x11844ce41a18afa 0xea62be85db0b86) (w 0x223c6228a610661 0x7741be83fd1466 0x1a7424e43c18096 0x1adc519888e88c3)))) (q (q (q (w 0x1544069860d11be 0x11841da83c10cda 0x844503887b0fe6 0x20443e888e512f6) (w 0x77434e883d1146 0xf06025857d0bb6 0xdf4119833510fd 0x19ac22e86bf0be2)) (q (w 0x14c42978da10cbe 0x176c10d852b12f6 0x14c2230c5d709d6 0x6f435f852b0cbe) (w 0x140c289884f08c2 0x1a740d083a90782 0x6862be804b0bb6 0x175c27588c30f6d))) (q (q (w 0x13ac0d087b1109e 0x686025857d0bae 0x1fb21b7c36f123d 0x31fc3f643a99c12) (w 0x2c46743c18436 0x1f3c30688d3109e 0xdbc1e0897b176a 0x176c2a880d3037a)) (q (w 0x684275867111b2 0x1a742be86bf0bae 0x25ec6d688788017 0x1f3c40787f10436) (w 0x84452788a081a7 0xdf43d781dd01a6 0x218465588d281a7 0x184c306888d17be))))))) (q (q (q (q (q (q (w 0x236443c82a310ee 0x2ed4105899b0752 0x2c28188cf01a6 0x176c2e1869d0d7e) (w 0x19c446c8839101e 0x6842be85d709d6 0x4e41df400b8cfe 0x2392069c47b0266)) (q (w 0x79c3cf41a18c26 0x16ec00541bd83fa 0x21ea10dc6d10017 0x3392151c8790096) (w 0x1924177436f8cbe 0x97c14880810156 0x1afc1fe840515fa 0x15f4242865f0d1a))) (q (q (w 0x2ae10c86d10d3a 0xc9c148808102d1 0x2bf412f899706b2 0x5a635f83fd080a) (w 0xbbe35b813102ed 0xbbc1d4c61111bd 0x1f4443180ed00ea 0x25ec43d87f30f62)) (q (w 0x85c0b4821903ba 0x19fc35f83b50436 0xbbe34e857d0da2 0x234c1e0c61110c1) (w 0x150c02580f708c3 0x19fc0b482ef0a27 0x1b4434e857d12f6 0x144a0b4c2170436)))) (q (q (q (w 0xbbe10b86d112f6 0x2ac17783a910c5 0x1a742be81690d1a 0x12c3bf40ab8436) (w 0x7c41e816981ee 0x86c05580230032 0xbbe0d088628157 0x86c41e86d10822)) (q (w 0x104420e421b8156 0x86c02580f71072 0x1272055c6d10156 0x1a742be80ab076e) (w 0x10441e040ab8da2 0x86e2a188d30da2 0xec41248dc90819 0x89434843a996e6))) (q (q (w 0x86c2c286f70d76 0x1b44055867f0752 0x150c4a984608437 0x86c36884110752) (w 0xf0607b88388437 0x102a230c4c51935 0x10042a1449d92ce 0xf0407b88d90ec6)) (q (w 0x234a289c5130803 0x92435b88d90c1e 0x2dc46998b73019a 0x3dc20088610a26) (w 0x86e1e0821b0422 0x1a3c0668ac50f21 0x1b841ac83570cd2 0x9246e4840b0622))))) (q (q (q (q (w 0x11c18f83b10da2 0x375c39c8b7116e6 0x86c3518b7d0d46 0xf06223852c8623) (w 0x13f466e81251801 0x1294112848a8803 0x10042c283b70422 0x8c41e883919b6)) (q (w 0x2f3c3bf44018da2 0x137c2238bd71832 0x10a252cb530b7a 0x12bc3608ad3076a) (w 0x1b44272842f0c5e 0xed62de882c8087 0x1294368804311ae 0x86c18888cf0156))) (q (q (w 0x1cf460c80108087 0x13f466e86f10b7a 0x1b4405582ef0d1e 0x2ac18884010086) (w 0xa1c1f740118436 0x10e36885850822 0x18c434f8dc90939 0x10040218c210d7e)) (q (w 0x86c05586d10d72 0x10e34085850022 0x119c5eb808b0905 0x16f460c84df088e) (w 0x100631786c08623 0x1dfa252c8d716a6 0xc4421a8bd71832 0x20e405584a50b7a)))) (q (q (q (w 0x30743bf43118da2 0x97c4cb816502c6 0xc441fe840515fa 0xc4636888390822) (w 0x1d0469981631a99 0xc4446744a5863e 0x4610d80110086 0x692021c68f0949)) (q (w 0x58c1ad80dd07ce 0x69634783270a0a 0x174421086350d81 0x2ac29a85310a66) (w 0x86e36884110d1e 0x19cc33286310d79 0xd6c6a683fd0436 0x694208868f0a7e))) (q (q (w 0x86e05586d11c42 0xc461fe899715f9 0x19ec18885d50a61 0x1a3c10d86750cce) (w 0x127210dc6d10822 0x259a1a8c32506a2 0x318a1bdc40b06f6 0xdec6e483ff06a6)) (q (w 0x38840d184110d7a 0xd4636883510156 0x108411f803b0595 0x19cc2e886b30a5a) (w 0xec31886c08077 0x259c2058dc906a6 0x104434783510d3e 0x69433f81650da2)))))) (q (q (q (q (q (w 0x86c05586d11c42 0x14b42e984648077 0x97c60e841f0842 0xec2028afd050e) (w 0x4a40d2821b02ca 0x1b4471084110086 0x1a3c00885070156 0x1e8c0f281788077)) (q (w 0x4c44008e3b061e 0x388c41289bf01ea 0xec0118019003e 0x441a383ed0d46) (w 0x259c20282ba8077 0x175456d421b87fe 0x99418886750cce 0x1b4420881650a7e))) (q (q (w 0x30741338930850f 0x1b4420881a30436 0x6943e082870f36 0x4428380430252) (w 0x1a8c01d8db30356 0x183446f403b8156 0x31140988d290087 0x1fcc408867f11ca)) (q (w 0x388435c887b0fa2 0x4402586d1107a 0x12c177403b8076 0xf02008c0110076) (w 0x2f3c21141298b7a 0x111c0948bd71832 0x68e2de868f09be 0x2fda0d2c3e31bc5)))) (q (q (q (w 0x1d4666421b8b7a 0xaee2c48d6e850f 0xb2e36886131786 0x68c16582bb1b05) (w 0xec05586d11282 0x9409640118022 0x58410d8189157e 0xbbc0b683a9042e)) (q (w 0x2ac4055841d0096 0x161400882170da2 0x64096403b8b1a 0x24fc2088cd11992) (w 0x16142c6803b0126 0xee00882170da2 0x2e8c060c68f0181 0x108c51788d70096))) (q (q (w 0x9400d841f0842 0x2ac401d82250916 0x85c05586d11112 0x12c46b40118022) (w 0x19dc296403b9746 0x2762de809c8157 0x2662096c65f1275 0xb2c6c1416d8cbe)) (q (w 0x1b44005821b1562 0x107c5cc8dbf042e 0x6c01080250916 0x85c10d800b1562) (w 0x18343cc41a38da2 0xb2e0b3894c8577 0x1b44005860d1785 0x440d182cb0f32))))) (q (q (q (q (w 0x212423643118906 0xd4662c80210b7a 0x1b440058b990622 0x122c0b385348623) (w 0xd442114353803e 0x441a98b990622 0xc46368800b0346 0xd46227805d1315)) (q (w 0x1aea1a9c6691641 0x18bc1a9812d0e6a 0xd4422786d10b12 0x2dd45f187ee825b) (w 0x1e6c3cb880d0456 0x844093812d08fe 0xc442c48ca11562 0x4b60d180110da2))) (q (q (w 0x14d2188c0250036 0xc421a8c21b142a 0x59a188c6d10016 0xdee0968353802a) (w 0x14bc29985490b7d 0x5940b1841e8753 0xf9e1cc8a8a8783 0xb60be802d02f1)) (q (w 0x1452056c4cb0159 0x27d2205c4370b06 0x9e43294411872e 0x93456b8a54883b) (w 0x14401889e68917 0x5e40bf85110a1a 0xc9c0b180dc893b 0x2dac1fc44a58a0a)))) (q (q (q (w 0xc6c0298ba08997 0xd2c1a7802d02fa 0x223218dcb290996 0x2e6a265c88f0096) (w 0xe3c5cd4513871a 0x196419b85ee8a57 0xe3c19a83310466 0x1ffc04389b0866f)) (q (w 0x152639d8267051e 0x153602580f711a1 0xffc05d8115043d 0x25fc58e88890316) (w 0x159c2358e2700ca 0x154604984310ed2 0x181a2dfca29177d 0x11342e9c22d0462))) (q (q (w 0xa8a2eac83d0d16 0x2b62151c87b01ee 0x1cb22ebc231045a 0x1df42dc45e78932) (w 0x255c1ec88008c6b 0x7c00c80230f06 0x21540b485d48ca7 0x6401186390ca6)) (q (w 0x175a329c845003e 0x2ab440045d7889a 0x175c41e816910aa 0x211400c8023003e) (w 0x8c301868d0f2e 0x8c4116801f0032 0x6b22ebc653108a 0x6b63e085d70c22)))))))) (q (q (q (q (q (q (w 0x4a23ac58b08e9 0x4e18a80e901fa 0x14322ebc0e919f5 0x19ae074865389ea) (w 0x29da338cb910695 0x17b431b82310456 0xa96118822b054a 0x289a348c3db1729)) (q (w 0x161c28b469f8ac2 0x8ac1178bcc8d67 0x8be0fe8c788457 0x8b43068ae31089) (w 0x161c5c346b98462 0x13dc2d6819c8d77 0x3b407185730dca 0x6763b780f101ea))) (q (q (w 0x211432f8df90ba5 0x8c4116860d054a 0x8c00c8169054e 0x3d42ba422d803e) (w 0xa7c69586aa8463 0x1ae43c842a58c4e 0x8c00c801f045a 0x8b634582ba8033)) (q (w 0x14b42338599001d 0x39407986e4801f 0x1804173864a854f 0x108421285d38c0e) (w 0xaec11680190906 0xaee34389ea845b 0x4c40be806b001d 0x1a1428a400f8a66)))) (q (q (q (w 0x14ce00c8423083e 0x1194235809109d9 0x11fc2418421083e 0x1ae6309877b0032) (w 0x1ae42c38dbf0249 0x108c210841f0a36 0x14cc309877b0656 0x1e6a299c0190d0a)) (q (w 0x374c04987970462 0x108420f860d08d6 0x120c243822d1746 0x184c3bd801908fe) (w 0xaea118c5330efe 0x2e8c20f842502d2 0x11fc2418487045a 0x5a611887ef0032))) (q (q (w 0x3232116c5bd1919 0x32ec4f542318b76 0x11a2212c4650577 0x1284127847f807e) (w 0x121e4f585eb058a 0x1e4228dc1190a35 0x1e42299c107022e 0x1e4235cc15902ba)) (q (w 0x173a370c07d010e 0xc241d147358aca 0x353419282aa8613 0x131c264852e8e73) (w 0x9c673082708e77 0x1cf63458453152d 0x2f42176c2ed0c95 0xacc1fd47418d12))))) (q (q (q (q (w 0x179446447698572 0x250c1928dd48eef 0xe6419a477d84ce 0x14043a0478381da) (w 0x1e6618a89e88e83 0x7260e483c30399 0x146a1e1c5bb0375 0x454359451b8866)) (q (w 0x11bc272861e8d67 0xef23d1c4351c5a 0xabc19a43bd8d12 0x10458947c18562) (w 0x1acc605818f0a32 0x173a020c20b0b0e 0x165a302c5610c0a 0x13b23f6c47d090a))) (q (q (w 0x111c00d47f98982 0xca450f47ff9732 0x1a2c700894b0fde 0x19fc2f280f91882) (w 0x35ca194cd7710fe 0x21162a284c1093e 0x154c2b489630a31 0x162c1c0484b8a0e)) (q (w 0x18f471a43818902 0x21de00a81248b17 0x230e36785c507f1 0xe6e1ed83df0735) (w 0xc32464c5a31211 0x35ca184caaf0612 0x1192186c6850816 0x21fc3b2844d108a)))) (q (q (q (w 0x173a205c4311836 0x246c402484583f2 0x213c6b94903910a 0x17944f5491f89be) (w 0xe6a49dc4310d0a 0xf64367439b87a6 0xca415149418b56 0x10c43ff84648653)) (q (w 0x7a42e649439942 0xb9c303494b8b56 0x192c345844d0bca 0x22460442e78c92) (w 0x254e2d58b228c93 0x1b324b1cb4f14d5 0x116463b43cd879a 0x1404086851c9303))) (q (q (w 0x260e342851d8862 0x263a08cc1191601 0xe441f2498f8b56 0x253c16e8d5912e2) (w 0x1d6c3a286930d9a 0x21de00e88768e8b 0x8fe155823f0099 0xf0621983c11719)) (q (w 0x82c00b81110701 0x5740ac877e8703 0xdb415e8c028eff 0x3c40178968932f) (w 0x3584257499994b2 0x4cc09c86de895f 0x232c07b88b08267 0x1a342288d4a9337)))))) (q (q (q (q (q (w 0x23fc309886e933b 0xdb61b68b66933f 0x3441b680d715dd 0x33457740d18d0e) (w 0x19f41b8837516ce 0xc7c2f2868d01a2 0xb1c50d40d18d0e 0x9ac15582490bda)) (q (w 0x34401186870bca 0xc7c066835c86db 0xd0a1b8c68d06da 0x1a1c12485ed058e) (w 0xb1c57682aa858f 0x3441b6860306e2 0xc7c2f2868d0046 0x3462f2899c8047))) (q (q (w 0x174a00cc01910a1 0x1a3406884210906 0x179451b80230bca 0x295420f40238032) (w 0x5a43c340d18be2 0x1a1c068824d06db 0x1a3422c8d4a81a3 0x93421d85f286e3)) (q (w 0x28a451143758d0e 0x1f7a21dc6871b92 0x59457345f383ce 0x42c08e836c8cfb) (w 0x1f3c02587d08f0f 0x2184025886290a3 0x1ecc0f58812935b 0x263415486248f67)))) (q (q (q (w 0x13cc2ad8dbc8553 0x12f429d878c8c4b 0x1b3436582d50ca2 0x12643518b5707ea) (w 0xe3c4e8869317e6 0x263626f846485ab 0xa444d8c3250d41 0x15240498b6306ae)) (q (w 0x108420f846a937f 0x26fe13389be883f 0x1ac4168849312e1 0x2db45b783fb07ee) (w 0x270e1b28dfc8d63 0x275e02a805314a5 0x3dc4f0c847101d 0x86404e49e78096))) (q (q (w 0xcfc1918168813b 0x27a619d8687049a 0x27d61a58dcf0699 0x253a4fdc5050fdd) (w 0x2b2502c90905ba 0x58435c40ad85d2 0x25de34489768d73 0x17023f1c67f0fc5)) (q (w 0x48c24545c1875a 0x8c628182308917 0x247a21dc3e90875 0x185c4e1450389ca) (w 0x6be30c81ae923f 0x1e8a22dc64508b5 0x25c00947a38116 0x1d165bb87448027))))) (q (q (q (q (w 0x228a358cb5b0d61 0x11ba4e1c88f159e 0x3e420f4a07885e 0xeb450f893081f3) (w 0x385407c4a159952 0x194686846a81f3 0x63c3d180df06da 0x12c049818d1992)) (q (w 0x1240a94a1b842e 0x85c0c68131031e 0x1245508aca8093 0x286c10b8019031a) (w 0x54e0ac8aca8093 0x6240828a7f1ced 0x1fc1b68153133e 0x35dc10b80490112))) (q (q (w 0x2b2a024c04b1436 0x376a0a9c2830046 0x1240a98a1b8126 0x2046ed40498032) (w 0x2fe20a9c01906da 0x23da50fc153003a 0x1f2c4824a238c1a 0xa2c3d08a1504c6)) (q (w 0xcf44b382ab00d6 0x9146548ddb0b82 0x287c06f80cd0d0e 0x12400c81530646) (w 0x54c0458dda82a7 0x37dc23441538032 0x187c3a884e51a12 0xa40458e2d0856)))) (q (q (q (w 0x170620b84270096 0x12540bd8af31869 0x187e4d184f10a1a 0x20543a8c60d1035) (w 0x2b0450fcdcd142b 0x314066861f027a 0x143424a85c10256 0x141c06f89a309e2)) (q (w 0x3902062c04902a6 0x1f1c18a8d7d0292 0x105c27881311b9a 0x2f02095c9311346) (w 0x243425c89f30002 0x156c2fb812b186a 0x1f5c3ee89310f8a 0x268c2868495018a))) (w 0x12406f84f10096 0xc582a6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,1491011),(5,1153060607929049303),(6,9076622340864584368191),(7,609131486839735713011389956121),(8,139103321989303),(9,1744497694461101755688331256176646),(12,163),(13,119860593524869),(16,119860593524871),(17,15503646901),(18,119860593524883),(19,702641815212294172),(21,14905446628855973748768),(22,17593863946245),(29,9335034403677772824780),(32,73752776990681340564414612),(33,126458199416918),(34,7181353014),(36,1013416029298810965),(37,16979255381),(54,144128933447737351),(57,238713322386694149),(61,114362498031751),(70,8523220019747507044377),(74,62871448287302216013889668),(75,548888),(77,139101979517073),(78,9445746393866841890961),(79,427876601297051668),(80,30831076779902308186267652),(82,1108003719927685270),(83,968373436022988947),(84,9961593115210722435078),(85,1108010317802823878),(86,122608365469839),(88,12885426217),(89,391830761445163027),(90,562980193548083220),(95,14905478176593689354272),(96,968389381894627481),(97,62871706577752443885592712),(98,8301904120816113213525),(99,1376363),(101,8523220012051395698710),(104,8338887687554022391942),(105,2150158270771006118226982751887364),(108,114362498228377),(109,99517144924307),(123,16980287575),(124,73752998153452941321846920),(127,83417800140907063963435015),(129,207993875794555023565875363844),(132,959350843269759088),(140,9002970490149880799365),(148,1108009217821393103),(150,9335065929423644672132),(151,130857387475110),(153,14647012049144898576388),(155,50583642497050),(169,8301904127414525157461),(180,80273342496881),(181,134155922342052),(182,134705074331846),(183,1139537711398125655),(186,436896996973273113),(192,391843407506776071),(200,35738154688537),(203,88253983147315782721110020),(204,139102919499972),(206,8214613602077204696530230297436181),(207,1013431976714305681),(208,14362001449),(209,1139534415212847257),(210,67077792981023),(211,9445872500153832145056),(212,292766964819157017),(214,12886237208),(215,33854018585804027250196524),(217,127008022913193),(218,882795695307456572),(219,1842030525603495980),(220,117108257243269),(221,1108007568822427798),(222,79169199546393),(224,8265100717857529208985),(227,56825417187140972093513861),(228,5111711971772587458231506138464396),(234,414377898989232148),(235,5839020087),(236,81919455436868),(237,27381252195),(241,9445872497405590012092),(257,79171347292193),(259,100617461899397),(269,1153045214095073440),(272,13960249479),(273,127008022667411),(274,1153045214430617760),(275,1098996520873787525),(276,1139534415213011092),(277,117110136397977),(278,9076811512392852299911),(279,292756517445337105),(280,1108009218089869447),(285,1315075283132653572),(287,3975812848604850446953719545266309),(293,129755526832261),(295,810742502202318980),(297,30240126918697),(298,3800452665381587591199),(300,463904850171019311),(302,10847144907794660253702),(310,9076838540037728886919),(312,74357461319984127709347991),(313,1035923583082487942),(314,1035927981732978822),(316,1906761929699564155888179903250436),(319,127006747459719),(320,74357461319966529617059902),(321,1884328),(322,508960089911697440),(323,184664628830322705),(326,463922444504342535),(331,122105677222655503660146720),(334,26106183779),(335,16913375373),(336,1806001728584532012),(337,139102583685172),(338,623993416771931880021937856634),(339,14942245541958624911366),(340,1135045110847455431),(341,102266259734690),(349,1135041261684269252),(353,98967322140813),(355,1017913033534840980),(356,1013429776953229424),(357,69823399128552517454151814),(361,32989308690452),(362,4612145421877625995317),(367,8486322021958314688646),(369,1108012517094178982),(370,1107986125795221654),(371,16040779982),(373,1040379347040919577),(374,16040706191),(375,14362673238),(377,35737282355232),(378,35737282273297),(379,127006412300457),(381,123709487784071),(382,508960089374457885),(388,77378373722796522057474193),(390,68010121093121211618459700),(392,9335065929424517562561),(397,2150098845719594947859730302967830),(404,16980017204),(411,882774250803863572),(412,47833118138393),(413,103366241058964),(418,131398149529631),(424,9445746393866840514580),(425,819738705199775877),(426,5704802357),(427,104465886920854),(431,1107989974220185750),(432,51682885181459),(438,9798992004),(439,134702926586022),(440,1040455773166428295),(442,1062973770632175749),(443,1010193228122421062063626649629),(444,815235655193903188),(445,626465669888724988478983692434),(448,1013422626637553797),(461,32038858784290777862602780),(462,307041168638452088749129302044),(463,307041168527758110209454997532),(464,53332421533776),(465,869298643609600157),(466,1013431976714281105),(467,851279847053607069),(468,9076807008792956420246),(469,3210026231940983791641),(473,1099002564899086405),(474,1153045214430683343),(477,2515281262251981731506388558430236),(478,120960574726291),(479,1842008532686258180),(480,8523364153084907806882),(481,1108009218089869462),(484,14905446628856175190060),(485,103366241099924),(486,13503566162689428013134),(490,562996688168656921),(499,562980193548083225),(503,14765695186),(512,1153060607593390268),(513,51683154124822),(515,8522819148252306530326),(517,118211795648564),(520,562979093835259945),(522,100617461989524),(526,1906761929698641818684494425669636),(527,729663413110751364),(528,896305396087570564),(529,950348591616016516),(530,1135041261684179140),(532,1315075283132653581),(533,178125984538628),(539,119861063303365),(541,869299743725363362),(544,262474421489161483201370275844),(546,1468229558850871302),(549,53332153065504),(554,92919471218838),(557,1139528367764480153),(559,99517144965267),(560,8228238765904430227589),(568,2150158273491163044394179269541892),(570,1013431975707672733),(572,97311141396511),(573,15053020595190753755202),(575,936857587298902149),(577,932334193106534532),(579,623995532613648292735972868261),(580,62128715882575),(581,14295670917),(589,6107619350),(590,262471096758649569834780794900),(594,968374535534575763),(595,25692699171557777468342276),(599,4949492319301976595413297863753896),(613,1139528367697477686),(614,116011228913830),(618,262474119405294048980687765580),(622,277330608654923736974124138512),(637,14351972260597132320786),(641,8523409190181498421300),(649,436884901539864605),(651,120960574849172),(653,1098995421160874117),(654,1098999269652930707),(655,60479448145951),(661,563003284097769503),(663,122060220711062),(665,7896021699202881994838),(666,123709488226454),(671,968374537145360519),(672,14757823148216879308818),(673,1139537711398584407),(676,8523220013705361375385),(677,51682885427219),(678,139103254085719),(679,14295441555),(680,67707742064250118758219929),(682,292764215905853460),(684,7305775437233015750710),(691,117111948386457),(694,15435956265),(698,30830818381368988665061396),(700,544757999337699798199271850116),(709,20771479621279251839931340023090495532),(719,436899747496984607),(727,50033617788953),(735,73751596254952032952402068),(745,1108012517094441158),(746,15503482966),(747,14647097636781151133702),(753,139100369002632),(755,2211045119104011747347490360803356),(756,15436316700),(759,15839297700),(761,702597278212522009),(762,15089733919008555704326),(764,56631359135831),(765,117110136520837),(766,4501505510174120886311),(770,563003285440143392),(772,1108003719121903763),(783,3210116288539160379410),(784,391830211957825544),(785,423386197419933721),(786,563001636575420442),(790,1639371844329504812),(794,2150173131189928875084353894891550),(795,138554371571884),(800,67077122302031),(802,127007888580761),(803,9224241334949502181530),(804,950348592085876873),(805,16040706222),(809,50583239294995),(817,1153060608063275196),(821,50583239565331),(823,139102516387987),(824,46246984111492259721396246),(830,1040449723704950919),(840,7382458423),(844,92918531563632),(847,563009333559468052),(848,105015844151461),(855,68726725247036),(856,2535529008627506978150144409042976),(857,1013427027301343385),(858,1745059),(859,8523265057398753345686),(860,824242854582845526),(861,1013428127954018461),(864,1153060608667254972),(865,15436611648),(866,436896997308620825),(867,92919739514929),(874,9298172444026011648160),(876,1751936540138848260),(877,30239120154649),(878,1769950938648330244),(879,1787965337157812228),(880,7895967656007152246870),(881,1751958533056086060),(882,1823994134176776196),(883,3318039),(884,7748447747163028619411),(885,114362363814021),(886,19948751844240868136501252),(887,3318025),(888,633901772974222061043531022488),(889,35737819324438),(890,3318031),(891,9445872513898264404125),(892,3252501),(893,382828510462550021),(894,3318037),(895,968382783818088601),(896,7859128224801036189853),(898,3252503),(899,959372834039341206),(900,8818557098109563429024),(901,3350807),(902,127007754363015),(905,3318043),(907,3318049),(909,3219749),(910,3252517),(912,3186983),(914,3252519),(915,1040384846075535415),(916,65894242622850079749456006),(917,1769972931565568044),(918,2150173130585465956269840052797468),(919,1783483730447679532),(920,14499618272979467206722),(921,1819512527466643500),(922,563003285104599072),(924,74356059173766546995822742),(925,131406069620886),(926,1040455223410835663),(927,7932991765037983121540),(928,117111143178387),(930,2535533960387553430199602225004574),(931,3350847),(932,123314344747336099095494722),(933,342311506039324676),(934,3252549),(935,3318085),(936,843806),(937,3252551),(938,3318087),(940,12886278208),(941,14942340130748496445506),(942,14610298737421724516418),(943,14647120165776485146642),(944,688320656035437137980463185938),(945,126458065199188),(946,127008492937429),(948,59927746158624),(949,87971199107207),(950,3252585),(951,3318109),(952,163426221028544491710826299398),(954,8389255239),(955,127006882062502),(957,756685010740740136),(958,8523265061247782297736),(959,7822243730107432730708),(961,562979092895604761),(962,1134987379439861884),(963,99516339626118),(964,33853944816841031409844268),(966,2271904730338006202848682145497134),(968,963850593599782998),(971,819735405523927094),(972,562985691240636452),(973,684627416702812184),(976,869295345141883030),(977,138553565978757),(979,864738961506115607),(981,100617462030484),(982,1153060604975915181),(985,1008885487811174433),(991,33539064520742),(992,29140346839060),(997,391843405828882440),(998,1008886589873487968),(1004,981897982155882520),(1008,117659019386966),(1009,16980394189),(1014,1135030266232430748),(1015,810728206269186100),(1020,1008928926104912016),(1023,981902929958592674),(1030,80273342496798),(1036,436896997308817433),(1039,9076807008793224503446),(1041,954862087519248519),(1043,7859209291242790887558),(1044,1139546508364259497),(1045,2535563669437339004807910449528836),(1046,1153045214564942031),(1047,563017029335531597),(1048,6641530511650326749316),(1049,11342758021),(1050,69521167673649411661299865),(1051,815239503753126021),(1053,968373436425642131),(1055,8301994206003068993669),(1057,122060220457095),(1058,436899746758762513),(1059,5838921759),(1060,122060220211335),(1061,604179122219481683581312147508),(1062,9335061429123893952540),(1063,127008694296791),(1064,1139528367697231896),(1065,959381083127947397),(1071,959356890516529212),(1075,2213847997219260760069),(1077,3763487110841554223108),(1083,810733705035423879),(1087,15436513332),(1089,15033229408),(1092,100616052613255),(1093,292763115857379348),(1099,1040432130377392215),(1102,5608202047313104224280),(1103,1134992872366907445),(1109,382841706145816605),(1113,2150098844208105591415719610859524),(1115,2150098844208105591415721020260358),(1117,14295892104),(1119,7268841412844082880644),(1120,1139528917520195732),(1121,4058720596511609569328),(1122,633901772974222057192153088024),(1124,68725987008574),(1126,1040384846075510839),(1131,981901280825409620),(1137,65894242622850078675615876),(1145,391843405828792327),(1149,720662262310944901),(1152,391848905400557593),(1153,1135006068653875252),(1154,15436529718),(1155,846776247090651269),(1156,8389378110),(1157,68725785419807),(1158,51682885672982),(1159,563009333223923780),(1160,6308913214),(1161,382838957635182617),(1162,382838957366747161),(1163,9002880402216092672153),(1164,382835107532316694),(1165,68725986746399),(1166,391843406298685460),(1167,32945590051500394952376348),(1168,68727060881470),(1169,14905446627756126617644),(1170,51681207705622),(1171,51682885394454),(1172,34088551882774),(1173,8486204919017993150497),(1174,563003285574426644),(1175,50583374045252),(1176,15436283928),(1177,47834460512287),(1178,1098995421160833157),(1179,117112082702469),(1180,270245118056046617),(1181,138553968992460),(1182,990909030104211609),(1183,92919471218836),(1184,60479649619999),(1185,9335034404227595763874),(1186,51682885673030),(1187,60478978252825),(1188,68311392817365298125914152),(1189,53331682910233),(1190,127008023134358),(1191,8389509214),(1192,60479448473622),(1193,53330005188633),(1194,1099002018432434381),(1195,8389509182),(1196,423386197419933718),(1197,85768417058849),(1198,135252212474006),(1199,869283249036443676),(1200,3579060193705750372372),(1201,274853822029602749338584711199),(1202,135802303979668),(1203,869296994543542434),(1204,30240126828564),(1205,120960574922900),(1206,35737819283488),(1207,689132664120836148),(1208,262470492037476332793191841836),(1209,423386197420032007),(1210,139100368904339),(1211,117110606307475),(1212,968383332164452484),(1213,9445872513898734166197),(1214,1139531666433941652),(1215,855784545856987271),(1216,1040449725516660871),(1217,120960574529683),(1218,7516905527),(1219,8523220012055220961367),(1220,1139527817807241364),(1221,13758939272),(1222,123708951281860),(1223,53332488216601),(1224,1022438075987951764),(1225,8523220013705227059332),(1226,7932955736241568268438),(1227,105016045478050),(1228,247727118711201797),(1229,68175560081475),(1230,127008761110663),(1231,16912810108),(1232,11342733465),(1233,47834460618772),(1234,123708817047688),(1235,6510305342),(1236,116010759012502),(1237,6308741171),(1238,1139528367697362984),(1239,382843355748802580),(1240,860288146155643045),(1241,391848903789715464),(1242,10201391128),(1243,1040440376714575934),(1244,1139514613868953628),(1245,689133764974657566),(1246,968374537145335958),(1247,8523220013705227083926),(1248,1139511323186667653),(1249,7896071254737473208368),(1250,319791311362375687),(1251,35738154885152),(1252,32989040254996),(1253,563017030140600349),(1254,117111746961556),(1255,720660063086346385),(1256,8389361724),(1257,15839297573),(1258,8389492796),(1259,391843405627465735),(1260,35737819299878),(1261,720662262310830213),(1262,15168348324),(1263,53332153090118),(1264,116554071703607),(1265,83569393803297),(1266,35737349390367),(1267,16979255351),(1268,846776245681176689),(1269,1135041261684228292),(1270,68725986549789),(1271,1139514621721690274),(1272,32989040255012),(1273,3911115110478942609412),(1274,88859811125191751070040070),(1275,130302598054029),(1276,34088551882790),(1277,7933050310181522538548),(1278,35738154696735),(1279,8389492828),(1280,35737819324454),(1281,436895898602479645),(1282,8389378095),(1283,13960323208),(1284,114905475416096),(1285,67626139820052),(1286,414377898519330836),(1287,9445602263833211363488),(1288,436871705521209361),(1289,14362091615),(1290,1884190),(1291,563017029805252677),(1292,81919790981188),(1293,869294245227544729),(1294,8523395679379461947524),(1295,100616656568350),(1296,88254721026087579625398276),(1297,138553901154417),(1298,4538191810746502094868),(1299,563009333223923732),(1300,869298644079460514),(1301,68725651431484),(1302,563000536661000252),(1304,382835108740366361),(1306,756658066396815385),(1307,15168086149),(1308,108307600261140),(1309,139103724667044),(1311,436895898602283028),(1312,53332153114694),(1313,436900846605959197),(1314,959354691829022867),(1315,53332622811168),(1316,247720521641435143),(1319,508942496047562769),(1320,30240126844950),(1322,124259109470341),(1323,7516708919),(1326,68725651243059),(1327,563000534983155732),(1329,120960574529669),(1330,963862685744357416),(1331,75566940623001156706558099),(1332,8523395679381877997718),(1333,33551491928950896100589612),(1334,382838957232504861),(1335,292764215905927199),(1336,436900847075713053),(1337,1108007568553975958),(1338,563017031214342189),(1340,1098996520874180756),(1341,562985690770677785),(1342,67076048298015),(1343,68725181423645),(1346,562997787881611284),(1347,562997787881611289),(1350,35737684926493),(1352,562996688168656916),(1356,212945636025492529259076435972),(1357,14905446628855839596585),(1358,118210789040275),(1360,6752237998240103989380),(1361,959382182505652377),(1362,119989023840504593755922457),(1363,14647012062339038109700),(1364,9002826357370088792197),(1365,91819959591047),(1366,68725315657759),(1368,1153060607928934560),(1369,144296838723706290810476723457673614475268),(1370,87971467567237),(1372,262470492037476332793527459884),(1373,138552827412575),(1375,87971199107205),(1376,100061396803607),(1377,1040435979809603759),(1379,8486313005409049944085),(1380,103366240837765),(1382,1035945576267300947),(1383,35738154885168),(1384,1108012517093875847),(1386,124807187701924),(1387,124806717800596),(1390,968391031027835033),(1391,14430150804),(1392,1013430327111630998),(1394,15503909030),(1396,100063075033111),(1397,99517748904069),(1400,127007552766087),(1404,68725315739679),(1405,14295908500),(1407,562996688168853533),(1409,114362363740231),(1410,563003285440045109),(1411,9297861636269839892500),(1412,963869838073323654),(1413,68725315715103),(1414,9002835366219214913669),(1416,63777589254200074196631684),(1418,6752319063033396625460),(1419,127005875355817),(1421,436895897662758937),(1423,123314603042287727034376258),(1427,47832917008403),(1428,34088551653395),(1429,25691666153878105062809606),(1430,53332421550148),(1432,53332421550112),(1433,436899197338517535),(1434,382823562593116179),(1435,45633893752854),(1436,3136194208104395808793),(1437,77380587498728999716487330),(1438,9003002017000365400221),(1439,138549807710341),(1440,134156258173124),(1441,936862535100989575),(1445,3691388975),(1446,508960090381459488),(1447,6308716575),(1448,963887429252333654),(1450,15033098307),(1451,16912310332),(1452,6510272579),(1454,1013430876867518624),(1455,68725651243067),(1456,8187682863),(1457,1040432131183288470),(1458,6308634671),(1460,9298127387684947132540),(1464,1139516820879220884),(1465,1139516820879220900),(1467,876638),(1468,6308716599),(1471,968391028141875336),(1473,67076719501344),(1474,68723839295520),(1477,53332488224799),(1478,127008023158934),(1486,277331515939624790701357154348),(1489,981902380337037398),(1490,12684599388),(1491,14295670931),(1492,118211594346631),(1493,50583642480708),(1494,7933032305682778628231),(1497,127008023117960),(1498,9335065933273747693721),(1499,14942340134597927993410),(1500,14610298741271156064322),(1501,563003286044188704),(1502,563003286044024861),(1504,32040297760945562395926534),(1505,119860593524848),(1507,118211795656837),(1508,127008492937366),(1509,113812742217864),(1511,13960265861),(1513,604169449115801793768163287122),(1514,52232909922324),(1515,122060220588167),(1516,16040706225),(1517,869283249036984348),(1518,963817602948472855),(1519,16040730798),(1521,30240126787609),(1522,4132561606656395673604),(1523,277331515423093440838376136765),(1524,127007888580741),(1525,463906499438460975),(1526,2535563671855448907461402873487413),(1527,436893149621911583),(1529,563017030878896181),(1530,1747458235386396716),(1532,815244451219816580),(1533,99516540985477),(1535,756673462713983016),(1536,1139534415078768788),(1538,436899197473169440),(1539,17614360195764928077432756408097587204),(1541,87971199090823),(1542,309519165997544756919495245870),(1543,9335178535359059820717),(1544,74357461319990176701071526),(1545,134156258173092),(1546,14765695124),(1547,92365352788008),(1549,14765711573),(1553,99517748977797),(1554,563003285842878496),(1555,954848886466486293),(1556,391858252256043033),(1557,1040435979809603750),(1558,8744747577974843482260),(1559,436899747228540953),(1560,6641377364520427208759),(1561,1040424433662099591),(1562,47834460635158),(1563,118211258417287),(1564,35737819299862),(1565,15503892644),(1566,1098999269653364869),(1568,1040455773166313607),(1569,119687567288493311217205314),(1570,238707824627228694),(1571,436878302859436054),(1572,563003834994450485),(1573,436884899660742676),(1575,127006882062505),(1576,15839436964),(1577,13503521126143398363185),(1578,15973802199),(1579,959366236768223379),(1580,123709689569415),(1581,508960090515300369),(1582,252566065286988412263367589892),(1584,9335047858390890127381),(1586,563017029805056045),(1588,563000534513369133),(1589,391858251249369095),(1591,15436873824),(1593,9076667379610442653865),(1594,436900846605951005),(1596,184665178586120209),(1597,1139540463197888669),(1598,8043649703784582684820),(1599,92919001432212),(1600,1098994319703179412),(1603,959372835650085017),(1605,1787953244006555652),(1608,436884901674221599),(1609,9076838540038802817159),(1611,563003285574262839),(1612,81917643235378),(1614,563012082741289047),(1615,68726859505751),(1616,139102651064525),(1617,391847256133115929),(1618,117111948681414),(1619,47834258989081),(1620,106115422920873),(1622,3468379737510098706453),(1623,563003285440184340),(1628,792728653515522181),(1631,761196308224721044),(1633,139102516584605),(1634,135802303979653),(1635,436884901674221593),(1636,87971199082632),(1637,463904850171043881),(1639,382835107062530056),(1640,9335065917328211648672),(1641,1013427027099984005),(1642,2150170653798360943369593620054020),(1645,1139534415213011140),(1647,35737349382169),(1648,83569796259864),(1649,815244452427931781),(1654,32038674249289998237212676),(1655,68726725238869),(1656,9335151509363719110844),(1659,2535576054278599099717986134999084),(1662,2150098843603716468584700197396484),(1663,68723436593188),(1664,34088820334630),(1665,123709689569413),(1666,508942496182009897),(1667,1010196855158174857030877593632),(1669,68726724976693),(1670,108307734503444),(1671,262474118076930293647676858374),(1672,105007723020320),(1674,563017029469773901),(1675,91813382119446),(1676,2251609936497483573855380341899308),(1679,436896996973273119),(1680,119687567144360528807575596),(1682,19647332235249081842548777),(1683,391835709247488007),(1686,936857587298918535),(1687,68725315878991),(1688,68725584339004),(1691,67077591801911),(1696,4612176961917619044372),(1697,105561505751093),(1698,9297848144166145523836),(1702,9076667379610442629270),(1703,7181320242),(1704,16912310364),(1705,292763115857453076),(1706,15053097165180512075842),(1708,6308732987),(1710,119688268305299409180672066),(1711,1376359),(1713,135252682399907),(1714,238715522013962260),(1716,2662693),(1717,161083554308100),(1718,76167972019532010070442038),(1722,869294245831483545),(1723,12080971828),(1724,1135026966690889852),(1725,1035947774888738918),(1726,391858251249393671),(1727,123615875171906914477318165),(1728,58337644489923968843964578),(1729,981897982156013608),(1731,6715299436706505596949),(1732,6715425574331791884309),(1733,810731501514899477),(1734,563009333223759925),(1735,67623992074276),(1736,1764772677633812499865675711709202),(1737,14905446628856040955950),(1740,563000534983155748),(1742,96218610172039),(1743,810731503327289365),(1747,1376286),(1748,127006747828393),(1749,32039744336098754493095956),(1750,391842306719981593),(1752,103366375415977),(1754,12214255657),(1755,12215189558),(1757,6678405983748827086872),(1763,1013398437112283152),(1764,869299743725289634),(1765,508942495712141344),(1766,127005875314838),(1768,32040113311524172215820309),(1773,869294245227544712),(1776,15089819494548301324294),(1777,67077793103919),(1778,7822243731756700311687),(1779,490925348289396781),(1780,14905532223640260059189),(1781,67074571862063),(1784,88253540411941717050294276),(1785,1013409433303359641),(1786,77378373722800370482413725),(1789,12818694238),(1791,1824030971037630470),(1793,436896998315450399),(1794,436896998315450393),(1797,499956189795901522),(1798,7121298999746992775313),(1799,6678505071188846551193),(1801,3579060210200840708116),(1802,127004935749767),(1804,67074370428967),(1805,19948751938817560292696068),(1806,3136315801445440061445),(1807,423386199433338905),(1810,8264843975289668870229),(1814,15839076485),(1815,3136216737647807332357),(1816,16577495204),(1820,391848903789715476),(1824,210474592093025682629977063430),(1828,307041168638452088749129244700),(1829,307041168638461097597651427356),(1833,436871705521192977),(1835,139627533044989972),(1842,10200883224),(1843,11275534360),(1851,11275567132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2604628 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x187430d8c311129 0x1f746d5889a8257 0x27ca0a4c0070096 0x187c48680030972) (w 0x12545608417986a 0x4ac0a4855b0a1e 0x13c4286804902a6 0x1a9415285ee8b83)) (q (w 0x8444b489c90466 0x17043dd87c50f8e 0x109c2a98149150a 0x124025850f0a1a) (w 0x13c40a9812b018a 0x35fc0ed8c488257 0x367c30684f10f8a 0x5f40e98d8a854b))) (q (q (w 0x21ac02d8055069e 0x50c70f8c290972 0x13c415280f301ca 0x2212152cd9f0c1a) (w 0xa942e0c7dd01ea 0x12c003812b1b12 0x30aa095c1530092 0xbdc4ce842101aa)) (q (w 0x17946278dcd04ce 0x2cfc56382a58032 0x287a352cd9f0c1a 0x27ca50fc131027a) (w 0xc6425c8bd51a9e 0x30d430f890d0006 0x143c2868495143e 0xa94498887f09e2)))) (q (q (q (w 0x54c062812b0d4a 0x12c59f804b0092 0x74c6d340c5818a 0x16c02a834f02fa) (w 0x12e407980e510d6 0x50c61a8e1f1b56 0x31c6af80071b6e 0x4ae06280491cce)) (q (w 0x156c20b813d1b4d 0x3d44d1850d092a 0x399c09580231aee 0x3140638283133e) (w 0x126278804b0092 0x3d4062cd0d066d 0x8c1758db68257 0x12c4cf812b1aee))) (q (q (w 0x3fa0a9c7590506 0x35745e086f90012 0x142c2b5856f0ab6 0x10fc25c8425084e) (w 0x13c40258c35121a 0x125c3a54009812e 0x240a78da681ff 0x12c4cf8d5f018e)) (q (w 0x1794343804902a6 0xa0c6bb80231b6e 0x10fc2cc89448013 0x27ac212820b08ea) (w 0x268c54884271cee 0x13c46bb86870012 0xa0c2f2804b133e 0x2602481531cce))))) (q (q (q (q (w 0x36346cc862713a5 0x31e1c784270a12 0xb0c0e482c10399 0xa7c61681c8829f) (w 0x61c55082708393 0x197c36a846308ba 0x7242f785ed086a 0x31c2858553029e)) (q (w 0x39dc10580c501be 0x399c004832b15fe 0x267c2f2875902a6 0x12400c84f10506) (w 0x31e49f80098096 0x3140a7ca2311fd 0x11ac22886c310fe 0x4444d1836d084e))) (q (q (w 0x37cc06380df020a 0x24049804b0092 0x54e06f893e818f 0x17a40a781c9950a) (w 0xa7e06380090096 0x5a20e4c1c90011 0x91422f8a371866 0x24c3f387fb0583)) (q (w 0xb0447f42c38bca 0x12c16181c9110a 0x179406380090126 0x8cc2a441c9853e) (w 0x3ec4e483351136 0xb0645787fd113e 0x29fc3f581530189 0x12400c81c90582)))) (q (q (q (w 0xa7c06380090096 0x149c0988c7e818f 0x142c213846b087e 0x13c4542856f01be) (w 0x293a0e4c0090126 0x1fec1618dc7113e 0x82c0ee87eb0bd2 0x91422f80f8853f)) (q (w 0x53c16088850d0e 0x31c105829f0392 0x12c02480190126 0xc4c62e40c78012) (w 0x3cc07280f9858e 0x52431b814301be 0x8c2f6842f1136 0x1f7434382451b52))) (q (q (w 0x179447f860d11fa 0x20720a4c04b029e 0x22bc0a485c11c72 0x105a0a4c04b0fba) (w 0x156c45487c90f4e 0x268c28680c5092a 0x4c45b140c589e2 0x10fc3cd8527064e)) (q (w 0x7262f28c4f133a 0xe3c0e48d910f8d 0x3d40748b3f0f92 0x9dc27880c501be) (w 0xd5400480c70292 0x24c2062c04b0092 0x52406286c30256 0x3160248009018e)))))) (q (q (q (q (q (w 0x1544d982eb100d 0x3cc072856b1056 0x106427889a30a16 0x4ae61a890d0972) (w 0xd3c0be83f10d59 0x317402d80550cb2 0x3cc072850910d6 0x109c6d488711b56)) (q (w 0x243425c84190256 0x30d421f8c4f0bee 0x39407c863680b7 0x17b421780df01e6) (w 0x1a1c1228da91b56 0x179402d88730ab2 0x2406381490bee 0x30d421f8419018a))) (q (q (w 0x20aa02dc04b0092 0x12e420c856b138a 0x3943d5890517a6 0x30d427880df01e6) (w 0x3961228687121a 0x14345ea8495082d 0x1b0c43f80e51346 0x524278890d00b6)) (q (w 0x3140248009018e 0xe9c6ce878680b7 0x24141228db10f56 0x39600c85e910fe) (w 0x50c07280231581 0x1240638149150e 0x4f44028009018a 0x227202dc0c500b6)))) (q (q (q (w 0x18dc06f82c70626 0x109c21787c71346 0x9146d480230bda 0x24c43e285e50d0e) (w 0x24063804b0f92 0x762024c0c50092 0x23c40b58343084e 0x1a1c122837d0626)) (q (w 0x22045ab8d4f0c1a 0x314024805b11f2 0x26278804b0012 0x2072024c6271681) (w 0x2eaa02dc89b1266 0x156c6988cef17ce 0x2052062c4f108e6 0xc6a072c8030c22))) (q (q (w 0x2be43de40f98722 0x382c4a7412b8f92 0x5ae423881c8293 0xdb20e4c4f10291) (w 0x64c09b41d98036 0x11ec2d683cc826f 0x27c214fcd550f2a 0xb061cb89d5056e)) (q (w 0x1e5a161c5610d59 0x30621084230182 0xb1e34a853b0d59 0x5fc0be813f1bc1) (w 0xfc66e48358866f 0x105e45080091145 0x17c220cc3991271 0x57c3e64423886a))))) (q (q (q (q (w 0xd941a5445d82b6 0x13a46bd436586ce 0x12c07b88d286cf 0x234c21b8cda88c7) (w 0x67a21bc46311be 0x237c21b819f8b76 0x10de2c6820f08c6 0x12c46f858d033d)) (q (w 0x138c1b3419f841e 0x16f404d8d7a86cf 0x16340cf83670bb2 0x26e02588df041e) (w 0x10dc27185bd0bb1 0x67e04d820f0b1a 0x234c0cf80f711bd 0x118c46f409b8136))) (q (q (w 0xd9e1da8d7a833f 0x27f21dac58d0801 0xdf41db88a703d6 0x26c3da8815076a) (w 0x67c2c6800b06ce 0xc0c0f589e486cf 0xd9c36888a711ea 0x26e40a809b0f6a)) (q (w 0x124423d855709b5 0x12dc25a894e86cf 0x10062d18bba876b 0xb40bc854b0205) (w 0x16940f4817d13ae 0x218221bc5610ad2 0x298a231c86f01ee 0x11d43ff44738b0e)))) (q (q (q (w 0x13fc2bd83ee8923 0x32a44b3828a89b7 0x17fc4a844e3848a 0x90c23c828889d3) (w 0x22bc44d83d11a2e 0xcec1be83f288f3 0x21bc17f824d07a2 0x239c0b0889b08f2)) (q (w 0x1ee40ee81310012 0x85c457881d042a 0x32e210ac117031e 0xc423843f38116) (w 0x5040bf8a410896 0x30144d181790166 0x2ce2d185cb0abe 0x23bc2d188fd1ba1))) (q (q (w 0x23bc47e80b30012 0x37d44cf40b38012 0x168c70f889b0da6 0x8040fa88af0ffa) (w 0x23bc42a80b303ba 0xbdc3be40b38012 0x24c0a7805b08e3 0x16e05987dd133e)) (q (w 0x226c13388330549 0x267c02d88af0e4e 0x16e00488ef029e 0x3512059c2470525) (w 0x5646b642a58112 0x53a23cc89b161a 0x142602d88db0c8a 0x46608c867b1551))))))) (q (q (q (q (q (q (w 0x179461d8431090d 0x310c1bb44878d0a 0xdde08186df077e 0x14ee0af815b0f09) (w 0x152627f857b1279 0x15662c1811b12d5 0x53a2e0c60d11fd 0x13f428488e70e7a)) (q (w 0x35e44cf850911ce 0x142647785490ab2 0x46c0c58ba70549 0x46c23c899e854b) (w 0x14ea23cc2a50d12 0x239a2a4cadd0866 0x22bc15285491a3e 0x14242e1899f0382))) (q (q (w 0x53a0e0c479103a 0x45c08387851c2a 0x2ec10f42a5848a 0x98c06c84051c1e) (w 0x338c149833b089a 0x14ec10a824305be 0x31fc0c7816102be 0x239c42a8093054a)) (q (w 0x7060e088db00b6 0x1daa10ac6651901 0xc7c4de421f82be 0xb7e1f08924854b) (w 0x1d820e0c1c1133d 0x13d423d8ab90e16 0x237a202c65b09e6 0x11e6308887b0046)))) (q (q (q (w 0x166c23d8b1f0e69 0x2812284cd070b42 0x114403d453b8b46 0x3324032836c80f7) (w 0x145a2a4c18d156a 0x22c23744398872 0x15844974559886a 0x90431985ee8b43)) (q (w 0x27fc48f86ac8bd3 0x1a14609461f8d26 0x2340d9887a8c8b 0x199619488848367) (w 0x2a940778d5d0c3d 0x16dc0e9809f07c6 0x22044a7880507b2 0x215c205887910ea))) (q (q (w 0x18e4194888512ae 0x74e552875c813f 0x6cc046809f10f5 0x236046887b18aa) (w 0x35da04fc3d70dc5 0x19fc60741b384ee 0x11c457c88728817 0xa8c0438805110a)) (q (w 0x1f140b08b1510f6 0x26fc0d98857011a 0x2343e281b310ae 0x1ac42e7408d904a) (w 0xa8e01684408367 0x15942e484930d51 0x4f41b082a288e3 0xa8e2d281e90d8a))))) (q (q (q (q (w 0x2ca249c6d31be9 0x4f429440b38116 0x236046887e8c3f 0x23443883291205) (w 0x10142fe408d90fa 0x101625985c88653 0x6a409d81e701f1 0x2342728ca481f3)) (q (w 0x6a633286a31276 0x174c2ac89fb0251 0x21ec3458c410a06 0x17940d488790012) (w 0x6a643f808d1aee 0x136c18685010fdd 0x21ec004887917d2 0x35dc226844908a2))) (q (q (w 0x23643f81a9011a 0x6a63fd80ef0fb5 0xc364088a1318e9 0x1b241ca84b71571) (w 0x13cc24789c91222 0x3ec50185110cae 0x138a281c5630b92 0x183443188df04d2)) (q (w 0x45c3c8883d0c26 0x34622acc8e5020e 0x2d3c52385cd0562 0x27f44a08b65134e) (w 0x17f61ec81ef07f2 0x23205ac0fb0169 0x16245d146659452 0xec4046457d8afa)))) (q (q (q (w 0x1a9624a8a168d2b 0x15bc0778a0b0d59 0x1e1408780da8d53 0x122c271829300be) (w 0x21541228ca912ce 0x154c4c7448b81ee 0x1b5609a8ab28d63 0x8b6118822d0041)) (q (w 0x40459383cf1a41 0x8ec38f871d0dfa 0x25cc20e4101806a 0xf3e10083fa8463) (w 0x2e7220ec20107ed 0x1b2c25e89711bc6 0x122455c46f99212 0xf0423546fd9222))) (q (q (w 0x26041b64727889a 0x10e62c184388e6b 0x46634481830231 0x60e2d18d2f09a9) (w 0x1356473805b11b5 0x23922ffc5ff1031 0x16ec164474b930a 0xb2610d85db0bc2)) (q (w 0x206a2edc11f1269 0xf7c12c476b97c6 0x86c0d38bc284b3 0x12c46c41a78016) (w 0x25f446c477d81ee 0x1e1606f80f518c2 0x39223cac38716bd 0xd94501879785ae)))))) (q (q (q (q (q (w 0x4c4277834d0696 0x1e9e18a852f0a5a 0xd341a583650f2d 0x2e3465f828286cb) (w 0x23fc48d881a8f2f 0x57c0848ade8f8b 0x125e24b8be48fcf 0x31f433f8cf1095d)) (q (w 0x72c25484ad0946 0x8241db8595039a 0xcac06f80fb0ff6 0x16ac19441cb8902) (w 0x1efc6ac86910c82 0xad412c8e4906d2 0x231c47c83ed039b 0x6ac246877d0d46))) (q (q (w 0x253433b85d28653 0xca447a868b089a 0xfb40d583650262 0x1df447286a311f2) (w 0x29c440d432988fa 0x1a2c22687a70b32 0x301a251c56311f2 0xc54494834d05ae)) (q (w 0x14bc2cc850285af 0x25c2254c8c711f2 0x128c47a82590c82 0xe14501865709e6) (w 0x272415a83290ff6 0xfb424681cb12d2 0x1a8c18a88c711f2 0x72e3ed877d11ca)))) (q (q (q (w 0x140c2cc8e310375 0xb5c09884a90ffe 0x128c213803911ea 0x13d411982b5070a) (w 0x280c4b489c90a22 0x23e400c80fb0ac6 0x1df447286a3118e 0x166471885308377)) (q (w 0x14446ac84ef084e 0x9642af8e490a1a 0x8cc47288c7039a 0xc541b28131065a) (w 0x94c72441cd91f2 0x16643868d5910da 0x88c4a68a1d06da 0x4c447d81cd11ea))) (q (q (w 0xc5447c801906ca 0x7363fd87db11ca 0x23ec0c3807f06d9 0x4c452b8928830f) (w 0x23d452b8cca85af 0x32fc0c3886d0446 0x25a40e689c8830f 0x1a8c16b818701be)) (q (w 0x6ec3fd877d11ca 0x6ec3fd82090fb6 0x61e3ed83ed0396 0x56c084822706d9) (w 0x13045e141bb82be 0x14bc218819908ce 0x2b7c084807f089e 0x23643408ca10376))))) (q (q (q (q (w 0x1f6c3be88e5030e 0x1e5a0c3c76b0f8a 0x2d446c81090fce 0x152404982828333) (w 0x113c47f81990ff6 0x23b410b81a3089a 0x5b40dd41cb8e96 0x2ab44728ae10377)) (q (w 0x15ec5da88ff1036 0x89e55688fe839b 0x7360e685bb0e95 0x6641b68ab50ff5) (w 0x2b8447f815f02b6 0x236400488e50346 0x6663ed8217039a 0xe0400d84df179d))) (q (q (w 0x7360af815b06da 0x2f0c272842f08c9 0x2d43fd81cd0a6a 0x2447281a311fe) (w 0x23b43ed81cb0332 0x206c2c28226816b 0x73610d822511ca 0x23942de81bb0a69)) (q (w 0x1b4447f881b155a 0x4220ddc217039a 0x10b4233851700fe 0x6ec5e184e50b06) (w 0x72c0cc80b511b2 0x1dac3ed818711da 0x61e2c1896a816b 0x2fec41d821f06d9)))) (q (q (q (w 0x2e9c605836c8333 0x239406388d912de 0x23410b8bfb0332 0x30a401f8b02818f) (w 0x1a4c356837d0686 0x145c5e1855309be 0x10e433d84ef09fe 0x23fc09189370866)) (q (w 0x2446c86890efa 0x1ab41be89768247 0xdb41de85530d26 0x2447f88d90246) (w 0x31c3ed808d0efa 0xf8459b4123816a 0x14d4098881b0a16 0x395c40d41bb9786))) (q (q (w 0x1fec0d480dd0262 0x14140dd857f0a8e 0xa0a0ddc5530fb6 0x72e00b884f17f2) (w 0x72c3ff898d1785 0xc8c00c81bb084e 0x11ea0ddcba711b2 0x5e432d8de1105e)) (q (w 0x7941a5825b0b6e 0x4ec1f086db1216 0x13ac3db881b0d26 0x16ec47f88f50bb2) (w 0x2f0c3688539109e 0x23e40dd8b5d0592 0x1f6c5d388d9118e 0x11d40d48b068377)))))))) (q (q (q (q (q (q (q (w 0xd2c366865b0b32 0x1f6c09d83e10d26 0x77c59c41cb91fe 0x1b440d341cd8ff6) (w 0x1e1c0e641a78762 0x23640d381cb0376 0x6ee40d87db174e 0xb2c47a82591565)) (q (w 0x143432d84ef09ea 0x289c35482b90712 0xa41a388c711f2 0x15bc0d487db06da) (w 0xebc66242278ff6 0x14d400d83c3044e 0x236440d81670396 0x23fc0dd836d178e))) (q (q (w 0xd1c09188e5034e 0x48e05a80c7011a 0x11ec6f08e1d077d 0x196c2db85b1105e) (w 0x1a4c594834b1216 0x23e435d88d907c2 0x4ec0d388ff118e 0x7343ed41678fb6)) (q (w 0xa0c34c8dda834f 0x6ee00e808d0032 0x6ec4aa868b0459 0x69c46c868909fa) (w 0x31c046881b02ce 0x2d4091874b009e 0x13f442388e48247 0x2b7c47241679036)))) (q (q (q (w 0x6ea0d3c81b108e 0x43c1b6822d0d16 0x255442388e5034e 0x2343448167126e) (w 0x6a40bc41679036 0x206c09d816711b2 0x1f6c09181dd0422 0x206a063c0b5018e)) (q (w 0x31c47688e51c06 0x10c42f284248247 0x10dc61741678506 0x231c3ed81431036) (w 0x23943be88ff016a 0x2f020d3c0c711da 0x13dc238884b080a 0x9544b9865709de))) (q (q (w 0x16942928529124e 0xd1c47c881b15d2 0x1df447f808d0d12 0x23640d38c8710da) (w 0x2d404688e50246 0x3352091c0c711da 0x13cc018848f027e 0x5e42e7817f09ea)) (q (w 0x3bc51f8b1b1486 0x1f6a0d3c1f50ac6 0x206c091819912a6 0x2d404680c711da) (w 0x6ee521896e8353 0x2b7c0e5ca4311b1 0x1fec0ee85ab0376 0x23b44a987db0412))))) (q (q (q (q (w 0x31c091881b0352 0x8c14140b5816a 0x36c46c084e2818f 0x23400c80c70247) (w 0x2972063c0b51132 0x6a620c83990ad2 0x2a945238b330eb9 0x1214258894311b2)) (q (w 0x9ac2e98bdf0b56 0x23942268c5515ca 0x231c47c80190efa 0x1eda0ddc68d0bca) (w 0x29fc3fd820d1ca6 0x23920e6c86d01ea 0x121c21f844d0d8a 0x6ec47f81cd11b2))) (q (q (w 0x2d444c87db0506 0x21b419581dd11da 0x326442f41bb818e 0x366435682330cb2) (w 0x73453f88d8839b 0x73647f83990ad2 0x2ea4113c32706d9 0x13f45c681b9106a)) (q (w 0x16ac0e5822d82c2 0x1fec0e6877d11ca 0x2d444c81bb0412 0x6ee06381dd11da) (w 0x23b42b181dd1715 0x15420e5c2090ff6 0x2ea41b641cd8032 0x58427e8b7f0372)))) (q (q (q (w 0x24c0e588d9039a 0x72e2a98c1a8373 0x29cc2cc81cd8b96 0x95605a88990d1e) (w 0x9540b180b306d9 0x7740d5821d061e 0x226427e8ba911da 0x191c11f4255816a)) (q (w 0x6fc0e181c518e6 0x298c08f86610cce 0x1a641b684330bb6 0x66c3ff411f8032) (w 0x4342528a9d139a 0x2ea412a87fb023e 0x2264347801909fa 0x258c367411f816a))) (q (q (w 0x16ac4d385cb0abe 0xd6c47a82ad078e 0xc9c0b189931a9a 0x1a3c4638019002e) (w 0xd5c05685368337 0x2c44132844f00d2 0x2b6347801906da 0x646e483ff07e5)) (q (w 0x259c1f982aa837f 0x2b40df835b064a 0x1a6434780190f42 0x2b610681dd0336) (w 0x77405681311231 0x4e401786ec815b 0x28346228b3502fe 0x1fec10e8563015e)))))) (q (q (q (q (q (w 0x47c46c80f5015a 0x1f6c13b81dd118e 0x226406381bb0372 0x21aa056c8ed016a) (w 0x291c25980550546 0x14a41b080af8b9a 0x23fc612817d005a 0x23943be85a5027a)) (q (w 0x6ec0dc87db015a 0x2d444c88f903ba 0x2bc36240ad91da 0xb40be85a5184a) (w 0x6424940af83d2 0x1fec05680b51132 0x47e47688ff0352 0x2eec30285a90939))) (q (q (w 0x66e0f480f50ac2 0x4f44728b8d0505 0x12dc1b341a98262 0x16ac4a7898f1296) (w 0x1bc36e83bf0ece 0x5e40be802d01c6 0x66c46c81a9050e 0x231c47c811f10da)) (q (w 0x1be47688ff03d2 0x2e0c32c86571c81 0x291c59a8aa50eba 0x5e409c8b330b56) (w 0x37ec204411f83d2 0x1ce4156830b14d6 0x21b43d08dcd11ea 0x291c5998131023e)))) (q (q (q (w 0xedc2d58179169e 0x7a446388f90032 0x1e1405a88990d1e 0x290a08fc77d11ca) (w 0x47c3fd81e90b56 0x23642d581cc823f 0x1bc3be88e5023e 0x1be05688ed03d2)) (q (w 0xc9c11185051069 0x87c22a8abf06da 0x2ad42bc411f82c2 0x172c38381150aa6) (w 0x1edc0f6840111b2 0x1b4c4f687fb0612 0x23fc47680190b56 0x1f6c08f88e50efa))) (q (q (w 0x2b405a889900de 0x4240c4406f818e 0x1bc40d40ad9112 0x1b6424c8bf480df) (w 0x349c4e88d6513aa 0x31e04680ed0732 0x236421984eb0dd5 0x188440d41098012)) (q (w 0x1fec08487b700ea 0x1d600488d908e6 0x1e0c18c8237018d 0x23447f88c70832) (w 0x149427783ee818f 0x161c40d813d0b6a 0x226400880c70ff6 0x34b2063c00911b2))))) (q (q (q (q (w 0x194233410980ce 0x3164084835700ba 0xdb421d84db0862 0x2446c8019174e) (w 0x1d644c8075018e 0x2f0a063c94d0505 0x4a426d868512aa 0xa0a0cdc68f09fa)) (q (w 0x11345e741a984ee 0x1eda0dcc4e50352 0x21440d817d03ca 0x14d4233813100d6) (w 0x645e187ff09be 0x213c1414085886a 0x21613b81b9010a 0x6e60b2816306d9))) (q (q (w 0x31e13b8505018d 0xd7c0848d9f1471 0x1a4c36683c7132a 0x2f5c33d84ef0b32) (w 0x1394063836d1752 0x6e429a83c31786 0x1a3c0cd88d9010a 0x4447f807511ca)) (q (w 0x17a203ac1711132 0x1e843ff8739085e 0x1a3c0dc873f0786 0x2c2c40d40858032) (w 0x1fea063c8ff078e 0x2340868109988a 0x3762808c5701ba 0x16fc2c381090119)))) (q (q (q (w 0x4f406e80cf0a32 0x14041ad865f1036 0xd5c132836d064e 0x2446c80190f42) (w 0x4404288e5018e 0x35c0668afa819f 0x214472800911b2 0x11b206bc86d019e)) (q (w 0x236428c857b18b2 0x161c1f740dd8012 0x994266800911b2 0x4404288e5018e) (w 0x4246ed88308213 0x1941b784cd01ba 0x35c1b6869904ca 0x239406381710032))) (q (q (w 0x21b40678011010a 0x21400887a2810b 0x1d644c807510da 0x2b4669815906d9) (w 0x47c472800911b2 0x1f6a042c2171112 0x2264037808500ea 0x243e84075816a)) (q (w 0x3bc63c40858f9e 0x233c43187f30f62 0x177c2a285e0815b 0x31e07a8a0c816b) (w 0x33e3f980090fe1 0x17602f805d06ad 0x35e46f800911a5 0xe5c4ea82b70669))))))) (q (q (q (q (q (q (w 0x1354245899e81bb 0x7043ee410991ce 0x47e3ff8536821b 0xeea0cdc03d0905) (w 0x153446e41bb948e 0x70e2b28cf6837f 0x716395874307c9 0xaa0e6c37f1225)) (q (w 0x1dc2015c2f31b26 0x2fca0f6c33101c6 0x12c46e421d8cb2 0x9561c881b6847f) (w 0x1ea10ec21d0661 0x12c3f9407b89d6 0x1d4456426b8fe2 0xa8e0dc8734850f))) (q (q (w 0xa8c0b4826f1351 0x56404181688547 0xade0c4818f1816 0x1d22164cbbd0fd1) (w 0x16459542cb836e 0x12c496805a85af 0xc962cd84028613 0xccc009c0570025)) (q (w 0xc541e986f31402 0xd2c00983488653 0x9445344013862a 0xcb63798a010262) (w 0x234200bc01706a5 0xc54692423f847e 0x116433b8c9286a7 0xe3c1a943659302)))) (q (q (q (w 0xd9e2d58a7086a7 0x2bc21a9c3d306a5 0x17943f1436f95a2 0xe166818bce8703) (w 0x1ca21c4c14317b9 0xe4627284df18b2 0xec62288ad108d5 0x1fca00dc01b11c5)) (q (w 0x7621ddc8a30726 0x14ba0ecc0250042 0x9c439d43bf84e2 0x2ac1df43f388a6) (w 0xefe34e803a8157 0xffe450804b1145 0x343a00dc0210035 0x163c0ec402186fe))) (q (q (w 0x13940ec44018b02 0xe5c6f386aa8807 0x10262c3851c880b 0x11bc212c5010721) (w 0x10b621884db07de 0x92a217c59314c5 0xebc046424b857e 0x39c63587708867)) (q (w 0x31a435689c90cae 0x232073c3150732 0xebe1be83af122a 0x21643e18115056d) (w 0xd8409e80ae856f 0x1e9410682b7015f 0x360a106c86918b6 0xade27284df09b6))))) (q (q (q (q (w 0x10de42c89531005 0x24a221cc0af1005 0x18944b8443b87c2 0xae41f181cf076a) (w 0x1ab42e585c908e2 0x158434989ff1212 0x25320e7c5ab169e 0x2ae43a242b98262)) (q (w 0x8b443144539212 0x16ac4858859041a 0x200a106c80310da 0x8343f2856906ce) (w 0x83421b87c2841b 0xf0451a800e845b 0x1a3c27e8821089a 0x299421c400f8506))) (q (q (w 0x1f0c434800f10c6 0x1cb2007c22d041a 0x10942ec420d8b66 0x59a116c4db07de) (w 0x1a8c141868508a2 0x1dec1de824e82cf 0x27ac01f86330b06 0x30ec2f2846f0bd6)) (q (w 0xa0c15b86850862 0x1a8c007886502ce 0xfe2238bac801f 0x179402381b904e1) (w 0x2e34226868b1876 0x118c431828315be 0x2aa007c507001e 0xb9c264868b089a)))) (q (q (q (w 0x1dea023c28318aa 0x20840dc811f0a0a 0x12140238371179e 0xb9c26484c308fa) (w 0x11343458c550bca 0x213c1c240478506 0x47e2d585fc8157 0x232057c5a5015d)) (q (w 0xf4407c41678d76 0x486090808c81f3 0x297a089c1130119 0xc8c046424f871e) (w 0xe1c18b81ec84e3 0x23520f6c69314ea 0x222a15bc8fd01ee 0x363a18bc1f301da))) (q (q (w 0x1da41fd8bf3055e 0xee404643238716 0x8f611e808c86e3 0x2321dcc9170119) (w 0xd04046433d867a 0xd7e1af808c8683 0x23219fc33f0119 0x46c04643ad875a)) (q (w 0xd0e1a1808c8237 0x23219dc33b0119 0xcac09243bd920e 0x1096343808c824b) (w 0x23208ec11d0119 0x41c046410b8216 0x43e087808c820f 0x23208bc1170119)))))) (q (q (q (q (q (w 0x1a2404644378d06 0x90e121808c8873 0x23218fc31f0119 0x91404643218642) (w 0x926124808c848b 0x232126c24d0119 0xe9c04644599382 0x11d6564808c874f)) (q (w 0x23223ecaa30119 0x27bc04644838f5a 0xb96172808c890b 0x232243caeb0119) (w 0x2b5c046448b95aa 0x124e584808c891b 0x23206dc0db0119 0x2dcc04644a396e2))) (q (q (w 0x12a6380808c894b 0x232256cbfb0119 0x25ec04643cb8796 0x29e053808c895f) (w 0x232259cc230119 0x1ba4046437986f2 0x138e5e3808c899b 0x232281c7ab0119)) (q (w 0x117c0464415882a 0x145e41d808c88bf 0x23228cc8370119 0xcac4114531904e) (w 0x81e103808c8a73 0x2322a3cd750119 0x36ec04645499bb6 0x15466d8808c8a9b)))) (q (q (q (w 0x2322bcccd10119 0x383c046458f92ca 0x166e2f1808c8b2b 0x2322d2ccc30119) (w 0x28dc04645a992ea 0x16fe414808c8b77 0x5ba2e4cb3b0119 0xcac378416f8656)) (q (w 0x8ae115808c8b9b 0x2322a1c32b0a85 0xdd404645d98e82 0x346068808c86eb) (w 0x21da2edc7870119 0x27a4046432b8656 0x17a62fd808c8bc7 0x232011c0230119))) (q (q (w 0x70404642a5854a 0x85610a808c8383 0x2320ccc1990119 0x48c04645598ab2) (w 0x436086808c8247 0x232299c5330119 0x46404641098212 0x17ee50d808c8233)) (q (w 0x28c2046cb3d0119 0xc4017850f0cb6 0x223c1c481788063 0x181618a8a6c8bfb) (w 0x20440ef80ef0bf9 0x8941df86be83bf 0x184c06c8862844b 0x137c2ef84c511ca))))) (q (q (q (q (w 0x21206cc6d10afa 0x4446780d903be 0x2b206cc58d019e 0x108a056c7b103e2) (w 0x2f8c40841f18bca 0x108e00884cb077f 0x3ec11283b7019d 0x5140a58e410cfe)) (q (w 0x20441f0834b1222 0x1f445da8ab10b32 0x36418a88b50846 0x1b4400884cb119e) (w 0x183c30588de828b 0x283c2ee84c50992 0x18c401d85c909be 0x15e4431883d0c5e))) (q (q (w 0x19a434a86630d82 0x239436884af0d3a 0x33a01dc0d9028a 0x85c108885103be) (w 0xee46780110076 0x237c06cc60d00e9 0xff43328ac3028b 0x1f440ef831f107a)) (q (w 0x33c4678a7f042e 0x52e01d84d50422 0x77c10c85510159 0x233c53f82170fa2) (w 0xec26a8211019e 0x20f409140ad8296 0x2b42ac893e8247 0x223c0a989c88297)))) (q (q (q (w 0x2cc4dd845482a7 0x253c32a85b705e2 0x2fb435383b50c7a 0x26ea0efc8b511c2) (w 0x115471681310876 0x54c0ef89ff0c4e 0x1354447814b015a 0x2b647288cf0076)) (q (w 0x223c05683bf0fa1 0x1e442ed80da8297 0x1cc4391825d009e 0x239449088110b62) (w 0x20bc06783af077a 0xb6425e865b07aa 0x1b2c484834b069e 0x233c44788b511c2))) (q (q (w 0x1a4c05687d104ee 0xee01d84d50296 0x223c01d83e11021 0x242425e86348077) (w 0xea06dc6930d96 0x223c05687d10712 0x2a9c0bd403b85de 0x3f47178334815b)) (q (w 0x1ac66787d08297 0x4c405982910d72 0xec18387a104be 0x2c5c02140b3919e) (w 0xec30988630166 0x2cc09187e08167 0x33f201dc0750076 0xf6c18a834d04a6))))))))) (q (q (q (q (q (q (q (q (w 0x2ce11b823513f2 0x115c60887090c15 0x19dc336826d04de 0x1c2b480e68247) (w 0x12c40840e7868e 0x137c2014153901e 0x34433b8afa83bf 0x119423780610a62)) (q (w 0x12342f840618bb2 0x8661c1825481a3 0x1194195803d0841 0x10b460a85010722) (w 0xf626d83ef0862 0x3060d680c10f35 0x9429a80cd15bd 0x9660d85830af6))) (q (q (w 0x2bec23388490335 0x1ffc2de84fd0862 0x15ec00c81d903be 0x960128c1b0b06) (w 0x3364ac84070a51 0x233a0cdc9e1119d 0x14141bd422593ce 0x8d60d1873d0a6a)) (q (w 0x95622684e5179d 0x9b621b8695067d 0x18244a680d517c6 0x235c12a812d0a0a) (w 0x1134427880f046a 0x1f3c469868b068e 0x174a06ac2250346 0x17ec2f28c5507e6)))) (q (q (q (w 0xd1c41c844d0d16 0x23643b189e1119e 0x27dc1ba80a284ab 0x12341048213075a) (w 0x22421a833b009a 0x203a026c24d095a 0x28e45888d501f2 0x201a02dc04b00b5)) (q (w 0x184c03a40f98022 0x207407c881285df 0xf5c1f183df1012 0xcae1738c5481f3) (w 0x9dc4a4434d8b7a 0x113429686770eb2 0xd3434585f70a42 0xd3e24c862c84ef))) (q (q (w 0x1ae21bacb8312e1 0x85457d437b840e 0x19423543838236 0x9343c843898316) (w 0x153c57d86490712 0x46c41e83830862 0xe2618088e48707 0x1fcc0478113031d)) (q (w 0x7740f581e10f62 0xfe41e8888e811f 0x239a1d7c08f08f2 0x1b842cd81130776) (w 0xede1be83cb08be 0xedc4318389075d 0x270a1c4c81107da 0xfb41fa83c712fe))))) (q (q (q (q (w 0x9141c485330d8e 0x1b1a1d7c45f0dc2 0xede122845f0dc2 0x10541c483ed1385) (w 0xebe1db8245075e 0x26ec1e88d0511c9 0x4c461c43b7802a 0xedc29983410626)) (q (w 0xe241d78863111e 0x23c1fb43b7884a 0xedc12689bb07a2 0x23e1bd888f0712) (w 0x273a1dbc389138d 0x2042047c08f03ba 0x23c08987f303c2 0xbfc4e1408f876e))) (q (q (w 0xe241f6808f0f62 0x23e1a383af10c6 0x218c0478479111d 0xc343f9408f875e) (w 0x237446789cf0226 0x228c10983830076 0xc344674213811e 0xbfe3f9803b11ba)) (q (w 0x26ec16fc5ab05bd 0x44c219833b049a 0x4c41bd888f05fe 0x228c01d88dd0426) (w 0x19c2109c383011e 0x1e4403f81850262 0xc4c138833b049a 0x109408983b90866)))) (q (q (q (w 0x2392126c08f1146 0x158c0fc85cf09b2 0x9340fcc8dd0fe6 0x1ec41c1803b119e) (w 0x93604788a30426 0x23c45180230289 0xec0fc88ce828b 0x82410987b10706)) (q (w 0x228c0a2888f049a 0x342a047c08f028b 0x20420fcc299069e 0x45457d421392a6) (w 0x1ad432488ba849b 0x127c2cb42998a9e 0x128425f801a85ff 0x10c434285eb08d6))) (q (q (w 0x1ad432484ff0cee 0x76214cc2990a9e 0x136c2c18c591686 0xdb403f83ef0862) (w 0x1a1414c851b0a9e 0x10042a282fe861b 0x113c01f852f08ce 0xa4201fc07f02be)) (q (w 0x19c276818d0176 0x11ac3f6849f00ca 0x9fc141845b0ace 0xdb4186803f00fe) (w 0xfbc342851b0a9e 0xfe2188299049a 0x1f7a032c4d91089 0x6a126c553131e)))))) (q (q (q (q (q (w 0x11a200dc50109fe 0x13a4050427f88a2 0x168c0a186231032 0x43c1b6429981e2) (w 0x18217fcadf09c6 0x10c435a84db03be 0xc362d1895080c3 0x216a1a7c05b08c5)) (q (w 0x94431834f17fe 0x50c1f2434f801e 0xa7c27b87470a4a 0x9241a1429f8f1a) (w 0x21a408f88028493 0xd3e1a7886510ba 0x155c1598b8506e9 0x8046f583fb0aca))) (q (q (w 0x1a4c1c789d117e6 0xdd62d58b4e8567 0x3e007834f10b5 0xb4a046c5870119) (w 0xabc4f8434f86fe 0x3c02389ac855f 0x27fc32686c886f7 0x218c00488650ac2)) (q (w 0xdec4378693008e 0x3e007886110da 0xdee07a8d41018d 0x4a1c1c3b30a21) (w 0x305c431401381ea 0x14da007c00f008e 0x11e347850502c6 0x15e4fc80571251)))) (q (q (q (w 0x12721c4c65918d1 0xd0a1d7c511091e 0x184c14343439432 0x141c025803a8767) (w 0xede01f8225844a 0x1f441dcc0f710a1 0x86c46243b7876e 0x68c4da43bb8016)) (q (w 0x174429643d5876e 0x1af436086690ce6 0xdf4302869487c3 0x1f642c4862f0d82) (w 0x1eec1ea87d5046a 0x1f3c00583bb0422 0xd1c1db80250346 0x184c007400b8da2))) (q (q (w 0x11b40358176846b 0x4a404a85bf184e 0x5c096801d0a0a 0x27409881dd0422) (w 0x111c26f85350436 0x1b441a3862f0622 0x5e012800b02e2 0xa1c48a860d01a9)) (q (w 0x5b41f0837d0d2a 0xfb422385bd0436 0x5c012800b0da2 0x1a5461389c8803b) (w 0xc442c486c106fa 0x9400b8c7b003a 0x5e112800b0da2 0x1b4434a843103c5))))) (q (q (q (q (w 0x173200ec0170b0a 0x1184092409589b6 0x14041c8882d0dee 0x136c60a80950ce6) (w 0x161400e86b507de 0x1b440058171002e 0xf7c70c89f88017 0x1cc372802a802f)) (q (w 0x2560118930803b 0x14841dc812b0fb9 0x24c417b8e66813b 0x4962a8800e81ab) (w 0x1b62095c3d305a9 0x27d2096c135027e 0x4b45288ccf00a6 0x4b651087190e42))) (q (q (w 0x5b61ef82c11245 0x22444468009111d 0x4b618a812c82ef 0x78e3d7804b0f61) (w 0x8960058011111d 0x1f4217bc3d91021 0xa4c0074391811e 0x13608b804c8527)) (q (w 0xede10b851706d9 0x1f321dcc4330675 0x23c02683b70a2e 0x163c282881e8777) (w 0xeec5ed856f174a 0x29c13681c111a2 0x1f34083827108ba 0x23c01f804d076e)))) (q (q (q (w 0x1a2c1b28a1c809b 0x5400f860d11d2 0x23c02688ed02be 0x29e122800e803f) (w 0x13400f8217043d 0x44c1dc401f811e 0x41c1388340809b 0x9162ea841e811f)) (q (w 0x9b63fd83671035 0x3c2e1861300dd 0x26842a4401f803e 0x1a8200fc01f0126) (w 0x151c209840d0642 0x2de2026c209009a 0x168402d406f8b32 0x3dc12a888c86cb))) (q (q (w 0x70402d84a3003e 0x15a41364255803e 0x8d2136c8ed0ff6 0x95612a826d0796) (w 0x13612a86d30099 0x128c2d289e11119 0x7c12a804d0096 0x124c212833e8097)) (q (w 0x7c2908c0b0312 0x2242025c04b042e 0x7c026c813108e 0xfb411a828684ab) (w 0x9b610b893f046b 0x952115c22b1071 0x15a43ef425584da 0x201a136c9d1108e))))))) (q (q (q (q (q (q (w 0x95413687e913da 0x704219837d003e 0x8d4281804b0d2a 0xc2454887f48097) (w 0x16c025811301be 0x7e00f800909e2 0x3a03ec07d001d 0x7c11586130bf6)) (q (w 0x7e025801f12de 0x1aba020c1150081 0x3a025c3990ad2 0x88c1224115851e) (w 0x12f40d741c18a42 0x3e607c8de2835f 0xfdc18b82d11165 0x5fc0bc83fb00a2))) (q (q (w 0xe9a115c0ed071a 0xc7c6b1835904be 0x156c2b580da846b 0x207400489d101b7) (w 0x91640b88131016 0x9560fb81e10f3d 0x9c45f86b30efd 0x1ef2136c15902ba)) (q (w 0x1eea147c1f303c2 0x1f4a147c28f0be6 0xb464f1881303ce 0x41c01381e11019) (w 0x244084107822e 0x20c3cf4367901e 0x7de3ef880d03ee 0x7ac01380830f39)))) (q (q (q (w 0x63c0ac81f703c2 0x9e0ee81891816 0xa9403c8255019d 0x41c6f28aab031a) (w 0x9e0ee80270236 0x1e63d880090f5d 0x77401381130311 0x1ae4004826c820f)) (q (w 0x1e40f5836683ef 0x5840fb80830232 0xfb40b881ad020e 0x7740c780270356) (w 0x2032013c0270226 0x1eca03cc7cd03de 0x1e428c80838406 0x9c0ee815d02b2))) (q (q (w 0x41e013881280f3 0x20a08cc11312b5 0x7740838119139e 0x273a083c079004e) (w 0x7bc04187f50226 0x9c03c810703c2 0x121c3cd402783ba 0x3541af816302ca)) (q (w 0x2743e8868f063e 0x1e60f3802707da 0x14fc3ea8ce1001d 0x1f4403c854d0cfa) (w 0xfb418f81e7013a 0x39203cc1ab004e 0x54c041c67d0a7e 0x16a422c85a5101a))))) (q (q (q (q (w 0x20a04ec31f103a 0x8c1394083863e 0x42c28284cc81ab 0xa9406a83bd101a) (w 0x71a06ac0091022 0x3540b1880d023a 0x7741f683eb06e6 0xdf40048811037a)) (q (w 0xf1c35185c3048a 0x1e401387bd013a 0x26423a80bc81ab 0xba41708163101a) (w 0x9141be80d505ca 0x6f42e181dd078e 0x2440880830d46 0x1e401387bd013a))) (q (q (w 0x58c259880c8133 0x2044041809906be 0x20e03c831f0012 0x12a456182350505) (w 0x48418f833f1002 0x1e4041880f0872 0x24242d6820c8133 0x275424c8099078e)) (q (w 0xcfc408837d13a2 0x203c21c812102ce 0x170c0d5831f0106 0x1e404e880b102e) (w 0x24046880e8107 0x197c336868f1022 0x9c16880790106 0x203a013c027051e)))) (q (q (q (w 0x3dc2654079804a 0x1a3c0064083911e 0x23602d899a801b 0x16a04cc05b056d) (w 0xc7c1f8409d9a2a 0x3564ae8738817b 0x1e22072c6b50459 0x109406841078c2e)) (q (w 0x316062805a81a3 0x1e32085c6b51285 0xf4c20e41138c32 0x47635a842c8233) (w 0x37420b3c38f0439 0x6e4151418f8b46 0x6f63498dea835b 0xc2002c2370009))) (q (q (w 0x106c37e403181e6 0x71e53f805a81e7 0x3a0f0c30b001d 0xc1c00741eb847a) (w 0x80e187800e83ef 0x3a048c091001d 0x21c00740938126 0x206040800e810f)) (q (w 0x3a106c243001d 0x984007421d84be 0x8d6131800e845b 0x3a11bc269001d) (w 0x904007423d84ce 0x90e123800e8483 0x3a045c08b001d 0xa2c007424584ca)))))) (q (q (q (q (q (w 0x956144800e848f 0x114a007c291001d 0x185c37c425f96ee 0x98e158831a84c3) (w 0x4ec0f38cdf0322 0x98c1fb426587a6 0x155c2cf426787f2 0x9b60ef846484d3)) (q (w 0x9ce21280a70be1 0x11aa141c23d0c0d 0xfc45042898126 0xa0e34682828517) (w 0xe8a147c23d06ad 0x3740e24291843a 0x12d416381b28547 0x12ec14f41b38b9e))) (q (q (w 0x327c40c847116f2 0x168c64b88c90a76 0xcca15bc8470d26 0xb1e078817b005e) (w 0x1dda168c23d04a9 0x53c309823d08a2 0x196c25342e191fe 0x143c24a842a85cb)) (q (w 0x12041548a6685d3 0x10c412189eb06da 0x180c26a86851876 0x1a343bb85e515ca) (w 0xaa647f814f0c26 0x3b41c688670455 0x8f417082a88457 0xb860f9822a8553)))) (q (q (q (w 0xc1e15386530dc9 0x55438c80030475 0xdfc1c586e70dc6 0x96c19883331b26) (w 0xc541a480130696 0x96e12286fe82ab 0xee2185c38f1391 0x211c3de430f8242)) (q (w 0xcfe043883e8637 0x33240c6815d06d9 0x5660ac8a4482bb 0xd263ee80f70f9d) (w 0xd2e2908543033d 0xd741e386790501 0x8f4065813106ae 0x1f41b640cb8d1a))) (q (q (w 0x5941ab428182ba 0x2f3c1b6435f848a 0x179417384c306de 0xd9e226868b18aa) (w 0xdbe07183190665 0x16602a805902f5 0xdce2288237025d 0xe362f2824314a9)) (q (w 0xe8e474822306cd 0x45e08b820d0675 0x83614982750229 0xd5c1ae89b1001d) (w 0x5242da881284eb 0x13c429081bf11de 0x10520a4c03f11a2 0x2c2c409435d814e))))) (q (q (q (q (w 0x6fc4778357078e 0xd5e47489870a42 0x16d4486803f11a1 0x1ccc6ff87cc874f) (w 0x1adc1ad82ad064e 0xe9c098814d028e 0x22941e3835704de 0x29f45858a05169e)) (q (w 0x23ac42088b90b6a 0x524474868d0d26 0x204c29081bf11de 0xdc4b4404d809a) (w 0xe1c00240378072 0xb4a002c9691392 0x12e42924147870e 0xf2468041498a4e))) (q (q (w 0x1dda0a6c2f91536 0x9d408a426f847a 0xd644cb824684eb 0xf5c321895685a7) (w 0xa362d1828c85f3 0xeb4332821d0179 0xaac0f58292817b 0x224a02fc22d00be)) (q (w 0x4444641eb8022 0x91a008c8a10016 0xcfc140405f80be 0x7620acc21702b2) (w 0x86c05a85e10956 0x18c412085ec816b 0x21c1b6421b8cfe 0xb14149428180fa)))) (q (q (q (w 0x59415242bf857e 0x13446e4165848a 0xf4409d8266854b 0x1fda162c347000e) (w 0x79c162433f8136 0xd5e10489da858b 0x1cba1d3c4d117dd 0x4e409986ed05ea)) (q (w 0x65a099c031166a 0x143c2af80391ad6 0xd5409941398a1a 0x4ce07a888b039a) (w 0xbd62158d690475 0x59e0a3810702cd 0x82c0498ab502b9 0xc8c2e28c6882bb))) (q (q (w 0xd418a81010462 0x1242080c30b0f32 0xe94107846d0afe 0x83e00c84eb0122) (w 0x17b421386790685 0x8c631384250bde 0x23f444d81a70ff9 0xa4a185c00711de)) (q (w 0x28ac657432380d6 0x183447243438ac2 0x28b421381b4874b 0x454033820c836b) (w 0xe9c59980d280cf 0x23a2069c1e91232 0x80c70643ad8c1a 0xee601880d2876f)))))))) (q (q (q (q (q (q (q (w 0x2441db8291001d 0x2401d42918406 0x80c0488292876f 0x8c61be82308777) (w 0x8217ec1f505f9 0xb3c1fb80570562 0x29bc0f783d11922 0x7be15287d28043)) (q (w 0x24c14484350381 0xa265728237089a 0x3a607480fd01fd 0x1a7a07fc3bb0f51) (w 0x109c48742cf81ea 0x10942f685f10c4e 0xcf21dec5e5014e 0x179413943cb8642))) (q (q (w 0xf2405b83f887a3 0x134c23d875b066e 0x135c1008347000e 0x9ee13d8968816f) (w 0xf261c386970585 0x19ac36f87950e5d 0x2ccc0e943d586aa 0x74e0f48285074e)) (q (w 0xe0e2b083830d3d 0x92621283710491 0xdc621985db0bc5 0xf5e18e84f50cb9) (w 0x10aa1ecc5651699 0x1f1a1efc50f0abe 0x1cba1f0c887003e 0x4d462543e5954a)))) (q (q (q (w 0xd1c00386e5054e 0x2b6056872e826b 0xfae3ed82c51035 0xe4c5de85690365) (w 0x22c12182928367 0x1fa411588868727 0x7ec0d9422b800e 0x1fa40f9822a8367)) (q (w 0x2244162881283f7 0x2a9c528422b91d6 0x23e41f588ac858b 0x186469b804487d7) (w 0xdc36e43ef8c3a 0x1d8400987030a22 0x19ac18a809700ae 0x906120829287e3))) (q (q (w 0xfce3648a250d9d 0x36189800d1355 0xcca189c411020d 0x7621fac3311c96) (w 0xff600c87ff1796 0xdb204dc09b11d1 0x2ad410f84039992 0x22ba10fc20b0126)) (q (w 0x2284203c8a50ac2 0x23dc2b088d28823 0x105631f858a8827 0xe5e1c383970e5d) (w 0x762099c13302fd 0x18da20ec5350786 0x92e1c985ef0496 0x1212155c0190555))))) (q (q (q (q (w 0x6450e441f8032 0x108e00c8dc88843 0x265a216c0190b29 0x641e044378032) (w 0xf600c803c8783 0x25e2020c0190081 0x6414844398032 0x10ee00c87268523)) (q (w 0x2f202fc01900bd 0x6416940bd8032 0x2ae22680aa8033 0x6340c481050501) (w 0x224c1a988f685a7 0x2b0c1c98226888f 0x267417183e903ee 0x89e346823d0bca))) (q (q (w 0x16bc4848a050389 0x8f430142e38b5a 0x7fc03643e98bca 0x27442f386aa80db) (w 0x269412544538d26 0x1f52121c4350486 0x13840ec424b807e 0x6ee0dd85ca83b3)) (q (w 0x110222ac5570f29 0x50c40c82c7064a 0x11062d18361062a 0x115e045808106d9) (w 0x168c18685ff12b1 0x11660de88b6861b 0xb1214cc2990ae9 0xd1c003872f1a1e)))) (q (q (q (w 0x116e02b8d0e858b 0x28041f7896d1696 0x1176100890107a6 0x24a40ca8aa70e1d) (w 0x2de41ed836b0b3a 0x254c1a380070d36 0x38c07689f1006a 0x13ea0cac3150662)) (q (w 0x1c6414e865d0742 0x169c364429d8476 0x1a341f4436b8c7a 0x67e0cf88f68743) (w 0x22a213bc277114d 0x11447e8d370016 0x228a1f4c61d0c32 0xd544584225844a))) (q (q (w 0x2b60a380ac88bf 0xcd2008c01111b5 0x239a230c91319da 0x5040f64225844a) (w 0x1a4c53a849b05c6 0x7ee0fd888683db 0x37c07a822911b1 0x12640ce878a8453)) (q (w 0xdb20fccd0b03f2 0xaa444d44638cde 0x119611e88968553 0x3c407185c70539) (w 0x1a4c4e489f113a2 0x44a14ec2c1062a 0x24242ab83b505ba 0x263c4a58471129e)))))) (q (q (q (q (q (w 0xf3216ec6930b56 0x24221e6c78f1772 0x51c0e28957035e 0x327c47541af81ba) (w 0xacc40944678c32 0x652234c3ed1a86 0x2fac36a4387870e 0x20c44d446f862a)) (q (w 0xe2c1578ace8107 0x58c1938d4c855f 0x315444741638d1e 0x1fda193c3a11126) (w 0x147a23ac8f70136 0x194405c44798b56 0x89446e44818c9e 0x4600888d0844b))) (q (q (w 0x14b4236850508ad 0x1a2c42781df069a 0x116c500434d889a 0x260c1b6445b87a6) (w 0x1d4451438d871a 0x121e03a88a6890b 0x172c06f855312f9 0x123e0128812891b)) (q (w 0x22c2248c02511b1 0x2a741aa84570876 0x1c45e88b5089a 0x24ac504810a8927) (w 0x306c2a985930b02 0x157c2e280f28217 0x2664596850f0a22 0x3ce07a812d006e)))) (q (q (q (w 0x7a414283b902fd 0x42c46980f5102a 0x2c0f5410b8926 0x2c08588e88017) (w 0x42e47b8487114e 0xc641b780c90271 0x4e602880311532 0xb8423a811f1029)) (q (w 0x5e2085c4930216 0x164c60d41eb891a 0x7ac0f487df0633 0x1d940988599188e) (w 0x9bc446436f971a 0x1276079880e891b 0xb2a24fc36f17c6 0x201c1b1898f08f2))) (q (q (w 0x18e444684b10556 0x9bc173821b046a 0x11342f28ae518aa 0xb2e249836f093e) (w 0x1324079876511b5 0x315413782e71136 0x3ce24982cb089a 0xa1a165cbe31039)) (q (w 0x652079c10b01e6 0x7aa0cac45d06fe 0x2e343b281310b32 0x5fa1b1c81d03d7) (w 0x80407a89190272 0xd8c1b7c80f0273 0x3cc100811f032a 0xe72079c10b0926))))) (q (q (q (q (w 0x6c407c853700de 0x1444098865709de 0xdc4cc82c70a1e 0x4407a8915025a) (w 0x1a2c18a8be3091e 0x2a741b3406f889a 0x3e622680251122 0x252444886d106a1)) (q (w 0x179462a82e704de 0x1bc07c801101ea 0x1be143844d0926 0x1ac27782b9199d) (w 0x3d42138bb30a1e 0x213c008826d03be 0x113403788ef004a 0x9442cc89b680df))) (q (q (w 0x4b61e98a01065a 0xc0c38c809f07f1 0xc403b82e5032e 0x5e40bf86ef00a2) (w 0x1de0e680f5017e 0x22443f4820f0f51 0x18e41f9859904de 0x3d403b81fd064e)) (q (w 0x124c17080f9091a 0x5e204fc44d025a 0x23b411481e70266 0xaa407c881b11b2) (w 0x1134037812d013e 0x386a037c10b01e6 0x333c52882c703fe 0x14dc1eb81311232)))) (q (q (q (w 0x353c3b284ef11aa 0xc54226859911d6 0x1145bb83e90d16 0x1bc30e861b11e2) (w 0x89c447406f8926 0x84c05fc8a3013f 0xe32079c06f11be 0x204207cc5e5133a)) (q (w 0x124c079810b823e 0x472079c06f11c2 0x1634340840908ae 0x1dc0f38810823b) (w 0x47446788e111ca 0x238424982e10fe6 0x239c079822511ba 0x2aec065406f80de))) (q (q (w 0x14840cf816b0106 0x1be037834b00ef 0x3ce4b482b51391 0x3b446988c10fed) (w 0x205208ec0df01ea 0x13f43408c3d0d62 0x7a414280d28267 0xa409988d3102a)) (q (w 0x23a41af816306da 0x229c243800b0846 0x148444988f70926 0xc5c1e784748053) (w 0x3cc3e080290716 0xa6c15688f7023a 0x13f44c487de8053 0x3d40768be3101e))))))) (q (q (q (q (w 0x34e03780f301be 0x10ec44881e9100d 0x940bc817b00d6 0x1fa2079cb8d0262) (w 0x3b453c89890782 0x13f434080f301be 0x26bc2138a3a8267 0xe5419a8233091a)) (q (w 0x5ae211835882c7 0x8f414186791012 0x113434582ad100e 0x22341dc8286832b) (w 0x16ac0f48a4702fe 0x18e41fa86ce832f 0x65c11e812f001a 0x7a42d581790262))) (q (q (w 0x58c14d8295032a 0x14842498029089a 0x8440ef80b4801b 0x1fa44278c7b0da2) (w 0x229205ac891110e 0xa0c33c816b069a 0x58c00680b5047a 0xa4226868b055a)) (q (w 0x3407a848c801b 0x1dca006c029089a 0x10ac5ea85770e9a 0x26bc31c86c9092a) (w 0xc9c32c823903aa 0xcc419a8201091a 0x124c17080291116 0x2d61c5829b0a42)))) (q (q (w 0x64405a80f5101d 0x1134099800d0716 0x36069806f0052 0xa400682cb0551) (w 0x150c1df400d80de 0x2d60068029833e 0x2fc1c581911021 0x67c03780b50a86)) (w 0x1dc473406f801a 0x6c00d00de 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2535563670040953260794049395326994),(3,1491011),(4,15100207189),(5,1139537164663005286),(6,5608368700840147746841),(7,96768164429864),(8,954831297166606400),(9,25995041347460474903707669),(11,67073900716079),(12,74355911599816155940028456),(13,117112150016204),(14,2150098845719262843409411208265734),(15,12953264180),(16,262474119515861905838128300063),(17,15503646772),(18,15101255893),(19,100609676443681),(20,626462343018120502600085708825),(21,14905446628855503986720),(22,17593863946245),(24,382835107062423557),(27,37936842579973),(29,1013427578131193942),(30,8302025742195778322485),(31,1745049),(32,1099002018432000153),(33,126458199416918),(34,7181353014),(35,999917328065290387),(36,134155922341997),(37,563009333559205917),(38,123155570753623),(43,34088551882759),(44,39034340671495),(45,8322211925),(46,104465886683271),(47,6862981519123384008744),(48,15101239348),(50,508960090381066257),(51,8486398590298805567528),(54,436862909226819591),(57,238713322386694149),(58,1581168),(60,123709487218718),(61,127008693690503),(62,84121834545192),(64,9195020328),(65,117659959001142),(66,1013427578130858008),(67,84121834528808),(69,9195003944),(70,8322211907),(71,1098968479300739124),(72,9731907624),(73,10268778536),(74,100615514914840),(75,548888),(76,8322375767),(77,1139537160098857056),(78,67076048461901),(79,8523359638482714017832),(80,30831076779902308186267652),(81,7821982483390122090521),(82,1108003719927685270),(83,11073388584),(84,9961593115210722435078),(85,127008694263941),(86,170158797070188605132299327490936994332676),(87,4612163453320041848857),(88,12885426217),(89,262463237633904821090837110809),(91,17614238560736589261707130940143378449),(94,9076667382909312073768),(96,64986847011609844342243352),(97,62871706577752443885592712),(98,61578758774869),(99,414377898519330841),(101,1040432125545472040),(102,1040383196808011798),(103,1013427578130890780),(104,107763146588212),(106,9076667379610174193814),(107,1035951623716372582),(108,1581159),(109,2535563672762438456116796822372382),(110,68723033874452),(114,1013431976714739872),(115,37782510923150869070675997),(116,4021773051973716844550),(121,8523364153075309944852),(123,16980287575),(124,8523386671082104922152),(127,7121262957747646038032),(128,1393940870750392650775687191052802468295704600),(129,207993875794555023565875363844),(131,4132561606655657492524),(132,1135024766794563636),(133,7895683898440275214401),(134,138546787024920),(135,117107988783156),(137,277332120254960645426268094510),(138,91270472073256),(139,846760851511083048),(140,436884902009823257),(141,117108257234996),(142,76473044561229200228556821),(143,477434891244937247),(144,117108525670452),(145,571996308344716775659786207367),(146,103366374359080),(148,1108009217821393103),(149,4612145421877625937973),(150,8523364144829711179829),(153,76473081454778370610339865),(154,1002760751408522934170427637764),(155,698225990808504877984694632466),(156,16118633946587775355473361285605998617),(162,963854438668697652),(163,68723436593172),(164,47834259382294),(165,46733271146501),(166,122105418783585388707782694),(167,16913318012),(169,139102583947294),(170,1182079706148219573603441491174613131540545560),(172,8301994206005082398760),(174,1013410532009648168),(178,968374534258720808),(179,309518862548492140661449261076),(180,80273342496881),(182,14905532219789083598901),(183,1139537705760907317),(186,436896996973273113),(187,963886880704430134),(192,391843407506776071),(193,309517050119137546082376630348),(195,123709353992340),(199,3911146640624740147221),(200,35738154688537),(204,118208238657588),(205,117661971939383),(206,8214613602077204696530230297436181),(207,126458199507046),(208,14362001449),(209,1139534415212847257),(210,67077792981023),(211,32040113270980228684161049),(212,1884201),(214,8523364136588810420337),(215,20771459326489037799536723686439763988),(217,563003284164976669),(218,738659064540209212),(219,1842030525603495980),(220,118209782145156),(221,20605184110272963805990943480818696220),(222,68723839303727),(223,139103255052384),(224,8523364120095464931460),(225,309518561313305554164122075180),(226,262462633466165444101101944862),(227,47834460495901),(228,563006584579088469),(229,14430150749),(230,382841706414252057),(231,4612163453319907917855),(233,279806488991766922354946727961),(235,5839020087),(236,119860794851473),(237,27381252195),(239,15101280465),(240,106114751766568),(241,1139528367697166352),(245,76473081454778373495848985),(246,170159960956070443039190909235031575953433),(247,123159664394264),(248,134155922079877),(251,106114751782952),(252,20771459301727517779339259157986615317),(253,58035154658964850273067033),(257,106114751537192),(259,100615582687284),(262,8486322019207656554536),(266,116009483796532),(268,15089999660526313381934),(269,139103388934184),(270,100617059360808),(271,1013428124195692584),(272,13960249479),(273,127008022667411),(275,127006546518056),(277,1008906378532102169),(278,96218475716648),(279,292756517445337105),(280,6051022999119355945012),(282,127005338427432),(283,127004801294376),(285,1315075283132653572),(286,127005875298344),(287,1139533865390080096),(288,96768634191912),(289,1135030810283384872),(290,100616522227752),(291,96768164659240),(292,801735851965055028),(293,126458132217880),(294,995381286065635353),(295,563000535318700052),(297,30240126918697),(298,792724804889280552),(300,56628540227631),(301,7932991765036909256744),(302,10847144907794660253702),(303,2535533960387553430199602224922654),(304,2535603290772593776522254252195884),(305,17613609744134922034277388468646780950),(306,3911007016939650539545),(307,262463238002880242657853120534),(308,563003285842427935),(309,1139528367697264668),(311,127006882062376),(312,12013690932),(313,124257967702056),(314,9076622334266440745000),(315,8302003212649144778806),(316,1906761929699564155888179903250436),(317,2029380561430907093001),(319,1040445876286324871),(320,84122438541352),(323,917568),(324,127008022667304),(325,105563384610880),(326,463924093771784199),(327,1040435979809374248),(328,7121298996996938539048),(329,96768030212136),(331,122105677222655503660146720),(332,30831187460366751316115481),(334,170158133085022172039692012709245767393305),(335,686641072052556811702170613802540927220891091631211790361),(336,1806001728584532012),(337,20771337528032665341440065392437608468),(338,123159664861280),(339,14942245541958624911366),(341,12483674284),(343,35737819324461),(345,37782843009586240235675673),(347,2535578531065556520650690733203481),(349,1135041261684269252),(351,130303738839080),(352,68723168157741),(353,563017030140862524),(354,144296672407940112621933042039261132537860),(355,238718269719232517),(356,55011880739619910873260086),(357,1134975279509708825),(359,4612172460519162552345),(360,8523220017553651859496),(361,720662262310944808),(362,4612145421877625995317),(363,25692293347692855668432917),(366,37783064393050165384306713),(367,53330005188630),(368,3911007016939516305433),(369,2535563671251059721575589824790553),(370,3136185211349763145732),(372,11953909041263882174468),(373,1040379347040919577),(374,16040706191),(375,1581097),(377,35737282355232),(378,2804215871770080878596),(379,117653516066879),(380,68726389481519),(381,123709487784071),(382,508960089374433305),(383,118211795271732),(387,122407133819733020384477188),(388,53332153114644),(389,76170591596807562296205337),(390,3800466176180469571606),(391,959372834509135924),(392,9335065929424517562561),(393,2535578531971291479010751478612009),(396,139102651064477),(397,83568722632728),(399,12282388532),(400,12550823988),(401,96768029425673),(402,53332421566486),(403,8781690566680533975080),(404,212951378829076674853833261080),(405,15503909070),(411,123615801299356177861386248),(412,47833118138393),(413,103365100077108),(414,1098981675118133300),(415,1139537164662259740),(416,1098976176620339252),(417,563003285440004116),(418,131398149529631),(420,684615318920396824),(422,127008694263848),(423,35738087759892),(424,9445746393866840514580),(425,562985691240636457),(426,5704802357),(427,869281050014056581),(430,100615246479400),(432,51682885181459),(434,53332153114692),(435,15503909010),(437,67077793390671),(438,9798992004),(439,35226509494977461275411011746698346521),(440,869281048738799668),(441,130857386958888),(442,6510043167),(443,10323037385189039406528903849940698339921562222596),(444,689132665597231156),(445,4612176957519572533273),(448,16980435149),(449,73752813663472761250160660),(450,123709689479301),(451,4612122900030527283225),(452,563017579560869933),(454,8523386671080359903272),(456,117653515960344),(457,11812249640),(459,14610384314609596538926),(461,32038858784290777862602780),(463,307041168527758110209454997532),(464,130857387352104),(465,1008924524299468896),(466,14362140758),(467,508960089508675615),(468,9076807008792956420246),(469,3210026231940983791641),(470,126458870505568),(471,262471096758663081733174534164),(472,1108012517094359175),(473,524329),(474,8389271631),(475,1013427578131193941),(477,106113879121960),(478,8522958762590473715752),(480,1040449725718372535),(481,1108009218089869462),(484,563003285439995957),(485,1098981675722113076),(486,8032136294269481239043923753140290),(488,127006746771496),(490,2535563671553217339956758638018564),(492,563012082338471968),(495,97926570476016762896941060),(496,819690320177823768),(498,17613995112392062015314723181810671641),(499,562980193548083225),(501,105563317731383),(503,7181353025),(504,227806962269857431056342564888),(510,981902929958150280),(511,1139528367697559616),(512,139103053717710),(513,720660062146707588),(514,563017027187785773),(515,9298167925025503092800),(517,1139548159443697837),(520,9298167936027263213632),(521,9298194957618987671645),(522,2535581008456939921866618655162412),(523,1013427578131185728),(524,562979093835128857),(526,1108009217821343894),(527,139100905914420),(528,1040453574142902404),(529,106115691372716),(530,2007092),(532,1315075283132653581),(534,783716505653289012),(535,139102516387973),(537,106115556941876),(539,12819341489),(540,118210855846020),(541,1040449725718257800),(544,262474421747415900232230543385),(546,1468229558850871302),(547,76170812957706756037189673),(549,53332153065504),(553,2535563672762327766641307019608092),(554,563003285842649141),(555,9799016488),(556,20771337532985030035273861553694343174),(557,2150187977402275921291882105503784),(559,14227628085),(560,17613995097535270386615641046327132164),(561,1139527814250283140),(562,1040432125746798632),(563,123153691795543),(564,67704457881710974262820889),(567,144296838723723622877905582458428570394628),(568,563017030140936269),(569,123709353599109),(570,1035896090862026780),(572,60479649472543),(573,15053020595190753755202),(574,959382182505422900),(575,936857587298902149),(576,34156250072199343877750792),(577,1153060604707446836),(578,117655261069376),(579,126451354222656),(580,62128715882575),(581,124807187562548),(582,8523350634032104128552),(584,123709487448148),(585,459414445488513064),(587,504463086280081412),(589,6107619350),(590,2364032816288434307298296295349949439265718297),(594,1139516820879081524),(613,1139528367697477686),(618,138552828133500),(621,15101288661),(622,277330608654923736974124138512),(644,1010196855158174857030407831584),(649,436884901539864605),(654,1098999269652930707),(661,563003284097769503),(663,122060220711062),(668,954848892909838389),(669,68725987008559),(672,14757823148216879308818),(673,1139537709519003701),(677,51682885427219),(678,5608481308422950846488),(682,292764215905853460),(694,15435956265),(698,30830818381368988665061396),(733,15167692852),(736,16912449639),(747,14647097636781151133702),(756,117109934825524),(762,15089733919008555704326),(764,56631359135831),(783,423386198426509337),(786,563001636575420442),(794,2150173131189928875084353894891550),(795,138554371571884),(800,67077122302031),(802,129757875970212),(805,16040706222),(821,50583239565331),(840,7382458423),(842,139101174472756),(850,68727664648261),(865,15436611648),(876,1751936540138848260),(879,1787965337157812228),(882,1823994134176776196),(883,3318039),(889,35737819324438),(890,3318031),(893,382828510462550021),(898,3252503),(901,3350807),(905,3318043),(907,3318049),(909,3219749),(910,3252517),(914,3252519),(917,1769972931565568044),(919,1783483730447679532),(921,1819512527466643500),(932,123314344747336099095494722),(935,3318085),(936,843806),(937,3252551),(938,3318087),(941,14942340130748496445506),(942,14610298737421724516418),(943,14647120165776485146642),(950,3252585),(951,3318109),(954,8389255239),(958,16979460183),(961,562979092895604761),(991,33539064520742),(997,391843405828882440),(1020,1008928926104912016),(1057,122060220457095),(1059,5838921759),(1062,9335061429123893952540),(1063,127008694296791),(1065,959381083127947397),(1077,3763487110841554223108),(1089,15033229408),(1109,382841706145816605),(1121,4058720596511609569328),(1126,1040384846075510839),(1145,391843405828792327),(1149,720662262310944901),(1152,391848905400557593),(1154,15436529718),(1156,8389378110),(1158,51682885672982),(1162,382838957366747161),(1165,68725986746399),(1166,391843406298685460),(1168,68727060881470),(1171,51682885394454),(1174,563003285574426644),(1176,15436283928),(1187,60478978252825),(1189,53331682910233),(1191,8389509214),(1193,53330005188633),(1195,8389509182),(1199,869283249036443676),(1200,3579060193705750372372),(1204,30240126828564),(1206,35737819283488),(1208,262470492037476332793191841836),(1209,423386197420032007),(1216,1040449725516660871),(1221,13758939272),(1223,53332488216601),(1224,1022438075987951764),(1228,247727118711201797),(1230,127008761110663),(1244,1139514613868953628),(1252,32989040254996),(1253,563017030140600349),(1256,8389361724),(1258,8389492796),(1260,35737819299878),(1262,15168348324),(1263,53332153090118),(1264,116554071703607),(1269,1135041261684228292),(1273,3911115110478942609412),(1276,34088551882790),(1279,8389492828),(1280,35737819324454),(1283,13960323208),(1288,436871705521209361),(1290,1884190),(1304,382835108740366361),(1312,53332153114694),(1315,53332622811168),(1316,247720521641435143),(1320,30240126844950),(1338,563017031214342189),(1341,562985690770677785),(1343,68725181423645),(1350,35737684926493),(1352,562996688168656916),(1357,14905446628855839596585),(1358,118210789040275),(1362,119989023840504593755922457),(1363,14647012062339038109700),(1366,68725315657759),(1382,1035945576267300947),(1391,14430150804),(1404,68725315739679),(1405,14295908500),(1410,563003285440045109),(1413,68725315715103),(1421,436895897662758937),(1423,123314603042287727034376258),(1428,34088551653395),(1432,53332421550112),(1433,436899197338517535),(1445,3691388975),(1448,963887429252333654),(1450,15033098307),(1452,6510272579),(1456,8187682863),(1460,9298127387684947132540),(1467,876638),(1468,6308716599),(1473,67076719501344),(1478,127008023158934),(1490,12684599388),(1492,118211594346631),(1499,14942340134597927993410),(1500,14610298741271156064322),(1508,127008492937366),(1514,52232909922324),(1516,16040706225),(1521,30240126787609),(1526,2535563671855448907461402873487413),(1529,563017030878896181),(1536,1139534415078768788),(1542,309519165997544756919495245870),(1546,14765695124),(1549,14765711573),(1563,118211258417287),(1565,15503892644),(1571,436878302859436054),(1573,436884899660742676),(1576,15839436964),(1577,13503521126143398363185),(1578,15973802199),(1586,563017029805056045),(1591,15436873824),(1594,436900846605951005),(1605,1787953244006555652),(1611,563003285574262839),(1614,563012082741289047),(1615,68726859505751),(1617,391847256133115929),(1619,47834258989081),(1622,3468379737510098706453),(1623,563003285440184340),(1635,436884901674221593),(1647,35737349382169),(1663,68723436593188),(1672,105007723020320),(1679,436896996973273119),(1683,391835709247488007),(1687,68725315878991),(1697,105561505751093),(1703,7181320242),(1704,16912310364),(1705,292763115857453076),(1726,391858251249393671),(1731,6715299436706505596949),(1750,391842306719981593),(1754,12214255657),(1765,508942495712141344),(1776,15089819494548301324294),(1777,67077793103919),(1780,14905532223640260059189),(1784,88253540411941717050294276),(1794,436896998315450393),(1801,3579060210200840708116),(1810,8264843975289668870229),(1833,436871705521192977),(1842,10200883224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2604628 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x4744b4827d0165 0x1be1a3800711e2 0x4b203bc3b30019 0x340378077089a) (w 0x20540e5898e80df 0x234c0e9881480ef 0x121c00588e900ee 0x1484022800d114e)) (q (w 0xf7a059c06f117a 0x1440ab83070192 0x5fc46986e70e9e 0x1dc015807302f2) (w 0xb8423a8201023e 0x3445e811d0166 0x1ce290806f008a 0x76203bc84d0a29))) (q (q (w 0x11e439740b389ce 0x2a9452384dd096e 0x252c2d58b3303a6 0x394c40481e906ea) (w 0x11417788a101ea 0xc4205ac45f0a42 0x224436883510702 0x7c205fc0f5110e)) (q (w 0x11c1b6843508fe 0xcac4ce84c30992 0x11342f2867f18aa 0x4cc05a8011017e) (w 0x2d610081ea808f 0x224417083c100ed 0x9434080b51172 0x1de290804509fa)))) (q (q (q (w 0x203c66f830111b1 0x79c17983e4816b 0x2d4309881b017f 0x117c2908045069e) (w 0x3d405a40d380ee 0x11c03b80d3016b 0x11e037800d00e6 0xecc6a980770169)) (q (w 0x11c037800d00e6 0x1ee42678852808f 0x23bc40e8a111296 0x2e34012813116d2) (w 0x1be165889b089a 0x11c45782ef0019 0x354c05f881c80e7 0x236c07a8073039a))) (q (q (w 0x232c47e88f700de 0xa4023c00d008e 0x150c30984848053 0x1be0068047033e) (w 0x22d4039c8e10215 0x8bc03d87b080ef 0x1634340851d06da 0x238417087f308e6)) (q (w 0x774091407b916a 0x30040c3801d0036 0x13c03d80df01c6 0x1a04239851d06da) (w 0x238417087f30b1a 0x2fc408401b916a 0x233c07a81cd1aa6 0x1bc03b88dd0036))))) (q (q (q (q (w 0x22d40068029111e 0x11c0cf854311c2 0x7630988fe8037 0x1f2a006c01b001a) (w 0x6e0a18a5104f6 0x306a014c60d050d 0x18340064047849a 0x294200404f850e)) (q (w 0x13f46238c1b0262 0x264022406f8d1e 0xfdc1bf846e80ef 0xfbc1e986f3055e) (w 0x1ee4cc8347000e 0x11a052c5210402 0x118a05ac2e10632 0x1bc5d48047085e))) (q (q (w 0x1dc27e80b5000e 0x11e006804f014a 0x11c22f811f06dd 0x13c05280770a42) (w 0x5d403d4047801a 0x3dc1d2406f8402 0x117c09c88ce80f7 0x112c2fc81ba814b)) (q (w 0x47c052805b0b46 0x80403d845f05c2 0x11c006804f00de 0x13c006806f00ee) (w 0x13e04c88e0808f 0x11e02386110019 0x3d41728df11461 0xc1c06482e880df)))) (q (q (q (w 0x1c6438f86d90e9e 0x31ba037c0f500de 0x183402385f70922 0x1440374099801a) (w 0x3d40bc817f0062 0x1440f3881a80a3 0x3430680290132 0x1bc3be88e480df)) (q (w 0x22c2037c00d0c1a 0xd5445c88b5004a 0x1844037408d811a 0x11e0068047011a) (w 0x3602385c10019 0x2b4553805314a1 0x27241cb8147058a 0x2d445c68814808f))) (q (q (w 0x205c02382c70262 0x5c18a80dd0926 0x25a4119800d0d26 0x185c16788d480df) (w 0x1db424e8614811b 0x5c037808d072e 0x37424986931392 0x3cc408406f801a)) (q (w 0x266037808d902a 0x27cc24b85a70911 0x13cc28886a50072 0x32bc2b082cf06f6) (w 0x1bc0228099101e 0xe6006869301ba 0x1b4c207837d0539 0x1ec410185c30d46)))))) (q (q (q (q (q (w 0x15c1e3806d1146 0x2944029817d03ba 0x205c1628adf027e 0x1a4c00b83870582) (w 0xe406f80f501e2 0xe407a880f001a 0x10ec04581b880af 0x20544088807171a)) (q (w 0x3d402b880f00db 0x9a44b840398072 0x6940228a7507b2 0xb740f48375074e) (w 0x1a4c249803917c6 0x51c1514039801a 0x1d746458cfe80af 0x29d41b581ed038a))) (q (q (w 0x3c4349847116b2 0x14ec2d1890900ae 0x112a037c5c308ce 0x22e2d18775195a) (w 0x22c0898455053d 0x2424238805700de 0xa642d1853b193e 0xe45ac8467015e)) (q (w 0xe600686930b86 0x350c1598b590925 0xe6006803907da 0x80c04880b30185) (w 0xe6014803880df 0x350c295880b0565 0x3401c809987da 0xe5c2ab89d08073)))) (q (q (q (w 0x3c42fa86df08f6 0x2424238844100ae 0x168c15980af06c2 0x2d6432084670a76) (w 0x2962e18693051a 0x3192056c927058d 0x5c02340af8712 0x2ce06e8693008f)) (q (w 0x3743498999008d 0x234028880e808f 0x11e0068493008e 0x12c432583271029) (w 0x253c02b8635059a 0x1934314855d12ae 0xe641f389d513a2 0x12044ff408d8926))) (q (q (w 0x11dc29e894f0152 0x8144fc875f0a82 0x1c5c392825d0cba 0xbc01981db0dea) (w 0x1cbc15080030002 0x5c05981b70e66 0x374349831512d2 0x141c0368033828e)) (q (w 0xe4023808d0926 0xcac408406d801a 0x14445f684b1102a 0x272405980370066) (w 0xdea019c08d0926 0xed432a80b90852 0x253c16d8bd50b72 0x2d8431f8de3040a))))) (q (q (q (q (w 0x1c6c39587810e2a 0x55c381870b0e0a 0xc000803102f6 0x60a380dd0d26) (w 0x12c4166864b064d 0x255c4a7863500ae 0x3742ad84150ad6 0xe40a8493028e)) (q (w 0x31c288862905e9 0x203c000800313fe 0x374046806d0066 0xa1c0238039001a) (w 0xe03c88108003 0x407a80391026 0xa3c0bb40018052 0x5ec0988c5111a6))) (q (q (w 0xf1c38e823b005e 0x8cc34982610eba 0x191422f402f8c4e 0x189c697802f117a) (w 0x275432d82330ae2 0xe6420c878313a2 0x51c2ba82e30a42 0x3e2017c00901ba)) (q (w 0x205440387df0b0e 0x2440785750063 0x392017c813005e 0x5f44ff81dd0aa6) (w 0x16642d98053181a 0x28424d8a51058a 0x50c00b83db0336 0x29d429081d71946)))) (q (q (q (w 0xc440740338d26 0x3c407a88130066 0xe4000802f01da 0x2282000c287001a) (w 0xa4000402f80ea 0x11341374001902e 0xc647488dd1122 0x1232019c09f11bd)) (q (w 0xde01288d3089a 0xde01b80331145 0x213c048806f07f9 0x11e44987e90f52) (w 0x24414882410845 0x14e3fb87b50406 0x11341c28a9d0359 0xcc0238053109e))) (q (q (w 0xcc13b88a28067 0x29fc02881dd03ca 0x345f18031006e 0xa1c24980010072) (w 0x2bec0bb40298052 0xce06580528063 0xc401983a1114d 0x15406f817d03ca)) (q (w 0x1ccc372844300b2 0x187c0568639080a 0x13e41ee83e316ee 0x251c32d84ef0836) (w 0x329c58585b5108e 0x36b409e85210d26 0xe400680010052 0x148c0a084448003))))))) (q (q (q (q (q (q (w 0x11dc2d684f70936 0x3d40a584608053 0x1d543b780290ae6 0x37a453a83ab0c52) (w 0x1a4c0de89d113aa 0x18341f68d43071e 0x27442a98c148063 0x203c019c0df071e)) (q (w 0x15ca01bc00915f2 0x6dc3ab87790052 0x2401b834f01ba 0x12640de83ed1a86) (w 0x11e1c789d113aa 0x14645c8af908d1 0x8cc0bf806b05a1 0x7cc0fd82f1117a))) (q (q (w 0x3b453d82e10f06 0x240402880470356 0xe400083ed1a86 0x3740834047801a) (w 0x275424c82f9069e 0x204a028c38f13a2 0xc457c8051006e 0x340008039008e)) (q (w 0xde1c781908063 0xc407a80038006 0x204a023c00d0002 0xe40068047006e) (w 0x6f423040478002 0x24540a580dd008a 0x11c0188003071e 0x204a001c00d0002)))) (q (q (q (w 0xe3c01c80030322 0x682000c00d0002 0x59a001c001004a 0x15ac06e81bd0c26) (w 0xc61c780f5049e 0xc60188037101d 0xeca01bc03b1145 0xc00680010062)) (q (w 0x64404c88128007 0x43098287071e 0x1162001c003001a 0x3740b34031871e) (w 0x2fcc0de84990066 0x1a4c143838f13a2 0x37401840338c26 0x34bc22940319a4e))) (q (q (w 0xc4c0b9865b0936 0xc40ce81f90056 0x2fcc0de82e10932 0x1a4c017838f13a2) (w 0x2446a845f0b86 0x400680330c26 0x2940d7402b8006 0x6c01888130a76)) (q (w 0x1d4c014401b88ce 0x22c23883cd0226 0x14ec64f85a3014a 0x119c00d88ed0d26) (w 0x6c19c82868037 0xc0158b550c26 0x1892000c001001a 0x30343888bb70326))))) (q (q (q (q (w 0x19ac15086290e66 0xb044ff801706d6 0x25c34985610792 0x1f42001c0010fae) (w 0x44988001069a 0x113413787c6801b 0x315200dc0010fa2 0x343e9801b068a)) (q (w 0x24c400087d10f7a 0x72402d400d8002 0x8841c6803c8037 0x1a144f581df0b06) (w 0x3dc2f2843109b6 0x40068521010a 0xa600087d31262 0x1eec1c6808104fd))) (q (q (w 0xaec31384ab0096 0x10c434285eb13d6 0x435180290bca 0xc2328d868057) (w 0x1f3c49681c7039e 0x1f6c3eb80970056 0xe00680290002 0xa40018c9d0fa9)) (q (w 0xe000800d0fb6 0xc014c05b0691 0x4a2001c001001a 0x1a2c19583670a0a) (w 0xc0008e64801b 0x1f5c08f87bc8003 0x24c5ec800e8007 0xe84137800f898e)))) (q (q (q (w 0x281a015c001047a 0x24c1e1841d03be 0x237c0b0868f005f 0xae000802b11d2) (w 0x40b880970255 0xc445584748063 0x112426f846c8063 0xdcc17680688067)) (q (w 0x624082836d08a2 0x1bcc128813111f6 0xcc00080931402 0xdc45587f30416) (w 0x223c01f8093119e 0xce000802b054a 0x57c140835706d9 0xca01cc2d302b6))) (q (q (w 0x224a019c0010512 0xfc469802b0062 0x100a015c0330002 0x1b0c0d182170486) (w 0x237c04982fb0056 0xae000803311d2 0x5c404b82f705a9 0xe400040318002)) (q (w 0xe601f80008067 0x123411e800f0741 0x1352007c00102ee 0x25c1e9816f05aa) (w 0x2401c800f02e2 0xac2908001009a 0xf6556880e8077 0xe4007803b0022)))))) (q (q (q (q (q (w 0x402680090a42 0x2be440a400f8056 0xac290800f033e 0x224c55688148023) (w 0x67c00888a702b2 0x1484026800f01ae 0x402007c0010056 0x347c000817101ce)) (q (w 0x840074011801e 0x5c44b982788043 0xcc419780350002 0x1b4c2064035862a) (w 0xd44af83c706fa 0x168c2e180e71212 0xca01dc001108e 0x2740c140338412))) (q (q (w 0x228445184f1018a 0x5c404b86930256 0x21aa023cd430002 0xc243358d7d01fa) (w 0x104445184f11482 0x1a4c095836b1142 0x5c404b86a3008e 0x230a023c5c30002)) (q (w 0x95422d82f105b2 0x4c1f88233069e 0x233412888cf0652 0x841e982af13b2) (w 0x11c26a804f07fe 0x3c00081710126 0xa2418a80390bee 0x3f41ea40138002)))) (q (q (q (w 0x3340a883090ac2 0x4c23385a30076 0x1a4c00b82c10d46 0x20442fb800f0b86) (w 0x5e2fb800f1236 0x5c01c805b13c1 0x8cc11b81148043 0x37c082833302d2)) (q (w 0x1d418a818511f6 0x11e00980010126 0xe400b815309a9 0x8cc1dd81e28097) (w 0x3ec2b1833300ca 0x17dc0078075062a 0x233c00b84d50026 0xb7a010c0390042))) (q (q (w 0x824023804b0262 0x5c26a802104d6 0xe42fb800f0002 0x4e00082890026) (w 0x32c4438b051119 0x3c2d180390026 0xc445140178bee 0x54a00bc5f7002e)) (q (w 0x1dc1ff8021823e 0x5c404b801709aa 0x17dc00780130002 0xb5c48640178072) (w 0x5c404b81cf0612 0x1354018c5a30002 0x132c4468a41112a 0x17dc0078227008f))))) (q (q (q (q (w 0x27c00b80130072 0x41448013002e 0x229c47880108027 0x4da008c01311ee) (w 0x19040e1825f0e26 0x152c01a8b7902da 0x25c0088aad0582 0x1b3464f800102e2)) (q (w 0x229a008c5a30d26 0x5c404b88930256 0x4444640178002 0x350c23880170036) (w 0xe400985a31396 0xf2008c6930d46 0xa940bb80178012 0x401c80110037))) (q (q (w 0x16c30688d88023 0xe40098011033e 0x142c07489fe8023 0x2b34209892d1afa) (w 0xe4009889311a6 0x72401d40358d46 0x223201dc5a30d46 0x168c01a803b0392)) (q (w 0x400d80110072 0x211c0a940118072 0xe400884d50106 0x234c0188a408023) (w 0x2282018c8f10037 0x203a01ac5a30392 0xd41c7852b0586 0xd1c01c80130062)))) (q (q (q (w 0x203a018c6930022 0x2420b803595f2 0x401c8031054a 0x5c404b80208063) (w 0x13541ff804f0002 0x54a010c0390062 0x6fc0ae80cf151a 0xc426a83ff0042)) (q (w 0x8600080110072 0x4c478801b001d 0x36400883470072 0x3640cf400f8042) (w 0x3e0098021001e 0x237a008c1cf1021 0x3e009800f074a 0x5c404b83ef023d))) (q (q (w 0x6e00785210002 0x203c12c83ef02a9 0xc5400081710072 0x3c290801b07a6) (w 0x6e009801b102a 0x1484010c8830055 0x87c0004031801e 0x183401887fb001e)) (q (w 0x6c00785210056 0x1d440154031951a 0x6c018800f0a42 0xc608f88068037) (w 0x1b0c009801b1209 0xcc000401b8026 0x31d44694033801e 0x16ac06c87f70072)))))))) (q (q (q (q (q (q (q (w 0x4c50a80330026 0x36401540338036 0x6c019800f0a42 0x25c08f87ea8037) (w 0x96a015c00102e2 0x41408880c10872 0x24c0c5834702e2 0x6c007800102c2)) (q (w 0xac28986c28067 0x14841a380450026 0x285400d800f0066 0x3c29080210026) (w 0x40b0802e8027 0x4c007801b0d1e 0x3540f082408027 0x1a3c0498275043a))) (q (q (w 0x3c000801b02c2 0x1fc000400f8026 0x2054478811e8027 0x1a2c010c8e90037) (w 0x14bc23684c10752 0x18440b88097089e 0x4c000815f001e 0x13f44c0824a8057)) (q (w 0x57c007861102e2 0x82c015402f8002 0x6340c5802f0a72 0xbe000815f0026) (w 0xce0078611088d 0x40b880970041 0xee21a846a8043 0x3c3088021089a)))) (q (q (q (w 0x184c05588f4807b 0xdb401e800f0c22 0xbc000818b02b6 0xdb41118020808b) (w 0x3c30880010112 0xcc455833e8097 0xdb4111889311a6 0x184400080250112)) (q (w 0x114017804b001e 0x224111836c808b 0x8401e81c0809b 0x3c01786110096) (w 0x2ac0e0403d8002 0x26c2aa87f6809f 0x3c30888930066 0x13e026804e8067))) (q (q (w 0x401e85c30066 0xbe02280df005e 0x8600786110041 0x2f2423684c10751) (w 0xac0258021089a 0x4e0098c368043 0x1074009804f11e9 0x1a3c00786110c26)) (q (w 0x1a3c010800102c2 0x4e017800102c2 0x4e00980b1001d 0x10841d484c918a9) (w 0x1134345801502be 0xdb4026803a802b 0x56111844d002a 0x4e00982ef001d))))) (q (q (q (q (w 0x1df4010c00f0342 0xe426a800f0c26 0x44467402b8026 0x40b8809711c2) (w 0xbe00980390023 0x1439785d7101d 0xc540c0854b16f2 0x2ab416082530b46)) (q (w 0x5c404b8467008e 0xe400785c30002 0x16015802f0026 0x5dc1a98017006d) (w 0x40158005054a 0x1601c800f0026 0x5e26a86130ef9 0x4c01c80110055))) (q (q (w 0x112c0e8880e8023 0x277c29484f70226 0x11c431c8601087e 0x327c2f2868d1212) (w 0x234c34985a30a76 0x184c0008171012e 0x3c01580050c22 0x27fa002c0110072)) (q (w 0xd9405780fd092e 0x4400285610612 0x16015800f0c26 0x105c01080090069) (w 0xac00282a500ea 0xe400786130002 0xd9c0a740018026 0x44738adf021e)))) (q (q (q (w 0xf4c1318118800b 0x3e1008143198e 0x3c0418023029d 0xfc3ee88fd1196) (w 0x4600080050a42 0x44477802511cd 0x183461d819e8023 0x29c008852111fe)) (q (w 0x422008c01d0002 0x1400888af0a42 0x20423540058002 0x421882ff089e) (w 0x4e0fb82aa8023 0x44053807b16a1 0x76000800501ee 0xbfc34585e50761))) (q (q (w 0x184c30888f50862 0x72010c01d0002 0x1407b80210342 0x760008390800b) (w 0x325c14540218022 0x1f22012c0050a0e 0x840028025192e 0x954031818a804b)) (q (w 0x10f415e836d00fa 0x23c23e8321078a 0xcec10a83410082 0x1435184250236) (w 0x1f52015c001014e 0xf4c3ed89211876 0x940f7802b0f92 0x8429080a7000a)))))) (q (q (q (q (q (w 0x122c2f640258002 0x400f831a8057 0xce0008060805f 0x86010802f0049) (w 0x86010803f1cc9 0x2d42012c01111c9 0x94053860d0022 0x43c1a040118002)) (q (w 0x4187402584e2 0x1c18682b6805f 0x119c4768143068e 0xd60088021000a) (w 0x14243ad8219052d 0xc7427c8d4f0292 0x5f401688f30206 0x6cc6258dcb07b2))) (q (q (w 0xc941a380070402 0x18da016c0010286 0x48412489910b22 0x433c80050d46) (w 0x29c61d86c28073 0x42838005005a 0x37c0ff891c805b 0x10c41dd80d10f3a)) (q (w 0xbe00080a7005e 0x354407088f306ed 0xbf44b080eb02fa 0x1c35181f50ad2) (w 0xee0008143068e 0x1401d802f0059 0xd401080110a0e 0x29c61d8c6e8023)))) (q (q (q (w 0x4601980110002 0xfaa012c0010049 0x841f681710c26 0x4600883b30022) (w 0x15a4443806501fd 0x277401c87e90366 0x142188c511132 0x224400080a7000e)) (q (w 0xcc0088db50022 0x45421b805c800b 0xdb4008c245048e 0x29c09280250bd2) (w 0x6a4000831f084a 0x1600080050046 0x6d4010c23113fd 0xdb4043820c804b))) (q (q (w 0xbe05d87f8805b 0x8b420f83cb0555 0x1f414981150906 0x8d420f40338002) (w 0xb40438117022a 0x4047803306da 0x11b44c5802e8067 0xa4c08a80671086)) (q (w 0xa240498199005a 0x40538425011e 0x960008024805f 0xc2e1802f0039) (w 0x184400d4035800e 0xd400385c3002a 0x6c00380728037 0x6c00380028037))))) (q (q (q (q (w 0x104401082c28007 0x1a4c2e180051142 0x5143e8401b8002 0x170c01740218002) (w 0x8400f88ad0c26 0x1ef2010c0010006 0xbe000810d1236 0xdb4155822d0229)) (q (w 0xc8410d85bb08ae 0x1a5419e848b04e2 0x40538425005e 0xc3e483e1005f) (w 0x1f6c30980010042 0x325c16440038042 0xcc26a40218b46 0x29c2908005084a))) (q (q (w 0x8d408a40358002 0x840498905085a 0x40538035192e 0x1464b80168043) (w 0x1b5c0108db50a42 0x5e1f680030b86 0x5c3e38c970051 0xafc01540178006)) (q (w 0x29c1498425057a 0x29c00d40218002 0x228402d852107fe 0x6e0008005003e) (w 0x27fc45384270091 0x109400d86110a16 0x2284203805b09e2 0x148400f83ff0b86)))) (q (q (q (w 0xba00dc001000a 0x6c3e487db0c26 0x400b83e10006 0x381446a800e8007) (w 0x22540c78e12801f 0x3e003800f111a 0x1a4412b8b8318a5 0xfdc54d814d06d2)) (q (w 0x8041e983ef12da 0x225401840178f26 0x144a9880e8037 0x1c431d83048053) (w 0x1b7c39b833704ba 0x2ee45db87490e4a 0x2de434887bf1706 0x15842af839f06d2))) (q (q (w 0xc12015c0010562 0x37841538b1f0e6e 0x173c2d383af016e 0xac409f802b0b96) (w 0xfdc59481a71696 0xfbc4b68b3104ce 0xae014820107a6 0x8044b68301002d)) (q (w 0xac52486fb026a 0x3c00d82010052 0x3e0018005000e 0xcec24580df0705) (w 0x5e0008425014e 0x255a00dc0290005 0x27fc315839b0c9a 0x22bc45681a713a2))))))) (q (q (q (q (q (q (w 0x42e188a9080e 0x10cc00b881c8053 0xdf400b402b8002 0xac18586930586) (w 0x6c01485c312a6 0x5e0038003001e 0x5e00b800f0765 0xa600080a700bd)) (q (w 0x7dc014839306d9 0x9c4190840b0556 0x26e4404833d0cea 0x29c21285530ac6) (w 0x109c13940298002 0xcec24580df0a22 0x254c01488090d2a 0x5c1d98001014e))) (q (q (w 0x5e001800f0036 0xc8414980210025 0x10cc1b8833d0102 0x4e00080a7084a) (w 0x2c6c21383d11209 0xc44c80130fd2 0x5c446800f110e 0x22643098001000a)) (q (w 0x1446c4003802e 0x5e000833c801f 0x9c200dc0010675 0x421240218002) (w 0xae000831e8053 0x107a017c0010d29 0x424540318002 0xe600084a4806b)))) (q (q (q (w 0x153201dc001040d 0x42dd403d8002 0x8e0008022807f 0xde2020c0010219) (w 0x405340458002 0x7e000801e808f 0x9a024c0010129 0x404740278002)) (q (w 0x13600081248097 0x592027c00106b9 0x405e40518002 0x600083bc80a7) (w 0xa402582fb0059 0x23b42fb802d808e 0x3c004801d0006 0x18443ed800311da))) (q (q (w 0x1f4c00a81ee80ab 0x5602a800311d2 0x23d4004800d11c9 0x560078055002a) (w 0x186413280db0049 0x1c00280a312ae 0xfaa02ac3d30006 0xa1c00a83ed02e2)) (q (w 0x1b5c01940159132 0xce00f8029008e 0xcc00186110745 0xce00187d30082) (w 0x255c474863918a9 0x22941e980331242 0xc00a87d3003e 0xce001822b003f))))) (q (q (q (q (w 0x14009803f024d 0xd400d80170042 0x11c01988a5005e 0x5c400180150052) (w 0x184c00a4017803e 0xc47780170037 0x4c7128024802f 0x144688055114a)) (q (w 0x5c00f85210006 0x5e00d8047002a 0xbac3fa80131149 0x23441d680010ade) (w 0x8fc26a81ef11ba 0xc00a8005002e 0x24c2000c0150c26 0x40068001005a))) (q (q (w 0x5e409d8814802f 0x11d446980ef03e6 0x183400a401f8c1a 0x229c00588f68043) (w 0xc002801f0042 0x2e00b8001002a 0x4c3fb856f0049 0x15401088a711a6)) (q (w 0x148400a80050016 0x40068017008e 0x140cd400b8036 0x7413288108027) (w 0x4c00488e1006e 0x2c0008007000a 0x224400689048003 0x140bb80010006)))) (q (q (q (w 0x112000c0010006 0x11c00287cf0022 0xe000804f009a 0x16c00e868f0031) (w 0x104018821d0006 0x402680470056 0x4c4688835a800f 0x1341be802b02f2)) (q (w 0x4013804f01be 0x1c000868f0013 0x1e007805b11ca 0xa401d804b06d9) (w 0x132005c001008e 0xf42b78001174a 0x402780510016 0xf2006c0070006))) (q (q (w 0x13c4008800b1522 0x11c001800d003a 0x402780df009a 0xc8c0bf4003800e) (w 0xdf402383fb05e2 0x9c02780df009a 0xe14380030002 0x2c34780090091)) (q (w 0xa003c00100a2 0x401188d30c1a 0x16c0214009800a 0x1c00080030046) (w 0xd0c1d6400b8012 0x37c026837d0046 0x2c0018001009e 0x183406b400b8012)))))) (q (q (w 0x40018023000a 0x1b0a003c00b000e 0x134011868f00a6 0xffa005c0070002) (w 0x11c00080050072 0x23a2006c00b000e 0x8c021860d125a 0xc000804f01be)) (q (w 0x14005800d09aa 0xedc20b40038012 0x2c00380050006 0x8c2b640038012) (w 0xa000c0030002 0x10c26 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h52 h58 h59 h60 h63 h64 h79 h92 h100 h108 h114 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2604628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3962 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,Z796,Z1641,(R Z2641 u116 116)⟩,⟨⟨(R u100 Z177 100),Z4044,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1001,(R u101 Z1891 101),(R u121 Z2978 121)⟩,⟨Z481,Z1200,(R u121 Z2100 121),Z3422⟩,⟨Z592,Z1503,Z2361,Z3757⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3982,(R u65 Z27 65),(R u65 Z27 65)⟩,Z830,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z296 u69 69),Z4068,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),(R Z3155 u127 127)⟩,⟨Z504,(R u121 Z1268 121),Z2170,Z3498⟩,⟨(R (R Z665 u69 69) u79 79),Z1527,Z2387,Z3898⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4000,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u114 Z922 114),Z1782,(R u63 Z2823 63)⟩,⟨⟨Z404,Z4091,Z404,Z404⟩,(R u85 Z1107 85),(R u101 Z1986 101),Z3208⟩,⟨Z521,(R Z1338 u92 92),(R u37 Z2287 37),Z3606⟩,⟨Z708,Z1547,(R (R Z2434 u79 79) u127 127),Z3921⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4023,(R u65 Z118 65),(R u65 Z118 65)⟩,Z968,(R u100 Z1851 100),(R u121 Z2931 121)⟩,⟨⟨Z460,Z4127,Z460,Z460⟩,(R u85 Z1157 85),(R u100 Z2044 100),Z3322⟩,⟨Z548,Z1393,Z2341,Z3668⟩,⟨Z780,(R u63 Z1572 63),(R Z2487 u108 108),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3966 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,Z815,(R Z1653 u92 92),(R Z2645 u116 116)⟩,⟨⟨(R u100 Z182 100),Z4051,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z1036 u92 92),(R u101 Z1901 101),(R u121 Z2982 121)⟩,⟨Z489,Z1216,Z2135,Z3428⟩,⟨(R (R Z614 u92 92) u108 108),Z1510,Z2369,Z3810⟩⟩,⟨⟨⟨Z35,Z3986,Z35,Z35⟩,(R u21 (R u1 Z849 1) 21),Z1730,Z2767⟩,⟨⟨(R Z326 u5 5),Z4073,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1066 85),(R u101 Z1938 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z508,(R u121 Z1280 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3506⟩,⟨(R (R Z670 u69 69) u79 79),Z1533,Z2391,Z3902⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4006,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u114 Z927 114),(R u100 Z1797 100),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨(R u1 Z421 1),(R Z4096 u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1112 85),(R u101 Z1998 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z528,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2313 101),Z3613⟩,⟨Z719,Z1554,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3925⟩⟩,⟨⟨⟨Z139,Z4028,Z139,Z139⟩,Z972,(R (R u100 Z1867 100) u116 116),(R u121 Z2935 121)⟩,⟨⟨Z469,Z4134,Z469,Z469⟩,(R u85 Z1169 85),Z2052,Z3327⟩,⟨(R Z560 u79 79),(R u21 Z1456 21),Z2345,Z3694⟩,⟨Z784,Z1584,(R u114 Z2586 114),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3971 u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,Z819,(R Z1657 u92 92),(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨(R u100 Z186 100),Z4056,(R u100 Z186 100),(R u100 Z186 100)⟩,(R (R Z1040 u92 92) u116 116),(R u37 Z1907 37),Z3105⟩,⟨Z496,(R Z1231 u120 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3446⟩,⟨Z618,Z1515,Z2373,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R u65 Z875 65) 85),(R u114 (R u100 Z1752 100) 114),(R u114 Z2797 114)⟩,⟨⟨Z359,Z4081,Z359,Z359⟩,(R u21 Z1078 21),Z1958,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z512,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2219 u108 108),Z3522⟩,⟨Z687,Z1539,(R u63 Z2398 63),Z3908⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4010 u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,Z936,(R u100 Z1801 100),Z2863⟩,⟨⟨(R u65 Z441 65),Z4115,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1131 21),Z2019,Z3306⟩,⟨Z532,Z1379,Z2325,Z3641⟩,⟨Z730,Z1559,Z2465,Z3930⟩⟩,⟨⟨⟨Z152,Z4034,Z152,Z152⟩,Z983,(R u37 Z1874 37),(R u121 Z2939 121)⟩,⟨⟨Z473,Z4148,Z473,Z473⟩,Z1182,(R u57 Z2067 57),Z3375⟩,⟨Z565,(R u85 Z1482 85),Z2349,Z3742⟩,⟨Z788,Z1609,(R (R u114 Z2591 114) u116 116),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3976 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,Z823,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z284,(R Z4061 u120 120),Z284,Z284⟩,(R u21 Z1046 21),(R u37 Z1913 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z500,(R u57 Z1245 57),(R Z2166 u108 108),Z3488⟩,⟨(R Z643 u5 5),Z1519,Z2382,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3996,(R u1 Z45 1),(R u1 Z45 1)⟩,Z900,Z1756,Z2806⟩,⟨⟨(R Z376 u136 136),Z4085,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1085 21),(R u37 Z1969 37),Z3204⟩,⟨Z517,Z1334,Z2276,Z3598⟩,⟨Z698,Z1543,Z2404,Z3916⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4018,(R u1 Z103 1),(R u1 Z103 1)⟩,Z954,Z1811,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z449 65),(R Z4120 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1142 21),Z2031,Z3317⟩,⟨Z541,(R Z1389 u92 92),Z2333,Z3661⟩,⟨(R Z747 u143 143),(R u63 Z1563 63),(R Z2483 u108 108),Z3935⟩⟩,⟨⟨⟨Z172,Z4039,Z172,Z172⟩,Z990,(R u37 Z1882 37),(R u121 Z2943 121)⟩,⟨⟨Z477,(R Z4154 u120 120),Z477,Z477⟩,Z1193,(R u57 Z2080 57),Z3415⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u85 Z1493 85),Z2354,Z3749⟩,⟨Z792,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u52 Z2600 52),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3963 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,Z797,Z1642,(R Z2642 u116 116)⟩,⟨⟨Z178,(R Z4046 u120 120),Z178,Z178⟩,(R u52 Z1005 52),(R u101 Z1894 101),(R u121 Z2979 121)⟩,⟨Z484,Z1202,(R u121 Z2102 121),Z3424⟩,⟨Z596,Z1504,Z2366,Z3765⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3983,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z297 u69 69),Z4069,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1060 85),(R u101 Z1935 101),Z3158⟩,⟨Z505,(R u121 Z1271 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3500⟩,⟨(R (R Z666 u69 69) u79 79),Z1529,(R u63 Z2388 63),Z3899⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4003,(R u65 Z67 65),(R u65 Z67 65)⟩,Z923,Z1785,(R u63 Z2824 63)⟩,⟨⟨Z405,Z4092,Z405,Z405⟩,(R u85 Z1108 85),(R u101 Z1987 101),Z3209⟩,⟨Z522,Z1339,(R Z2299 u173 173),Z3608⟩,⟨Z712,Z1548,Z2435,Z3922⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4024,(R u65 Z128 65),(R u65 Z128 65)⟩,Z969,(R u100 Z1857 100),(R u121 Z2932 121)⟩,⟨⟨Z462,Z4128,Z462,Z462⟩,(R u85 Z1159 85),Z2046,Z3323⟩,⟨Z554,Z1447,Z2342,Z3670⟩,⟨Z781,(R u63 Z1573 63),(R Z2511 u50 50),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3967 u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,Z816,(R Z1654 u92 92),Z2646⟩,⟨⟨(R u100 Z183 100),Z4052,(R u100 Z183 100),(R u100 Z183 100)⟩,(R (R Z1037 u92 92) u116 116),(R u101 (R Z1904 u69 69) 101),(R u121 Z3039 121)⟩,⟨Z491,Z1219,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3430⟩,⟨(R (R Z615 u92 92) u108 108),Z1511,Z2370,Z3816⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3987,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 (R u65 Z862 65) 85),(R (R Z1735 u36 36) u50 50),Z2768⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4074,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z509,Z1288,Z2211,Z3517⟩,⟨Z671,Z1536,(R u63 Z2392 63),Z3904⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4007,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u114 Z928 114),(R u100 Z1798 100),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R Z429 u137 137),Z4099,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1128,(R u101 Z1999 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z529,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3632⟩,⟨Z720,Z1556,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3926⟩⟩,⟨⟨⟨Z141,Z4029,Z141,Z141⟩,Z980,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u121 Z2936 121)⟩,⟨⟨Z470,Z4135,Z470,Z470⟩,(R u85 Z1170 85),(R u100 Z2055 100),Z3328⟩,⟨(R Z561 u79 79),(R Z1470 u157 157),Z2346,Z3697⟩,⟨Z785,(R (R Z1603 u79 79) u127 127),(R (R u114 Z2588 114) u116 116),Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3972 u79 79),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z820,(R Z1658 u92 92),(R u60 (R u52 Z2665 52) 60)⟩,⟨⟨(R u100 Z187 100),Z4058,(R u100 Z187 100),(R u100 Z187 100)⟩,(R (R Z1041 u92 92) u116 116),(R u37 Z1908 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z497,Z1235,Z2161,Z3447⟩,⟨(R Z639 u5 5),Z1516,Z2374,Z3824⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3991,(R u1 Z41 1),(R u1 Z41 1)⟩,Z883,(R u100 Z1753 100),(R u114 Z2798 114)⟩,⟨⟨Z363,Z4082,Z363,Z363⟩,(R u21 Z1080 21),(R u37 Z1959 37),Z3192⟩,⟨Z513,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2220 u108 108),Z3524⟩,⟨Z690,Z1540,(R u63 Z2399 63),Z3909⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4013,(R u1 Z91 1),(R u1 Z91 1)⟩,Z941,Z1808,Z2869⟩,⟨⟨(R u65 Z443 65),Z4117,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1132 21),Z2020,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨Z533,Z1384,Z2329,Z3645⟩,⟨Z734,(R u63 Z1560 63),Z2470,Z3931⟩⟩,⟨⟨⟨Z155,Z4035,Z155,Z155⟩,Z985,(R u37 Z1875 37),(R u121 Z2940 121)⟩,⟨⟨Z474,Z4149,Z474,Z474⟩,Z1187,(R u57 Z2070 57),Z3384⟩,⟨Z566,(R u85 Z1487 85),Z2351,Z3745⟩,⟨Z789,(R (R Z1627 u28 28) u160 160),(R u114 Z2592 114),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3977 u79 79) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z824 u79 79),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z288,Z4063,Z288,Z288⟩,(R u21 Z1048 21),(R Z1931 u166 166),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z501,(R u57 Z1248 57),(R Z2167 u108 108),Z3489⟩,⟨Z651,Z1521,Z2383,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3997,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z906 u50 50),(R u114 Z1757 114),(R u63 Z2811 63)⟩,⟨⟨Z399,Z4086,Z399,Z399⟩,(R u85 Z1103 85),(R u37 Z1970 37),Z3205⟩,⟨Z518,(R Z1335 u92 92),(R u37 Z2278 37),Z3601⟩,⟨Z699,Z1544,Z2409,Z3918⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4019,(R u1 Z104 1),(R u1 Z104 1)⟩,Z956,Z1817,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z450 65),Z4122,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1143 21),(R Z2033 u36 36),Z3318⟩,⟨Z542,(R Z1390 u92 92),Z2335,Z3663⟩,⟨(R Z748 u143 143),(R u63 Z1566 63),(R Z2484 u108 108),(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4040,(R u100 Z174 100),(R u100 Z174 100)⟩,Z992,(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121)⟩,⟨⟨Z478,(R Z4155 u120 120),Z478,Z478⟩,Z1196,Z2086,Z3417⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1496,Z2356,Z3750⟩,⟨Z793,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u52 Z2604 52),(R Z3957 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3964 u79 79),(R u1 Z6 1),(R u1 Z6 1)⟩,Z801,Z1646,(R Z2643 u116 116)⟩,⟨⟨(R u100 Z180 100),Z4048,(R u100 Z180 100),(R u100 Z180 100)⟩,(R (R Z1010 u28 28) u148 148),(R u101 Z1895 101),(R u121 (R u114 Z2980 114) 121)⟩,⟨Z486,Z1205,(R u121 Z2106 121),Z3425⟩,⟨(R Z612 u92 92),Z1506,Z2367,Z3774⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3984,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z300,Z4070,Z300,Z300⟩,(R u85 Z1061 85),(R u101 Z1936 101),Z3168⟩,⟨Z506,(R u121 Z1274 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3501⟩,⟨(R (R Z668 u69 69) u79 79),Z1530,Z2389,Z3900⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4004,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u114 Z924 114),(R Z1788 u36 36),Z2829⟩,⟨⟨Z406,Z4093,Z406,Z406⟩,(R u85 Z1109 85),(R u101 Z1995 101),Z3210⟩,⟨Z524,(R Z1340 u92 92),(R u101 Z2304 101),Z3611⟩,⟨Z713,Z1550,Z2439,Z3923⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4025,(R u65 Z129 65),(R u65 Z129 65)⟩,Z970,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u121 Z2933 121)⟩,⟨⟨Z463,(R Z4129 u120 120),Z463,Z463⟩,(R u85 Z1166 85),(R u100 Z2048 100),Z3325⟩,⟨Z558,(R u21 Z1449 21),Z2343,Z3689⟩,⟨Z782,Z1574,(R u121 (R u114 Z2516 114) 121),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3968 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,Z817,(R Z1655 u92 92),(R u60 (R u52 Z2652 52) 60)⟩,⟨⟨Z184,Z4054,Z184,Z184⟩,(R Z1038 u116 116),Z1905,(R u121 Z3040 121)⟩,⟨Z492,Z1222,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3441⟩,⟨(R (R Z616 u92 92) u108 108),Z1512,Z2371,Z3820⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3988,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R u65 Z868 65) 85),(R u100 Z1749 100),(R Z2776 u50 50)⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R Z4075 u120 120),(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1076,(R u101 Z1941 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z510,Z1305,(R Z2217 u108 108),Z3519⟩,⟨Z681,Z1537,(R u63 Z2394 63),Z3905⟩⟩,⟨⟨⟨Z87,Z4008,Z87,Z87⟩,(R u114 Z929 114),(R u100 Z1799 100),(R u52 Z2860 52)⟩,⟨⟨(R u65 Z434 65),Z4100,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1129,(R u101 Z2000 101),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z530,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2320 101),Z3635⟩,⟨Z723,(R u63 Z1557 63),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3927⟩⟩,⟨⟨⟨Z146,(R Z4030 u120 120),Z146,Z146⟩,Z981,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z2937 121)⟩,⟨⟨Z471,(R Z4137 u120 120),Z471,Z471⟩,(R u85 Z1171 85),(R Z2061 u120 120),Z3351⟩,⟨(R Z563 u79 79),(R u85 Z1475 85),Z2347,Z3701⟩,⟨Z786,Z1606,(R (R u114 Z2589 114) u116 116),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3974 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,Z821,Z1659,(R u52 (R (R Z2670 u36 36) u50 50) 52)⟩,⟨⟨Z188,Z4059,Z188,Z188⟩,(R u21 Z1044 21),(R u37 Z1910 37),(R u57 Z3111 57)⟩,⟨Z498,(R u57 Z1239 57),(R Z2164 u108 108),Z3471⟩,⟨(R Z640 u5 5),Z1517,Z2375,Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3992,(R u1 Z43 1),(R u1 Z43 1)⟩,Z894,(R u114 (R u100 Z1754 100) 114),Z2799⟩,⟨⟨Z366,Z4083,Z366,Z366⟩,(R u21 Z1081 21),(R u37 Z1960 37),Z3198⟩,⟨Z515,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2221 u108 108),Z3525⟩,⟨(R Z692 u142 142),Z1541,(R u63 Z2401 63),Z3911⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4014,(R u1 Z92 1),(R u1 Z92 1)⟩,Z944,Z1809,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u65 Z446 65),Z4118,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1133 21),Z2025,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨Z534,Z1387,Z2330,Z3649⟩,⟨Z743,Z1561,Z2471,Z3933⟩⟩,⟨⟨⟨Z158,Z4036,Z158,Z158⟩,Z988,(R u37 Z1878 37),(R u121 Z2941 121)⟩,⟨⟨Z475,(R Z4150 u120 120),Z475,Z475⟩,Z1190,(R u57 Z2074 57),Z3388⟩,⟨Z567,(R u85 Z1488 85),Z2352,Z3746⟩,⟨Z790,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R u114 Z2593 114) u116 116),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3979 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z825 u79 79),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z290,Z4065,Z290,Z290⟩,(R u21 Z1049 21),(R u101 Z1932 101),(R u121 Z3137 121)⟩,⟨Z502,(R u57 Z1251 57),Z2168,Z3491⟩,⟨Z654,Z1524,(R u63 Z2385 63),Z3896⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3998,(R u65 Z63 65),(R u65 Z63 65)⟩,Z920,(R u114 Z1758 114),(R u63 Z2814 63)⟩,⟨⟨Z400,Z4089,Z400,Z400⟩,(R u85 Z1104 85),(R u37 Z1972 37),Z3206⟩,⟨Z519,(R Z1336 u92 92),(R u37 Z2281 37),Z3602⟩,⟨Z700,Z1545,Z2413,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4020,(R u65 Z116 65),(R u65 Z116 65)⟩,Z959,(R u100 Z1845 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z455,Z4124,Z455,Z455⟩,(R u21 Z1144 21),(R Z2034 u36 36),Z3319⟩,⟨Z546,(R Z1391 u92 92),Z2339,Z3665⟩,⟨Z777,(R u63 Z1569 63),Z2485,Z3938⟩⟩,⟨⟨⟨Z175,Z4041,Z175,Z175⟩,(R u52 Z993 52),(R u101 Z1889 101),(R u121 Z2945 121)⟩,⟨⟨Z479,Z4158,Z479,Z479⟩,Z1197,(R u121 Z2093 121),Z3418⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1500,Z2358,Z3752⟩,⟨Z794,Z1635,Z2607,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3965 u79 79),(R u1 Z7 1),(R u1 Z7 1)⟩,Z814,Z1647,(R Z2644 u116 116)⟩,⟨⟨Z181,Z4050,Z181,Z181⟩,Z1016,(R u101 Z1898 101),(R u121 (R u114 Z2981 114) 121)⟩,⟨Z488,Z1213,Z2117,Z3427⟩,⟨(R Z613 u108 108),Z1507,Z2368,Z3795⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3985,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R u1 Z847 1) 21),Z1712,Z2753⟩,⟨⟨(R Z323 u5 5),Z4072,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1065 85),(R u101 Z1937 101),Z3178⟩,⟨Z507,(R u121 Z1277 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3505⟩,⟨(R Z669 u69 69),Z1532,(R u63 Z2390 63),Z3901⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4005,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u114 Z925 114),(R u100 Z1796 100),Z2851⟩,⟨⟨(R u1 Z408 1),(R Z4095 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1111 85),(R u101 Z1996 101),(R u63 Z3227 63)⟩,⟨Z525,Z1341,(R u101 Z2311 101),Z3612⟩,⟨Z718,Z1553,Z2450,Z3924⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4027,(R u65 Z130 65),(R u65 Z130 65)⟩,Z971,(R (R u100 Z1866 100) u108 108),(R u121 Z2934 121)⟩,⟨⟨Z465,Z4131,Z465,Z465⟩,(R u85 Z1168 85),(R u100 Z2050 100),Z3326⟩,⟨(R Z559 u79 79),(R u21 Z1452 21),Z2344,Z3690⟩,⟨Z783,Z1580,(R u114 Z2574 114),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3970 u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,Z818,Z1656,(R u52 Z2654 52)⟩,⟨⟨(R u100 Z185 100),Z4055,(R u100 Z185 100),(R u100 Z185 100)⟩,(R (R Z1039 u92 92) u116 116),(R u37 Z1906 37),(R u121 Z3041 121)⟩,⟨Z495,Z1225,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3445⟩,⟨(R (R Z617 u92 92) u108 108),Z1513,Z2372,Z3821⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3989,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R u65 Z873 65) 85),(R u114 (R u100 Z1750 100) 114),(R u114 Z2796 114)⟩,⟨⟨Z353,Z4077,Z353,Z353⟩,(R u21 Z1077 21),Z1957,(R (R Z3182 u64 64) u190 190)⟩,⟨Z511,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2218 u108 108),Z3521⟩,⟨Z683,Z1538,Z2395,Z3907⟩⟩,⟨⟨⟨Z88,(R Z4009 u120 120),Z88,Z88⟩,Z930,(R u100 Z1800 100),Z2862⟩,⟨⟨(R u65 Z437 65),Z4114,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1130 21),Z2011,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z531,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2322 101),Z3639⟩,⟨Z727,Z1558,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3929⟩⟩,⟨⟨⟨Z149,Z4032,Z149,Z149⟩,Z982,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u121 Z2938 121)⟩,⟨⟨Z472,Z4139,Z472,Z472⟩,Z1180,Z2064,Z3357⟩,⟨(R Z564 u79 79),(R u85 Z1481 85),Z2348,Z3703⟩,⟨Z787,Z1608,(R (R u114 Z2590 114) u116 116),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3975 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,Z822,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z270 u5 5),Z4060,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1045 21),(R u37 Z1911 37),(R u57 Z3112 57)⟩,⟨Z499,(R u57 Z1242 57),(R Z2165 u108 108),Z3473⟩,⟨(R Z642 u5 5),Z1518,Z2379,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3995,(R u1 Z44 1),(R u1 Z44 1)⟩,Z897,(R u114 Z1755 114),(R Z2803 u120 120)⟩,⟨⟨Z372,Z4084,Z372,Z372⟩,(R u21 Z1083 21),(R u37 Z1961 37),Z3199⟩,⟨Z516,Z1331,Z2222,Z3550⟩,⟨(R Z693 u142 142),Z1542,(R u63 Z2402 63),(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4017,(R u1 Z102 1),(R u1 Z102 1)⟩,Z945,Z1810,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z447 65),Z4119,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1140 21),Z2026,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨Z538,(R Z1388 u92 92),Z2332,Z3651⟩,⟨(R Z745 u143 143),(R u63 Z1562 63),(R Z2482 u108 108),Z3934⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4037,(R Z164 u36 36),(R Z164 u36 36)⟩,Z989,(R u37 Z1879 37),(R u121 Z2942 121)⟩,⟨⟨Z476,Z4152,Z476,Z476⟩,Z1191,(R u57 Z2076 57),Z3412⟩,⟨(R (R Z586 u28 28) u140 140),(R u85 Z1490 85),Z2353,Z3747⟩,⟨Z791,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2594,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3981,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z827 u79 79),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z291,Z4066,Z291,Z291⟩,(R u21 Z1053 21),(R u101 Z1933 101),(R u121 Z3138 121)⟩,⟨Z503,(R u121 Z1265 121),(R Z2169 u108 108),Z3495⟩,⟨Z663,Z1525,Z2386,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3999,(R u65 Z64 65),(R u65 Z64 65)⟩,Z921,Z1765,(R u63 Z2815 63)⟩,⟨⟨Z402,Z4090,Z402,Z402⟩,(R u85 Z1106 85),(R u101 Z1985 101),Z3207⟩,⟨Z520,(R Z1337 u92 92),(R u37 Z2284 37),Z3603⟩,⟨Z701,Z1546,(R (R Z2432 u79 79) u127 127),Z3920⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4021,(R u65 Z117 65),(R u65 Z117 65)⟩,Z967,(R u100 Z1848 100),(R u121 Z2930 121)⟩,⟨⟨Z459,Z4126,Z459,Z459⟩,(R u85 Z1156 85),(R u100 Z2042 100),Z3321⟩,⟨Z547,(R Z1392 u92 92),Z2340,Z3666⟩,⟨Z778,(R u63 Z1571 63),(R Z2486 u108 108),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4043,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u52 Z996 52),(R u101 Z1890 101),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z480,(R Z4163 u120 120),Z480,Z480⟩,Z1199,(R u121 Z2096 121),Z3420⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1501,Z2359,Z3756⟩,⟨Z795,Z1640,Z2613,(R Z3961 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
